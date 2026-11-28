module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27136_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27136_0_start : Option (Grid 12) := box27136_0_startRows.map Grid.ofRows
private theorem box27136_0_start_eq : (some (angleStart row27136Pattern row27136Cuts (203787883138514, 204157319045446))) = box27136_0_start := by decide +kernel

private def box27136_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_start.bind (run row27136Orientation.signs 15 0x32102130321021303210927676922130321092767692213054a3ba539041))).map Grid.toRows)
private def box27136_0_gram0_run0 : Option (Grid 12) := box27136_0_gram0_run0Rows.map Grid.ofRows
private theorem box27136_0_gram0_run0_eq : (box27136_0_start.bind (run row27136Orientation.signs 15 0x32102130321021303210927676922130321092767692213054a3ba539041)) = box27136_0_gram0_run0 := by decide +kernel

private theorem box27136_0_gram0_run : box27136_0_start.bind (run row27136Orientation.signs 15 0x32102130321021303210927676922130321092767692213054a3ba539041) = box27136_0_gram0_run0 :=
  box27136_0_gram0_run0_eq

private def box27136_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram0_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27136_0_gram0_left : Option (Grid 12) := box27136_0_gram0_leftRows.map Grid.ofRows
private theorem box27136_0_gram0_left_eq : splitChild? row27136Orientation.signs box27136_0_gram0_run0 0 0 4 7 (-108883598559678) false = box27136_0_gram0_left := by decide +kernel

private def box27136_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram0_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27136_0_gram0_right : Option (Grid 12) := box27136_0_gram0_rightRows.map Grid.ofRows
private theorem box27136_0_gram0_right_eq : splitChild? row27136Orientation.signs box27136_0_gram0_run0 0 0 4 7 (-108883598559678) true = box27136_0_gram0_right := by decide +kernel

private def box27136_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram0_left.bind (run row27136Orientation.signs 3 0x97a4749897a4))).map Grid.toRows)
private def box27136_0_gram1_run0 : Option (Grid 12) := box27136_0_gram1_run0Rows.map Grid.ofRows
private theorem box27136_0_gram1_run0_eq : (box27136_0_gram0_left.bind (run row27136Orientation.signs 3 0x97a4749897a4)) = box27136_0_gram1_run0 := by decide +kernel

private theorem box27136_0_gram1_run : box27136_0_gram0_left.bind (run row27136Orientation.signs 3 0x97a4749897a4) = box27136_0_gram1_run0 :=
  box27136_0_gram1_run0_eq

def box27136_0_gram1 : Tree 12 := .close 3 0x97a4749897a4
private theorem box27136_0_gram1_checked : box27136_0_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27136_0_gram1_run (by decide +kernel)

private def box27136_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram0_right.bind (run row27136Orientation.signs 2 0x93a4a974))).map Grid.toRows)
private def box27136_0_gram2_run0 : Option (Grid 12) := box27136_0_gram2_run0Rows.map Grid.ofRows
private theorem box27136_0_gram2_run0_eq : (box27136_0_gram0_right.bind (run row27136Orientation.signs 2 0x93a4a974)) = box27136_0_gram2_run0 := by decide +kernel

private theorem box27136_0_gram2_run : box27136_0_gram0_right.bind (run row27136Orientation.signs 2 0x93a4a974) = box27136_0_gram2_run0 :=
  box27136_0_gram2_run0_eq

private def box27136_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram2_run0 0 0 3 7 (111320701832466) false).map Grid.toRows)
private def box27136_0_gram2_left : Option (Grid 12) := box27136_0_gram2_leftRows.map Grid.ofRows
private theorem box27136_0_gram2_left_eq : splitChild? row27136Orientation.signs box27136_0_gram2_run0 0 0 3 7 (111320701832466) false = box27136_0_gram2_left := by decide +kernel

private def box27136_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram2_run0 0 0 3 7 (111320701832466) true).map Grid.toRows)
private def box27136_0_gram2_right : Option (Grid 12) := box27136_0_gram2_rightRows.map Grid.ofRows
private theorem box27136_0_gram2_right_eq : splitChild? row27136Orientation.signs box27136_0_gram2_run0 0 0 3 7 (111320701832466) true = box27136_0_gram2_right := by decide +kernel

private def box27136_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram2_left.bind (run row27136Orientation.signs 7 0x543154a753a773a575a375bab7a3))).map Grid.toRows)
private def box27136_0_gram3_run0 : Option (Grid 12) := box27136_0_gram3_run0Rows.map Grid.ofRows
private theorem box27136_0_gram3_run0_eq : (box27136_0_gram2_left.bind (run row27136Orientation.signs 7 0x543154a753a773a575a375bab7a3)) = box27136_0_gram3_run0 := by decide +kernel

private theorem box27136_0_gram3_run : box27136_0_gram2_left.bind (run row27136Orientation.signs 7 0x543154a753a773a575a375bab7a3) = box27136_0_gram3_run0 :=
  box27136_0_gram3_run0_eq

def box27136_0_gram3 : Tree 12 := .close 7 0x543154a753a773a575a375bab7a3
private theorem box27136_0_gram3_checked : box27136_0_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27136_0_gram3_run (by decide +kernel)

private theorem box27136_0_gram4_run : box27136_0_gram2_right.bind (run row27136Orientation.signs 0 0x0) = box27136_0_gram2_right :=
  run_from_zero row27136Orientation.signs 0 box27136_0_gram2_right

private def box27136_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram2_right 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27136_0_gram4_left : Option (Grid 12) := box27136_0_gram4_leftRows.map Grid.ofRows
private theorem box27136_0_gram4_left_eq : splitChild? row27136Orientation.signs box27136_0_gram2_right 0 0 4 7 (-61246738316794) false = box27136_0_gram4_left := by decide +kernel

private def box27136_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram2_right 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27136_0_gram4_right : Option (Grid 12) := box27136_0_gram4_rightRows.map Grid.ofRows
private theorem box27136_0_gram4_right_eq : splitChild? row27136Orientation.signs box27136_0_gram2_right 0 0 4 7 (-61246738316794) true = box27136_0_gram4_right := by decide +kernel

private def box27136_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram4_left.bind (run row27136Orientation.signs 5 0xa1b5b198b9a37194a974))).map Grid.toRows)
private def box27136_0_gram5_run0 : Option (Grid 12) := box27136_0_gram5_run0Rows.map Grid.ofRows
private theorem box27136_0_gram5_run0_eq : (box27136_0_gram4_left.bind (run row27136Orientation.signs 5 0xa1b5b198b9a37194a974)) = box27136_0_gram5_run0 := by decide +kernel

private theorem box27136_0_gram5_run : box27136_0_gram4_left.bind (run row27136Orientation.signs 5 0xa1b5b198b9a37194a974) = box27136_0_gram5_run0 :=
  box27136_0_gram5_run0_eq

private def box27136_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram5_run0 0 0 3 7 (153741284255219) false).map Grid.toRows)
private def box27136_0_gram5_left : Option (Grid 12) := box27136_0_gram5_leftRows.map Grid.ofRows
private theorem box27136_0_gram5_left_eq : splitChild? row27136Orientation.signs box27136_0_gram5_run0 0 0 3 7 (153741284255219) false = box27136_0_gram5_left := by decide +kernel

private def box27136_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram5_run0 0 0 3 7 (153741284255219) true).map Grid.toRows)
private def box27136_0_gram5_right : Option (Grid 12) := box27136_0_gram5_rightRows.map Grid.ofRows
private theorem box27136_0_gram5_right_eq : splitChild? row27136Orientation.signs box27136_0_gram5_run0 0 0 3 7 (153741284255219) true = box27136_0_gram5_right := by decide +kernel

private theorem box27136_0_gram6_run : box27136_0_gram5_left.bind (run row27136Orientation.signs 0 0x0) = box27136_0_gram5_left :=
  run_from_zero row27136Orientation.signs 0 box27136_0_gram5_left

private def box27136_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram5_left 0 0 4 7 (-85065168438236) false).map Grid.toRows)
private def box27136_0_gram6_left : Option (Grid 12) := box27136_0_gram6_leftRows.map Grid.ofRows
private theorem box27136_0_gram6_left_eq : splitChild? row27136Orientation.signs box27136_0_gram5_left 0 0 4 7 (-85065168438236) false = box27136_0_gram6_left := by decide +kernel

private def box27136_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram5_left 0 0 4 7 (-85065168438236) true).map Grid.toRows)
private def box27136_0_gram6_right : Option (Grid 12) := box27136_0_gram6_rightRows.map Grid.ofRows
private theorem box27136_0_gram6_right_eq : splitChild? row27136Orientation.signs box27136_0_gram5_left 0 0 4 7 (-85065168438236) true = box27136_0_gram6_right := by decide +kernel

private def box27136_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram6_left.bind (run row27136Orientation.signs 12 0xb296b2a3927121903270a29797a471a4a194a97490747043))).map Grid.toRows)
private def box27136_0_gram7_run0 : Option (Grid 12) := box27136_0_gram7_run0Rows.map Grid.ofRows
private theorem box27136_0_gram7_run0_eq : (box27136_0_gram6_left.bind (run row27136Orientation.signs 12 0xb296b2a3927121903270a29797a471a4a194a97490747043)) = box27136_0_gram7_run0 := by decide +kernel

private theorem box27136_0_gram7_run : box27136_0_gram6_left.bind (run row27136Orientation.signs 12 0xb296b2a3927121903270a29797a471a4a194a97490747043) = box27136_0_gram7_run0 :=
  box27136_0_gram7_run0_eq

def box27136_0_gram7 : Tree 12 := .close 12 0xb296b2a3927121903270a29797a471a4a194a97490747043
private theorem box27136_0_gram7_checked : box27136_0_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_0_gram7_run (by decide +kernel)

private def box27136_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram6_right.bind (run row27136Orientation.signs 15 0xb2a9a297b2969276a974b9a37692927121909043978193ba71a4a194a974))).map Grid.toRows)
private def box27136_0_gram8_run0 : Option (Grid 12) := box27136_0_gram8_run0Rows.map Grid.ofRows
private theorem box27136_0_gram8_run0_eq : (box27136_0_gram6_right.bind (run row27136Orientation.signs 15 0xb2a9a297b2969276a974b9a37692927121909043978193ba71a4a194a974)) = box27136_0_gram8_run0 := by decide +kernel

private theorem box27136_0_gram8_run : box27136_0_gram6_right.bind (run row27136Orientation.signs 15 0xb2a9a297b2969276a974b9a37692927121909043978193ba71a4a194a974) = box27136_0_gram8_run0 :=
  box27136_0_gram8_run0_eq

def box27136_0_gram8 : Tree 12 := .close 15 0xb2a9a297b2969276a974b9a37692927121909043978193ba71a4a194a974
private theorem box27136_0_gram8_checked : box27136_0_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27136_0_gram8_run (by decide +kernel)

def box27136_0_gram6 : Tree 12 := .split 0 0x0 4 7 (-85065168438236) box27136_0_gram7 box27136_0_gram8
private theorem box27136_0_gram6_checked : box27136_0_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27136_0_gram6_run box27136_0_gram6_left_eq box27136_0_gram6_right_eq box27136_0_gram7_checked box27136_0_gram8_checked

private def box27136_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram5_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_0_gram9_run0 : Option (Grid 12) := box27136_0_gram9_run0Rows.map Grid.ofRows
private theorem box27136_0_gram9_run0_eq : (box27136_0_gram5_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_0_gram9_run0 := by decide +kernel

private theorem box27136_0_gram9_run : box27136_0_gram5_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_0_gram9_run0 :=
  box27136_0_gram9_run0_eq

def box27136_0_gram9 : Tree 12 := .close 1 0x7043
private theorem box27136_0_gram9_checked : box27136_0_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27136_0_gram9_run (by decide +kernel)

def box27136_0_gram5 : Tree 12 := .split 5 0xa1b5b198b9a37194a974 3 7 (153741284255219) box27136_0_gram6 box27136_0_gram9
private theorem box27136_0_gram5_checked : box27136_0_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27136_0_gram5_run box27136_0_gram5_left_eq box27136_0_gram5_right_eq box27136_0_gram6_checked box27136_0_gram9_checked

private def box27136_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram4_right.bind (run row27136Orientation.signs 4 0xa1b5b198b9a3a974))).map Grid.toRows)
private def box27136_0_gram10_run0 : Option (Grid 12) := box27136_0_gram10_run0Rows.map Grid.ofRows
private theorem box27136_0_gram10_run0_eq : (box27136_0_gram4_right.bind (run row27136Orientation.signs 4 0xa1b5b198b9a3a974)) = box27136_0_gram10_run0 := by decide +kernel

private theorem box27136_0_gram10_run : box27136_0_gram4_right.bind (run row27136Orientation.signs 4 0xa1b5b198b9a3a974) = box27136_0_gram10_run0 :=
  box27136_0_gram10_run0_eq

private def box27136_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram10_run0 0 0 3 7 (157739010438956) false).map Grid.toRows)
private def box27136_0_gram10_left : Option (Grid 12) := box27136_0_gram10_leftRows.map Grid.ofRows
private theorem box27136_0_gram10_left_eq : splitChild? row27136Orientation.signs box27136_0_gram10_run0 0 0 3 7 (157739010438956) false = box27136_0_gram10_left := by decide +kernel

private def box27136_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram10_run0 0 0 3 7 (157739010438956) true).map Grid.toRows)
private def box27136_0_gram10_right : Option (Grid 12) := box27136_0_gram10_rightRows.map Grid.ofRows
private theorem box27136_0_gram10_right_eq : splitChild? row27136Orientation.signs box27136_0_gram10_run0 0 0 3 7 (157739010438956) true = box27136_0_gram10_right := by decide +kernel

private theorem box27136_0_gram11_run : box27136_0_gram10_left.bind (run row27136Orientation.signs 0 0x0) = box27136_0_gram10_left :=
  run_from_zero row27136Orientation.signs 0 box27136_0_gram10_left

private def box27136_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram10_left 0 0 4 7 (-37428308195352) false).map Grid.toRows)
private def box27136_0_gram11_left : Option (Grid 12) := box27136_0_gram11_leftRows.map Grid.ofRows
private theorem box27136_0_gram11_left_eq : splitChild? row27136Orientation.signs box27136_0_gram10_left 0 0 4 7 (-37428308195352) false = box27136_0_gram11_left := by decide +kernel

private def box27136_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram10_left 0 0 4 7 (-37428308195352) true).map Grid.toRows)
private def box27136_0_gram11_right : Option (Grid 12) := box27136_0_gram11_rightRows.map Grid.ofRows
private theorem box27136_0_gram11_right_eq : splitChild? row27136Orientation.signs box27136_0_gram10_left 0 0 4 7 (-37428308195352) true = box27136_0_gram11_right := by decide +kernel

private def box27136_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram11_left.bind (run row27136Orientation.signs 12 0xb9a3904393bab9a393bab9a3704171a4a1947194a9747043))).map Grid.toRows)
private def box27136_0_gram12_run0 : Option (Grid 12) := box27136_0_gram12_run0Rows.map Grid.ofRows
private theorem box27136_0_gram12_run0_eq : (box27136_0_gram11_left.bind (run row27136Orientation.signs 12 0xb9a3904393bab9a393bab9a3704171a4a1947194a9747043)) = box27136_0_gram12_run0 := by decide +kernel

private theorem box27136_0_gram12_run : box27136_0_gram11_left.bind (run row27136Orientation.signs 12 0xb9a3904393bab9a393bab9a3704171a4a1947194a9747043) = box27136_0_gram12_run0 :=
  box27136_0_gram12_run0_eq

private def box27136_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram12_run0 0 0 3 7 (134529856135711) false).map Grid.toRows)
private def box27136_0_gram12_left : Option (Grid 12) := box27136_0_gram12_leftRows.map Grid.ofRows
private theorem box27136_0_gram12_left_eq : splitChild? row27136Orientation.signs box27136_0_gram12_run0 0 0 3 7 (134529856135711) false = box27136_0_gram12_left := by decide +kernel

private def box27136_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram12_run0 0 0 3 7 (134529856135711) true).map Grid.toRows)
private def box27136_0_gram12_right : Option (Grid 12) := box27136_0_gram12_rightRows.map Grid.ofRows
private theorem box27136_0_gram12_right_eq : splitChild? row27136Orientation.signs box27136_0_gram12_run0 0 0 3 7 (134529856135711) true = box27136_0_gram12_right := by decide +kernel

private def box27136_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram12_left.bind (run row27136Orientation.signs 32 0xa297a296927676a4a694a974a6b3a9b263b276926492a67264726372976276429281827142319721423071302130321032ba42a76497b2969276a2b3769282919281827170412130321032bab296927121902180713080437041713084738273807370417130))).map Grid.toRows)
private def box27136_0_gram13_run0 : Option (Grid 12) := box27136_0_gram13_run0Rows.map Grid.ofRows
private theorem box27136_0_gram13_run0_eq : (box27136_0_gram12_left.bind (run row27136Orientation.signs 32 0xa297a296927676a4a694a974a6b3a9b263b276926492a67264726372976276429281827142319721423071302130321032ba42a76497b2969276a2b3769282919281827170412130321032bab296927121902180713080437041713084738273807370417130)) = box27136_0_gram13_run0 := by decide +kernel

private def box27136_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram13_run0.bind (run row27136Orientation.signs 19 0xa297a296927676a4a694a974a6b3a9b263b276926492a6726472637297627642928182714231))).map Grid.toRows)
private def box27136_0_gram13_run32 : Option (Grid 12) := box27136_0_gram13_run32Rows.map Grid.ofRows
private theorem box27136_0_gram13_run32_eq : (box27136_0_gram13_run0.bind (run row27136Orientation.signs 19 0xa297a296927676a4a694a974a6b3a9b263b276926492a6726472637297627642928182714231)) = box27136_0_gram13_run32 := by decide +kernel

private theorem box27136_0_gram13_run : box27136_0_gram12_left.bind (run row27136Orientation.signs 51 0xa297a296927676a4a694a974a6b3a9b263b276926492a67264726372976276429281827142319721423071302130321032ba42a76497b2969276a2b3769282919281827170412130321032bab296927121902180713080437041713084738273807370417130) = box27136_0_gram13_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0xa297a296927676a4a694a974a6b3a9b263b276926492a67264726372976276429281827142319721423071302130321032ba42a76497b2969276a2b3769282919281827170412130321032bab296927121902180713080437041713084738273807370417130 box27136_0_gram13_run0_eq (box27136_0_gram13_run32_eq)

def box27136_0_gram13 : Tree 12 := .close 51 0xa297a296927676a4a694a974a6b3a9b263b276926492a67264726372976276429281827142319721423071302130321032ba42a76497b2969276a2b3769282919281827170412130321032bab296927121902180713080437041713084738273807370417130
private theorem box27136_0_gram13_checked : box27136_0_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27136_0_gram13_run (by decide +kernel)

private def box27136_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram12_right.bind (run row27136Orientation.signs 32 0xa297927676a4a974a6b3a2b363b2769264926472637297627642928182714231972142302130321032baa6976497b29692767692928182712130321032bab2969271219021807130827380737043))).map Grid.toRows)
private def box27136_0_gram14_run0 : Option (Grid 12) := box27136_0_gram14_run0Rows.map Grid.ofRows
private theorem box27136_0_gram14_run0_eq : (box27136_0_gram12_right.bind (run row27136Orientation.signs 32 0xa297927676a4a974a6b3a2b363b2769264926472637297627642928182714231972142302130321032baa6976497b29692767692928182712130321032bab2969271219021807130827380737043)) = box27136_0_gram14_run0 := by decide +kernel

private def box27136_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram14_run0.bind (run row27136Orientation.signs 7 0xa297927676a4a974a6b3a2b363b2))).map Grid.toRows)
private def box27136_0_gram14_run32 : Option (Grid 12) := box27136_0_gram14_run32Rows.map Grid.ofRows
private theorem box27136_0_gram14_run32_eq : (box27136_0_gram14_run0.bind (run row27136Orientation.signs 7 0xa297927676a4a974a6b3a2b363b2)) = box27136_0_gram14_run32 := by decide +kernel

private theorem box27136_0_gram14_run : box27136_0_gram12_right.bind (run row27136Orientation.signs 39 0xa297927676a4a974a6b3a2b363b2769264926472637297627642928182714231972142302130321032baa6976497b29692767692928182712130321032bab2969271219021807130827380737043) = box27136_0_gram14_run32 :=
  run_from_eq row27136Orientation.signs 32 7 0xa297927676a4a974a6b3a2b363b2769264926472637297627642928182714231972142302130321032baa6976497b29692767692928182712130321032bab2969271219021807130827380737043 box27136_0_gram14_run0_eq (box27136_0_gram14_run32_eq)

def box27136_0_gram14 : Tree 12 := .close 39 0xa297927676a4a974a6b3a2b363b2769264926472637297627642928182714231972142302130321032baa6976497b29692767692928182712130321032bab2969271219021807130827380737043
private theorem box27136_0_gram14_checked : box27136_0_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27136_0_gram14_run (by decide +kernel)

def box27136_0_gram12 : Tree 12 := .split 12 0xb9a3904393bab9a393bab9a3704171a4a1947194a9747043 3 7 (134529856135711) box27136_0_gram13 box27136_0_gram14
private theorem box27136_0_gram12_checked : box27136_0_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box27136_0_gram12_run box27136_0_gram12_left_eq box27136_0_gram12_right_eq box27136_0_gram13_checked box27136_0_gram14_checked

private def box27136_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram11_right.bind (run row27136Orientation.signs 3 0x649771a4a974))).map Grid.toRows)
private def box27136_0_gram15_run0 : Option (Grid 12) := box27136_0_gram15_run0Rows.map Grid.ofRows
private theorem box27136_0_gram15_run0_eq : (box27136_0_gram11_right.bind (run row27136Orientation.signs 3 0x649771a4a974)) = box27136_0_gram15_run0 := by decide +kernel

private theorem box27136_0_gram15_run : box27136_0_gram11_right.bind (run row27136Orientation.signs 3 0x649771a4a974) = box27136_0_gram15_run0 :=
  box27136_0_gram15_run0_eq

private def box27136_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram15_run0 0 0 3 7 (134529856135711) false).map Grid.toRows)
private def box27136_0_gram15_left : Option (Grid 12) := box27136_0_gram15_leftRows.map Grid.ofRows
private theorem box27136_0_gram15_left_eq : splitChild? row27136Orientation.signs box27136_0_gram15_run0 0 0 3 7 (134529856135711) false = box27136_0_gram15_left := by decide +kernel

private def box27136_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_0_gram15_run0 0 0 3 7 (134529856135711) true).map Grid.toRows)
private def box27136_0_gram15_right : Option (Grid 12) := box27136_0_gram15_rightRows.map Grid.ofRows
private theorem box27136_0_gram15_right_eq : splitChild? row27136Orientation.signs box27136_0_gram15_run0 0 0 3 7 (134529856135711) true = box27136_0_gram15_right := by decide +kernel

private def box27136_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram15_left.bind (run row27136Orientation.signs 32 0x906292712130321032ba97b8b7a8b398b29671a5a8946074a9b3b9a3b79384739273754121808470327075ba93ba9374a1749174907482738073714370437130))).map Grid.toRows)
private def box27136_0_gram16_run0 : Option (Grid 12) := box27136_0_gram16_run0Rows.map Grid.ofRows
private theorem box27136_0_gram16_run0_eq : (box27136_0_gram15_left.bind (run row27136Orientation.signs 32 0x906292712130321032ba97b8b7a8b398b29671a5a8946074a9b3b9a3b79384739273754121808470327075ba93ba9374a1749174907482738073714370437130)) = box27136_0_gram16_run0 := by decide +kernel

private theorem box27136_0_gram16_run : box27136_0_gram15_left.bind (run row27136Orientation.signs 32 0x906292712130321032ba97b8b7a8b398b29671a5a8946074a9b3b9a3b79384739273754121808470327075ba93ba9374a1749174907482738073714370437130) = box27136_0_gram16_run0 :=
  box27136_0_gram16_run0_eq

def box27136_0_gram16 : Tree 12 := .close 32 0x906292712130321032ba97b8b7a8b398b29671a5a8946074a9b3b9a3b79384739273754121808470327075ba93ba9374a1749174907482738073714370437130
private theorem box27136_0_gram16_checked : box27136_0_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_0_gram16_run (by decide +kernel)

private def box27136_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram15_right.bind (run row27136Orientation.signs 32 0x60926072904292818271423171404230213032103287927670947692906282919281213032103287927660748273769282919281213064973287827376928291928132109276917471437692928121807130827380737043))).map Grid.toRows)
private def box27136_0_gram17_run0 : Option (Grid 12) := box27136_0_gram17_run0Rows.map Grid.ofRows
private theorem box27136_0_gram17_run0_eq : (box27136_0_gram15_right.bind (run row27136Orientation.signs 32 0x60926072904292818271423171404230213032103287927670947692906282919281213032103287927660748273769282919281213064973287827376928291928132109276917471437692928121807130827380737043)) = box27136_0_gram17_run0 := by decide +kernel

private def box27136_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram17_run0.bind (run row27136Orientation.signs 12 0x609260729042928182714231714042302130321032879276))).map Grid.toRows)
private def box27136_0_gram17_run32 : Option (Grid 12) := box27136_0_gram17_run32Rows.map Grid.ofRows
private theorem box27136_0_gram17_run32_eq : (box27136_0_gram17_run0.bind (run row27136Orientation.signs 12 0x609260729042928182714231714042302130321032879276)) = box27136_0_gram17_run32 := by decide +kernel

private theorem box27136_0_gram17_run : box27136_0_gram15_right.bind (run row27136Orientation.signs 44 0x60926072904292818271423171404230213032103287927670947692906282919281213032103287927660748273769282919281213064973287827376928291928132109276917471437692928121807130827380737043) = box27136_0_gram17_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0x60926072904292818271423171404230213032103287927670947692906282919281213032103287927660748273769282919281213064973287827376928291928132109276917471437692928121807130827380737043 box27136_0_gram17_run0_eq (box27136_0_gram17_run32_eq)

def box27136_0_gram17 : Tree 12 := .close 44 0x60926072904292818271423171404230213032103287927670947692906282919281213032103287927660748273769282919281213064973287827376928291928132109276917471437692928121807130827380737043
private theorem box27136_0_gram17_checked : box27136_0_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_0_gram17_run (by decide +kernel)

def box27136_0_gram15 : Tree 12 := .split 3 0x649771a4a974 3 7 (134529856135711) box27136_0_gram16 box27136_0_gram17
private theorem box27136_0_gram15_checked : box27136_0_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27136_0_gram15_run box27136_0_gram15_left_eq box27136_0_gram15_right_eq box27136_0_gram16_checked box27136_0_gram17_checked

def box27136_0_gram11 : Tree 12 := .split 0 0x0 4 7 (-37428308195352) box27136_0_gram12 box27136_0_gram15
private theorem box27136_0_gram11_checked : box27136_0_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box27136_0_gram11_run box27136_0_gram11_left_eq box27136_0_gram11_right_eq box27136_0_gram12_checked box27136_0_gram15_checked

private def box27136_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_0_gram10_right.bind (run row27136Orientation.signs 26 0x20877083807373827082807280328291827121303210328782912130328782912130321032878291213032107130213032877043))).map Grid.toRows)
private def box27136_0_gram18_run0 : Option (Grid 12) := box27136_0_gram18_run0Rows.map Grid.ofRows
private theorem box27136_0_gram18_run0_eq : (box27136_0_gram10_right.bind (run row27136Orientation.signs 26 0x20877083807373827082807280328291827121303210328782912130328782912130321032878291213032107130213032877043)) = box27136_0_gram18_run0 := by decide +kernel

private theorem box27136_0_gram18_run : box27136_0_gram10_right.bind (run row27136Orientation.signs 26 0x20877083807373827082807280328291827121303210328782912130328782912130321032878291213032107130213032877043) = box27136_0_gram18_run0 :=
  box27136_0_gram18_run0_eq

def box27136_0_gram18 : Tree 12 := .close 26 0x20877083807373827082807280328291827121303210328782912130328782912130321032878291213032107130213032877043
private theorem box27136_0_gram18_checked : box27136_0_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27136_0_gram18_run (by decide +kernel)

def box27136_0_gram10 : Tree 12 := .split 4 0xa1b5b198b9a3a974 3 7 (157739010438956) box27136_0_gram11 box27136_0_gram18
private theorem box27136_0_gram10_checked : box27136_0_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_0_gram10_run box27136_0_gram10_left_eq box27136_0_gram10_right_eq box27136_0_gram11_checked box27136_0_gram18_checked

def box27136_0_gram4 : Tree 12 := .split 0 0x0 4 7 (-61246738316794) box27136_0_gram5 box27136_0_gram10
private theorem box27136_0_gram4_checked : box27136_0_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_0_gram4_run box27136_0_gram4_left_eq box27136_0_gram4_right_eq box27136_0_gram5_checked box27136_0_gram10_checked

def box27136_0_gram2 : Tree 12 := .split 2 0x93a4a974 3 7 (111320701832466) box27136_0_gram3 box27136_0_gram4
private theorem box27136_0_gram2_checked : box27136_0_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_0_gram2_run box27136_0_gram2_left_eq box27136_0_gram2_right_eq box27136_0_gram3_checked box27136_0_gram4_checked

def box27136_0_gram0 : Tree 12 := .split 15 0x32102130321021303210927676922130321092767692213054a3ba539041 4 7 (-108883598559678) box27136_0_gram1 box27136_0_gram2
private theorem box27136_0_gram0_checked : box27136_0_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_0_start = true :=
  Tree.checkToFrom_split_eq box27136_0_gram0_run box27136_0_gram0_left_eq box27136_0_gram0_right_eq box27136_0_gram1_checked box27136_0_gram2_checked

def box27136_0 : CoherenceTree 12 := .box box27136_0_gram0

theorem box27136_0_checked : box27136_0.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27136_0_gram0)
    box27136_0_start_eq box27136_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
