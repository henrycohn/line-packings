module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.Bounds

/-! # Gram checks for row 30378 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram10_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_8_gram28_run0 : Option (Grid 12) := box30378_8_gram28_run0Rows.map Grid.ofRows
private theorem box30378_8_gram28_run0_eq : (box30378_8_gram10_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_8_gram28_run0 := by decide +kernel

private theorem box30378_8_gram28_run : box30378_8_gram10_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_8_gram28_run0 :=
  box30378_8_gram28_run0_eq

private def box30378_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram28_run0 0 0 7 11 (43174732310676) false).map Grid.toRows)
private def box30378_8_gram28_left : Option (Grid 12) := box30378_8_gram28_leftRows.map Grid.ofRows
private theorem box30378_8_gram28_left_eq : splitChild? row30378Orientation.signs box30378_8_gram28_run0 0 0 7 11 (43174732310676) false = box30378_8_gram28_left := by decide +kernel

private def box30378_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram28_run0 0 0 7 11 (43174732310676) true).map Grid.toRows)
private def box30378_8_gram28_right : Option (Grid 12) := box30378_8_gram28_rightRows.map Grid.ofRows
private theorem box30378_8_gram28_right_eq : splitChild? row30378Orientation.signs box30378_8_gram28_run0 0 0 7 11 (43174732310676) true = box30378_8_gram28_right := by decide +kernel

private def box30378_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram28_left.bind (run row30378Orientation.signs 8 0xa5b775a8a597975375a8a59775b8a9b7))).map Grid.toRows)
private def box30378_8_gram29_run0 : Option (Grid 12) := box30378_8_gram29_run0Rows.map Grid.ofRows
private theorem box30378_8_gram29_run0_eq : (box30378_8_gram28_left.bind (run row30378Orientation.signs 8 0xa5b775a8a597975375a8a59775b8a9b7)) = box30378_8_gram29_run0 := by decide +kernel

private theorem box30378_8_gram29_run : box30378_8_gram28_left.bind (run row30378Orientation.signs 8 0xa5b775a8a597975375a8a59775b8a9b7) = box30378_8_gram29_run0 :=
  box30378_8_gram29_run0_eq

private def box30378_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram29_run0 0 0 7 8 (186553733861200) false).map Grid.toRows)
private def box30378_8_gram29_left : Option (Grid 12) := box30378_8_gram29_leftRows.map Grid.ofRows
private theorem box30378_8_gram29_left_eq : splitChild? row30378Orientation.signs box30378_8_gram29_run0 0 0 7 8 (186553733861200) false = box30378_8_gram29_left := by decide +kernel

private def box30378_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram29_run0 0 0 7 8 (186553733861200) true).map Grid.toRows)
private def box30378_8_gram29_right : Option (Grid 12) := box30378_8_gram29_rightRows.map Grid.ofRows
private theorem box30378_8_gram29_right_eq : splitChild? row30378Orientation.signs box30378_8_gram29_run0 0 0 7 8 (186553733861200) true = box30378_8_gram29_right := by decide +kernel

private def box30378_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram29_left.bind (run row30378Orientation.signs 5 0x9086a07375a8b3a8a387))).map Grid.toRows)
private def box30378_8_gram30_run0 : Option (Grid 12) := box30378_8_gram30_run0Rows.map Grid.ofRows
private theorem box30378_8_gram30_run0_eq : (box30378_8_gram29_left.bind (run row30378Orientation.signs 5 0x9086a07375a8b3a8a387)) = box30378_8_gram30_run0 := by decide +kernel

private theorem box30378_8_gram30_run : box30378_8_gram29_left.bind (run row30378Orientation.signs 5 0x9086a07375a8b3a8a387) = box30378_8_gram30_run0 :=
  box30378_8_gram30_run0_eq

private def box30378_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram30_run0 0 0 7 11 (32702883354384) false).map Grid.toRows)
private def box30378_8_gram30_left : Option (Grid 12) := box30378_8_gram30_leftRows.map Grid.ofRows
private theorem box30378_8_gram30_left_eq : splitChild? row30378Orientation.signs box30378_8_gram30_run0 0 0 7 11 (32702883354384) false = box30378_8_gram30_left := by decide +kernel

private def box30378_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram30_run0 0 0 7 11 (32702883354384) true).map Grid.toRows)
private def box30378_8_gram30_right : Option (Grid 12) := box30378_8_gram30_rightRows.map Grid.ofRows
private theorem box30378_8_gram30_right_eq : splitChild? row30378Orientation.signs box30378_8_gram30_run0 0 0 7 11 (32702883354384) true = box30378_8_gram30_right := by decide +kernel

private def box30378_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram30_left.bind (run row30378Orientation.signs 16 0x2153326090866082809398a763a79086b093975375b853b8a6b796b786b7b387))).map Grid.toRows)
private def box30378_8_gram31_run0 : Option (Grid 12) := box30378_8_gram31_run0Rows.map Grid.ofRows
private theorem box30378_8_gram31_run0_eq : (box30378_8_gram30_left.bind (run row30378Orientation.signs 16 0x2153326090866082809398a763a79086b093975375b853b8a6b796b786b7b387)) = box30378_8_gram31_run0 := by decide +kernel

private theorem box30378_8_gram31_run : box30378_8_gram30_left.bind (run row30378Orientation.signs 16 0x2153326090866082809398a763a79086b093975375b853b8a6b796b786b7b387) = box30378_8_gram31_run0 :=
  box30378_8_gram31_run0_eq

private def box30378_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram31_run0 0 0 7 8 (176274197641346) false).map Grid.toRows)
private def box30378_8_gram31_left : Option (Grid 12) := box30378_8_gram31_leftRows.map Grid.ofRows
private theorem box30378_8_gram31_left_eq : splitChild? row30378Orientation.signs box30378_8_gram31_run0 0 0 7 8 (176274197641346) false = box30378_8_gram31_left := by decide +kernel

private def box30378_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram31_run0 0 0 7 8 (176274197641346) true).map Grid.toRows)
private def box30378_8_gram31_right : Option (Grid 12) := box30378_8_gram31_rightRows.map Grid.ofRows
private theorem box30378_8_gram31_right_eq : splitChild? row30378Orientation.signs box30378_8_gram31_run0 0 0 7 8 (176274197641346) true = box30378_8_gram31_right := by decide +kernel

private def box30378_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram31_left.bind (run row30378Orientation.signs 32 0xa0636082a041a1b063a0a680638040b77086b076b0a38073a0636082a0b1a0517051405171b071baa5b754b763b7a1b77086b09380935093715371b0b4a974a975b853b875a8b3a8a9b7a6b795b798a763a7b097ba87b387a38771867086b0769783708361303120))).map Grid.toRows)
private def box30378_8_gram32_run0 : Option (Grid 12) := box30378_8_gram32_run0Rows.map Grid.ofRows
private theorem box30378_8_gram32_run0_eq : (box30378_8_gram31_left.bind (run row30378Orientation.signs 32 0xa0636082a041a1b063a0a680638040b77086b076b0a38073a0636082a0b1a0517051405171b071baa5b754b763b7a1b77086b09380935093715371b0b4a974a975b853b875a8b3a8a9b7a6b795b798a763a7b097ba87b387a38771867086b0769783708361303120)) = box30378_8_gram32_run0 := by decide +kernel

private def box30378_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram32_run0.bind (run row30378Orientation.signs 20 0xa0636082a041a1b063a0a680638040b77086b076b0a38073a0636082a0b1a0517051405171b071ba))).map Grid.toRows)
private def box30378_8_gram32_run32 : Option (Grid 12) := box30378_8_gram32_run32Rows.map Grid.ofRows
private theorem box30378_8_gram32_run32_eq : (box30378_8_gram32_run0.bind (run row30378Orientation.signs 20 0xa0636082a041a1b063a0a680638040b77086b076b0a38073a0636082a0b1a0517051405171b071ba)) = box30378_8_gram32_run32 := by decide +kernel

private theorem box30378_8_gram32_run : box30378_8_gram31_left.bind (run row30378Orientation.signs 52 0xa0636082a041a1b063a0a680638040b77086b076b0a38073a0636082a0b1a0517051405171b071baa5b754b763b7a1b77086b09380935093715371b0b4a974a975b853b875a8b3a8a9b7a6b795b798a763a7b097ba87b387a38771867086b0769783708361303120) = box30378_8_gram32_run32 :=
  run_from_eq row30378Orientation.signs 32 20 0xa0636082a041a1b063a0a680638040b77086b076b0a38073a0636082a0b1a0517051405171b071baa5b754b763b7a1b77086b09380935093715371b0b4a974a975b853b875a8b3a8a9b7a6b795b798a763a7b097ba87b387a38771867086b0769783708361303120 box30378_8_gram32_run0_eq (box30378_8_gram32_run32_eq)

def box30378_8_gram32 : Tree 12 := .close 52 0xa0636082a041a1b063a0a680638040b77086b076b0a38073a0636082a0b1a0517051405171b071baa5b754b763b7a1b77086b09380935093715371b0b4a974a975b853b875a8b3a8a9b7a6b795b798a763a7b097ba87b387a38771867086b0769783708361303120
private theorem box30378_8_gram32_checked : box30378_8_gram32.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box30378_8_gram32_run (by decide +kernel)

private def box30378_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram31_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_8_gram33_run0 : Option (Grid 12) := box30378_8_gram33_run0Rows.map Grid.ofRows
private theorem box30378_8_gram33_run0_eq : (box30378_8_gram31_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_8_gram33_run0 := by decide +kernel

private theorem box30378_8_gram33_run : box30378_8_gram31_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_8_gram33_run0 :=
  box30378_8_gram33_run0_eq

def box30378_8_gram33 : Tree 12 := .close 1 0x8076
private theorem box30378_8_gram33_checked : box30378_8_gram33.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box30378_8_gram33_run (by decide +kernel)

def box30378_8_gram31 : Tree 12 := .split 16 0x2153326090866082809398a763a79086b093975375b853b8a6b796b786b7b387 7 8 (176274197641346) box30378_8_gram32 box30378_8_gram33
private theorem box30378_8_gram31_checked : box30378_8_gram31.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box30378_8_gram31_run box30378_8_gram31_left_eq box30378_8_gram31_right_eq box30378_8_gram32_checked box30378_8_gram33_checked

private def box30378_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram30_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_8_gram34_run0 : Option (Grid 12) := box30378_8_gram34_run0Rows.map Grid.ofRows
private theorem box30378_8_gram34_run0_eq : (box30378_8_gram30_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_8_gram34_run0 := by decide +kernel

private theorem box30378_8_gram34_run : box30378_8_gram30_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_8_gram34_run0 :=
  box30378_8_gram34_run0_eq

def box30378_8_gram34 : Tree 12 := .close 1 0xb087
private theorem box30378_8_gram34_checked : box30378_8_gram34.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box30378_8_gram34_run (by decide +kernel)

def box30378_8_gram30 : Tree 12 := .split 5 0x9086a07375a8b3a8a387 7 11 (32702883354384) box30378_8_gram31 box30378_8_gram34
private theorem box30378_8_gram30_checked : box30378_8_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box30378_8_gram30_run box30378_8_gram30_left_eq box30378_8_gram30_right_eq box30378_8_gram31_checked box30378_8_gram34_checked

private def box30378_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram29_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_8_gram35_run0 : Option (Grid 12) := box30378_8_gram35_run0Rows.map Grid.ofRows
private theorem box30378_8_gram35_run0_eq : (box30378_8_gram29_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_8_gram35_run0 := by decide +kernel

private theorem box30378_8_gram35_run : box30378_8_gram29_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_8_gram35_run0 :=
  box30378_8_gram35_run0_eq

def box30378_8_gram35 : Tree 12 := .close 1 0x8076
private theorem box30378_8_gram35_checked : box30378_8_gram35.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box30378_8_gram35_run (by decide +kernel)

def box30378_8_gram29 : Tree 12 := .split 8 0xa5b775a8a597975375a8a59775b8a9b7 7 8 (186553733861200) box30378_8_gram30 box30378_8_gram35
private theorem box30378_8_gram29_checked : box30378_8_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box30378_8_gram29_run box30378_8_gram29_left_eq box30378_8_gram29_right_eq box30378_8_gram30_checked box30378_8_gram35_checked

private def box30378_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram28_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_8_gram36_run0 : Option (Grid 12) := box30378_8_gram36_run0Rows.map Grid.ofRows
private theorem box30378_8_gram36_run0_eq : (box30378_8_gram28_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_8_gram36_run0 := by decide +kernel

private theorem box30378_8_gram36_run : box30378_8_gram28_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_8_gram36_run0 :=
  box30378_8_gram36_run0_eq

def box30378_8_gram36 : Tree 12 := .close 1 0xb087
private theorem box30378_8_gram36_checked : box30378_8_gram36.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box30378_8_gram36_run (by decide +kernel)

def box30378_8_gram28 : Tree 12 := .split 1 0x98b7 7 11 (43174732310676) box30378_8_gram29 box30378_8_gram36
theorem box30378_8_gram28_checked : box30378_8_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box30378_8_gram28_run box30378_8_gram28_left_eq box30378_8_gram28_right_eq box30378_8_gram29_checked box30378_8_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
