module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_30_gram28_run : box30328_30_gram27_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram27_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram27_left

private def box30328_30_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram27_left 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram28_left : Option (Grid 12) := box30328_30_gram28_leftRows.map Grid.ofRows
private theorem box30328_30_gram28_left_eq : splitChild? row30328Orientation.signs box30328_30_gram27_left 0 0 5 7 (-189682446628139) false = box30328_30_gram28_left := by decide +kernel

private def box30328_30_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram27_left 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram28_right : Option (Grid 12) := box30328_30_gram28_rightRows.map Grid.ofRows
private theorem box30328_30_gram28_right_eq : splitChild? row30328Orientation.signs box30328_30_gram27_left 0 0 5 7 (-189682446628139) true = box30328_30_gram28_right := by decide +kernel

private def box30328_30_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram28_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram29_run0 : Option (Grid 12) := box30328_30_gram29_run0Rows.map Grid.ofRows
private theorem box30328_30_gram29_run0_eq : (box30328_30_gram28_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_30_gram29_run0 := by decide +kernel

private theorem box30328_30_gram29_run : box30328_30_gram28_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_30_gram29_run0 :=
  box30328_30_gram29_run0_eq

private def box30328_30_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram29_run0 0 0 0 5 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram29_left : Option (Grid 12) := box30328_30_gram29_leftRows.map Grid.ofRows
private theorem box30328_30_gram29_left_eq : splitChild? row30328Orientation.signs box30328_30_gram29_run0 0 0 0 5 (86013174373092) false = box30328_30_gram29_left := by decide +kernel

private def box30328_30_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram29_run0 0 0 0 5 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram29_right : Option (Grid 12) := box30328_30_gram29_rightRows.map Grid.ofRows
private theorem box30328_30_gram29_right_eq : splitChild? row30328Orientation.signs box30328_30_gram29_run0 0 0 0 5 (86013174373092) true = box30328_30_gram29_right := by decide +kernel

private def box30328_30_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram29_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_30_gram30_run0 : Option (Grid 12) := box30328_30_gram30_run0Rows.map Grid.ofRows
private theorem box30328_30_gram30_run0_eq : (box30328_30_gram29_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_30_gram30_run0 := by decide +kernel

private theorem box30328_30_gram30_run : box30328_30_gram29_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_30_gram30_run0 :=
  box30328_30_gram30_run0_eq

private def box30328_30_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram30_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram30_left : Option (Grid 12) := box30328_30_gram30_leftRows.map Grid.ofRows
private theorem box30328_30_gram30_left_eq : splitChild? row30328Orientation.signs box30328_30_gram30_run0 0 0 0 7 (86013174373092) false = box30328_30_gram30_left := by decide +kernel

private def box30328_30_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram30_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram30_right : Option (Grid 12) := box30328_30_gram30_rightRows.map Grid.ofRows
private theorem box30328_30_gram30_right_eq : splitChild? row30328Orientation.signs box30328_30_gram30_run0 0 0 0 7 (86013174373092) true = box30328_30_gram30_right := by decide +kernel

private def box30328_30_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram30_left.bind (run row30328Orientation.signs 3 0xa075a0727210))).map Grid.toRows)
private def box30328_30_gram31_run0 : Option (Grid 12) := box30328_30_gram31_run0Rows.map Grid.ofRows
private theorem box30328_30_gram31_run0_eq : (box30328_30_gram30_left.bind (run row30328Orientation.signs 3 0xa075a0727210)) = box30328_30_gram31_run0 := by decide +kernel

private theorem box30328_30_gram31_run : box30328_30_gram30_left.bind (run row30328Orientation.signs 3 0xa075a0727210) = box30328_30_gram31_run0 :=
  box30328_30_gram31_run0_eq

def box30328_30_gram31 : Tree 12 := .close 3 0xa075a0727210
private theorem box30328_30_gram31_checked : box30328_30_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram30_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram31_run (by decide +kernel)

private def box30328_30_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram30_right.bind (run row30328Orientation.signs 7 0x71a5a17271207210712072107230))).map Grid.toRows)
private def box30328_30_gram32_run0 : Option (Grid 12) := box30328_30_gram32_run0Rows.map Grid.ofRows
private theorem box30328_30_gram32_run0_eq : (box30328_30_gram30_right.bind (run row30328Orientation.signs 7 0x71a5a17271207210712072107230)) = box30328_30_gram32_run0 := by decide +kernel

private theorem box30328_30_gram32_run : box30328_30_gram30_right.bind (run row30328Orientation.signs 7 0x71a5a17271207210712072107230) = box30328_30_gram32_run0 :=
  box30328_30_gram32_run0_eq

private def box30328_30_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram32_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram32_left : Option (Grid 12) := box30328_30_gram32_leftRows.map Grid.ofRows
private theorem box30328_30_gram32_left_eq : splitChild? row30328Orientation.signs box30328_30_gram32_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram32_left := by decide +kernel

private def box30328_30_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram32_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram32_right : Option (Grid 12) := box30328_30_gram32_rightRows.map Grid.ofRows
private theorem box30328_30_gram32_right_eq : splitChild? row30328Orientation.signs box30328_30_gram32_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram32_right := by decide +kernel

private def box30328_30_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram32_left.bind (run row30328Orientation.signs 4 0xa075a072a0517210))).map Grid.toRows)
private def box30328_30_gram33_run0 : Option (Grid 12) := box30328_30_gram33_run0Rows.map Grid.ofRows
private theorem box30328_30_gram33_run0_eq : (box30328_30_gram32_left.bind (run row30328Orientation.signs 4 0xa075a072a0517210)) = box30328_30_gram33_run0 := by decide +kernel

private theorem box30328_30_gram33_run : box30328_30_gram32_left.bind (run row30328Orientation.signs 4 0xa075a072a0517210) = box30328_30_gram33_run0 :=
  box30328_30_gram33_run0_eq

def box30328_30_gram33 : Tree 12 := .close 4 0xa075a072a0517210
private theorem box30328_30_gram33_checked : box30328_30_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram32_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram33_run (by decide +kernel)

private def box30328_30_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram32_right.bind (run row30328Orientation.signs 2 0xa075a072))).map Grid.toRows)
private def box30328_30_gram34_run0 : Option (Grid 12) := box30328_30_gram34_run0Rows.map Grid.ofRows
private theorem box30328_30_gram34_run0_eq : (box30328_30_gram32_right.bind (run row30328Orientation.signs 2 0xa075a072)) = box30328_30_gram34_run0 := by decide +kernel

private theorem box30328_30_gram34_run : box30328_30_gram32_right.bind (run row30328Orientation.signs 2 0xa075a072) = box30328_30_gram34_run0 :=
  box30328_30_gram34_run0_eq

def box30328_30_gram34 : Tree 12 := .close 2 0xa075a072
private theorem box30328_30_gram34_checked : box30328_30_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram32_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram34_run (by decide +kernel)

def box30328_30_gram32 : Tree 12 := .split 7 0x71a5a17271207210712072107230 5 7 (-199598293162056) box30328_30_gram33 box30328_30_gram34
private theorem box30328_30_gram32_checked : box30328_30_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram32_run box30328_30_gram32_left_eq box30328_30_gram32_right_eq box30328_30_gram33_checked box30328_30_gram34_checked

def box30328_30_gram30 : Tree 12 := .split 2 0xa0512150 0 7 (86013174373092) box30328_30_gram31 box30328_30_gram32
private theorem box30328_30_gram30_checked : box30328_30_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram29_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram30_run box30328_30_gram30_left_eq box30328_30_gram30_right_eq box30328_30_gram31_checked box30328_30_gram32_checked

private def box30328_30_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram29_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram35_run0 : Option (Grid 12) := box30328_30_gram35_run0Rows.map Grid.ofRows
private theorem box30328_30_gram35_run0_eq : (box30328_30_gram29_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram35_run0 := by decide +kernel

private theorem box30328_30_gram35_run : box30328_30_gram29_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram35_run0 :=
  box30328_30_gram35_run0_eq

private def box30328_30_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram35_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram35_left : Option (Grid 12) := box30328_30_gram35_leftRows.map Grid.ofRows
private theorem box30328_30_gram35_left_eq : splitChild? row30328Orientation.signs box30328_30_gram35_run0 0 0 0 7 (86013174373092) false = box30328_30_gram35_left := by decide +kernel

private def box30328_30_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram35_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram35_right : Option (Grid 12) := box30328_30_gram35_rightRows.map Grid.ofRows
private theorem box30328_30_gram35_right_eq : splitChild? row30328Orientation.signs box30328_30_gram35_run0 0 0 0 7 (86013174373092) true = box30328_30_gram35_right := by decide +kernel

private def box30328_30_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram35_left.bind (run row30328Orientation.signs 12 0xb17071a5b075b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_30_gram36_run0 : Option (Grid 12) := box30328_30_gram36_run0Rows.map Grid.ofRows
private theorem box30328_30_gram36_run0_eq : (box30328_30_gram35_left.bind (run row30328Orientation.signs 12 0xb17071a5b075b073b3a2a372a172b052b271327071207210)) = box30328_30_gram36_run0 := by decide +kernel

private theorem box30328_30_gram36_run : box30328_30_gram35_left.bind (run row30328Orientation.signs 12 0xb17071a5b075b073b3a2a372a172b052b271327071207210) = box30328_30_gram36_run0 :=
  box30328_30_gram36_run0_eq

def box30328_30_gram36 : Tree 12 := .close 12 0xb17071a5b075b073b3a2a372a172b052b271327071207210
private theorem box30328_30_gram36_checked : box30328_30_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram35_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram36_run (by decide +kernel)

private def box30328_30_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram35_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_30_gram37_run0 : Option (Grid 12) := box30328_30_gram37_run0Rows.map Grid.ofRows
private theorem box30328_30_gram37_run0_eq : (box30328_30_gram35_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_30_gram37_run0 := by decide +kernel

private theorem box30328_30_gram37_run : box30328_30_gram35_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_30_gram37_run0 :=
  box30328_30_gram37_run0_eq

private def box30328_30_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram37_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram37_left : Option (Grid 12) := box30328_30_gram37_leftRows.map Grid.ofRows
private theorem box30328_30_gram37_left_eq : splitChild? row30328Orientation.signs box30328_30_gram37_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram37_left := by decide +kernel

private def box30328_30_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram37_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram37_right : Option (Grid 12) := box30328_30_gram37_rightRows.map Grid.ofRows
private theorem box30328_30_gram37_right_eq : splitChild? row30328Orientation.signs box30328_30_gram37_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram37_right := by decide +kernel

private def box30328_30_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram37_left.bind (run row30328Orientation.signs 13 0xb073a372a07232707210b3a771a5a372327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram38_run0 : Option (Grid 12) := box30328_30_gram38_run0Rows.map Grid.ofRows
private theorem box30328_30_gram38_run0_eq : (box30328_30_gram37_left.bind (run row30328Orientation.signs 13 0xb073a372a07232707210b3a771a5a372327072b5a1b5b2a5ba75)) = box30328_30_gram38_run0 := by decide +kernel

private theorem box30328_30_gram38_run : box30328_30_gram37_left.bind (run row30328Orientation.signs 13 0xb073a372a07232707210b3a771a5a372327072b5a1b5b2a5ba75) = box30328_30_gram38_run0 :=
  box30328_30_gram38_run0_eq

private def box30328_30_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram38_run0 0 0 0 5 (91626854615041) false).map Grid.toRows)
private def box30328_30_gram38_left : Option (Grid 12) := box30328_30_gram38_leftRows.map Grid.ofRows
private theorem box30328_30_gram38_left_eq : splitChild? row30328Orientation.signs box30328_30_gram38_run0 0 0 0 5 (91626854615041) false = box30328_30_gram38_left := by decide +kernel

private def box30328_30_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram38_run0 0 0 0 5 (91626854615041) true).map Grid.toRows)
private def box30328_30_gram38_right : Option (Grid 12) := box30328_30_gram38_rightRows.map Grid.ofRows
private theorem box30328_30_gram38_right_eq : splitChild? row30328Orientation.signs box30328_30_gram38_run0 0 0 0 5 (91626854615041) true = box30328_30_gram38_right := by decide +kernel

private def box30328_30_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram38_left.bind (run row30328Orientation.signs 3 0x70a5a075a051))).map Grid.toRows)
private def box30328_30_gram39_run0 : Option (Grid 12) := box30328_30_gram39_run0Rows.map Grid.ofRows
private theorem box30328_30_gram39_run0_eq : (box30328_30_gram38_left.bind (run row30328Orientation.signs 3 0x70a5a075a051)) = box30328_30_gram39_run0 := by decide +kernel

private theorem box30328_30_gram39_run : box30328_30_gram38_left.bind (run row30328Orientation.signs 3 0x70a5a075a051) = box30328_30_gram39_run0 :=
  box30328_30_gram39_run0_eq

def box30328_30_gram39 : Tree 12 := .close 3 0x70a5a075a051
private theorem box30328_30_gram39_checked : box30328_30_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram39_run (by decide +kernel)

private def box30328_30_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram38_right.bind (run row30328Orientation.signs 32 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b7807365b0b3a031505320321053b731b7b07387536572a372a0726072b3a07120312053107210321053b731b7b073a372b3a03270712031207210b0524251a0512150))).map Grid.toRows)
private def box30328_30_gram40_run0 : Option (Grid 12) := box30328_30_gram40_run0Rows.map Grid.ofRows
private theorem box30328_30_gram40_run0_eq : (box30328_30_gram38_right.bind (run row30328Orientation.signs 32 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b7807365b0b3a031505320321053b731b7b07387536572a372a0726072b3a07120312053107210321053b731b7b073a372b3a03270712031207210b0524251a0512150)) = box30328_30_gram40_run0 := by decide +kernel

private def box30328_30_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram40_run0.bind (run row30328Orientation.signs 32 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b78073))).map Grid.toRows)
private def box30328_30_gram40_run32 : Option (Grid 12) := box30328_30_gram40_run32Rows.map Grid.ofRows
private theorem box30328_30_gram40_run32_eq : (box30328_30_gram40_run0.bind (run row30328Orientation.signs 32 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b78073)) = box30328_30_gram40_run32 := by decide +kernel

private def box30328_30_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram40_run32.bind (run row30328Orientation.signs 28 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6))).map Grid.toRows)
private def box30328_30_gram40_run64 : Option (Grid 12) := box30328_30_gram40_run64Rows.map Grid.ofRows
private theorem box30328_30_gram40_run64_eq : (box30328_30_gram40_run32.bind (run row30328Orientation.signs 28 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6)) = box30328_30_gram40_run64 := by decide +kernel

private theorem box30328_30_gram40_run : box30328_30_gram38_right.bind (run row30328Orientation.signs 92 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b7807365b0b3a031505320321053b731b7b07387536572a372a0726072b3a07120312053107210321053b731b7b073a372b3a03270712031207210b0524251a0512150) = box30328_30_gram40_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b7807365b0b3a031505320321053b731b7b07387536572a372a0726072b3a07120312053107210321053b731b7b073a372b3a03270712031207210b0524251a0512150 box30328_30_gram40_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b78073 box30328_30_gram40_run32_eq (box30328_30_gram40_run64_eq))

def box30328_30_gram40 : Tree 12 := .close 92 0x634164a963b8865343a2a6326532a432427163b88653a25374824382a372637261728732653242714231713053203120321063b843b882b6b48374838653a25343a2a3726372873265324231532031207210321063b843b882b6b3758653a2538253a3726372315082307130532031207210321053b7807365b0b3a031505320321053b731b7b07387536572a372a0726072b3a07120312053107210321053b731b7b073a372b3a03270712031207210b0524251a0512150
private theorem box30328_30_gram40_checked : box30328_30_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram40_run (by decide +kernel)

def box30328_30_gram38 : Tree 12 := .split 13 0xb073a372a07232707210b3a771a5a372327072b5a1b5b2a5ba75 0 5 (91626854615041) box30328_30_gram39 box30328_30_gram40
private theorem box30328_30_gram38_checked : box30328_30_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram38_run box30328_30_gram38_left_eq box30328_30_gram38_right_eq box30328_30_gram39_checked box30328_30_gram40_checked

private def box30328_30_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram37_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0517210))).map Grid.toRows)
private def box30328_30_gram41_run0 : Option (Grid 12) := box30328_30_gram41_run0Rows.map Grid.ofRows
private theorem box30328_30_gram41_run0_eq : (box30328_30_gram37_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0517210)) = box30328_30_gram41_run0 := by decide +kernel

private theorem box30328_30_gram41_run : box30328_30_gram37_right.bind (run row30328Orientation.signs 5 0x70a5a075a072a0517210) = box30328_30_gram41_run0 :=
  box30328_30_gram41_run0_eq

def box30328_30_gram41 : Tree 12 := .close 5 0x70a5a075a072a0517210
private theorem box30328_30_gram41_checked : box30328_30_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram37_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram41_run (by decide +kernel)

def box30328_30_gram37 : Tree 12 := .split 1 0x7230 5 7 (-199598293162056) box30328_30_gram38 box30328_30_gram41
private theorem box30328_30_gram37_checked : box30328_30_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram35_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram37_run box30328_30_gram37_left_eq box30328_30_gram37_right_eq box30328_30_gram38_checked box30328_30_gram41_checked

def box30328_30_gram35 : Tree 12 := .split 1 0x2150 0 7 (86013174373092) box30328_30_gram36 box30328_30_gram37
private theorem box30328_30_gram35_checked : box30328_30_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram35_run box30328_30_gram35_left_eq box30328_30_gram35_right_eq box30328_30_gram36_checked box30328_30_gram37_checked

def box30328_30_gram29 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (86013174373092) box30328_30_gram30 box30328_30_gram35
private theorem box30328_30_gram29_checked : box30328_30_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram29_run box30328_30_gram29_left_eq box30328_30_gram29_right_eq box30328_30_gram30_checked box30328_30_gram35_checked

private def box30328_30_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram28_right.bind (run row30328Orientation.signs 21 0xa075a072a051721071a5a175a1727120721072b571a5a172b2717120721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram42_run0 : Option (Grid 12) := box30328_30_gram42_run0Rows.map Grid.ofRows
private theorem box30328_30_gram42_run0_eq : (box30328_30_gram28_right.bind (run row30328Orientation.signs 21 0xa075a072a051721071a5a175a1727120721072b571a5a172b2717120721071a5712072b5a1b5b2a5ba75)) = box30328_30_gram42_run0 := by decide +kernel

private theorem box30328_30_gram42_run : box30328_30_gram28_right.bind (run row30328Orientation.signs 21 0xa075a072a051721071a5a175a1727120721072b571a5a172b2717120721071a5712072b5a1b5b2a5ba75) = box30328_30_gram42_run0 :=
  box30328_30_gram42_run0_eq

def box30328_30_gram42 : Tree 12 := .close 21 0xa075a072a051721071a5a175a1727120721072b571a5a172b2717120721071a5712072b5a1b5b2a5ba75
private theorem box30328_30_gram42_checked : box30328_30_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram28_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram42_run (by decide +kernel)

def box30328_30_gram28 : Tree 12 := .split 0 0x0 5 7 (-189682446628139) box30328_30_gram29 box30328_30_gram42
theorem box30328_30_gram28_checked : box30328_30_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram27_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram28_run box30328_30_gram28_left_eq box30328_30_gram28_right_eq box30328_30_gram29_checked box30328_30_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
