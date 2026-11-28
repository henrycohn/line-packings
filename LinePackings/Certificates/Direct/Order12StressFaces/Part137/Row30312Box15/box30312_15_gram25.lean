module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

/-! # Gram checks for row 30312 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram11_right.bind (run row30312Orientation.signs 6 0xb372b2a942a9a975ba61a761))).map Grid.toRows)
private def box30312_15_gram25_run0 : Option (Grid 12) := box30312_15_gram25_run0Rows.map Grid.ofRows
private theorem box30312_15_gram25_run0_eq : (box30312_15_gram11_right.bind (run row30312Orientation.signs 6 0xb372b2a942a9a975ba61a761)) = box30312_15_gram25_run0 := by decide +kernel

private theorem box30312_15_gram25_run : box30312_15_gram11_right.bind (run row30312Orientation.signs 6 0xb372b2a942a9a975ba61a761) = box30312_15_gram25_run0 :=
  box30312_15_gram25_run0_eq

private def box30312_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram25_run0 0 0 5 11 (-93031908571022) false).map Grid.toRows)
private def box30312_15_gram25_left : Option (Grid 12) := box30312_15_gram25_leftRows.map Grid.ofRows
private theorem box30312_15_gram25_left_eq : splitChild? row30312Orientation.signs box30312_15_gram25_run0 0 0 5 11 (-93031908571022) false = box30312_15_gram25_left := by decide +kernel

private def box30312_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram25_run0 0 0 5 11 (-93031908571022) true).map Grid.toRows)
private def box30312_15_gram25_right : Option (Grid 12) := box30312_15_gram25_rightRows.map Grid.ofRows
private theorem box30312_15_gram25_right_eq : splitChild? row30312Orientation.signs box30312_15_gram25_run0 0 0 5 11 (-93031908571022) true = box30312_15_gram25_right := by decide +kernel

private def box30312_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram25_left.bind (run row30312Orientation.signs 32 0x743242717492743242717492427143a87492a39293727432321043929372427131203210317674926372a491427131203210317692a572a571a5a9756372a7b176b1321072a571a521a571953120321074b993b731b721a6a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_15_gram26_run0 : Option (Grid 12) := box30312_15_gram26_run0Rows.map Grid.ofRows
private theorem box30312_15_gram26_run0_eq : (box30312_15_gram25_left.bind (run row30312Orientation.signs 32 0x743242717492743242717492427143a87492a39293727432321043929372427131203210317674926372a491427131203210317692a572a571a5a9756372a7b176b1321072a571a521a571953120321074b993b731b721a6a7b597b5a1b591b5b1a5b195)) = box30312_15_gram26_run0 := by decide +kernel

private def box30312_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram26_run0.bind (run row30312Orientation.signs 18 0x743242717492743242717492427143a87492a39293727432321043929372427131203210))).map Grid.toRows)
private def box30312_15_gram26_run32 : Option (Grid 12) := box30312_15_gram26_run32Rows.map Grid.ofRows
private theorem box30312_15_gram26_run32_eq : (box30312_15_gram26_run0.bind (run row30312Orientation.signs 18 0x743242717492743242717492427143a87492a39293727432321043929372427131203210)) = box30312_15_gram26_run32 := by decide +kernel

private theorem box30312_15_gram26_run : box30312_15_gram25_left.bind (run row30312Orientation.signs 50 0x743242717492743242717492427143a87492a39293727432321043929372427131203210317674926372a491427131203210317692a572a571a5a9756372a7b176b1321072a571a521a571953120321074b993b731b721a6a7b597b5a1b591b5b1a5b195) = box30312_15_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 18 0x743242717492743242717492427143a87492a39293727432321043929372427131203210317674926372a491427131203210317692a572a571a5a9756372a7b176b1321072a571a521a571953120321074b993b731b721a6a7b597b5a1b591b5b1a5b195 box30312_15_gram26_run0_eq (box30312_15_gram26_run32_eq)

private def box30312_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram26_run32 0 0 5 6 (66423350736752) false).map Grid.toRows)
private def box30312_15_gram26_left : Option (Grid 12) := box30312_15_gram26_leftRows.map Grid.ofRows
private theorem box30312_15_gram26_left_eq : splitChild? row30312Orientation.signs box30312_15_gram26_run32 0 0 5 6 (66423350736752) false = box30312_15_gram26_left := by decide +kernel

private def box30312_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram26_run32 0 0 5 6 (66423350736752) true).map Grid.toRows)
private def box30312_15_gram26_right : Option (Grid 12) := box30312_15_gram26_rightRows.map Grid.ofRows
private theorem box30312_15_gram26_right_eq : splitChild? row30312Orientation.signs box30312_15_gram26_run32 0 0 5 6 (66423350736752) true = box30312_15_gram26_right := by decide +kernel

private def box30312_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram26_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_15_gram27_run0 : Option (Grid 12) := box30312_15_gram27_run0Rows.map Grid.ofRows
private theorem box30312_15_gram27_run0_eq : (box30312_15_gram26_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_15_gram27_run0 := by decide +kernel

private theorem box30312_15_gram27_run : box30312_15_gram26_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_15_gram27_run0 :=
  box30312_15_gram27_run0_eq

def box30312_15_gram27 : Tree 12 := .close 1 0xa652
private theorem box30312_15_gram27_checked : box30312_15_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram27_run (by decide +kernel)

private def box30312_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram26_right.bind (run row30312Orientation.signs 32 0x43a8a475a3929372437297427432427154b943a8a475749297427432b471427154b943a87432b471a471427143a87492a3927432a4714271321043a87492a39293727432a47142713120321043a83176a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152))).map Grid.toRows)
private def box30312_15_gram28_run0 : Option (Grid 12) := box30312_15_gram28_run0Rows.map Grid.ofRows
private theorem box30312_15_gram28_run0_eq : (box30312_15_gram26_right.bind (run row30312Orientation.signs 32 0x43a8a475a3929372437297427432427154b943a8a475749297427432b471427154b943a87432b471a471427143a87492a3927432a4714271321043a87492a39293727432a47142713120321043a83176a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152)) = box30312_15_gram28_run0 := by decide +kernel

private def box30312_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram28_run0.bind (run row30312Orientation.signs 27 0x43a8a475a3929372437297427432427154b943a8a475749297427432b471427154b943a87432b471a471427143a87492a3927432a471))).map Grid.toRows)
private def box30312_15_gram28_run32 : Option (Grid 12) := box30312_15_gram28_run32Rows.map Grid.ofRows
private theorem box30312_15_gram28_run32_eq : (box30312_15_gram28_run0.bind (run row30312Orientation.signs 27 0x43a8a475a3929372437297427432427154b943a8a475749297427432b471427154b943a87432b471a471427143a87492a3927432a471)) = box30312_15_gram28_run32 := by decide +kernel

private theorem box30312_15_gram28_run : box30312_15_gram26_right.bind (run row30312Orientation.signs 59 0x43a8a475a3929372437297427432427154b943a8a475749297427432b471427154b943a87432b471a471427143a87492a3927432a4714271321043a87492a39293727432a47142713120321043a83176a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152) = box30312_15_gram28_run32 :=
  run_from_eq row30312Orientation.signs 32 27 0x43a8a475a3929372437297427432427154b943a8a475749297427432b471427154b943a87432b471a471427143a87492a3927432a4714271321043a87492a39293727432a47142713120321043a83176a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152 box30312_15_gram28_run0_eq (box30312_15_gram28_run32_eq)

def box30312_15_gram28 : Tree 12 := .close 59 0x43a8a475a3929372437297427432427154b943a8a475749297427432b471427154b943a87432b471a471427143a87492a3927432a4714271321043a87492a39293727432a47142713120321043a83176a4927492a39293726372743276b1427131203210317692a572a5a975a765a265716521656152
private theorem box30312_15_gram28_checked : box30312_15_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram28_run (by decide +kernel)

def box30312_15_gram26 : Tree 12 := .split 50 0x743242717492743242717492427143a87492a39293727432321043929372427131203210317674926372a491427131203210317692a572a571a5a9756372a7b176b1321072a571a521a571953120321074b993b731b721a6a7b597b5a1b591b5b1a5b195 5 6 (66423350736752) box30312_15_gram27 box30312_15_gram28
private theorem box30312_15_gram26_checked : box30312_15_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram26_run box30312_15_gram26_left_eq box30312_15_gram26_right_eq box30312_15_gram27_checked box30312_15_gram28_checked

private def box30312_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram25_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b195))).map Grid.toRows)
private def box30312_15_gram29_run0 : Option (Grid 12) := box30312_15_gram29_run0Rows.map Grid.ofRows
private theorem box30312_15_gram29_run0_eq : (box30312_15_gram25_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b195)) = box30312_15_gram29_run0 := by decide +kernel

private theorem box30312_15_gram29_run : box30312_15_gram25_right.bind (run row30312Orientation.signs 7 0xb2a9a975ba6174b9a7b597b5b195) = box30312_15_gram29_run0 :=
  box30312_15_gram29_run0_eq

private def box30312_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram29_run0 0 0 5 6 (65033197042984) false).map Grid.toRows)
private def box30312_15_gram29_left : Option (Grid 12) := box30312_15_gram29_leftRows.map Grid.ofRows
private theorem box30312_15_gram29_left_eq : splitChild? row30312Orientation.signs box30312_15_gram29_run0 0 0 5 6 (65033197042984) false = box30312_15_gram29_left := by decide +kernel

private def box30312_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram29_run0 0 0 5 6 (65033197042984) true).map Grid.toRows)
private def box30312_15_gram29_right : Option (Grid 12) := box30312_15_gram29_rightRows.map Grid.ofRows
private theorem box30312_15_gram29_right_eq : splitChild? row30312Orientation.signs box30312_15_gram29_run0 0 0 5 6 (65033197042984) true = box30312_15_gram29_right := by decide +kernel

private def box30312_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_15_gram30_run0 : Option (Grid 12) := box30312_15_gram30_run0Rows.map Grid.ofRows
private theorem box30312_15_gram30_run0_eq : (box30312_15_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_15_gram30_run0 := by decide +kernel

private theorem box30312_15_gram30_run : box30312_15_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_15_gram30_run0 :=
  box30312_15_gram30_run0_eq

def box30312_15_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_15_gram30_checked : box30312_15_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram30_run (by decide +kernel)

private def box30312_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram29_right.bind (run row30312Orientation.signs 16 0x329090a1a09290a1327093b7b37272a591a5a975a765b265a265a16571652165))).map Grid.toRows)
private def box30312_15_gram31_run0 : Option (Grid 12) := box30312_15_gram31_run0Rows.map Grid.ofRows
private theorem box30312_15_gram31_run0_eq : (box30312_15_gram29_right.bind (run row30312Orientation.signs 16 0x329090a1a09290a1327093b7b37272a591a5a975a765b265a265a16571652165)) = box30312_15_gram31_run0 := by decide +kernel

private theorem box30312_15_gram31_run : box30312_15_gram29_right.bind (run row30312Orientation.signs 16 0x329090a1a09290a1327093b7b37272a591a5a975a765b265a265a16571652165) = box30312_15_gram31_run0 :=
  box30312_15_gram31_run0_eq

private def box30312_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram31_run0 0 0 1 6 (30916655260117) false).map Grid.toRows)
private def box30312_15_gram31_left : Option (Grid 12) := box30312_15_gram31_leftRows.map Grid.ofRows
private theorem box30312_15_gram31_left_eq : splitChild? row30312Orientation.signs box30312_15_gram31_run0 0 0 1 6 (30916655260117) false = box30312_15_gram31_left := by decide +kernel

private def box30312_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram31_run0 0 0 1 6 (30916655260117) true).map Grid.toRows)
private def box30312_15_gram31_right : Option (Grid 12) := box30312_15_gram31_rightRows.map Grid.ofRows
private theorem box30312_15_gram31_right_eq : splitChild? row30312Orientation.signs box30312_15_gram31_run0 0 0 1 6 (30916655260117) true = box30312_15_gram31_right := by decide +kernel

private def box30312_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram31_left.bind (run row30312Orientation.signs 4 0x4271716576b19651))).map Grid.toRows)
private def box30312_15_gram32_run0 : Option (Grid 12) := box30312_15_gram32_run0Rows.map Grid.ofRows
private theorem box30312_15_gram32_run0_eq : (box30312_15_gram31_left.bind (run row30312Orientation.signs 4 0x4271716576b19651)) = box30312_15_gram32_run0 := by decide +kernel

private theorem box30312_15_gram32_run : box30312_15_gram31_left.bind (run row30312Orientation.signs 4 0x4271716576b19651) = box30312_15_gram32_run0 :=
  box30312_15_gram32_run0_eq

private def box30312_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram32_run0 0 0 5 11 (-82505985801452) false).map Grid.toRows)
private def box30312_15_gram32_left : Option (Grid 12) := box30312_15_gram32_leftRows.map Grid.ofRows
private theorem box30312_15_gram32_left_eq : splitChild? row30312Orientation.signs box30312_15_gram32_run0 0 0 5 11 (-82505985801452) false = box30312_15_gram32_left := by decide +kernel

private def box30312_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram32_run0 0 0 5 11 (-82505985801452) true).map Grid.toRows)
private def box30312_15_gram32_right : Option (Grid 12) := box30312_15_gram32_rightRows.map Grid.ofRows
private theorem box30312_15_gram32_right_eq : splitChild? row30312Orientation.signs box30312_15_gram32_run0 0 0 5 11 (-82505985801452) true = box30312_15_gram32_right := by decide +kernel

private def box30312_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram32_left.bind (run row30312Orientation.signs 32 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a4714271312032107492427131203210317674926372427131203210317692a572a5a9757492637276b14271312082a6a7b572a571957492ba6186a9a7b597b5a1b5b1a5b195))).map Grid.toRows)
private def box30312_15_gram33_run0 : Option (Grid 12) := box30312_15_gram33_run0Rows.map Grid.ofRows
private theorem box30312_15_gram33_run0_eq : (box30312_15_gram32_left.bind (run row30312Orientation.signs 32 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a4714271312032107492427131203210317674926372427131203210317692a572a5a9757492637276b14271312082a6a7b572a571957492ba6186a9a7b597b5a1b5b1a5b195)) = box30312_15_gram33_run0 := by decide +kernel

private def box30312_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram33_run0.bind (run row30312Orientation.signs 32 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a47142713120))).map Grid.toRows)
private def box30312_15_gram33_run32 : Option (Grid 12) := box30312_15_gram33_run32Rows.map Grid.ofRows
private theorem box30312_15_gram33_run32_eq : (box30312_15_gram33_run0.bind (run row30312Orientation.signs 32 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a47142713120)) = box30312_15_gram33_run32 := by decide +kernel

private def box30312_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram33_run32.bind (run row30312Orientation.signs 2 0x43a8a498))).map Grid.toRows)
private def box30312_15_gram33_run64 : Option (Grid 12) := box30312_15_gram33_run64Rows.map Grid.ofRows
private theorem box30312_15_gram33_run64_eq : (box30312_15_gram33_run32.bind (run row30312Orientation.signs 2 0x43a8a498)) = box30312_15_gram33_run64 := by decide +kernel

private theorem box30312_15_gram33_run : box30312_15_gram32_left.bind (run row30312Orientation.signs 66 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a4714271312032107492427131203210317674926372427131203210317692a572a5a9757492637276b14271312082a6a7b572a571957492ba6186a9a7b597b5a1b5b1a5b195) = box30312_15_gram33_run64 :=
  run_from_eq row30312Orientation.signs 32 34 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a4714271312032107492427131203210317674926372427131203210317692a572a5a9757492637276b14271312082a6a7b572a571957492ba6186a9a7b597b5a1b5b1a5b195 box30312_15_gram33_run0_eq (run_from_eq row30312Orientation.signs 32 2 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a47142713120 box30312_15_gram33_run32_eq (box30312_15_gram33_run64_eq))

private def box30312_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram33_run64 0 0 5 6 (74087512677882) false).map Grid.toRows)
private def box30312_15_gram33_left : Option (Grid 12) := box30312_15_gram33_leftRows.map Grid.ofRows
private theorem box30312_15_gram33_left_eq : splitChild? row30312Orientation.signs box30312_15_gram33_run64 0 0 5 6 (74087512677882) false = box30312_15_gram33_left := by decide +kernel

private def box30312_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram33_run64 0 0 5 6 (74087512677882) true).map Grid.toRows)
private def box30312_15_gram33_right : Option (Grid 12) := box30312_15_gram33_rightRows.map Grid.ofRows
private theorem box30312_15_gram33_right_eq : splitChild? row30312Orientation.signs box30312_15_gram33_run64 0 0 5 6 (74087512677882) true = box30312_15_gram33_right := by decide +kernel

private def box30312_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram33_left.bind (run row30312Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box30312_15_gram34_run0 : Option (Grid 12) := box30312_15_gram34_run0Rows.map Grid.ofRows
private theorem box30312_15_gram34_run0_eq : (box30312_15_gram33_left.bind (run row30312Orientation.signs 2 0xa652a265)) = box30312_15_gram34_run0 := by decide +kernel

private theorem box30312_15_gram34_run : box30312_15_gram33_left.bind (run row30312Orientation.signs 2 0xa652a265) = box30312_15_gram34_run0 :=
  box30312_15_gram34_run0_eq

def box30312_15_gram34 : Tree 12 := .close 2 0xa652a265
private theorem box30312_15_gram34_checked : box30312_15_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram34_run (by decide +kernel)

private def box30312_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram33_right.bind (run row30312Orientation.signs 32 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492a39243929372637298427432a47142713120321082bab8a943a8b276317676b592a572a5a975ba65a765b265a265a1657165216598a4749243727432a4714271))).map Grid.toRows)
private def box30312_15_gram35_run0 : Option (Grid 12) := box30312_15_gram35_run0Rows.map Grid.ofRows
private theorem box30312_15_gram35_run0_eq : (box30312_15_gram33_right.bind (run row30312Orientation.signs 32 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492a39243929372637298427432a47142713120321082bab8a943a8b276317676b592a572a5a975ba65a765b265a265a1657165216598a4749243727432a4714271)) = box30312_15_gram35_run0 := by decide +kernel

private def box30312_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram35_run0.bind (run row30312Orientation.signs 32 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492))).map Grid.toRows)
private def box30312_15_gram35_run32 : Option (Grid 12) := box30312_15_gram35_run32Rows.map Grid.ofRows
private theorem box30312_15_gram35_run32_eq : (box30312_15_gram35_run0.bind (run row30312Orientation.signs 32 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492)) = box30312_15_gram35_run32 := by decide +kernel

private def box30312_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram35_run32.bind (run row30312Orientation.signs 5 0x87437492437297428732))).map Grid.toRows)
private def box30312_15_gram35_run64 : Option (Grid 12) := box30312_15_gram35_run64Rows.map Grid.ofRows
private theorem box30312_15_gram35_run64_eq : (box30312_15_gram35_run32.bind (run row30312Orientation.signs 5 0x87437492437297428732)) = box30312_15_gram35_run64 := by decide +kernel

private theorem box30312_15_gram35_run : box30312_15_gram33_right.bind (run row30312Orientation.signs 69 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492a39243929372637298427432a47142713120321082bab8a943a8b276317676b592a572a5a975ba65a765b265a265a1657165216598a4749243727432a4714271) = box30312_15_gram35_run64 :=
  run_from_eq row30312Orientation.signs 32 37 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492a39243929372637298427432a47142713120321082bab8a943a8b276317676b592a572a5a975ba65a765b265a265a1657165216598a4749243727432a4714271 box30312_15_gram35_run0_eq (run_from_eq row30312Orientation.signs 32 5 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492 box30312_15_gram35_run32_eq (box30312_15_gram35_run64_eq))

def box30312_15_gram35 : Tree 12 := .close 69 0x8743749243729742873274324271321082bab8a943a83176a384b8737492a392b372937263729842874287327432a47142713120321082bab8a943a8317692a572a5a975a76582437492a39243929372637298427432a47142713120321082bab8a943a8b276317676b592a572a5a975ba65a765b265a265a1657165216598a4749243727432a4714271
private theorem box30312_15_gram35_checked : box30312_15_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram35_run (by decide +kernel)

def box30312_15_gram33 : Tree 12 := .split 66 0x43a8a49898a474927432a471427143a874927432a471427143a874927432a471427143a87432a47143a874927432a47142717432321043a87492a3929372a4714271312032107492427131203210317674926372427131203210317692a572a5a9757492637276b14271312082a6a7b572a571957492ba6186a9a7b597b5a1b5b1a5b195 5 6 (74087512677882) box30312_15_gram34 box30312_15_gram35
private theorem box30312_15_gram33_checked : box30312_15_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram33_run box30312_15_gram33_left_eq box30312_15_gram33_right_eq box30312_15_gram34_checked box30312_15_gram35_checked

private def box30312_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram32_right.bind (run row30312Orientation.signs 32 0x53b798a47492b372a47142713120321031767492637242713120321096ba317672a5a975749263724271a49885a682a6a7b598a47492ba6186a9b27697b596b576b5b165))).map Grid.toRows)
private def box30312_15_gram36_run0 : Option (Grid 12) := box30312_15_gram36_run0Rows.map Grid.ofRows
private theorem box30312_15_gram36_run0_eq : (box30312_15_gram32_right.bind (run row30312Orientation.signs 32 0x53b798a47492b372a47142713120321031767492637242713120321096ba317672a5a975749263724271a49885a682a6a7b598a47492ba6186a9b27697b596b576b5b165)) = box30312_15_gram36_run0 := by decide +kernel

private def box30312_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram36_run0.bind (run row30312Orientation.signs 2 0x53b798a4))).map Grid.toRows)
private def box30312_15_gram36_run32 : Option (Grid 12) := box30312_15_gram36_run32Rows.map Grid.ofRows
private theorem box30312_15_gram36_run32_eq : (box30312_15_gram36_run0.bind (run row30312Orientation.signs 2 0x53b798a4)) = box30312_15_gram36_run32 := by decide +kernel

private theorem box30312_15_gram36_run : box30312_15_gram32_right.bind (run row30312Orientation.signs 34 0x53b798a47492b372a47142713120321031767492637242713120321096ba317672a5a975749263724271a49885a682a6a7b598a47492ba6186a9b27697b596b576b5b165) = box30312_15_gram36_run32 :=
  run_from_eq row30312Orientation.signs 32 2 0x53b798a47492b372a47142713120321031767492637242713120321096ba317672a5a975749263724271a49885a682a6a7b598a47492ba6186a9b27697b596b576b5b165 box30312_15_gram36_run0_eq (box30312_15_gram36_run32_eq)

private def box30312_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram36_run32 0 0 5 6 (74087512677882) false).map Grid.toRows)
private def box30312_15_gram36_left : Option (Grid 12) := box30312_15_gram36_leftRows.map Grid.ofRows
private theorem box30312_15_gram36_left_eq : splitChild? row30312Orientation.signs box30312_15_gram36_run32 0 0 5 6 (74087512677882) false = box30312_15_gram36_left := by decide +kernel

private def box30312_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram36_run32 0 0 5 6 (74087512677882) true).map Grid.toRows)
private def box30312_15_gram36_right : Option (Grid 12) := box30312_15_gram36_rightRows.map Grid.ofRows
private theorem box30312_15_gram36_right_eq : splitChild? row30312Orientation.signs box30312_15_gram36_run32 0 0 5 6 (74087512677882) true = box30312_15_gram36_right := by decide +kernel

private def box30312_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram36_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265))).map Grid.toRows)
private def box30312_15_gram37_run0 : Option (Grid 12) := box30312_15_gram37_run0Rows.map Grid.ofRows
private theorem box30312_15_gram37_run0_eq : (box30312_15_gram36_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265)) = box30312_15_gram37_run0 := by decide +kernel

private theorem box30312_15_gram37_run : box30312_15_gram36_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265) = box30312_15_gram37_run0 :=
  box30312_15_gram37_run0_eq

def box30312_15_gram37 : Tree 12 := .close 3 0xa2b6b265a265
private theorem box30312_15_gram37_checked : box30312_15_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram37_run (by decide +kernel)

private def box30312_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram36_right.bind (run row30312Orientation.signs 32 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a3924392b37293726372984242713120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a9759175ba65a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_15_gram38_run0 : Option (Grid 12) := box30312_15_gram38_run0Rows.map Grid.ofRows
private theorem box30312_15_gram38_run0_eq : (box30312_15_gram36_right.bind (run row30312Orientation.signs 32 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a3924392b37293726372984242713120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a9759175ba65a765b265a265b165a16571652165)) = box30312_15_gram38_run0 := by decide +kernel

private def box30312_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram38_run0.bind (run row30312Orientation.signs 32 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a492))).map Grid.toRows)
private def box30312_15_gram38_run32 : Option (Grid 12) := box30312_15_gram38_run32Rows.map Grid.ofRows
private theorem box30312_15_gram38_run32_eq : (box30312_15_gram38_run0.bind (run row30312Orientation.signs 32 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a492)) = box30312_15_gram38_run32 := by decide +kernel

private def box30312_15_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram38_run32.bind (run row30312Orientation.signs 12 0x71949184749298728732743242718741321082ba81bab8a9))).map Grid.toRows)
private def box30312_15_gram38_run64 : Option (Grid 12) := box30312_15_gram38_run64Rows.map Grid.ofRows
private theorem box30312_15_gram38_run64_eq : (box30312_15_gram38_run32.bind (run row30312Orientation.signs 12 0x71949184749298728732743242718741321082ba81bab8a9)) = box30312_15_gram38_run64 := by decide +kernel

private theorem box30312_15_gram38_run : box30312_15_gram36_right.bind (run row30312Orientation.signs 76 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a3924392b37293726372984242713120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a9759175ba65a765b265a265b165a16571652165) = box30312_15_gram38_run64 :=
  run_from_eq row30312Orientation.signs 32 44 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a3924392b37293726372984242713120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a9759175ba65a765b265a265b165a16571652165 box30312_15_gram38_run0_eq (run_from_eq row30312Orientation.signs 32 12 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a492 box30312_15_gram38_run32_eq (box30312_15_gram38_run64_eq))

def box30312_15_gram38 : Tree 12 := .close 76 0x71949184749298728732743242718741321082ba81bab8a943a892b631768194a384b85382437492a392b37293726372437298427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a3924392b37293726372984242713120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a9759175ba65a765b265a265b165a16571652165
private theorem box30312_15_gram38_checked : box30312_15_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram38_run (by decide +kernel)

def box30312_15_gram36 : Tree 12 := .split 34 0x53b798a47492b372a47142713120321031767492637242713120321096ba317672a5a975749263724271a49885a682a6a7b598a47492ba6186a9b27697b596b576b5b165 5 6 (74087512677882) box30312_15_gram37 box30312_15_gram38
private theorem box30312_15_gram36_checked : box30312_15_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram36_run box30312_15_gram36_left_eq box30312_15_gram36_right_eq box30312_15_gram37_checked box30312_15_gram38_checked

def box30312_15_gram32 : Tree 12 := .split 4 0x4271716576b19651 5 11 (-82505985801452) box30312_15_gram33 box30312_15_gram36
private theorem box30312_15_gram32_checked : box30312_15_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram32_run box30312_15_gram32_left_eq box30312_15_gram32_right_eq box30312_15_gram33_checked box30312_15_gram36_checked

private def box30312_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram31_right.bind (run row30312Orientation.signs 30 0x3172312032103172312032103172427131203210b8a9b4a974923176637242713210317674926372427132903120749276b190a1427121a6b165a165))).map Grid.toRows)
private def box30312_15_gram39_run0 : Option (Grid 12) := box30312_15_gram39_run0Rows.map Grid.ofRows
private theorem box30312_15_gram39_run0_eq : (box30312_15_gram31_right.bind (run row30312Orientation.signs 30 0x3172312032103172312032103172427131203210b8a9b4a974923176637242713210317674926372427132903120749276b190a1427121a6b165a165)) = box30312_15_gram39_run0 := by decide +kernel

private theorem box30312_15_gram39_run : box30312_15_gram31_right.bind (run row30312Orientation.signs 30 0x3172312032103172312032103172427131203210b8a9b4a974923176637242713210317674926372427132903120749276b190a1427121a6b165a165) = box30312_15_gram39_run0 :=
  box30312_15_gram39_run0_eq

private def box30312_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram39_run0 0 0 5 11 (-82505985801452) false).map Grid.toRows)
private def box30312_15_gram39_left : Option (Grid 12) := box30312_15_gram39_leftRows.map Grid.ofRows
private theorem box30312_15_gram39_left_eq : splitChild? row30312Orientation.signs box30312_15_gram39_run0 0 0 5 11 (-82505985801452) false = box30312_15_gram39_left := by decide +kernel

private def box30312_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram39_run0 0 0 5 11 (-82505985801452) true).map Grid.toRows)
private def box30312_15_gram39_right : Option (Grid 12) := box30312_15_gram39_rightRows.map Grid.ofRows
private theorem box30312_15_gram39_right_eq : splitChild? row30312Orientation.signs box30312_15_gram39_run0 0 0 5 11 (-82505985801452) true = box30312_15_gram39_right := by decide +kernel

private def box30312_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram39_left.bind (run row30312Orientation.signs 32 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a47492a39243929372317276b1a47142713120321082a63176a7b592a572a571a57195a975749276b1ba613120321086a9a7b597b591b5b1a5b265317231203210))).map Grid.toRows)
private def box30312_15_gram40_run0 : Option (Grid 12) := box30312_15_gram40_run0Rows.map Grid.ofRows
private theorem box30312_15_gram40_run0_eq : (box30312_15_gram39_left.bind (run row30312Orientation.signs 32 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a47492a39243929372317276b1a47142713120321082a63176a7b592a572a571a57195a975749276b1ba613120321086a9a7b597b591b5b1a5b265317231203210)) = box30312_15_gram40_run0 := by decide +kernel

private def box30312_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram40_run0.bind (run row30312Orientation.signs 32 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a4))).map Grid.toRows)
private def box30312_15_gram40_run32 : Option (Grid 12) := box30312_15_gram40_run32Rows.map Grid.ofRows
private theorem box30312_15_gram40_run32_eq : (box30312_15_gram40_run0.bind (run row30312Orientation.signs 32 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a4)) = box30312_15_gram40_run32 := by decide +kernel

private def box30312_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram40_run32.bind (run row30312Orientation.signs 32 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a8))).map Grid.toRows)
private def box30312_15_gram40_run64 : Option (Grid 12) := box30312_15_gram40_run64Rows.map Grid.ofRows
private theorem box30312_15_gram40_run64_eq : (box30312_15_gram40_run32.bind (run row30312Orientation.signs 32 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a8)) = box30312_15_gram40_run64 := by decide +kernel

private def box30312_15_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram40_run64.bind (run row30312Orientation.signs 21 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b8738243))).map Grid.toRows)
private def box30312_15_gram40_run96 : Option (Grid 12) := box30312_15_gram40_run96Rows.map Grid.ofRows
private theorem box30312_15_gram40_run96_eq : (box30312_15_gram40_run64.bind (run row30312Orientation.signs 21 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b8738243)) = box30312_15_gram40_run96 := by decide +kernel

private theorem box30312_15_gram40_run : box30312_15_gram39_left.bind (run row30312Orientation.signs 117 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a47492a39243929372317276b1a47142713120321082a63176a7b592a572a571a57195a975749276b1ba613120321086a9a7b597b591b5b1a5b265317231203210) = box30312_15_gram40_run96 :=
  run_from_eq row30312Orientation.signs 32 85 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a47492a39243929372317276b1a47142713120321082a63176a7b592a572a571a57195a975749276b1ba613120321086a9a7b597b591b5b1a5b265317231203210 box30312_15_gram40_run0_eq (run_from_eq row30312Orientation.signs 32 53 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a4 box30312_15_gram40_run32_eq (run_from_eq row30312Orientation.signs 32 21 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a8 box30312_15_gram40_run64_eq (box30312_15_gram40_run96_eq)))

def box30312_15_gram40 : Tree 12 := .close 117 0x31a8a398819431949184a39298729372437298428742873274324271321082ba81bab8a943a8b87382437492a392b3729372437231729842874287327432a47142713120321082bab8a943a8a38482437492a3924372317298427432a47142713120321082bab8a943a882437492a39293724372317298427432a47142713120321082bab8a943a898a47492a392937231727432a47142713120321043a8a498b27692a572a5a97598a47492a39243929372317276b1a47142713120321082a63176a7b592a572a571a57195a975749276b1ba613120321086a9a7b597b591b5b1a5b265317231203210
private theorem box30312_15_gram40_checked : box30312_15_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram40_run (by decide +kernel)

private def box30312_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram39_right.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5a97598a474926372317276b1a471427131203210a49882a6a7b572a571a598a47492317285b1a4714271ba613120321074b986a9a7b597b5b265b16531723210))).map Grid.toRows)
private def box30312_15_gram41_run0 : Option (Grid 12) := box30312_15_gram41_run0Rows.map Grid.ofRows
private theorem box30312_15_gram41_run0_eq : (box30312_15_gram39_right.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5a97598a474926372317276b1a471427131203210a49882a6a7b572a571a598a47492317285b1a4714271ba613120321074b986a9a7b597b5b265b16531723210)) = box30312_15_gram41_run0 := by decide +kernel

private def box30312_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram41_run0.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5))).map Grid.toRows)
private def box30312_15_gram41_run32 : Option (Grid 12) := box30312_15_gram41_run32Rows.map Grid.ofRows
private theorem box30312_15_gram41_run32_eq : (box30312_15_gram41_run0.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5)) = box30312_15_gram41_run32 := by decide +kernel

private def box30312_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram41_run32.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b3729372437231729842))).map Grid.toRows)
private def box30312_15_gram41_run64 : Option (Grid 12) := box30312_15_gram41_run64Rows.map Grid.ofRows
private theorem box30312_15_gram41_run64_eq : (box30312_15_gram41_run32.bind (run row30312Orientation.signs 32 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b3729372437231729842)) = box30312_15_gram41_run64 := by decide +kernel

private def box30312_15_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram41_run64.bind (run row30312Orientation.signs 12 0x31a8a398a1b5b195819491843184a3929872937298428742))).map Grid.toRows)
private def box30312_15_gram41_run96 : Option (Grid 12) := box30312_15_gram41_run96Rows.map Grid.ofRows
private theorem box30312_15_gram41_run96_eq : (box30312_15_gram41_run64.bind (run row30312Orientation.signs 12 0x31a8a398a1b5b195819491843184a3929872937298428742)) = box30312_15_gram41_run96 := by decide +kernel

private theorem box30312_15_gram41_run : box30312_15_gram39_right.bind (run row30312Orientation.signs 108 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5a97598a474926372317276b1a471427131203210a49882a6a7b572a571a598a47492317285b1a4714271ba613120321074b986a9a7b597b5b265b16531723210) = box30312_15_gram41_run96 :=
  run_from_eq row30312Orientation.signs 32 76 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5a97598a474926372317276b1a471427131203210a49882a6a7b572a571a598a47492317285b1a4714271ba613120321074b986a9a7b597b5b265b16531723210 box30312_15_gram41_run0_eq (run_from_eq row30312Orientation.signs 32 44 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5 box30312_15_gram41_run32_eq (run_from_eq row30312Orientation.signs 32 12 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b3729372437231729842 box30312_15_gram41_run64_eq (box30312_15_gram41_run96_eq)))

def box30312_15_gram41 : Tree 12 := .close 108 0x31a8a398a1b5b195819491843184a3929872937298428742873242713120321082ba81bab8a93184b8538243b37243729842743242713120321085ba82ba81bab8a943a853b7b85382437492a392b37293724372317298427432a47142713120321085ba82bab8a943a853b75376b8537492a392b37293726372437231729842a471427153613120321085ba82bab8a95376b27672a591a5a97598a474926372317276b1a471427131203210a49882a6a7b572a571a598a47492317285b1a4714271ba613120321074b986a9a7b597b5b265b16531723210
private theorem box30312_15_gram41_checked : box30312_15_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram41_run (by decide +kernel)

def box30312_15_gram39 : Tree 12 := .split 30 0x3172312032103172312032103172427131203210b8a9b4a974923176637242713210317674926372427132903120749276b190a1427121a6b165a165 5 11 (-82505985801452) box30312_15_gram40 box30312_15_gram41
private theorem box30312_15_gram39_checked : box30312_15_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram39_run box30312_15_gram39_left_eq box30312_15_gram39_right_eq box30312_15_gram40_checked box30312_15_gram41_checked

def box30312_15_gram31 : Tree 12 := .split 16 0x329090a1a09290a1327093b7b37272a591a5a975a765b265a265a16571652165 1 6 (30916655260117) box30312_15_gram32 box30312_15_gram39
private theorem box30312_15_gram31_checked : box30312_15_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram31_run box30312_15_gram31_left_eq box30312_15_gram31_right_eq box30312_15_gram32_checked box30312_15_gram39_checked

def box30312_15_gram29 : Tree 12 := .split 7 0xb2a9a975ba6174b9a7b597b5b195 5 6 (65033197042984) box30312_15_gram30 box30312_15_gram31
private theorem box30312_15_gram29_checked : box30312_15_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram29_run box30312_15_gram29_left_eq box30312_15_gram29_right_eq box30312_15_gram30_checked box30312_15_gram31_checked

def box30312_15_gram25 : Tree 12 := .split 6 0xb372b2a942a9a975ba61a761 5 11 (-93031908571022) box30312_15_gram26 box30312_15_gram29
theorem box30312_15_gram25_checked : box30312_15_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram25_run box30312_15_gram25_left_eq box30312_15_gram25_right_eq box30312_15_gram26_checked box30312_15_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
