module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram22_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram23_run0 : Option (Grid 12) := box30328_27_gram23_run0Rows.map Grid.ofRows
private theorem box30328_27_gram23_run0_eq : (box30328_27_gram22_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram23_run0 := by decide +kernel

private theorem box30328_27_gram23_run : box30328_27_gram22_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram23_run0 :=
  box30328_27_gram23_run0_eq

private def box30328_27_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram23_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram23_left : Option (Grid 12) := box30328_27_gram23_leftRows.map Grid.ofRows
private theorem box30328_27_gram23_left_eq : splitChild? row30328Orientation.signs box30328_27_gram23_run0 0 0 0 7 (96003797649717) false = box30328_27_gram23_left := by decide +kernel

private def box30328_27_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram23_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram23_right : Option (Grid 12) := box30328_27_gram23_rightRows.map Grid.ofRows
private theorem box30328_27_gram23_right_eq : splitChild? row30328Orientation.signs box30328_27_gram23_run0 0 0 0 7 (96003797649717) true = box30328_27_gram23_right := by decide +kernel

private theorem box30328_27_gram24_run : box30328_27_gram23_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram23_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram23_left

private def box30328_27_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram23_left 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram24_left : Option (Grid 12) := box30328_27_gram24_leftRows.map Grid.ofRows
private theorem box30328_27_gram24_left_eq : splitChild? row30328Orientation.signs box30328_27_gram23_left 0 0 5 7 (-188716769876642) false = box30328_27_gram24_left := by decide +kernel

private def box30328_27_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram23_left 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram24_right : Option (Grid 12) := box30328_27_gram24_rightRows.map Grid.ofRows
private theorem box30328_27_gram24_right_eq : splitChild? row30328Orientation.signs box30328_27_gram23_left 0 0 5 7 (-188716769876642) true = box30328_27_gram24_right := by decide +kernel

private def box30328_27_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram24_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram25_run0 : Option (Grid 12) := box30328_27_gram25_run0Rows.map Grid.ofRows
private theorem box30328_27_gram25_run0_eq : (box30328_27_gram24_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_27_gram25_run0 := by decide +kernel

private theorem box30328_27_gram25_run : box30328_27_gram24_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_27_gram25_run0 :=
  box30328_27_gram25_run0_eq

private def box30328_27_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram25_run0 0 0 0 5 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram25_left : Option (Grid 12) := box30328_27_gram25_leftRows.map Grid.ofRows
private theorem box30328_27_gram25_left_eq : splitChild? row30328Orientation.signs box30328_27_gram25_run0 0 0 0 5 (84708178831131) false = box30328_27_gram25_left := by decide +kernel

private def box30328_27_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram25_run0 0 0 0 5 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram25_right : Option (Grid 12) := box30328_27_gram25_rightRows.map Grid.ofRows
private theorem box30328_27_gram25_right_eq : splitChild? row30328Orientation.signs box30328_27_gram25_run0 0 0 0 5 (84708178831131) true = box30328_27_gram25_right := by decide +kernel

private def box30328_27_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram25_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram26_run0 : Option (Grid 12) := box30328_27_gram26_run0Rows.map Grid.ofRows
private theorem box30328_27_gram26_run0_eq : (box30328_27_gram25_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram26_run0 := by decide +kernel

private theorem box30328_27_gram26_run : box30328_27_gram25_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram26_run0 :=
  box30328_27_gram26_run0_eq

private def box30328_27_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram26_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram26_left : Option (Grid 12) := box30328_27_gram26_leftRows.map Grid.ofRows
private theorem box30328_27_gram26_left_eq : splitChild? row30328Orientation.signs box30328_27_gram26_run0 0 0 0 7 (84708178831131) false = box30328_27_gram26_left := by decide +kernel

private def box30328_27_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram26_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram26_right : Option (Grid 12) := box30328_27_gram26_rightRows.map Grid.ofRows
private theorem box30328_27_gram26_right_eq : splitChild? row30328Orientation.signs box30328_27_gram26_run0 0 0 0 7 (84708178831131) true = box30328_27_gram26_right := by decide +kernel

private def box30328_27_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram26_left.bind (run row30328Orientation.signs 3 0x715071207210))).map Grid.toRows)
private def box30328_27_gram27_run0 : Option (Grid 12) := box30328_27_gram27_run0Rows.map Grid.ofRows
private theorem box30328_27_gram27_run0_eq : (box30328_27_gram26_left.bind (run row30328Orientation.signs 3 0x715071207210)) = box30328_27_gram27_run0 := by decide +kernel

private theorem box30328_27_gram27_run : box30328_27_gram26_left.bind (run row30328Orientation.signs 3 0x715071207210) = box30328_27_gram27_run0 :=
  box30328_27_gram27_run0_eq

def box30328_27_gram27 : Tree 12 := .close 3 0x715071207210
private theorem box30328_27_gram27_checked : box30328_27_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram26_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram27_run (by decide +kernel)

private def box30328_27_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram26_right.bind (run row30328Orientation.signs 26 0x70b5b075b073b3a0a372a072b071a0513270721072b5b052b2717120721071a5b073a17271207210b3a2a3723270723071207210))).map Grid.toRows)
private def box30328_27_gram28_run0 : Option (Grid 12) := box30328_27_gram28_run0Rows.map Grid.ofRows
private theorem box30328_27_gram28_run0_eq : (box30328_27_gram26_right.bind (run row30328Orientation.signs 26 0x70b5b075b073b3a0a372a072b071a0513270721072b5b052b2717120721071a5b073a17271207210b3a2a3723270723071207210)) = box30328_27_gram28_run0 := by decide +kernel

private theorem box30328_27_gram28_run : box30328_27_gram26_right.bind (run row30328Orientation.signs 26 0x70b5b075b073b3a0a372a072b071a0513270721072b5b052b2717120721071a5b073a17271207210b3a2a3723270723071207210) = box30328_27_gram28_run0 :=
  box30328_27_gram28_run0_eq

def box30328_27_gram28 : Tree 12 := .close 26 0x70b5b075b073b3a0a372a072b071a0513270721072b5b052b2717120721071a5b073a17271207210b3a2a3723270723071207210
private theorem box30328_27_gram28_checked : box30328_27_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram28_run (by decide +kernel)

def box30328_27_gram26 : Tree 12 := .split 1 0x2150 0 7 (84708178831131) box30328_27_gram27 box30328_27_gram28
private theorem box30328_27_gram26_checked : box30328_27_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram25_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram26_run box30328_27_gram26_left_eq box30328_27_gram26_right_eq box30328_27_gram27_checked box30328_27_gram28_checked

private def box30328_27_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram25_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_27_gram29_run0 : Option (Grid 12) := box30328_27_gram29_run0Rows.map Grid.ofRows
private theorem box30328_27_gram29_run0_eq : (box30328_27_gram25_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_27_gram29_run0 := by decide +kernel

private theorem box30328_27_gram29_run : box30328_27_gram25_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_27_gram29_run0 :=
  box30328_27_gram29_run0_eq

private def box30328_27_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram29_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram29_left : Option (Grid 12) := box30328_27_gram29_leftRows.map Grid.ofRows
private theorem box30328_27_gram29_left_eq : splitChild? row30328Orientation.signs box30328_27_gram29_run0 0 0 0 7 (84708178831131) false = box30328_27_gram29_left := by decide +kernel

private def box30328_27_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram29_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram29_right : Option (Grid 12) := box30328_27_gram29_rightRows.map Grid.ofRows
private theorem box30328_27_gram29_right_eq : splitChild? row30328Orientation.signs box30328_27_gram29_run0 0 0 0 7 (84708178831131) true = box30328_27_gram29_right := by decide +kernel

private def box30328_27_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram29_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_27_gram30_run0 : Option (Grid 12) := box30328_27_gram30_run0Rows.map Grid.ofRows
private theorem box30328_27_gram30_run0_eq : (box30328_27_gram29_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_27_gram30_run0 := by decide +kernel

private theorem box30328_27_gram30_run : box30328_27_gram29_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_27_gram30_run0 :=
  box30328_27_gram30_run0_eq

def box30328_27_gram30 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_27_gram30_checked : box30328_27_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram30_run (by decide +kernel)

private def box30328_27_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram29_right.bind (run row30328Orientation.signs 32 0x31b7a372b3a03120321031b7b073a372b3a03120321031b7a372b3a03120321031b7b073b3a0a372a072327071203120721072b571a5b052b071a0513270a1207120b210721072b571a5a072b271b071a1207120721071a5b073a051b3a0a1207120b073b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_27_gram31_run0 : Option (Grid 12) := box30328_27_gram31_run0Rows.map Grid.ofRows
private theorem box30328_27_gram31_run0_eq : (box30328_27_gram29_right.bind (run row30328Orientation.signs 32 0x31b7a372b3a03120321031b7b073a372b3a03120321031b7a372b3a03120321031b7b073b3a0a372a072327071203120721072b571a5b052b071a0513270a1207120b210721072b571a5a072b271b071a1207120721071a5b073a051b3a0a1207120b073b3a2a372a072327072307210)) = box30328_27_gram31_run0 := by decide +kernel

private def box30328_27_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram31_run0.bind (run row30328Orientation.signs 24 0x31b7a372b3a03120321031b7b073a372b3a03120321031b7a372b3a03120321031b7b073b3a0a372a072327071203120))).map Grid.toRows)
private def box30328_27_gram31_run32 : Option (Grid 12) := box30328_27_gram31_run32Rows.map Grid.ofRows
private theorem box30328_27_gram31_run32_eq : (box30328_27_gram31_run0.bind (run row30328Orientation.signs 24 0x31b7a372b3a03120321031b7b073a372b3a03120321031b7a372b3a03120321031b7b073b3a0a372a072327071203120)) = box30328_27_gram31_run32 := by decide +kernel

private theorem box30328_27_gram31_run : box30328_27_gram29_right.bind (run row30328Orientation.signs 56 0x31b7a372b3a03120321031b7b073a372b3a03120321031b7a372b3a03120321031b7b073b3a0a372a072327071203120721072b571a5b052b071a0513270a1207120b210721072b571a5a072b271b071a1207120721071a5b073a051b3a0a1207120b073b3a2a372a072327072307210) = box30328_27_gram31_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x31b7a372b3a03120321031b7b073a372b3a03120321031b7a372b3a03120321031b7b073b3a0a372a072327071203120721072b571a5b052b071a0513270a1207120b210721072b571a5a072b271b071a1207120721071a5b073a051b3a0a1207120b073b3a2a372a072327072307210 box30328_27_gram31_run0_eq (box30328_27_gram31_run32_eq)

private def box30328_27_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram31_run32 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram31_left : Option (Grid 12) := box30328_27_gram31_leftRows.map Grid.ofRows
private theorem box30328_27_gram31_left_eq : splitChild? row30328Orientation.signs box30328_27_gram31_run32 0 0 5 7 (-198838377856108) false = box30328_27_gram31_left := by decide +kernel

private def box30328_27_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram31_run32 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram31_right : Option (Grid 12) := box30328_27_gram31_rightRows.map Grid.ofRows
private theorem box30328_27_gram31_right_eq : splitChild? row30328Orientation.signs box30328_27_gram31_run32 0 0 5 7 (-198838377856108) true = box30328_27_gram31_right := by decide +kernel

private def box30328_27_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram31_left.bind (run row30328Orientation.signs 32 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a37263726532403165b06370b25071306320532031207210321053b7b07380738753607274b1b3a03170712031207210321053b731b7a8b572b571a5ba75b073a372b3a031203210))).map Grid.toRows)
private def box30328_27_gram32_run0 : Option (Grid 12) := box30328_27_gram32_run0Rows.map Grid.ofRows
private theorem box30328_27_gram32_run0_eq : (box30328_27_gram31_left.bind (run row30328Orientation.signs 32 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a37263726532403165b06370b25071306320532031207210321053b7b07380738753607274b1b3a03170712031207210321053b731b7a8b572b571a5ba75b073a372b3a031203210)) = box30328_27_gram32_run0 := by decide +kernel

private def box30328_27_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram32_run0.bind (run row30328Orientation.signs 32 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a372637265324031))).map Grid.toRows)
private def box30328_27_gram32_run32 : Option (Grid 12) := box30328_27_gram32_run32Rows.map Grid.ofRows
private theorem box30328_27_gram32_run32_eq : (box30328_27_gram32_run0.bind (run row30328Orientation.signs 32 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a372637265324031)) = box30328_27_gram32_run32 := by decide +kernel

private def box30328_27_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram32_run32.bind (run row30328Orientation.signs 32 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483))).map Grid.toRows)
private def box30328_27_gram32_run64 : Option (Grid 12) := box30328_27_gram32_run64Rows.map Grid.ofRows
private theorem box30328_27_gram32_run64_eq : (box30328_27_gram32_run32.bind (run row30328Orientation.signs 32 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483)) = box30328_27_gram32_run64 := by decide +kernel

private def box30328_27_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram32_run64.bind (run row30328Orientation.signs 15 0x764164a96174746374a243a24382647263726172a632a432427174807210))).map Grid.toRows)
private def box30328_27_gram32_run96 : Option (Grid 12) := box30328_27_gram32_run96Rows.map Grid.ofRows
private theorem box30328_27_gram32_run96_eq : (box30328_27_gram32_run64.bind (run row30328Orientation.signs 15 0x764164a96174746374a243a24382647263726172a632a432427174807210)) = box30328_27_gram32_run96 := by decide +kernel

private theorem box30328_27_gram32_run : box30328_27_gram31_left.bind (run row30328Orientation.signs 111 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a37263726532403165b06370b25071306320532031207210321053b7b07380738753607274b1b3a03170712031207210321053b731b7a8b572b571a5ba75b073a372b3a031203210) = box30328_27_gram32_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a37263726532403165b06370b25071306320532031207210321053b7b07380738753607274b1b3a03170712031207210321053b731b7a8b572b571a5ba75b073a372b3a031203210 box30328_27_gram32_run0_eq (run_from_eq row30328Orientation.signs 32 47 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a372637265324031 box30328_27_gram32_run32_eq (run_from_eq row30328Orientation.signs 32 15 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483 box30328_27_gram32_run64_eq (box30328_27_gram32_run96_eq)))

def box30328_27_gram32 : Tree 12 := .close 111 0x764164a96174746374a243a24382647263726172a632a432427174807210321064a963b843b882b6b375b48380738653a253805374a243a2a37263728732a6326532a43242714231403174807130532031207210321063b843b882b6b483748380738653a253805343a2a37263728732653242714231403171305320312074107210321063b843b853b782b6b37587a3a8538653a253a37263726532403165b06370b25071306320532031207210321053b7b07380738753607274b1b3a03170712031207210321053b731b7a8b572b571a5ba75b073a372b3a031203210
private theorem box30328_27_gram32_checked : box30328_27_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram32_run (by decide +kernel)

private def box30328_27_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram31_right.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_27_gram33_run0 : Option (Grid 12) := box30328_27_gram33_run0Rows.map Grid.ofRows
private theorem box30328_27_gram33_run0_eq : (box30328_27_gram31_right.bind (run row30328Orientation.signs 1 0xa075)) = box30328_27_gram33_run0 := by decide +kernel

private theorem box30328_27_gram33_run : box30328_27_gram31_right.bind (run row30328Orientation.signs 1 0xa075) = box30328_27_gram33_run0 :=
  box30328_27_gram33_run0_eq

def box30328_27_gram33 : Tree 12 := .close 1 0xa075
private theorem box30328_27_gram33_checked : box30328_27_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram33_run (by decide +kernel)

def box30328_27_gram31 : Tree 12 := .split 56 0x31b7a372b3a03120321031b7b073a372b3a03120321031b7a372b3a03120321031b7b073b3a0a372a072327071203120721072b571a5b052b071a0513270a1207120b210721072b571a5a072b271b071a1207120721071a5b073a051b3a0a1207120b073b3a2a372a072327072307210 5 7 (-198838377856108) box30328_27_gram32 box30328_27_gram33
private theorem box30328_27_gram31_checked : box30328_27_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram31_run box30328_27_gram31_left_eq box30328_27_gram31_right_eq box30328_27_gram32_checked box30328_27_gram33_checked

def box30328_27_gram29 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (84708178831131) box30328_27_gram30 box30328_27_gram31
private theorem box30328_27_gram29_checked : box30328_27_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram25_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram29_run box30328_27_gram29_left_eq box30328_27_gram29_right_eq box30328_27_gram30_checked box30328_27_gram31_checked

def box30328_27_gram25 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (84708178831131) box30328_27_gram26 box30328_27_gram29
private theorem box30328_27_gram25_checked : box30328_27_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram24_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram25_run box30328_27_gram25_left_eq box30328_27_gram25_right_eq box30328_27_gram26_checked box30328_27_gram29_checked

private def box30328_27_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram24_right.bind (run row30328Orientation.signs 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram34_run0 : Option (Grid 12) := box30328_27_gram34_run0Rows.map Grid.ofRows
private theorem box30328_27_gram34_run0_eq : (box30328_27_gram24_right.bind (run row30328Orientation.signs 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_27_gram34_run0 := by decide +kernel

private theorem box30328_27_gram34_run : box30328_27_gram24_right.bind (run row30328Orientation.signs 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_27_gram34_run0 :=
  box30328_27_gram34_run0_eq

def box30328_27_gram34 : Tree 12 := .close 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_27_gram34_checked : box30328_27_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram34_run (by decide +kernel)

def box30328_27_gram24 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram25 box30328_27_gram34
private theorem box30328_27_gram24_checked : box30328_27_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram23_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram24_run box30328_27_gram24_left_eq box30328_27_gram24_right_eq box30328_27_gram25_checked box30328_27_gram34_checked

private def box30328_27_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram23_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_27_gram35_run0 : Option (Grid 12) := box30328_27_gram35_run0Rows.map Grid.ofRows
private theorem box30328_27_gram35_run0_eq : (box30328_27_gram23_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_27_gram35_run0 := by decide +kernel

private theorem box30328_27_gram35_run : box30328_27_gram23_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_27_gram35_run0 :=
  box30328_27_gram35_run0_eq

private def box30328_27_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram35_run0 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram35_left : Option (Grid 12) := box30328_27_gram35_leftRows.map Grid.ofRows
private theorem box30328_27_gram35_left_eq : splitChild? row30328Orientation.signs box30328_27_gram35_run0 0 0 5 7 (-188716769876642) false = box30328_27_gram35_left := by decide +kernel

private def box30328_27_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram35_run0 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram35_right : Option (Grid 12) := box30328_27_gram35_rightRows.map Grid.ofRows
private theorem box30328_27_gram35_right_eq : splitChild? row30328Orientation.signs box30328_27_gram35_run0 0 0 5 7 (-188716769876642) true = box30328_27_gram35_right := by decide +kernel

private def box30328_27_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram35_left.bind (run row30328Orientation.signs 8 0x71a572b5a1b5b2a5ba75637232707250))).map Grid.toRows)
private def box30328_27_gram36_run0 : Option (Grid 12) := box30328_27_gram36_run0Rows.map Grid.ofRows
private theorem box30328_27_gram36_run0_eq : (box30328_27_gram35_left.bind (run row30328Orientation.signs 8 0x71a572b5a1b5b2a5ba75637232707250)) = box30328_27_gram36_run0 := by decide +kernel

private theorem box30328_27_gram36_run : box30328_27_gram35_left.bind (run row30328Orientation.signs 8 0x71a572b5a1b5b2a5ba75637232707250) = box30328_27_gram36_run0 :=
  box30328_27_gram36_run0_eq

private def box30328_27_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram36_run0 0 0 0 5 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram36_left : Option (Grid 12) := box30328_27_gram36_leftRows.map Grid.ofRows
private theorem box30328_27_gram36_left_eq : splitChild? row30328Orientation.signs box30328_27_gram36_run0 0 0 0 5 (84708178831131) false = box30328_27_gram36_left := by decide +kernel

private def box30328_27_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram36_run0 0 0 0 5 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram36_right : Option (Grid 12) := box30328_27_gram36_rightRows.map Grid.ofRows
private theorem box30328_27_gram36_right_eq : splitChild? row30328Orientation.signs box30328_27_gram36_run0 0 0 0 5 (84708178831131) true = box30328_27_gram36_right := by decide +kernel

private def box30328_27_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram36_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_27_gram37_run0 : Option (Grid 12) := box30328_27_gram37_run0Rows.map Grid.ofRows
private theorem box30328_27_gram37_run0_eq : (box30328_27_gram36_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_27_gram37_run0 := by decide +kernel

private theorem box30328_27_gram37_run : box30328_27_gram36_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_27_gram37_run0 :=
  box30328_27_gram37_run0_eq

private def box30328_27_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram37_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram37_left : Option (Grid 12) := box30328_27_gram37_leftRows.map Grid.ofRows
private theorem box30328_27_gram37_left_eq : splitChild? row30328Orientation.signs box30328_27_gram37_run0 0 0 0 7 (107299416468302) false = box30328_27_gram37_left := by decide +kernel

private def box30328_27_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram37_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram37_right : Option (Grid 12) := box30328_27_gram37_rightRows.map Grid.ofRows
private theorem box30328_27_gram37_right_eq : splitChild? row30328Orientation.signs box30328_27_gram37_run0 0 0 0 7 (107299416468302) true = box30328_27_gram37_right := by decide +kernel

private def box30328_27_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram37_left.bind (run row30328Orientation.signs 32 0x60b5b0756573b07350737053637253705320321063b853b786b0b3708650b35031505320321053b731b7b073805365b0b3a053207120312053b7b073a372b052b3a03270b210721071a5b073a372a0726072a051b3a03270a1207120721071a5b073a372a072a0513270a12071207210b3a7a372a07232707120))).map Grid.toRows)
private def box30328_27_gram38_run0 : Option (Grid 12) := box30328_27_gram38_run0Rows.map Grid.ofRows
private theorem box30328_27_gram38_run0_eq : (box30328_27_gram37_left.bind (run row30328Orientation.signs 32 0x60b5b0756573b07350737053637253705320321063b853b786b0b3708650b35031505320321053b731b7b073805365b0b3a053207120312053b7b073a372b052b3a03270b210721071a5b073a372a0726072a051b3a03270a1207120721071a5b073a372a072a0513270a12071207210b3a7a372a07232707120)) = box30328_27_gram38_run0 := by decide +kernel

private def box30328_27_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram38_run0.bind (run row30328Orientation.signs 29 0x60b5b0756573b07350737053637253705320321063b853b786b0b3708650b35031505320321053b731b7b073805365b0b3a053207120312053b7))).map Grid.toRows)
private def box30328_27_gram38_run32 : Option (Grid 12) := box30328_27_gram38_run32Rows.map Grid.ofRows
private theorem box30328_27_gram38_run32_eq : (box30328_27_gram38_run0.bind (run row30328Orientation.signs 29 0x60b5b0756573b07350737053637253705320321063b853b786b0b3708650b35031505320321053b731b7b073805365b0b3a053207120312053b7)) = box30328_27_gram38_run32 := by decide +kernel

private theorem box30328_27_gram38_run : box30328_27_gram37_left.bind (run row30328Orientation.signs 61 0x60b5b0756573b07350737053637253705320321063b853b786b0b3708650b35031505320321053b731b7b073805365b0b3a053207120312053b7b073a372b052b3a03270b210721071a5b073a372a0726072a051b3a03270a1207120721071a5b073a372a072a0513270a12071207210b3a7a372a07232707120) = box30328_27_gram38_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x60b5b0756573b07350737053637253705320321063b853b786b0b3708650b35031505320321053b731b7b073805365b0b3a053207120312053b7b073a372b052b3a03270b210721071a5b073a372a0726072a051b3a03270a1207120721071a5b073a372a072a0513270a12071207210b3a7a372a07232707120 box30328_27_gram38_run0_eq (box30328_27_gram38_run32_eq)

def box30328_27_gram38 : Tree 12 := .close 61 0x60b5b0756573b07350737053637253705320321063b853b786b0b3708650b35031505320321053b731b7b073805365b0b3a053207120312053b7b073a372b052b3a03270b210721071a5b073a372a0726072a051b3a03270a1207120721071a5b073a372a072a0513270a12071207210b3a7a372a07232707120
private theorem box30328_27_gram38_checked : box30328_27_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram37_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram38_run (by decide +kernel)

private def box30328_27_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram37_right.bind (run row30328Orientation.signs 32 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b25065205320321053b731b772b5b0738053b052605274b165b0b3a0ba5031207410b21053b771a5b073a051b3a05320a1207120b0738073b3a2a372a072607232707230))).map Grid.toRows)
private def box30328_27_gram39_run0 : Option (Grid 12) := box30328_27_gram39_run0Rows.map Grid.ofRows
private theorem box30328_27_gram39_run0_eq : (box30328_27_gram37_right.bind (run row30328Orientation.signs 32 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b25065205320321053b731b772b5b0738053b052605274b165b0b3a0ba5031207410b21053b771a5b073a051b3a05320a1207120b0738073b3a2a372a072607232707230)) = box30328_27_gram39_run0 := by decide +kernel

private def box30328_27_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram39_run0.bind (run row30328Orientation.signs 32 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b2506520))).map Grid.toRows)
private def box30328_27_gram39_run32 : Option (Grid 12) := box30328_27_gram39_run32Rows.map Grid.ofRows
private theorem box30328_27_gram39_run32_eq : (box30328_27_gram39_run0.bind (run row30328Orientation.signs 32 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b2506520)) = box30328_27_gram39_run32 := by decide +kernel

private def box30328_27_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram39_run32.bind (run row30328Orientation.signs 22 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276))).map Grid.toRows)
private def box30328_27_gram39_run64 : Option (Grid 12) := box30328_27_gram39_run64Rows.map Grid.ofRows
private theorem box30328_27_gram39_run64_eq : (box30328_27_gram39_run32.bind (run row30328Orientation.signs 22 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276)) = box30328_27_gram39_run64 := by decide +kernel

private theorem box30328_27_gram39_run : box30328_27_gram37_right.bind (run row30328Orientation.signs 86 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b25065205320321053b731b772b5b0738053b052605274b165b0b3a0ba5031207410b21053b771a5b073a051b3a05320a1207120b0738073b3a2a372a072607232707230) = box30328_27_gram39_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b25065205320321053b731b772b5b0738053b052605274b165b0b3a0ba5031207410b21053b771a5b073a051b3a05320a1207120b0738073b3a2a372a072607232707230 box30328_27_gram39_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b2506520 box30328_27_gram39_run32_eq (box30328_27_gram39_run64_eq))

def box30328_27_gram39 : Tree 12 := .close 86 0x42a342838263a25343a24382a37263727632a43242714231726071302130762053203120321063b843b88276b3756073865343a2a3726072873276b1427142313150532071203120321063b843b853b782b672b531a5a3726172615286b065b0b37063708650b350b25065205320321053b731b772b5b0738053b052605274b165b0b3a0ba5031207410b21053b771a5b073a051b3a05320a1207120b0738073b3a2a372a072607232707230
private theorem box30328_27_gram39_checked : box30328_27_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram37_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram39_run (by decide +kernel)

def box30328_27_gram37 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (107299416468302) box30328_27_gram38 box30328_27_gram39
private theorem box30328_27_gram37_checked : box30328_27_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram36_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram37_run box30328_27_gram37_left_eq box30328_27_gram37_right_eq box30328_27_gram38_checked box30328_27_gram39_checked

private def box30328_27_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram36_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_27_gram40_run0 : Option (Grid 12) := box30328_27_gram40_run0Rows.map Grid.ofRows
private theorem box30328_27_gram40_run0_eq : (box30328_27_gram36_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_27_gram40_run0 := by decide +kernel

private theorem box30328_27_gram40_run : box30328_27_gram36_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_27_gram40_run0 :=
  box30328_27_gram40_run0_eq

private def box30328_27_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram40_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram40_left : Option (Grid 12) := box30328_27_gram40_leftRows.map Grid.ofRows
private theorem box30328_27_gram40_left_eq : splitChild? row30328Orientation.signs box30328_27_gram40_run0 0 0 0 7 (107299416468302) false = box30328_27_gram40_left := by decide +kernel

private def box30328_27_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram40_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram40_right : Option (Grid 12) := box30328_27_gram40_rightRows.map Grid.ofRows
private theorem box30328_27_gram40_right_eq : splitChild? row30328Orientation.signs box30328_27_gram40_run0 0 0 0 7 (107299416468302) true = box30328_27_gram40_right := by decide +kernel

private def box30328_27_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram40_left.bind (run row30328Orientation.signs 32 0x607382535320321063b882b6865363b843b831b7865365b0b3706370b2505320b0736072b3708650632071203120321053b731b772b5b073605265b0b3a0b250a372321031b7b073b052b3a03120b2107210b0736572a372a0726072b3a0a37032707120721071a5b073a051a120b3a7a372a07232707120))).map Grid.toRows)
private def box30328_27_gram41_run0 : Option (Grid 12) := box30328_27_gram41_run0Rows.map Grid.ofRows
private theorem box30328_27_gram41_run0_eq : (box30328_27_gram40_left.bind (run row30328Orientation.signs 32 0x607382535320321063b882b6865363b843b831b7865365b0b3706370b2505320b0736072b3708650632071203120321053b731b772b5b073605265b0b3a0b250a372321031b7b073b052b3a03120b2107210b0736572a372a0726072b3a0a37032707120721071a5b073a051a120b3a7a372a07232707120)) = box30328_27_gram41_run0 := by decide +kernel

private def box30328_27_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram41_run0.bind (run row30328Orientation.signs 28 0x607382535320321063b882b6865363b843b831b7865365b0b3706370b2505320b0736072b3708650632071203120321053b731b772b5b073))).map Grid.toRows)
private def box30328_27_gram41_run32 : Option (Grid 12) := box30328_27_gram41_run32Rows.map Grid.ofRows
private theorem box30328_27_gram41_run32_eq : (box30328_27_gram41_run0.bind (run row30328Orientation.signs 28 0x607382535320321063b882b6865363b843b831b7865365b0b3706370b2505320b0736072b3708650632071203120321053b731b772b5b073)) = box30328_27_gram41_run32 := by decide +kernel

private theorem box30328_27_gram41_run : box30328_27_gram40_left.bind (run row30328Orientation.signs 60 0x607382535320321063b882b6865363b843b831b7865365b0b3706370b2505320b0736072b3708650632071203120321053b731b772b5b073605265b0b3a0b250a372321031b7b073b052b3a03120b2107210b0736572a372a0726072b3a0a37032707120721071a5b073a051a120b3a7a372a07232707120) = box30328_27_gram41_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x607382535320321063b882b6865363b843b831b7865365b0b3706370b2505320b0736072b3708650632071203120321053b731b772b5b073605265b0b3a0b250a372321031b7b073b052b3a03120b2107210b0736572a372a0726072b3a0a37032707120721071a5b073a051a120b3a7a372a07232707120 box30328_27_gram41_run0_eq (box30328_27_gram41_run32_eq)

private def box30328_27_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram41_run32 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram41_left : Option (Grid 12) := box30328_27_gram41_leftRows.map Grid.ofRows
private theorem box30328_27_gram41_left_eq : splitChild? row30328Orientation.signs box30328_27_gram41_run32 0 0 5 7 (-198838377856108) false = box30328_27_gram41_left := by decide +kernel

private def box30328_27_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram41_run32 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram41_right : Option (Grid 12) := box30328_27_gram41_rightRows.map Grid.ofRows
private theorem box30328_27_gram41_right_eq : splitChild? row30328Orientation.signs box30328_27_gram41_run32 0 0 5 7 (-198838377856108) true = box30328_27_gram41_right := by decide +kernel

private def box30328_27_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram41_left.bind (run row30328Orientation.signs 32 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253805343a2a3726372873265324271713053203120321063b882b6748386536572873274b142314031315053203120321063b853b731b782b672b571a586536370))).map Grid.toRows)
private def box30328_27_gram42_run0 : Option (Grid 12) := box30328_27_gram42_run0Rows.map Grid.ofRows
private theorem box30328_27_gram42_run0_eq : (box30328_27_gram41_left.bind (run row30328Orientation.signs 32 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253805343a2a3726372873265324271713053203120321063b882b6748386536572873274b142314031315053203120321063b853b731b782b672b571a586536370)) = box30328_27_gram42_run0 := by decide +kernel

private def box30328_27_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram42_run0.bind (run row30328Orientation.signs 32 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253))).map Grid.toRows)
private def box30328_27_gram42_run32 : Option (Grid 12) := box30328_27_gram42_run32Rows.map Grid.ofRows
private theorem box30328_27_gram42_run32_eq : (box30328_27_gram42_run0.bind (run row30328Orientation.signs 32 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253)) = box30328_27_gram42_run32 := by decide +kernel

private def box30328_27_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram42_run32.bind (run row30328Orientation.signs 6 0x643242717461436163413210))).map Grid.toRows)
private def box30328_27_gram42_run64 : Option (Grid 12) := box30328_27_gram42_run64Rows.map Grid.ofRows
private theorem box30328_27_gram42_run64_eq : (box30328_27_gram42_run32.bind (run row30328Orientation.signs 6 0x643242717461436163413210)) = box30328_27_gram42_run64 := by decide +kernel

private theorem box30328_27_gram42_run : box30328_27_gram41_left.bind (run row30328Orientation.signs 70 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253805343a2a3726372873265324271713053203120321063b882b6748386536572873274b142314031315053203120321063b853b731b782b672b571a586536370) = box30328_27_gram42_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253805343a2a3726372873265324271713053203120321063b882b6748386536572873274b142314031315053203120321063b853b731b782b672b571a586536370 box30328_27_gram42_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253 box30328_27_gram42_run32_eq (box30328_27_gram42_run64_eq))

def box30328_27_gram42 : Tree 12 := .close 70 0x64324271746143616341321064a963b84283865374a243a274824382a37263726172a632763285326532a432427142317480713053203120321063b843b88276b375b483748380738653a253805343a2a3726372873265324271713053203120321063b882b6748386536572873274b142314031315053203120321063b853b731b782b672b571a586536370
private theorem box30328_27_gram42_checked : box30328_27_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram42_run (by decide +kernel)

private def box30328_27_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram41_right.bind (run row30328Orientation.signs 5 0x50a7a0b570b5ba75b075))).map Grid.toRows)
private def box30328_27_gram43_run0 : Option (Grid 12) := box30328_27_gram43_run0Rows.map Grid.ofRows
private theorem box30328_27_gram43_run0_eq : (box30328_27_gram41_right.bind (run row30328Orientation.signs 5 0x50a7a0b570b5ba75b075)) = box30328_27_gram43_run0 := by decide +kernel

private theorem box30328_27_gram43_run : box30328_27_gram41_right.bind (run row30328Orientation.signs 5 0x50a7a0b570b5ba75b075) = box30328_27_gram43_run0 :=
  box30328_27_gram43_run0_eq

def box30328_27_gram43 : Tree 12 := .close 5 0x50a7a0b570b5ba75b075
private theorem box30328_27_gram43_checked : box30328_27_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram43_run (by decide +kernel)

def box30328_27_gram41 : Tree 12 := .split 60 0x607382535320321063b882b6865363b843b831b7865365b0b3706370b2505320b0736072b3708650632071203120321053b731b772b5b073605265b0b3a0b250a372321031b7b073b052b3a03120b2107210b0736572a372a0726072b3a0a37032707120721071a5b073a051a120b3a7a372a07232707120 5 7 (-198838377856108) box30328_27_gram42 box30328_27_gram43
private theorem box30328_27_gram41_checked : box30328_27_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram41_run box30328_27_gram41_left_eq box30328_27_gram41_right_eq box30328_27_gram42_checked box30328_27_gram43_checked

private def box30328_27_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram40_right.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b250632053207120321053b731b772b5b073b052605274b165b0b3a0b250b21071a5b073a372b052a051b3a0b2a032a0a12071203120b0738073b3a2a372a072607232707230))).map Grid.toRows)
private def box30328_27_gram44_run0 : Option (Grid 12) := box30328_27_gram44_run0Rows.map Grid.ofRows
private theorem box30328_27_gram44_run0_eq : (box30328_27_gram40_right.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b250632053207120321053b731b772b5b073b052605274b165b0b3a0b250b21071a5b073a372b052a051b3a0b2a032a0a12071203120b0738073b3a2a372a072607232707230)) = box30328_27_gram44_run0 := by decide +kernel

private def box30328_27_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram44_run0.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b25063205320))).map Grid.toRows)
private def box30328_27_gram44_run32 : Option (Grid 12) := box30328_27_gram44_run32Rows.map Grid.ofRows
private theorem box30328_27_gram44_run32_eq : (box30328_27_gram44_run0.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b25063205320)) = box30328_27_gram44_run32 := by decide +kernel

private def box30328_27_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram44_run32.bind (run row30328Orientation.signs 21 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a3726372873276326532))).map Grid.toRows)
private def box30328_27_gram44_run64 : Option (Grid 12) := box30328_27_gram44_run64Rows.map Grid.ofRows
private theorem box30328_27_gram44_run64_eq : (box30328_27_gram44_run32.bind (run row30328Orientation.signs 21 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a3726372873276326532)) = box30328_27_gram44_run64 := by decide +kernel

private theorem box30328_27_gram44_run : box30328_27_gram40_right.bind (run row30328Orientation.signs 85 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b250632053207120321053b731b772b5b073b052605274b165b0b3a0b250b21071a5b073a372b052a051b3a0b2a032a0a12071203120b0738073b3a2a372a072607232707230) = box30328_27_gram44_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b250632053207120321053b731b772b5b073b052605274b165b0b3a0b250b21071a5b073a372b052a051b3a0b2a032a0a12071203120b0738073b3a2a372a072607232707230 box30328_27_gram44_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b25063205320 box30328_27_gram44_run32_eq (box30328_27_gram44_run64_eq))

def box30328_27_gram44 : Tree 12 := .close 85 0x42a34283a25343a253824382a372423143b8b386827672638653a253825343a2a372637287327632653242714231713053203120b410321063b8403186b03150532031207410321043b853b782b672b531a5865380536572a372607265b0b37063703270b250632053207120321053b731b772b5b073b052605274b165b0b3a0b250b21071a5b073a372b052a051b3a0b2a032a0a12071203120b0738073b3a2a372a072607232707230
private theorem box30328_27_gram44_checked : box30328_27_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram40_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram44_run (by decide +kernel)

def box30328_27_gram40 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (107299416468302) box30328_27_gram41 box30328_27_gram44
private theorem box30328_27_gram40_checked : box30328_27_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram36_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram40_run box30328_27_gram40_left_eq box30328_27_gram40_right_eq box30328_27_gram41_checked box30328_27_gram44_checked

def box30328_27_gram36 : Tree 12 := .split 8 0x71a572b5a1b5b2a5ba75637232707250 0 5 (84708178831131) box30328_27_gram37 box30328_27_gram40
private theorem box30328_27_gram36_checked : box30328_27_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram35_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram36_run box30328_27_gram36_left_eq box30328_27_gram36_right_eq box30328_27_gram37_checked box30328_27_gram40_checked

private def box30328_27_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram35_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram45_run0 : Option (Grid 12) := box30328_27_gram45_run0Rows.map Grid.ofRows
private theorem box30328_27_gram45_run0_eq : (box30328_27_gram35_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_27_gram45_run0 := by decide +kernel

private theorem box30328_27_gram45_run : box30328_27_gram35_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_27_gram45_run0 :=
  box30328_27_gram45_run0_eq

private def box30328_27_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram45_run0 0 0 0 5 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram45_left : Option (Grid 12) := box30328_27_gram45_leftRows.map Grid.ofRows
private theorem box30328_27_gram45_left_eq : splitChild? row30328Orientation.signs box30328_27_gram45_run0 0 0 0 5 (84708178831131) false = box30328_27_gram45_left := by decide +kernel

private def box30328_27_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram45_run0 0 0 0 5 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram45_right : Option (Grid 12) := box30328_27_gram45_rightRows.map Grid.ofRows
private theorem box30328_27_gram45_right_eq : splitChild? row30328Orientation.signs box30328_27_gram45_run0 0 0 0 5 (84708178831131) true = box30328_27_gram45_right := by decide +kernel

private def box30328_27_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram45_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_27_gram46_run0 : Option (Grid 12) := box30328_27_gram46_run0Rows.map Grid.ofRows
private theorem box30328_27_gram46_run0_eq : (box30328_27_gram45_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_27_gram46_run0 := by decide +kernel

private theorem box30328_27_gram46_run : box30328_27_gram45_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_27_gram46_run0 :=
  box30328_27_gram46_run0_eq

private def box30328_27_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram46_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram46_left : Option (Grid 12) := box30328_27_gram46_leftRows.map Grid.ofRows
private theorem box30328_27_gram46_left_eq : splitChild? row30328Orientation.signs box30328_27_gram46_run0 0 0 0 7 (107299416468302) false = box30328_27_gram46_left := by decide +kernel

private def box30328_27_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram46_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram46_right : Option (Grid 12) := box30328_27_gram46_rightRows.map Grid.ofRows
private theorem box30328_27_gram46_right_eq : splitChild? row30328Orientation.signs box30328_27_gram46_run0 0 0 0 7 (107299416468302) true = box30328_27_gram46_right := by decide +kernel

private def box30328_27_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram46_left.bind (run row30328Orientation.signs 4 0x2170725071207210))).map Grid.toRows)
private def box30328_27_gram47_run0 : Option (Grid 12) := box30328_27_gram47_run0Rows.map Grid.ofRows
private theorem box30328_27_gram47_run0_eq : (box30328_27_gram46_left.bind (run row30328Orientation.signs 4 0x2170725071207210)) = box30328_27_gram47_run0 := by decide +kernel

private theorem box30328_27_gram47_run : box30328_27_gram46_left.bind (run row30328Orientation.signs 4 0x2170725071207210) = box30328_27_gram47_run0 :=
  box30328_27_gram47_run0_eq

def box30328_27_gram47 : Tree 12 := .close 4 0x2170725071207210
private theorem box30328_27_gram47_checked : box30328_27_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram47_run (by decide +kernel)

private def box30328_27_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram46_right.bind (run row30328Orientation.signs 10 0x70b5b0a5a075b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_27_gram48_run0 : Option (Grid 12) := box30328_27_gram48_run0Rows.map Grid.ofRows
private theorem box30328_27_gram48_run0_eq : (box30328_27_gram46_right.bind (run row30328Orientation.signs 10 0x70b5b0a5a075b073b3a2a372a072327072507230)) = box30328_27_gram48_run0 := by decide +kernel

private theorem box30328_27_gram48_run : box30328_27_gram46_right.bind (run row30328Orientation.signs 10 0x70b5b0a5a075b073b3a2a372a072327072507230) = box30328_27_gram48_run0 :=
  box30328_27_gram48_run0_eq

def box30328_27_gram48 : Tree 12 := .close 10 0x70b5b0a5a075b073b3a2a372a072327072507230
private theorem box30328_27_gram48_checked : box30328_27_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram48_run (by decide +kernel)

def box30328_27_gram46 : Tree 12 := .split 2 0xb0522150 0 7 (107299416468302) box30328_27_gram47 box30328_27_gram48
private theorem box30328_27_gram46_checked : box30328_27_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram46_run box30328_27_gram46_left_eq box30328_27_gram46_right_eq box30328_27_gram47_checked box30328_27_gram48_checked

private def box30328_27_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram45_right.bind (run row30328Orientation.signs 3 0x7120a0512150))).map Grid.toRows)
private def box30328_27_gram49_run0 : Option (Grid 12) := box30328_27_gram49_run0Rows.map Grid.ofRows
private theorem box30328_27_gram49_run0_eq : (box30328_27_gram45_right.bind (run row30328Orientation.signs 3 0x7120a0512150)) = box30328_27_gram49_run0 := by decide +kernel

private theorem box30328_27_gram49_run : box30328_27_gram45_right.bind (run row30328Orientation.signs 3 0x7120a0512150) = box30328_27_gram49_run0 :=
  box30328_27_gram49_run0_eq

private def box30328_27_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram49_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram49_left : Option (Grid 12) := box30328_27_gram49_leftRows.map Grid.ofRows
private theorem box30328_27_gram49_left_eq : splitChild? row30328Orientation.signs box30328_27_gram49_run0 0 0 0 7 (107299416468302) false = box30328_27_gram49_left := by decide +kernel

private def box30328_27_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram49_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram49_right : Option (Grid 12) := box30328_27_gram49_rightRows.map Grid.ofRows
private theorem box30328_27_gram49_right_eq : splitChild? row30328Orientation.signs box30328_27_gram49_run0 0 0 0 7 (107299416468302) true = box30328_27_gram49_right := by decide +kernel

private def box30328_27_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram49_left.bind (run row30328Orientation.signs 10 0x7251725071507120721071a5a175a17271207210))).map Grid.toRows)
private def box30328_27_gram50_run0 : Option (Grid 12) := box30328_27_gram50_run0Rows.map Grid.ofRows
private theorem box30328_27_gram50_run0_eq : (box30328_27_gram49_left.bind (run row30328Orientation.signs 10 0x7251725071507120721071a5a175a17271207210)) = box30328_27_gram50_run0 := by decide +kernel

private theorem box30328_27_gram50_run : box30328_27_gram49_left.bind (run row30328Orientation.signs 10 0x7251725071507120721071a5a175a17271207210) = box30328_27_gram50_run0 :=
  box30328_27_gram50_run0_eq

def box30328_27_gram50 : Tree 12 := .close 10 0x7251725071507120721071a5a175a17271207210
private theorem box30328_27_gram50_checked : box30328_27_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram50_run (by decide +kernel)

private def box30328_27_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram49_right.bind (run row30328Orientation.signs 26 0x705353705320321053b731b7b3a0b073a372a072b052b271a051327071203120721071a5a1207120b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_27_gram51_run0 : Option (Grid 12) := box30328_27_gram51_run0Rows.map Grid.ofRows
private theorem box30328_27_gram51_run0_eq : (box30328_27_gram49_right.bind (run row30328Orientation.signs 26 0x705353705320321053b731b7b3a0b073a372a072b052b271a051327071203120721071a5a1207120b3a2a372a072327072507230)) = box30328_27_gram51_run0 := by decide +kernel

private theorem box30328_27_gram51_run : box30328_27_gram49_right.bind (run row30328Orientation.signs 26 0x705353705320321053b731b7b3a0b073a372a072b052b271a051327071203120721071a5a1207120b3a2a372a072327072507230) = box30328_27_gram51_run0 :=
  box30328_27_gram51_run0_eq

def box30328_27_gram51 : Tree 12 := .close 26 0x705353705320321053b731b7b3a0b073a372a072b052b271a051327071203120721071a5a1207120b3a2a372a072327072507230
private theorem box30328_27_gram51_checked : box30328_27_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram51_run (by decide +kernel)

def box30328_27_gram49 : Tree 12 := .split 3 0x7120a0512150 0 7 (107299416468302) box30328_27_gram50 box30328_27_gram51
private theorem box30328_27_gram49_checked : box30328_27_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram49_run box30328_27_gram49_left_eq box30328_27_gram49_right_eq box30328_27_gram50_checked box30328_27_gram51_checked

def box30328_27_gram45 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (84708178831131) box30328_27_gram46 box30328_27_gram49
private theorem box30328_27_gram45_checked : box30328_27_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram35_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram45_run box30328_27_gram45_left_eq box30328_27_gram45_right_eq box30328_27_gram46_checked box30328_27_gram49_checked

def box30328_27_gram35 : Tree 12 := .split 2 0x80737230 5 7 (-188716769876642) box30328_27_gram36 box30328_27_gram45
private theorem box30328_27_gram35_checked : box30328_27_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram23_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram35_run box30328_27_gram35_left_eq box30328_27_gram35_right_eq box30328_27_gram36_checked box30328_27_gram45_checked

def box30328_27_gram23 : Tree 12 := .split 1 0x2150 0 7 (96003797649717) box30328_27_gram24 box30328_27_gram35
theorem box30328_27_gram23_checked : box30328_27_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram22_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram23_run box30328_27_gram23_left_eq box30328_27_gram23_right_eq box30328_27_gram24_checked box30328_27_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
