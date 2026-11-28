module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram14_left.bind (run row30328Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box30328_26_gram15_run0 : Option (Grid 12) := box30328_26_gram15_run0Rows.map Grid.ofRows
private theorem box30328_26_gram15_run0_eq : (box30328_26_gram14_left.bind (run row30328Orientation.signs 2 0x42512150)) = box30328_26_gram15_run0 := by decide +kernel

private theorem box30328_26_gram15_run : box30328_26_gram14_left.bind (run row30328Orientation.signs 2 0x42512150) = box30328_26_gram15_run0 :=
  box30328_26_gram15_run0_eq

private def box30328_26_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram15_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram15_left : Option (Grid 12) := box30328_26_gram15_leftRows.map Grid.ofRows
private theorem box30328_26_gram15_left_eq : splitChild? row30328Orientation.signs box30328_26_gram15_run0 0 0 0 7 (95592158019744) false = box30328_26_gram15_left := by decide +kernel

private def box30328_26_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram15_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram15_right : Option (Grid 12) := box30328_26_gram15_rightRows.map Grid.ofRows
private theorem box30328_26_gram15_right_eq : splitChild? row30328Orientation.signs box30328_26_gram15_run0 0 0 0 7 (95592158019744) true = box30328_26_gram15_right := by decide +kernel

private theorem box30328_26_gram16_run : box30328_26_gram15_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram15_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram15_left

private def box30328_26_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram15_left 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram16_left : Option (Grid 12) := box30328_26_gram16_leftRows.map Grid.ofRows
private theorem box30328_26_gram16_left_eq : splitChild? row30328Orientation.signs box30328_26_gram15_left 0 0 5 7 (-188398786697939) false = box30328_26_gram16_left := by decide +kernel

private def box30328_26_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram15_left 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram16_right : Option (Grid 12) := box30328_26_gram16_rightRows.map Grid.ofRows
private theorem box30328_26_gram16_right_eq : splitChild? row30328Orientation.signs box30328_26_gram15_left 0 0 5 7 (-188398786697939) true = box30328_26_gram16_right := by decide +kernel

private def box30328_26_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram16_left.bind (run row30328Orientation.signs 8 0xa072721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram17_run0 : Option (Grid 12) := box30328_26_gram17_run0Rows.map Grid.ofRows
private theorem box30328_26_gram17_run0_eq : (box30328_26_gram16_left.bind (run row30328Orientation.signs 8 0xa072721071a5712072b5a1b5b2a5ba75)) = box30328_26_gram17_run0 := by decide +kernel

private theorem box30328_26_gram17_run : box30328_26_gram16_left.bind (run row30328Orientation.signs 8 0xa072721071a5712072b5a1b5b2a5ba75) = box30328_26_gram17_run0 :=
  box30328_26_gram17_run0_eq

private def box30328_26_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram17_run0 0 0 0 5 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram17_left : Option (Grid 12) := box30328_26_gram17_leftRows.map Grid.ofRows
private theorem box30328_26_gram17_left_eq : splitChild? row30328Orientation.signs box30328_26_gram17_run0 0 0 0 5 (84273847033508) false = box30328_26_gram17_left := by decide +kernel

private def box30328_26_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram17_run0 0 0 0 5 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram17_right : Option (Grid 12) := box30328_26_gram17_rightRows.map Grid.ofRows
private theorem box30328_26_gram17_right_eq : splitChild? row30328Orientation.signs box30328_26_gram17_run0 0 0 0 5 (84273847033508) true = box30328_26_gram17_right := by decide +kernel

private def box30328_26_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram17_left.bind (run row30328Orientation.signs 3 0x7120a0512150))).map Grid.toRows)
private def box30328_26_gram18_run0 : Option (Grid 12) := box30328_26_gram18_run0Rows.map Grid.ofRows
private theorem box30328_26_gram18_run0_eq : (box30328_26_gram17_left.bind (run row30328Orientation.signs 3 0x7120a0512150)) = box30328_26_gram18_run0 := by decide +kernel

private theorem box30328_26_gram18_run : box30328_26_gram17_left.bind (run row30328Orientation.signs 3 0x7120a0512150) = box30328_26_gram18_run0 :=
  box30328_26_gram18_run0_eq

private def box30328_26_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram18_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram18_left : Option (Grid 12) := box30328_26_gram18_leftRows.map Grid.ofRows
private theorem box30328_26_gram18_left_eq : splitChild? row30328Orientation.signs box30328_26_gram18_run0 0 0 0 7 (84273847033508) false = box30328_26_gram18_left := by decide +kernel

private def box30328_26_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram18_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram18_right : Option (Grid 12) := box30328_26_gram18_rightRows.map Grid.ofRows
private theorem box30328_26_gram18_right_eq : splitChild? row30328Orientation.signs box30328_26_gram18_run0 0 0 0 7 (84273847033508) true = box30328_26_gram18_right := by decide +kernel

private def box30328_26_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram18_left.bind (run row30328Orientation.signs 3 0x715071207210))).map Grid.toRows)
private def box30328_26_gram19_run0 : Option (Grid 12) := box30328_26_gram19_run0Rows.map Grid.ofRows
private theorem box30328_26_gram19_run0_eq : (box30328_26_gram18_left.bind (run row30328Orientation.signs 3 0x715071207210)) = box30328_26_gram19_run0 := by decide +kernel

private theorem box30328_26_gram19_run : box30328_26_gram18_left.bind (run row30328Orientation.signs 3 0x715071207210) = box30328_26_gram19_run0 :=
  box30328_26_gram19_run0_eq

def box30328_26_gram19 : Tree 12 := .close 3 0x715071207210
private theorem box30328_26_gram19_checked : box30328_26_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram19_run (by decide +kernel)

private def box30328_26_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram18_right.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a07272307210))).map Grid.toRows)
private def box30328_26_gram20_run0 : Option (Grid 12) := box30328_26_gram20_run0Rows.map Grid.ofRows
private theorem box30328_26_gram20_run0_eq : (box30328_26_gram18_right.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a07272307210)) = box30328_26_gram20_run0 := by decide +kernel

private theorem box30328_26_gram20_run : box30328_26_gram18_right.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a07272307210) = box30328_26_gram20_run0 :=
  box30328_26_gram20_run0_eq

def box30328_26_gram20 : Tree 12 := .close 7 0x70a5a075a051a120a07272307210
private theorem box30328_26_gram20_checked : box30328_26_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram18_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram20_run (by decide +kernel)

def box30328_26_gram18 : Tree 12 := .split 3 0x7120a0512150 0 7 (84273847033508) box30328_26_gram19 box30328_26_gram20
private theorem box30328_26_gram18_checked : box30328_26_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram18_run box30328_26_gram18_left_eq box30328_26_gram18_right_eq box30328_26_gram19_checked box30328_26_gram20_checked

private def box30328_26_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram17_right.bind (run row30328Orientation.signs 32 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072b2717120721072b571a5b271a051a1207120721071a5a072a051a370a1207120721071a5a072a051a1207120721071a5a072a051a120712072104251a0512150))).map Grid.toRows)
private def box30328_26_gram21_run0 : Option (Grid 12) := box30328_26_gram21_run0Rows.map Grid.ofRows
private theorem box30328_26_gram21_run0_eq : (box30328_26_gram17_right.bind (run row30328Orientation.signs 32 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072b2717120721072b571a5b271a051a1207120721071a5a072a051a370a1207120721071a5a072a051a1207120721071a5a072a051a120712072104251a0512150)) = box30328_26_gram21_run0 := by decide +kernel

private def box30328_26_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram21_run0.bind (run row30328Orientation.signs 32 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072))).map Grid.toRows)
private def box30328_26_gram21_run32 : Option (Grid 12) := box30328_26_gram21_run32Rows.map Grid.ofRows
private theorem box30328_26_gram21_run32_eq : (box30328_26_gram21_run0.bind (run row30328Orientation.signs 32 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072)) = box30328_26_gram21_run32 := by decide +kernel

private def box30328_26_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram21_run32.bind (run row30328Orientation.signs 15 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120))).map Grid.toRows)
private def box30328_26_gram21_run64 : Option (Grid 12) := box30328_26_gram21_run64Rows.map Grid.ofRows
private theorem box30328_26_gram21_run64_eq : (box30328_26_gram21_run32.bind (run row30328Orientation.signs 15 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120)) = box30328_26_gram21_run64 := by decide +kernel

private theorem box30328_26_gram21_run : box30328_26_gram17_right.bind (run row30328Orientation.signs 79 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072b2717120721072b571a5b271a051a1207120721071a5a072a051a370a1207120721071a5a072a051a1207120721071a5a072a051a120712072104251a0512150) = box30328_26_gram21_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072b2717120721072b571a5b271a051a1207120721071a5a072a051a370a1207120721071a5a072a051a1207120721071a5a072a051a120712072104251a0512150 box30328_26_gram21_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072 box30328_26_gram21_run32_eq (box30328_26_gram21_run64_eq))

private def box30328_26_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram21_run64 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram21_left : Option (Grid 12) := box30328_26_gram21_leftRows.map Grid.ofRows
private theorem box30328_26_gram21_left_eq : splitChild? row30328Orientation.signs box30328_26_gram21_run64 0 0 0 7 (84273847033508) false = box30328_26_gram21_left := by decide +kernel

private def box30328_26_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram21_run64 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram21_right : Option (Grid 12) := box30328_26_gram21_rightRows.map Grid.ofRows
private theorem box30328_26_gram21_right_eq : splitChild? row30328Orientation.signs box30328_26_gram21_run64 0 0 0 7 (84273847033508) true = box30328_26_gram21_right := by decide +kernel

private def box30328_26_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram21_left.bind (run row30328Orientation.signs 2 0x71507120))).map Grid.toRows)
private def box30328_26_gram22_run0 : Option (Grid 12) := box30328_26_gram22_run0Rows.map Grid.ofRows
private theorem box30328_26_gram22_run0_eq : (box30328_26_gram21_left.bind (run row30328Orientation.signs 2 0x71507120)) = box30328_26_gram22_run0 := by decide +kernel

private theorem box30328_26_gram22_run : box30328_26_gram21_left.bind (run row30328Orientation.signs 2 0x71507120) = box30328_26_gram22_run0 :=
  box30328_26_gram22_run0_eq

def box30328_26_gram22 : Tree 12 := .close 2 0x71507120
private theorem box30328_26_gram22_checked : box30328_26_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram22_run (by decide +kernel)

private def box30328_26_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram21_right.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372653265b0b3706370b2507130632053203120b310321053b7b073605265b0b3a031703120321031b7b0736072b3a0712031207210a372a072b071327071207210))).map Grid.toRows)
private def box30328_26_gram23_run0 : Option (Grid 12) := box30328_26_gram23_run0Rows.map Grid.ofRows
private theorem box30328_26_gram23_run0_eq : (box30328_26_gram21_right.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372653265b0b3706370b2507130632053203120b310321053b7b073605265b0b3a031703120321031b7b0736072b3a0712031207210a372a072b071327071207210)) = box30328_26_gram23_run0 := by decide +kernel

private def box30328_26_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram23_run0.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372))).map Grid.toRows)
private def box30328_26_gram23_run32 : Option (Grid 12) := box30328_26_gram23_run32Rows.map Grid.ofRows
private theorem box30328_26_gram23_run32_eq : (box30328_26_gram23_run0.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372)) = box30328_26_gram23_run32 := by decide +kernel

private def box30328_26_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram23_run32.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a372))).map Grid.toRows)
private def box30328_26_gram23_run64 : Option (Grid 12) := box30328_26_gram23_run64Rows.map Grid.ofRows
private theorem box30328_26_gram23_run64_eq : (box30328_26_gram23_run32.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a372)) = box30328_26_gram23_run64 := by decide +kernel

private def box30328_26_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram23_run64.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a43242714231))).map Grid.toRows)
private def box30328_26_gram23_run96 : Option (Grid 12) := box30328_26_gram23_run96Rows.map Grid.ofRows
private theorem box30328_26_gram23_run96_eq : (box30328_26_gram23_run64.bind (run row30328Orientation.signs 32 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a43242714231)) = box30328_26_gram23_run96 := by decide +kernel

private def box30328_26_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram23_run96.bind (run row30328Orientation.signs 7 0x764164a9617474a2a632a4327432))).map Grid.toRows)
private def box30328_26_gram23_run128 : Option (Grid 12) := box30328_26_gram23_run128Rows.map Grid.ofRows
private theorem box30328_26_gram23_run128_eq : (box30328_26_gram23_run96.bind (run row30328Orientation.signs 7 0x764164a9617474a2a632a4327432)) = box30328_26_gram23_run128 := by decide +kernel

private theorem box30328_26_gram23_run : box30328_26_gram21_right.bind (run row30328Orientation.signs 135 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372653265b0b3706370b2507130632053203120b310321053b7b073605265b0b3a031703120321031b7b0736072b3a0712031207210a372a072b071327071207210) = box30328_26_gram23_run128 :=
  run_from_eq row30328Orientation.signs 32 103 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372653265b0b3706370b2507130632053203120b310321053b7b073605265b0b3a031703120321031b7b0736072b3a0712031207210a372a072b071327071207210 box30328_26_gram23_run0_eq (run_from_eq row30328Orientation.signs 32 71 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372 box30328_26_gram23_run32_eq (run_from_eq row30328Orientation.signs 32 39 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a372 box30328_26_gram23_run64_eq (run_from_eq row30328Orientation.signs 32 7 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a43242714231 box30328_26_gram23_run96_eq (box30328_26_gram23_run128_eq))))

def box30328_26_gram23 : Tree 12 := .close 135 0x764164a9617474a2a632a43274324271748064a963b842768073865374a243a243828732a6326532a432427142314031748064a963b882b68073865343a24382a3728732a6326532a432427142314031748063b882b680738653a253805343a24382a3726372617287326532427142314031748071305320321063b843b882b6748380738653a253805343a2a3726372805287326532427142313120b41074107210321063b882b68653a2538253a3726372653240317130532031207210321063b843b853b782b6b07386536372653265b0b3706370b2507130632053203120b310321053b7b073605265b0b3a031703120321031b7b0736072b3a0712031207210a372a072b071327071207210
private theorem box30328_26_gram23_checked : box30328_26_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram23_run (by decide +kernel)

def box30328_26_gram21 : Tree 12 := .split 79 0x72b5b05274b1b2717120721072b571a5b073a120a072b271a051b3a0a120721072b571a5b073a372a072b052b271a0513270a12071207210b3a772b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b5a072b2717120721072b571a5b271a051a1207120721071a5a072a051a370a1207120721071a5a072a051a1207120721071a5a072a051a120712072104251a0512150 0 7 (84273847033508) box30328_26_gram22 box30328_26_gram23
private theorem box30328_26_gram21_checked : box30328_26_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram21_run box30328_26_gram21_left_eq box30328_26_gram21_right_eq box30328_26_gram22_checked box30328_26_gram23_checked

def box30328_26_gram17 : Tree 12 := .split 8 0xa072721071a5712072b5a1b5b2a5ba75 0 5 (84273847033508) box30328_26_gram18 box30328_26_gram21
private theorem box30328_26_gram17_checked : box30328_26_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram17_run box30328_26_gram17_left_eq box30328_26_gram17_right_eq box30328_26_gram18_checked box30328_26_gram21_checked

private def box30328_26_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram16_right.bind (run row30328Orientation.signs 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram24_run0 : Option (Grid 12) := box30328_26_gram24_run0Rows.map Grid.ofRows
private theorem box30328_26_gram24_run0_eq : (box30328_26_gram16_right.bind (run row30328Orientation.signs 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_26_gram24_run0 := by decide +kernel

private theorem box30328_26_gram24_run : box30328_26_gram16_right.bind (run row30328Orientation.signs 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_26_gram24_run0 :=
  box30328_26_gram24_run0_eq

def box30328_26_gram24 : Tree 12 := .close 11 0xa075a072a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_26_gram24_checked : box30328_26_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram16_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram24_run (by decide +kernel)

def box30328_26_gram16 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram17 box30328_26_gram24
private theorem box30328_26_gram16_checked : box30328_26_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram16_run box30328_26_gram16_left_eq box30328_26_gram16_right_eq box30328_26_gram17_checked box30328_26_gram24_checked

private def box30328_26_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram15_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_26_gram25_run0 : Option (Grid 12) := box30328_26_gram25_run0Rows.map Grid.ofRows
private theorem box30328_26_gram25_run0_eq : (box30328_26_gram15_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_26_gram25_run0 := by decide +kernel

private theorem box30328_26_gram25_run : box30328_26_gram15_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_26_gram25_run0 :=
  box30328_26_gram25_run0_eq

private def box30328_26_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram25_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram25_left : Option (Grid 12) := box30328_26_gram25_leftRows.map Grid.ofRows
private theorem box30328_26_gram25_left_eq : splitChild? row30328Orientation.signs box30328_26_gram25_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram25_left := by decide +kernel

private def box30328_26_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram25_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram25_right : Option (Grid 12) := box30328_26_gram25_rightRows.map Grid.ofRows
private theorem box30328_26_gram25_right_eq : splitChild? row30328Orientation.signs box30328_26_gram25_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram25_right := by decide +kernel

private def box30328_26_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram25_left.bind (run row30328Orientation.signs 9 0x6372b052a0513270a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram26_run0 : Option (Grid 12) := box30328_26_gram26_run0Rows.map Grid.ofRows
private theorem box30328_26_gram26_run0_eq : (box30328_26_gram25_left.bind (run row30328Orientation.signs 9 0x6372b052a0513270a8b572b5a1b5b2a5ba75)) = box30328_26_gram26_run0 := by decide +kernel

private theorem box30328_26_gram26_run : box30328_26_gram25_left.bind (run row30328Orientation.signs 9 0x6372b052a0513270a8b572b5a1b5b2a5ba75) = box30328_26_gram26_run0 :=
  box30328_26_gram26_run0_eq

private def box30328_26_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram26_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram26_left : Option (Grid 12) := box30328_26_gram26_leftRows.map Grid.ofRows
private theorem box30328_26_gram26_left_eq : splitChild? row30328Orientation.signs box30328_26_gram26_run0 0 0 0 7 (106910469005980) false = box30328_26_gram26_left := by decide +kernel

private def box30328_26_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram26_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram26_right : Option (Grid 12) := box30328_26_gram26_rightRows.map Grid.ofRows
private theorem box30328_26_gram26_right_eq : splitChild? row30328Orientation.signs box30328_26_gram26_run0 0 0 0 7 (106910469005980) true = box30328_26_gram26_right := by decide +kernel

private def box30328_26_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram26_left.bind (run row30328Orientation.signs 30 0xb210b073b3a0a120b073a372a072b3a0327071207210a37271a5a051a1207120a072a0513270a120721071a5b073a051a120b3a7a372a07232707120))).map Grid.toRows)
private def box30328_26_gram27_run0 : Option (Grid 12) := box30328_26_gram27_run0Rows.map Grid.ofRows
private theorem box30328_26_gram27_run0_eq : (box30328_26_gram26_left.bind (run row30328Orientation.signs 30 0xb210b073b3a0a120b073a372a072b3a0327071207210a37271a5a051a1207120a072a0513270a120721071a5b073a051a120b3a7a372a07232707120)) = box30328_26_gram27_run0 := by decide +kernel

private theorem box30328_26_gram27_run : box30328_26_gram26_left.bind (run row30328Orientation.signs 30 0xb210b073b3a0a120b073a372a072b3a0327071207210a37271a5a051a1207120a072a0513270a120721071a5b073a051a120b3a7a372a07232707120) = box30328_26_gram27_run0 :=
  box30328_26_gram27_run0_eq

private def box30328_26_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram27_run0 0 0 0 5 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram27_left : Option (Grid 12) := box30328_26_gram27_leftRows.map Grid.ofRows
private theorem box30328_26_gram27_left_eq : splitChild? row30328Orientation.signs box30328_26_gram27_run0 0 0 0 5 (84273847033508) false = box30328_26_gram27_left := by decide +kernel

private def box30328_26_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram27_run0 0 0 0 5 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram27_right : Option (Grid 12) := box30328_26_gram27_rightRows.map Grid.ofRows
private theorem box30328_26_gram27_right_eq : splitChild? row30328Orientation.signs box30328_26_gram27_run0 0 0 0 5 (84273847033508) true = box30328_26_gram27_right := by decide +kernel

private def box30328_26_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram27_left.bind (run row30328Orientation.signs 21 0x705353705320321053b7b35031505320321053b731b7b073b3a0a3723270712031207210b052a0512150))).map Grid.toRows)
private def box30328_26_gram28_run0 : Option (Grid 12) := box30328_26_gram28_run0Rows.map Grid.ofRows
private theorem box30328_26_gram28_run0_eq : (box30328_26_gram27_left.bind (run row30328Orientation.signs 21 0x705353705320321053b7b35031505320321053b731b7b073b3a0a3723270712031207210b052a0512150)) = box30328_26_gram28_run0 := by decide +kernel

private theorem box30328_26_gram28_run : box30328_26_gram27_left.bind (run row30328Orientation.signs 21 0x705353705320321053b7b35031505320321053b731b7b073b3a0a3723270712031207210b052a0512150) = box30328_26_gram28_run0 :=
  box30328_26_gram28_run0_eq

def box30328_26_gram28 : Tree 12 := .close 21 0x705353705320321053b7b35031505320321053b731b7b073b3a0a3723270712031207210b052a0512150
private theorem box30328_26_gram28_checked : box30328_26_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram27_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram28_run (by decide +kernel)

private def box30328_26_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram27_right.bind (run row30328Orientation.signs 25 0x65b0b2505320321043b853b731b7b3706320b073605265b0b3a0b073a372a0726072b3a032703120b2107210b052a0512150))).map Grid.toRows)
private def box30328_26_gram29_run0 : Option (Grid 12) := box30328_26_gram29_run0Rows.map Grid.ofRows
private theorem box30328_26_gram29_run0_eq : (box30328_26_gram27_right.bind (run row30328Orientation.signs 25 0x65b0b2505320321043b853b731b7b3706320b073605265b0b3a0b073a372a0726072b3a032703120b2107210b052a0512150)) = box30328_26_gram29_run0 := by decide +kernel

private theorem box30328_26_gram29_run : box30328_26_gram27_right.bind (run row30328Orientation.signs 25 0x65b0b2505320321043b853b731b7b3706320b073605265b0b3a0b073a372a0726072b3a032703120b2107210b052a0512150) = box30328_26_gram29_run0 :=
  box30328_26_gram29_run0_eq

private def box30328_26_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram29_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram29_left : Option (Grid 12) := box30328_26_gram29_leftRows.map Grid.ofRows
private theorem box30328_26_gram29_left_eq : splitChild? row30328Orientation.signs box30328_26_gram29_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram29_left := by decide +kernel

private def box30328_26_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram29_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram29_right : Option (Grid 12) := box30328_26_gram29_rightRows.map Grid.ofRows
private theorem box30328_26_gram29_right_eq : splitChild? row30328Orientation.signs box30328_26_gram29_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram29_right := by decide +kernel

private def box30328_26_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram29_left.bind (run row30328Orientation.signs 32 0x634164a963b8865343a24382a37263726172a632763285326532a4324271423174807130321063b843b88276b375748380738653a253805343a2a372637287326532423153203120b410321063b882b6865374b14031315053203120321063b853b731b772b571a58073865363706520))).map Grid.toRows)
private def box30328_26_gram30_run0 : Option (Grid 12) := box30328_26_gram30_run0Rows.map Grid.ofRows
private theorem box30328_26_gram30_run0_eq : (box30328_26_gram29_left.bind (run row30328Orientation.signs 32 0x634164a963b8865343a24382a37263726172a632763285326532a4324271423174807130321063b843b88276b375748380738653a253805343a2a372637287326532423153203120b410321063b882b6865374b14031315053203120321063b853b731b772b571a58073865363706520)) = box30328_26_gram30_run0 := by decide +kernel

private def box30328_26_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram30_run0.bind (run row30328Orientation.signs 24 0x634164a963b8865343a24382a37263726172a632763285326532a4324271423174807130321063b843b88276b3757483))).map Grid.toRows)
private def box30328_26_gram30_run32 : Option (Grid 12) := box30328_26_gram30_run32Rows.map Grid.ofRows
private theorem box30328_26_gram30_run32_eq : (box30328_26_gram30_run0.bind (run row30328Orientation.signs 24 0x634164a963b8865343a24382a37263726172a632763285326532a4324271423174807130321063b843b88276b3757483)) = box30328_26_gram30_run32 := by decide +kernel

private theorem box30328_26_gram30_run : box30328_26_gram29_left.bind (run row30328Orientation.signs 56 0x634164a963b8865343a24382a37263726172a632763285326532a4324271423174807130321063b843b88276b375748380738653a253805343a2a372637287326532423153203120b410321063b882b6865374b14031315053203120321063b853b731b772b571a58073865363706520) = box30328_26_gram30_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x634164a963b8865343a24382a37263726172a632763285326532a4324271423174807130321063b843b88276b375748380738653a253805343a2a372637287326532423153203120b410321063b882b6865374b14031315053203120321063b853b731b772b571a58073865363706520 box30328_26_gram30_run0_eq (box30328_26_gram30_run32_eq)

def box30328_26_gram30 : Tree 12 := .close 56 0x634164a963b8865343a24382a37263726172a632763285326532a4324271423174807130321063b843b88276b375748380738653a253805343a2a372637287326532423153203120b410321063b882b6865374b14031315053203120321063b853b731b772b571a58073865363706520
private theorem box30328_26_gram30_checked : box30328_26_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram30_run (by decide +kernel)

private def box30328_26_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram29_right.bind (run row30328Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box30328_26_gram31_run0 : Option (Grid 12) := box30328_26_gram31_run0Rows.map Grid.ofRows
private theorem box30328_26_gram31_run0_eq : (box30328_26_gram29_right.bind (run row30328Orientation.signs 2 0x70b5b075)) = box30328_26_gram31_run0 := by decide +kernel

private theorem box30328_26_gram31_run : box30328_26_gram29_right.bind (run row30328Orientation.signs 2 0x70b5b075) = box30328_26_gram31_run0 :=
  box30328_26_gram31_run0_eq

def box30328_26_gram31 : Tree 12 := .close 2 0x70b5b075
private theorem box30328_26_gram31_checked : box30328_26_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram29_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram31_run (by decide +kernel)

def box30328_26_gram29 : Tree 12 := .split 25 0x65b0b2505320321043b853b731b7b3706320b073605265b0b3a0b073a372a0726072b3a032703120b2107210b052a0512150 5 7 (-198587027290023) box30328_26_gram30 box30328_26_gram31
private theorem box30328_26_gram29_checked : box30328_26_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram27_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram29_run box30328_26_gram29_left_eq box30328_26_gram29_right_eq box30328_26_gram30_checked box30328_26_gram31_checked

def box30328_26_gram27 : Tree 12 := .split 30 0xb210b073b3a0a120b073a372a072b3a0327071207210a37271a5a051a1207120a072a0513270a120721071a5b073a051a120b3a7a372a07232707120 0 5 (84273847033508) box30328_26_gram28 box30328_26_gram29
private theorem box30328_26_gram27_checked : box30328_26_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram26_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram27_run box30328_26_gram27_left_eq box30328_26_gram27_right_eq box30328_26_gram28_checked box30328_26_gram29_checked

private def box30328_26_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram26_right.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320532072b5b073a372a0726072605265b0b3a03270b21053b772b5b073b05274b1b3a0b21071a5b073a051b3a0a120b0738073b3a26572a372a072607232707230))).map Grid.toRows)
private def box30328_26_gram32_run0 : Option (Grid 12) := box30328_26_gram32_run0Rows.map Grid.ofRows
private theorem box30328_26_gram32_run0_eq : (box30328_26_gram26_right.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320532072b5b073a372a0726072605265b0b3a03270b21053b772b5b073b05274b1b3a0b21071a5b073a051b3a0a120b0738073b3a26572a372a072607232707230)) = box30328_26_gram32_run0 := by decide +kernel

private def box30328_26_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram32_run0.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320))).map Grid.toRows)
private def box30328_26_gram32_run32 : Option (Grid 12) := box30328_26_gram32_run32Rows.map Grid.ofRows
private theorem box30328_26_gram32_run32_eq : (box30328_26_gram32_run0.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320)) = box30328_26_gram32_run32 := by decide +kernel

private def box30328_26_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram32_run32.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053))).map Grid.toRows)
private def box30328_26_gram32_run64 : Option (Grid 12) := box30328_26_gram32_run64Rows.map Grid.ofRows
private theorem box30328_26_gram32_run64_eq : (box30328_26_gram32_run32.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053)) = box30328_26_gram32_run64 := by decide +kernel

private def box30328_26_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram32_run64.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253))).map Grid.toRows)
private def box30328_26_gram32_run96 : Option (Grid 12) := box30328_26_gram32_run96Rows.map Grid.ofRows
private theorem box30328_26_gram32_run96_eq : (box30328_26_gram32_run64.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253)) = box30328_26_gram32_run96 := by decide +kernel

private def box30328_26_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram32_run96.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a6))).map Grid.toRows)
private def box30328_26_gram32_run128 : Option (Grid 12) := box30328_26_gram32_run128Rows.map Grid.ofRows
private theorem box30328_26_gram32_run128_eq : (box30328_26_gram32_run96.bind (run row30328Orientation.signs 32 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a6)) = box30328_26_gram32_run128 := by decide +kernel

private def box30328_26_gram32_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram32_run128.bind (run row30328Orientation.signs 10 0x432132707260312043104210321042a840a84287))).map Grid.toRows)
private def box30328_26_gram32_run160 : Option (Grid 12) := box30328_26_gram32_run160Rows.map Grid.ofRows
private theorem box30328_26_gram32_run160_eq : (box30328_26_gram32_run128.bind (run row30328Orientation.signs 10 0x432132707260312043104210321042a840a84287)) = box30328_26_gram32_run160 := by decide +kernel

private theorem box30328_26_gram32_run : box30328_26_gram26_right.bind (run row30328Orientation.signs 170 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320532072b5b073a372a0726072605265b0b3a03270b21053b772b5b073b05274b1b3a0b21071a5b073a051b3a0a120b0738073b3a26572a372a072607232707230) = box30328_26_gram32_run160 :=
  run_from_eq row30328Orientation.signs 32 138 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320532072b5b073a372a0726072605265b0b3a03270b21053b772b5b073b05274b1b3a0b21071a5b073a051b3a0a120b0738073b3a26572a372a072607232707230 box30328_26_gram32_run0_eq (run_from_eq row30328Orientation.signs 32 106 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320 box30328_26_gram32_run32_eq (run_from_eq row30328Orientation.signs 32 74 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053 box30328_26_gram32_run64_eq (run_from_eq row30328Orientation.signs 32 42 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253 box30328_26_gram32_run96_eq (run_from_eq row30328Orientation.signs 32 10 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a6 box30328_26_gram32_run128_eq (box30328_26_gram32_run160_eq)))))

def box30328_26_gram32 : Tree 12 := .close 170 0x432132707260312043104210321042a840a842878276a894607386538253805374a2a48253824382a8729872a0726072805287328532a4324081427187b07480637072608150713076203120321063b8658797a692a68276817674836073a8538653825380535382a6726072805287328532403165b0637032707260315076206120312063b843b8b387827631a5607386538253a37261726072b062873265b063703270726076205320712063b88276607387638653607265b0637032707260873076205320321063b882b631a5607386538053a3726072637032705320321063b853b780b672b531a5b07360738653a37265b0b370637053203120b21063b853b7b07386536072605265b0b3a0637032706320532072b5b073a372a0726072605265b0b3a03270b21053b772b5b073b05274b1b3a0b21071a5b073a051b3a0a120b0738073b3a26572a372a072607232707230
private theorem box30328_26_gram32_checked : box30328_26_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram32_run (by decide +kernel)

def box30328_26_gram26 : Tree 12 := .split 9 0x6372b052a0513270a8b572b5a1b5b2a5ba75 0 7 (106910469005980) box30328_26_gram27 box30328_26_gram32
private theorem box30328_26_gram26_checked : box30328_26_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram25_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram26_run box30328_26_gram26_left_eq box30328_26_gram26_right_eq box30328_26_gram27_checked box30328_26_gram32_checked

private def box30328_26_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram25_right.bind (run row30328Orientation.signs 6 0x71a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram33_run0 : Option (Grid 12) := box30328_26_gram33_run0Rows.map Grid.ofRows
private theorem box30328_26_gram33_run0_eq : (box30328_26_gram25_right.bind (run row30328Orientation.signs 6 0x71a5712072b5a1b5b2a5ba75)) = box30328_26_gram33_run0 := by decide +kernel

private theorem box30328_26_gram33_run : box30328_26_gram25_right.bind (run row30328Orientation.signs 6 0x71a5712072b5a1b5b2a5ba75) = box30328_26_gram33_run0 :=
  box30328_26_gram33_run0_eq

private def box30328_26_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram33_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram33_left : Option (Grid 12) := box30328_26_gram33_leftRows.map Grid.ofRows
private theorem box30328_26_gram33_left_eq : splitChild? row30328Orientation.signs box30328_26_gram33_run0 0 0 0 7 (106910469005980) false = box30328_26_gram33_left := by decide +kernel

private def box30328_26_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram33_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram33_right : Option (Grid 12) := box30328_26_gram33_rightRows.map Grid.ofRows
private theorem box30328_26_gram33_right_eq : splitChild? row30328Orientation.signs box30328_26_gram33_run0 0 0 0 7 (106910469005980) true = box30328_26_gram33_right := by decide +kernel

private def box30328_26_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram33_left.bind (run row30328Orientation.signs 10 0x70a5a075a072a0517210a1b771a5a17271207210))).map Grid.toRows)
private def box30328_26_gram34_run0 : Option (Grid 12) := box30328_26_gram34_run0Rows.map Grid.ofRows
private theorem box30328_26_gram34_run0_eq : (box30328_26_gram33_left.bind (run row30328Orientation.signs 10 0x70a5a075a072a0517210a1b771a5a17271207210)) = box30328_26_gram34_run0 := by decide +kernel

private theorem box30328_26_gram34_run : box30328_26_gram33_left.bind (run row30328Orientation.signs 10 0x70a5a075a072a0517210a1b771a5a17271207210) = box30328_26_gram34_run0 :=
  box30328_26_gram34_run0_eq

def box30328_26_gram34 : Tree 12 := .close 10 0x70a5a075a072a0517210a1b771a5a17271207210
private theorem box30328_26_gram34_checked : box30328_26_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram34_run (by decide +kernel)

private def box30328_26_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram33_right.bind (run row30328Orientation.signs 32 0x705353705320321031505320321053b731b7b3a5a372532071207210321053b731b771a5b3a0a120b0a5b073b3a2a372a072a05132707120721071a5a12071203120a073a07232707230))).map Grid.toRows)
private def box30328_26_gram35_run0 : Option (Grid 12) := box30328_26_gram35_run0Rows.map Grid.ofRows
private theorem box30328_26_gram35_run0_eq : (box30328_26_gram33_right.bind (run row30328Orientation.signs 32 0x705353705320321031505320321053b731b7b3a5a372532071207210321053b731b771a5b3a0a120b0a5b073b3a2a372a072a05132707120721071a5a12071203120a073a07232707230)) = box30328_26_gram35_run0 := by decide +kernel

private def box30328_26_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram35_run0.bind (run row30328Orientation.signs 5 0x70535370532032103150))).map Grid.toRows)
private def box30328_26_gram35_run32 : Option (Grid 12) := box30328_26_gram35_run32Rows.map Grid.ofRows
private theorem box30328_26_gram35_run32_eq : (box30328_26_gram35_run0.bind (run row30328Orientation.signs 5 0x70535370532032103150)) = box30328_26_gram35_run32 := by decide +kernel

private theorem box30328_26_gram35_run : box30328_26_gram33_right.bind (run row30328Orientation.signs 37 0x705353705320321031505320321053b731b7b3a5a372532071207210321053b731b771a5b3a0a120b0a5b073b3a2a372a072a05132707120721071a5a12071203120a073a07232707230) = box30328_26_gram35_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x705353705320321031505320321053b731b7b3a5a372532071207210321053b731b771a5b3a0a120b0a5b073b3a2a372a072a05132707120721071a5a12071203120a073a07232707230 box30328_26_gram35_run0_eq (box30328_26_gram35_run32_eq)

def box30328_26_gram35 : Tree 12 := .close 37 0x705353705320321031505320321053b731b7b3a5a372532071207210321053b731b771a5b3a0a120b0a5b073b3a2a372a072a05132707120721071a5a12071203120a073a07232707230
private theorem box30328_26_gram35_checked : box30328_26_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram35_run (by decide +kernel)

def box30328_26_gram33 : Tree 12 := .split 6 0x71a5712072b5a1b5b2a5ba75 0 7 (106910469005980) box30328_26_gram34 box30328_26_gram35
private theorem box30328_26_gram33_checked : box30328_26_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram25_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram33_run box30328_26_gram33_left_eq box30328_26_gram33_right_eq box30328_26_gram34_checked box30328_26_gram35_checked

def box30328_26_gram25 : Tree 12 := .split 1 0x7230 5 7 (-188398786697939) box30328_26_gram26 box30328_26_gram33
private theorem box30328_26_gram25_checked : box30328_26_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram25_run box30328_26_gram25_left_eq box30328_26_gram25_right_eq box30328_26_gram26_checked box30328_26_gram33_checked

def box30328_26_gram15 : Tree 12 := .split 2 0x42512150 0 7 (95592158019744) box30328_26_gram16 box30328_26_gram25
theorem box30328_26_gram15_checked : box30328_26_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram14_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram15_run box30328_26_gram15_left_eq box30328_26_gram15_right_eq box30328_26_gram16_checked box30328_26_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
