module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_29_gram26_run : box30328_29_gram25_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram25_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram25_left

private def box30328_29_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram25_left 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram26_left : Option (Grid 12) := box30328_29_gram26_leftRows.map Grid.ofRows
private theorem box30328_29_gram26_left_eq : splitChild? row30328Orientation.signs box30328_29_gram25_left 0 0 5 7 (-189358586733260) false = box30328_29_gram26_left := by decide +kernel

private def box30328_29_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram25_left 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram26_right : Option (Grid 12) := box30328_29_gram26_rightRows.map Grid.ofRows
private theorem box30328_29_gram26_right_eq : splitChild? row30328Orientation.signs box30328_29_gram25_left 0 0 5 7 (-189358586733260) true = box30328_29_gram26_right := by decide +kernel

private def box30328_29_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram26_left.bind (run row30328Orientation.signs 5 0x72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram27_run0 : Option (Grid 12) := box30328_29_gram27_run0Rows.map Grid.ofRows
private theorem box30328_29_gram27_run0_eq : (box30328_29_gram26_left.bind (run row30328Orientation.signs 5 0x72b5a1b5b2a571a5ba75)) = box30328_29_gram27_run0 := by decide +kernel

private theorem box30328_29_gram27_run : box30328_29_gram26_left.bind (run row30328Orientation.signs 5 0x72b5a1b5b2a571a5ba75) = box30328_29_gram27_run0 :=
  box30328_29_gram27_run0_eq

private def box30328_29_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram27_run0 0 0 0 5 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram27_left : Option (Grid 12) := box30328_29_gram27_leftRows.map Grid.ofRows
private theorem box30328_29_gram27_left_eq : splitChild? row30328Orientation.signs box30328_29_gram27_run0 0 0 0 5 (85577842500922) false = box30328_29_gram27_left := by decide +kernel

private def box30328_29_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram27_run0 0 0 0 5 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram27_right : Option (Grid 12) := box30328_29_gram27_rightRows.map Grid.ofRows
private theorem box30328_29_gram27_right_eq : splitChild? row30328Orientation.signs box30328_29_gram27_run0 0 0 0 5 (85577842500922) true = box30328_29_gram27_right := by decide +kernel

private def box30328_29_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram27_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_29_gram28_run0 : Option (Grid 12) := box30328_29_gram28_run0Rows.map Grid.ofRows
private theorem box30328_29_gram28_run0_eq : (box30328_29_gram27_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_29_gram28_run0 := by decide +kernel

private theorem box30328_29_gram28_run : box30328_29_gram27_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_29_gram28_run0 :=
  box30328_29_gram28_run0_eq

private def box30328_29_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram28_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram28_left : Option (Grid 12) := box30328_29_gram28_leftRows.map Grid.ofRows
private theorem box30328_29_gram28_left_eq : splitChild? row30328Orientation.signs box30328_29_gram28_run0 0 0 0 7 (85577842500922) false = box30328_29_gram28_left := by decide +kernel

private def box30328_29_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram28_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram28_right : Option (Grid 12) := box30328_29_gram28_rightRows.map Grid.ofRows
private theorem box30328_29_gram28_right_eq : splitChild? row30328Orientation.signs box30328_29_gram28_run0 0 0 0 7 (85577842500922) true = box30328_29_gram28_right := by decide +kernel

private def box30328_29_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram28_left.bind (run row30328Orientation.signs 3 0xa075a0727210))).map Grid.toRows)
private def box30328_29_gram29_run0 : Option (Grid 12) := box30328_29_gram29_run0Rows.map Grid.ofRows
private theorem box30328_29_gram29_run0_eq : (box30328_29_gram28_left.bind (run row30328Orientation.signs 3 0xa075a0727210)) = box30328_29_gram29_run0 := by decide +kernel

private theorem box30328_29_gram29_run : box30328_29_gram28_left.bind (run row30328Orientation.signs 3 0xa075a0727210) = box30328_29_gram29_run0 :=
  box30328_29_gram29_run0_eq

def box30328_29_gram29 : Tree 12 := .close 3 0xa075a0727210
private theorem box30328_29_gram29_checked : box30328_29_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram28_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram29_run (by decide +kernel)

private def box30328_29_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram28_right.bind (run row30328Orientation.signs 5 0xa072721071a572307120))).map Grid.toRows)
private def box30328_29_gram30_run0 : Option (Grid 12) := box30328_29_gram30_run0Rows.map Grid.ofRows
private theorem box30328_29_gram30_run0_eq : (box30328_29_gram28_right.bind (run row30328Orientation.signs 5 0xa072721071a572307120)) = box30328_29_gram30_run0 := by decide +kernel

private theorem box30328_29_gram30_run : box30328_29_gram28_right.bind (run row30328Orientation.signs 5 0xa072721071a572307120) = box30328_29_gram30_run0 :=
  box30328_29_gram30_run0_eq

private def box30328_29_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram30_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram30_left : Option (Grid 12) := box30328_29_gram30_leftRows.map Grid.ofRows
private theorem box30328_29_gram30_left_eq : splitChild? row30328Orientation.signs box30328_29_gram30_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram30_left := by decide +kernel

private def box30328_29_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram30_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram30_right : Option (Grid 12) := box30328_29_gram30_rightRows.map Grid.ofRows
private theorem box30328_29_gram30_right_eq : splitChild? row30328Orientation.signs box30328_29_gram30_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram30_right := by decide +kernel

private def box30328_29_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram30_left.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_29_gram31_run0 : Option (Grid 12) := box30328_29_gram31_run0Rows.map Grid.ofRows
private theorem box30328_29_gram31_run0_eq : (box30328_29_gram30_left.bind (run row30328Orientation.signs 1 0xa075)) = box30328_29_gram31_run0 := by decide +kernel

private theorem box30328_29_gram31_run : box30328_29_gram30_left.bind (run row30328Orientation.signs 1 0xa075) = box30328_29_gram31_run0 :=
  box30328_29_gram31_run0_eq

def box30328_29_gram31 : Tree 12 := .close 1 0xa075
private theorem box30328_29_gram31_checked : box30328_29_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram30_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram31_run (by decide +kernel)

private def box30328_29_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram30_right.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_29_gram32_run0 : Option (Grid 12) := box30328_29_gram32_run0Rows.map Grid.ofRows
private theorem box30328_29_gram32_run0_eq : (box30328_29_gram30_right.bind (run row30328Orientation.signs 1 0xa075)) = box30328_29_gram32_run0 := by decide +kernel

private theorem box30328_29_gram32_run : box30328_29_gram30_right.bind (run row30328Orientation.signs 1 0xa075) = box30328_29_gram32_run0 :=
  box30328_29_gram32_run0_eq

def box30328_29_gram32 : Tree 12 := .close 1 0xa075
private theorem box30328_29_gram32_checked : box30328_29_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram30_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram32_run (by decide +kernel)

def box30328_29_gram30 : Tree 12 := .split 5 0xa072721071a572307120 5 7 (-199344004237883) box30328_29_gram31 box30328_29_gram32
private theorem box30328_29_gram30_checked : box30328_29_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram28_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram30_run box30328_29_gram30_left_eq box30328_29_gram30_right_eq box30328_29_gram31_checked box30328_29_gram32_checked

def box30328_29_gram28 : Tree 12 := .split 2 0xa0512150 0 7 (85577842500922) box30328_29_gram29 box30328_29_gram30
private theorem box30328_29_gram28_checked : box30328_29_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram27_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram28_run box30328_29_gram28_left_eq box30328_29_gram28_right_eq box30328_29_gram29_checked box30328_29_gram30_checked

private def box30328_29_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram27_right.bind (run row30328Orientation.signs 3 0x4251a0512150))).map Grid.toRows)
private def box30328_29_gram33_run0 : Option (Grid 12) := box30328_29_gram33_run0Rows.map Grid.ofRows
private theorem box30328_29_gram33_run0_eq : (box30328_29_gram27_right.bind (run row30328Orientation.signs 3 0x4251a0512150)) = box30328_29_gram33_run0 := by decide +kernel

private theorem box30328_29_gram33_run : box30328_29_gram27_right.bind (run row30328Orientation.signs 3 0x4251a0512150) = box30328_29_gram33_run0 :=
  box30328_29_gram33_run0_eq

private def box30328_29_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram33_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram33_left : Option (Grid 12) := box30328_29_gram33_leftRows.map Grid.ofRows
private theorem box30328_29_gram33_left_eq : splitChild? row30328Orientation.signs box30328_29_gram33_run0 0 0 0 7 (85577842500922) false = box30328_29_gram33_left := by decide +kernel

private def box30328_29_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram33_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram33_right : Option (Grid 12) := box30328_29_gram33_rightRows.map Grid.ofRows
private theorem box30328_29_gram33_right_eq : splitChild? row30328Orientation.signs box30328_29_gram33_run0 0 0 0 7 (85577842500922) true = box30328_29_gram33_right := by decide +kernel

private def box30328_29_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram33_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210))).map Grid.toRows)
private def box30328_29_gram34_run0 : Option (Grid 12) := box30328_29_gram34_run0Rows.map Grid.ofRows
private theorem box30328_29_gram34_run0_eq : (box30328_29_gram33_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210)) = box30328_29_gram34_run0 := by decide +kernel

private theorem box30328_29_gram34_run : box30328_29_gram33_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210) = box30328_29_gram34_run0 :=
  box30328_29_gram34_run0_eq

def box30328_29_gram34 : Tree 12 := .close 4 0x70a5a075a0727210
private theorem box30328_29_gram34_checked : box30328_29_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram34_run (by decide +kernel)

private def box30328_29_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram33_right.bind (run row30328Orientation.signs 17 0xa372a072b052a0513270721071a5a120a072721071a5b073b3a7a372327072307120))).map Grid.toRows)
private def box30328_29_gram35_run0 : Option (Grid 12) := box30328_29_gram35_run0Rows.map Grid.ofRows
private theorem box30328_29_gram35_run0_eq : (box30328_29_gram33_right.bind (run row30328Orientation.signs 17 0xa372a072b052a0513270721071a5a120a072721071a5b073b3a7a372327072307120)) = box30328_29_gram35_run0 := by decide +kernel

private theorem box30328_29_gram35_run : box30328_29_gram33_right.bind (run row30328Orientation.signs 17 0xa372a072b052a0513270721071a5a120a072721071a5b073b3a7a372327072307120) = box30328_29_gram35_run0 :=
  box30328_29_gram35_run0_eq

private def box30328_29_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram35_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram35_left : Option (Grid 12) := box30328_29_gram35_leftRows.map Grid.ofRows
private theorem box30328_29_gram35_left_eq : splitChild? row30328Orientation.signs box30328_29_gram35_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram35_left := by decide +kernel

private def box30328_29_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram35_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram35_right : Option (Grid 12) := box30328_29_gram35_rightRows.map Grid.ofRows
private theorem box30328_29_gram35_right_eq : splitChild? row30328Orientation.signs box30328_29_gram35_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram35_right := by decide +kernel

private def box30328_29_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram35_left.bind (run row30328Orientation.signs 32 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a37263726072b3a07210321031b7b073a372a072b3a0327071203120721071a5a372a072b052b071a051327071207210a8b572b5a1b5b2a571a5ba75b073b3a0a1207120))).map Grid.toRows)
private def box30328_29_gram36_run0 : Option (Grid 12) := box30328_29_gram36_run0Rows.map Grid.ofRows
private theorem box30328_29_gram36_run0_eq : (box30328_29_gram35_left.bind (run row30328Orientation.signs 32 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a37263726072b3a07210321031b7b073a372a072b3a0327071203120721071a5a372a072b052b071a051327071207210a8b572b5a1b5b2a571a5ba75b073b3a0a1207120)) = box30328_29_gram36_run0 := by decide +kernel

private def box30328_29_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram36_run0.bind (run row30328Orientation.signs 32 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a3726372))).map Grid.toRows)
private def box30328_29_gram36_run32 : Option (Grid 12) := box30328_29_gram36_run32Rows.map Grid.ofRows
private theorem box30328_29_gram36_run32_eq : (box30328_29_gram36_run0.bind (run row30328Orientation.signs 32 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a3726372)) = box30328_29_gram36_run32 := by decide +kernel

private def box30328_29_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram36_run32.bind (run row30328Orientation.signs 32 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120))).map Grid.toRows)
private def box30328_29_gram36_run64 : Option (Grid 12) := box30328_29_gram36_run64Rows.map Grid.ofRows
private theorem box30328_29_gram36_run64_eq : (box30328_29_gram36_run32.bind (run row30328Orientation.signs 32 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120)) = box30328_29_gram36_run64 := by decide +kernel

private def box30328_29_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram36_run64.bind (run row30328Orientation.signs 30 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a3728732653242714031748053203120))).map Grid.toRows)
private def box30328_29_gram36_run96 : Option (Grid 12) := box30328_29_gram36_run96Rows.map Grid.ofRows
private theorem box30328_29_gram36_run96_eq : (box30328_29_gram36_run64.bind (run row30328Orientation.signs 30 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a3728732653242714031748053203120)) = box30328_29_gram36_run96 := by decide +kernel

private theorem box30328_29_gram36_run : box30328_29_gram35_left.bind (run row30328Orientation.signs 126 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a37263726072b3a07210321031b7b073a372a072b3a0327071203120721071a5a372a072b052b071a051327071207210a8b572b5a1b5b2a571a5ba75b073b3a0a1207120) = box30328_29_gram36_run96 :=
  run_from_eq row30328Orientation.signs 32 94 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a37263726072b3a07210321031b7b073a372a072b3a0327071203120721071a5a372a072b052b071a051327071207210a8b572b5a1b5b2a571a5ba75b073b3a0a1207120 box30328_29_gram36_run0_eq (run_from_eq row30328Orientation.signs 32 62 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a3726372 box30328_29_gram36_run32_eq (run_from_eq row30328Orientation.signs 32 30 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120 box30328_29_gram36_run64_eq (box30328_29_gram36_run96_eq)))

private def box30328_29_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram36_run96 0 0 0 5 (91202914284630) false).map Grid.toRows)
private def box30328_29_gram36_left : Option (Grid 12) := box30328_29_gram36_leftRows.map Grid.ofRows
private theorem box30328_29_gram36_left_eq : splitChild? row30328Orientation.signs box30328_29_gram36_run96 0 0 0 5 (91202914284630) false = box30328_29_gram36_left := by decide +kernel

private def box30328_29_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram36_run96 0 0 0 5 (91202914284630) true).map Grid.toRows)
private def box30328_29_gram36_right : Option (Grid 12) := box30328_29_gram36_rightRows.map Grid.ofRows
private theorem box30328_29_gram36_right_eq : splitChild? row30328Orientation.signs box30328_29_gram36_run96 0 0 0 5 (91202914284630) true = box30328_29_gram36_right := by decide +kernel

private def box30328_29_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram36_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_29_gram37_run0 : Option (Grid 12) := box30328_29_gram37_run0Rows.map Grid.ofRows
private theorem box30328_29_gram37_run0_eq : (box30328_29_gram36_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_29_gram37_run0 := by decide +kernel

private theorem box30328_29_gram37_run : box30328_29_gram36_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_29_gram37_run0 :=
  box30328_29_gram37_run0_eq

def box30328_29_gram37 : Tree 12 := .close 3 0x217072507150
private theorem box30328_29_gram37_checked : box30328_29_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram37_run (by decide +kernel)

private def box30328_29_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram36_right.bind (run row30328Orientation.signs 32 0x4362634264714271746171303120321064a963b8865374a243a27482a372637261728732a6326532a4327432427142317130532031207210321063b8865343a2748243828732653242714231748031502150))).map Grid.toRows)
private def box30328_29_gram38_run0 : Option (Grid 12) := box30328_29_gram38_run0Rows.map Grid.ofRows
private theorem box30328_29_gram38_run0_eq : (box30328_29_gram36_right.bind (run row30328Orientation.signs 32 0x4362634264714271746171303120321064a963b8865374a243a27482a372637261728732a6326532a4327432427142317130532031207210321063b8865343a2748243828732653242714231748031502150)) = box30328_29_gram38_run0 := by decide +kernel

private def box30328_29_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram38_run0.bind (run row30328Orientation.signs 9 0x4362634264714271746171303120321064a9))).map Grid.toRows)
private def box30328_29_gram38_run32 : Option (Grid 12) := box30328_29_gram38_run32Rows.map Grid.ofRows
private theorem box30328_29_gram38_run32_eq : (box30328_29_gram38_run0.bind (run row30328Orientation.signs 9 0x4362634264714271746171303120321064a9)) = box30328_29_gram38_run32 := by decide +kernel

private theorem box30328_29_gram38_run : box30328_29_gram36_right.bind (run row30328Orientation.signs 41 0x4362634264714271746171303120321064a963b8865374a243a27482a372637261728732a6326532a4327432427142317130532031207210321063b8865343a2748243828732653242714231748031502150) = box30328_29_gram38_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x4362634264714271746171303120321064a963b8865374a243a27482a372637261728732a6326532a4327432427142317130532031207210321063b8865343a2748243828732653242714231748031502150 box30328_29_gram38_run0_eq (box30328_29_gram38_run32_eq)

def box30328_29_gram38 : Tree 12 := .close 41 0x4362634264714271746171303120321064a963b8865374a243a27482a372637261728732a6326532a4327432427142317130532031207210321063b8865343a2748243828732653242714231748031502150
private theorem box30328_29_gram38_checked : box30328_29_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram36_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram38_run (by decide +kernel)

def box30328_29_gram36 : Tree 12 := .split 126 0x63b882b68073865343a24382a37287326532427142314031748063b843b882b6b48380738653a253825343a2a372873265324271403174805320312063b882b6b375748380738653a253805343a2a372637287326532423140317210321063b843b853b782b6b375807387538653a2538253a3726372713053203120321063b853b782b68653657265b0b3a063703170b250632053203120321086ba53b731b7b073a853a672a372605265b0b3a05320321053b731b7b073a37263726072b3a07210321031b7b073a372a072b3a0327071203120721071a5a372a072b052b071a051327071207210a8b572b5a1b5b2a571a5ba75b073b3a0a1207120 0 5 (91202914284630) box30328_29_gram37 box30328_29_gram38
private theorem box30328_29_gram36_checked : box30328_29_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram35_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram36_run box30328_29_gram36_left_eq box30328_29_gram36_right_eq box30328_29_gram37_checked box30328_29_gram38_checked

private def box30328_29_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram35_right.bind (run row30328Orientation.signs 2 0x70a5a075))).map Grid.toRows)
private def box30328_29_gram39_run0 : Option (Grid 12) := box30328_29_gram39_run0Rows.map Grid.ofRows
private theorem box30328_29_gram39_run0_eq : (box30328_29_gram35_right.bind (run row30328Orientation.signs 2 0x70a5a075)) = box30328_29_gram39_run0 := by decide +kernel

private theorem box30328_29_gram39_run : box30328_29_gram35_right.bind (run row30328Orientation.signs 2 0x70a5a075) = box30328_29_gram39_run0 :=
  box30328_29_gram39_run0_eq

def box30328_29_gram39 : Tree 12 := .close 2 0x70a5a075
private theorem box30328_29_gram39_checked : box30328_29_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram35_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram39_run (by decide +kernel)

def box30328_29_gram35 : Tree 12 := .split 17 0xa372a072b052a0513270721071a5a120a072721071a5b073b3a7a372327072307120 5 7 (-199344004237883) box30328_29_gram36 box30328_29_gram39
private theorem box30328_29_gram35_checked : box30328_29_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram33_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram35_run box30328_29_gram35_left_eq box30328_29_gram35_right_eq box30328_29_gram36_checked box30328_29_gram39_checked

def box30328_29_gram33 : Tree 12 := .split 3 0x4251a0512150 0 7 (85577842500922) box30328_29_gram34 box30328_29_gram35
private theorem box30328_29_gram33_checked : box30328_29_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram27_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram33_run box30328_29_gram33_left_eq box30328_29_gram33_right_eq box30328_29_gram34_checked box30328_29_gram35_checked

def box30328_29_gram27 : Tree 12 := .split 5 0x72b5a1b5b2a571a5ba75 0 5 (85577842500922) box30328_29_gram28 box30328_29_gram33
private theorem box30328_29_gram27_checked : box30328_29_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram26_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram27_run box30328_29_gram27_left_eq box30328_29_gram27_right_eq box30328_29_gram28_checked box30328_29_gram33_checked

private def box30328_29_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram26_right.bind (run row30328Orientation.signs 15 0xa075a072a051a12072b5a072b271a051721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram40_run0 : Option (Grid 12) := box30328_29_gram40_run0Rows.map Grid.ofRows
private theorem box30328_29_gram40_run0_eq : (box30328_29_gram26_right.bind (run row30328Orientation.signs 15 0xa075a072a051a12072b5a072b271a051721071a5712072b5a1b5b2a5ba75)) = box30328_29_gram40_run0 := by decide +kernel

private theorem box30328_29_gram40_run : box30328_29_gram26_right.bind (run row30328Orientation.signs 15 0xa075a072a051a12072b5a072b271a051721071a5712072b5a1b5b2a5ba75) = box30328_29_gram40_run0 :=
  box30328_29_gram40_run0_eq

def box30328_29_gram40 : Tree 12 := .close 15 0xa075a072a051a12072b5a072b271a051721071a5712072b5a1b5b2a5ba75
private theorem box30328_29_gram40_checked : box30328_29_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram40_run (by decide +kernel)

def box30328_29_gram26 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram27 box30328_29_gram40
theorem box30328_29_gram26_checked : box30328_29_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram25_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram26_run box30328_29_gram26_left_eq box30328_29_gram26_right_eq box30328_29_gram27_checked box30328_29_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
