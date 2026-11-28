module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram260_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram288_run0 : Option (Grid 12) := box30328_28_gram288_run0Rows.map Grid.ofRows
private theorem box30328_28_gram288_run0_eq : (box30328_28_gram260_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_28_gram288_run0 := by decide +kernel

private theorem box30328_28_gram288_run : box30328_28_gram260_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_28_gram288_run0 :=
  box30328_28_gram288_run0_eq

private def box30328_28_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram288_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram288_left : Option (Grid 12) := box30328_28_gram288_leftRows.map Grid.ofRows
private theorem box30328_28_gram288_left_eq : splitChild? row30328Orientation.signs box30328_28_gram288_run0 0 0 0 5 (130234429369519) false = box30328_28_gram288_left := by decide +kernel

private def box30328_28_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram288_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram288_right : Option (Grid 12) := box30328_28_gram288_rightRows.map Grid.ofRows
private theorem box30328_28_gram288_right_eq : splitChild? row30328Orientation.signs box30328_28_gram288_run0 0 0 0 5 (130234429369519) true = box30328_28_gram288_right := by decide +kernel

private def box30328_28_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram288_left.bind (run row30328Orientation.signs 26 0x53b731b765b0b3a0a372a0726072b071a05132707120721072b571a5a172b052b271721071a5b0a5a172712031207210a0512150))).map Grid.toRows)
private def box30328_28_gram289_run0 : Option (Grid 12) := box30328_28_gram289_run0Rows.map Grid.ofRows
private theorem box30328_28_gram289_run0_eq : (box30328_28_gram288_left.bind (run row30328Orientation.signs 26 0x53b731b765b0b3a0a372a0726072b071a05132707120721072b571a5a172b052b271721071a5b0a5a172712031207210a0512150)) = box30328_28_gram289_run0 := by decide +kernel

private theorem box30328_28_gram289_run : box30328_28_gram288_left.bind (run row30328Orientation.signs 26 0x53b731b765b0b3a0a372a0726072b071a05132707120721072b571a5a172b052b271721071a5b0a5a172712031207210a0512150) = box30328_28_gram289_run0 :=
  box30328_28_gram289_run0_eq

private def box30328_28_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram289_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram289_left : Option (Grid 12) := box30328_28_gram289_leftRows.map Grid.ofRows
private theorem box30328_28_gram289_left_eq : splitChild? row30328Orientation.signs box30328_28_gram289_run0 0 0 0 7 (85142843986937) false = box30328_28_gram289_left := by decide +kernel

private def box30328_28_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram289_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram289_right : Option (Grid 12) := box30328_28_gram289_rightRows.map Grid.ofRows
private theorem box30328_28_gram289_right_eq : splitChild? row30328Orientation.signs box30328_28_gram289_run0 0 0 0 7 (85142843986937) true = box30328_28_gram289_right := by decide +kernel

private def box30328_28_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram289_left.bind (run row30328Orientation.signs 2 0x71507120))).map Grid.toRows)
private def box30328_28_gram290_run0 : Option (Grid 12) := box30328_28_gram290_run0Rows.map Grid.ofRows
private theorem box30328_28_gram290_run0_eq : (box30328_28_gram289_left.bind (run row30328Orientation.signs 2 0x71507120)) = box30328_28_gram290_run0 := by decide +kernel

private theorem box30328_28_gram290_run : box30328_28_gram289_left.bind (run row30328Orientation.signs 2 0x71507120) = box30328_28_gram290_run0 :=
  box30328_28_gram290_run0_eq

def box30328_28_gram290 : Tree 12 := .close 2 0x71507120
private theorem box30328_28_gram290_checked : box30328_28_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram289_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram290_run (by decide +kernel)

private def box30328_28_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram289_right.bind (run row30328Orientation.signs 10 0xa072a253a372637253204210321043b8b3703170))).map Grid.toRows)
private def box30328_28_gram291_run0 : Option (Grid 12) := box30328_28_gram291_run0Rows.map Grid.ofRows
private theorem box30328_28_gram291_run0_eq : (box30328_28_gram289_right.bind (run row30328Orientation.signs 10 0xa072a253a372637253204210321043b8b3703170)) = box30328_28_gram291_run0 := by decide +kernel

private theorem box30328_28_gram291_run : box30328_28_gram289_right.bind (run row30328Orientation.signs 10 0xa072a253a372637253204210321043b8b3703170) = box30328_28_gram291_run0 :=
  box30328_28_gram291_run0_eq

private def box30328_28_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram291_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram291_left : Option (Grid 12) := box30328_28_gram291_leftRows.map Grid.ofRows
private theorem box30328_28_gram291_left_eq : splitChild? row30328Orientation.signs box30328_28_gram291_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram291_left := by decide +kernel

private def box30328_28_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram291_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram291_right : Option (Grid 12) := box30328_28_gram291_rightRows.map Grid.ofRows
private theorem box30328_28_gram291_right_eq : splitChild? row30328Orientation.signs box30328_28_gram291_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram291_right := by decide +kernel

private def box30328_28_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram291_left.bind (run row30328Orientation.signs 32 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a63285326532a43274b1427164317410321063b882b6b1a5a1758653a25382536572a372637261724231403131707120721053b7a8b572b571a5ba75867382738753))).map Grid.toRows)
private def box30328_28_gram292_run0 : Option (Grid 12) := box30328_28_gram292_run0Rows.map Grid.ofRows
private theorem box30328_28_gram292_run0_eq : (box30328_28_gram291_left.bind (run row30328Orientation.signs 32 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a63285326532a43274b1427164317410321063b882b6b1a5a1758653a25382536572a372637261724231403131707120721053b7a8b572b571a5ba75867382738753)) = box30328_28_gram292_run0 := by decide +kernel

private def box30328_28_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram292_run0.bind (run row30328Orientation.signs 32 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a632))).map Grid.toRows)
private def box30328_28_gram292_run32 : Option (Grid 12) := box30328_28_gram292_run32Rows.map Grid.ofRows
private theorem box30328_28_gram292_run32_eq : (box30328_28_gram292_run0.bind (run row30328Orientation.signs 32 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a632)) = box30328_28_gram292_run32 := by decide +kernel

private def box30328_28_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram292_run32.bind (run row30328Orientation.signs 3 0xa64343a2a482))).map Grid.toRows)
private def box30328_28_gram292_run64 : Option (Grid 12) := box30328_28_gram292_run64Rows.map Grid.ofRows
private theorem box30328_28_gram292_run64_eq : (box30328_28_gram292_run32.bind (run row30328Orientation.signs 3 0xa64343a2a482)) = box30328_28_gram292_run64 := by decide +kernel

private theorem box30328_28_gram292_run : box30328_28_gram291_left.bind (run row30328Orientation.signs 67 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a63285326532a43274b1427164317410321063b882b6b1a5a1758653a25382536572a372637261724231403131707120721053b7a8b572b571a5ba75867382738753) = box30328_28_gram292_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a63285326532a43274b1427164317410321063b882b6b1a5a1758653a25382536572a372637261724231403131707120721053b7a8b572b571a5ba75867382738753 box30328_28_gram292_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a632 box30328_28_gram292_run32_eq (box30328_28_gram292_run64_eq))

def box30328_28_gram292 : Tree 12 := .close 67 0xa64343a2a482a38263824382a6726472a372a842a832763242717461a480748064a97286827676856385658374838073a8538653a25382535382a372a072876280528732a63285326532a43274b1427164317410321063b882b6b1a5a1758653a25382536572a372637261724231403131707120721053b7a8b572b571a5ba75867382738753
private theorem box30328_28_gram292_checked : box30328_28_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram291_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram292_run (by decide +kernel)

private def box30328_28_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram291_right.bind (run row30328Orientation.signs 2 0x70a5a075))).map Grid.toRows)
private def box30328_28_gram293_run0 : Option (Grid 12) := box30328_28_gram293_run0Rows.map Grid.ofRows
private theorem box30328_28_gram293_run0_eq : (box30328_28_gram291_right.bind (run row30328Orientation.signs 2 0x70a5a075)) = box30328_28_gram293_run0 := by decide +kernel

private theorem box30328_28_gram293_run : box30328_28_gram291_right.bind (run row30328Orientation.signs 2 0x70a5a075) = box30328_28_gram293_run0 :=
  box30328_28_gram293_run0_eq

def box30328_28_gram293 : Tree 12 := .close 2 0x70a5a075
private theorem box30328_28_gram293_checked : box30328_28_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram293_run (by decide +kernel)

def box30328_28_gram291 : Tree 12 := .split 10 0xa072a253a372637253204210321043b8b3703170 5 7 (-178982696418779) box30328_28_gram292 box30328_28_gram293
private theorem box30328_28_gram291_checked : box30328_28_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram289_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram291_run box30328_28_gram291_left_eq box30328_28_gram291_right_eq box30328_28_gram292_checked box30328_28_gram293_checked

def box30328_28_gram289 : Tree 12 := .split 26 0x53b731b765b0b3a0a372a0726072b071a05132707120721072b571a5a172b052b271721071a5b0a5a172712031207210a0512150 0 7 (85142843986937) box30328_28_gram290 box30328_28_gram291
private theorem box30328_28_gram289_checked : box30328_28_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram288_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram289_run box30328_28_gram289_left_eq box30328_28_gram289_right_eq box30328_28_gram290_checked box30328_28_gram291_checked

private def box30328_28_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram288_right.bind (run row30328Orientation.signs 32 0x31b771b0b3a0a37232a0a372a072b071a0513270721072b571a5a172b052b27171b072b571a5a172b052b27171b072a0712031204210a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_28_gram294_run0 : Option (Grid 12) := box30328_28_gram294_run0Rows.map Grid.ofRows
private theorem box30328_28_gram294_run0_eq : (box30328_28_gram288_right.bind (run row30328Orientation.signs 32 0x31b771b0b3a0a37232a0a372a072b071a0513270721072b571a5a172b052b27171b072b571a5a172b052b27171b072a0712031204210a0b5b0a5b052a05140512150)) = box30328_28_gram294_run0 := by decide +kernel

private def box30328_28_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram294_run0.bind (run row30328Orientation.signs 1 0x31b7))).map Grid.toRows)
private def box30328_28_gram294_run32 : Option (Grid 12) := box30328_28_gram294_run32Rows.map Grid.ofRows
private theorem box30328_28_gram294_run32_eq : (box30328_28_gram294_run0.bind (run row30328Orientation.signs 1 0x31b7)) = box30328_28_gram294_run32 := by decide +kernel

private theorem box30328_28_gram294_run : box30328_28_gram288_right.bind (run row30328Orientation.signs 33 0x31b771b0b3a0a37232a0a372a072b071a0513270721072b571a5a172b052b27171b072b571a5a172b052b27171b072a0712031204210a0b5b0a5b052a05140512150) = box30328_28_gram294_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x31b771b0b3a0a37232a0a372a072b071a0513270721072b571a5a172b052b27171b072b571a5a172b052b27171b072a0712031204210a0b5b0a5b052a05140512150 box30328_28_gram294_run0_eq (box30328_28_gram294_run32_eq)

private def box30328_28_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram294_run32 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram294_left : Option (Grid 12) := box30328_28_gram294_leftRows.map Grid.ofRows
private theorem box30328_28_gram294_left_eq : splitChild? row30328Orientation.signs box30328_28_gram294_run32 0 0 0 7 (85142843986937) false = box30328_28_gram294_left := by decide +kernel

private def box30328_28_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram294_run32 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram294_right : Option (Grid 12) := box30328_28_gram294_rightRows.map Grid.ofRows
private theorem box30328_28_gram294_right_eq : splitChild? row30328Orientation.signs box30328_28_gram294_run32 0 0 0 7 (85142843986937) true = box30328_28_gram294_right := by decide +kernel

private def box30328_28_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram294_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b680b687658653a253a37263726172a0726072605286b1b07176b065b071b072a0b370b250b410531032106172a072607274b1b071ba70a270b170317071207210))).map Grid.toRows)
private def box30328_28_gram295_run0 : Option (Grid 12) := box30328_28_gram295_run0Rows.map Grid.ofRows
private theorem box30328_28_gram295_run0_eq : (box30328_28_gram294_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b680b687658653a253a37263726172a0726072605286b1b07176b065b071b072a0b370b250b410531032106172a072607274b1b071ba70a270b170317071207210)) = box30328_28_gram295_run0 := by decide +kernel

private def box30328_28_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram295_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b6))).map Grid.toRows)
private def box30328_28_gram295_run32 : Option (Grid 12) := box30328_28_gram295_run32Rows.map Grid.ofRows
private theorem box30328_28_gram295_run32_eq : (box30328_28_gram295_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b6)) = box30328_28_gram295_run32 := by decide +kernel

private def box30328_28_gram295_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram295_run32.bind (run row30328Orientation.signs 9 0xa28442a34263a853a253a48253824382a372))).map Grid.toRows)
private def box30328_28_gram295_run64 : Option (Grid 12) := box30328_28_gram295_run64Rows.map Grid.ofRows
private theorem box30328_28_gram295_run64_eq : (box30328_28_gram295_run32.bind (run row30328Orientation.signs 9 0xa28442a34263a853a253a48253824382a372)) = box30328_28_gram295_run64 := by decide +kernel

private theorem box30328_28_gram295_run : box30328_28_gram294_left.bind (run row30328Orientation.signs 73 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b680b687658653a253a37263726172a0726072605286b1b07176b065b071b072a0b370b250b410531032106172a072607274b1b071ba70a270b170317071207210) = box30328_28_gram295_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b680b687658653a253a37263726172a0726072605286b1b07176b065b071b072a0b370b250b410531032106172a072607274b1b071ba70a270b170317071207210 box30328_28_gram295_run0_eq (run_from_eq row30328Orientation.signs 32 9 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b6 box30328_28_gram295_run32_eq (box30328_28_gram295_run64_eq))

def box30328_28_gram295 : Tree 12 := .close 73 0xa28442a34263a853a253a48253824382a3726372a832763285326471427172a0748064a963b8827674838073a8538653a2538253538287326532a43242714031a6b076b0a8307410b31063b843b831b782b680b687658653a253a37263726172a0726072605286b1b07176b065b071b072a0b370b250b410531032106172a072607274b1b071ba70a270b170317071207210
private theorem box30328_28_gram295_checked : box30328_28_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram294_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram295_run (by decide +kernel)

private def box30328_28_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram294_right.bind (run row30328Orientation.signs 5 0x72a053103210b3703170))).map Grid.toRows)
private def box30328_28_gram296_run0 : Option (Grid 12) := box30328_28_gram296_run0Rows.map Grid.ofRows
private theorem box30328_28_gram296_run0_eq : (box30328_28_gram294_right.bind (run row30328Orientation.signs 5 0x72a053103210b3703170)) = box30328_28_gram296_run0 := by decide +kernel

private theorem box30328_28_gram296_run : box30328_28_gram294_right.bind (run row30328Orientation.signs 5 0x72a053103210b3703170) = box30328_28_gram296_run0 :=
  box30328_28_gram296_run0_eq

private def box30328_28_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram296_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram296_left : Option (Grid 12) := box30328_28_gram296_leftRows.map Grid.ofRows
private theorem box30328_28_gram296_left_eq : splitChild? row30328Orientation.signs box30328_28_gram296_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram296_left := by decide +kernel

private def box30328_28_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram296_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram296_right : Option (Grid 12) := box30328_28_gram296_rightRows.map Grid.ofRows
private theorem box30328_28_gram296_right_eq : splitChild? row30328Orientation.signs box30328_28_gram296_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram296_right := by decide +kernel

private def box30328_28_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram296_left.bind (run row30328Orientation.signs 32 0x73207286327676856385728565838653825353826372873276328532653272a063b86587827687658653a25382535382657263728732653272a063b882b68653a2536372a07265b086a05310321063b886738073a8538753a2538253a672a37263726072b0713170a8b753b772b571a582738753))).map Grid.toRows)
private def box30328_28_gram297_run0 : Option (Grid 12) := box30328_28_gram297_run0Rows.map Grid.ofRows
private theorem box30328_28_gram297_run0_eq : (box30328_28_gram296_left.bind (run row30328Orientation.signs 32 0x73207286327676856385728565838653825353826372873276328532653272a063b86587827687658653a25382535382657263728732653272a063b882b68653a2536372a07265b086a05310321063b886738073a8538753a2538253a672a37263726072b0713170a8b753b772b571a582738753)) = box30328_28_gram297_run0 := by decide +kernel

private def box30328_28_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram297_run0.bind (run row30328Orientation.signs 26 0x73207286327676856385728565838653825353826372873276328532653272a063b86587827687658653a2538253538265726372))).map Grid.toRows)
private def box30328_28_gram297_run32 : Option (Grid 12) := box30328_28_gram297_run32Rows.map Grid.ofRows
private theorem box30328_28_gram297_run32_eq : (box30328_28_gram297_run0.bind (run row30328Orientation.signs 26 0x73207286327676856385728565838653825353826372873276328532653272a063b86587827687658653a2538253538265726372)) = box30328_28_gram297_run32 := by decide +kernel

private theorem box30328_28_gram297_run : box30328_28_gram296_left.bind (run row30328Orientation.signs 58 0x73207286327676856385728565838653825353826372873276328532653272a063b86587827687658653a25382535382657263728732653272a063b882b68653a2536372a07265b086a05310321063b886738073a8538753a2538253a672a37263726072b0713170a8b753b772b571a582738753) = box30328_28_gram297_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x73207286327676856385728565838653825353826372873276328532653272a063b86587827687658653a25382535382657263728732653272a063b882b68653a2536372a07265b086a05310321063b886738073a8538753a2538253a672a37263726072b0713170a8b753b772b571a582738753 box30328_28_gram297_run0_eq (box30328_28_gram297_run32_eq)

def box30328_28_gram297 : Tree 12 := .close 58 0x73207286327676856385728565838653825353826372873276328532653272a063b86587827687658653a25382535382657263728732653272a063b882b68653a2536372a07265b086a05310321063b886738073a8538753a2538253a672a37263726072b0713170a8b753b772b571a582738753
private theorem box30328_28_gram297_checked : box30328_28_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram296_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram297_run (by decide +kernel)

private def box30328_28_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram296_right.bind (run row30328Orientation.signs 32 0x807380638653637287625362805260527632653263b882b6658386538253637265b0b3105310321063b831b7b1a5a17586738273875363726072b071b37031707120721053b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_28_gram298_run0 : Option (Grid 12) := box30328_28_gram298_run0Rows.map Grid.ofRows
private theorem box30328_28_gram298_run0_eq : (box30328_28_gram296_right.bind (run row30328Orientation.signs 32 0x807380638653637287625362805260527632653263b882b6658386538253637265b0b3105310321063b831b7b1a5a17586738273875363726072b071b37031707120721053b7b0a772b571a5ba75)) = box30328_28_gram298_run0 := by decide +kernel

private def box30328_28_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram298_run0.bind (run row30328Orientation.signs 7 0x8073806386536372876253628052))).map Grid.toRows)
private def box30328_28_gram298_run32 : Option (Grid 12) := box30328_28_gram298_run32Rows.map Grid.ofRows
private theorem box30328_28_gram298_run32_eq : (box30328_28_gram298_run0.bind (run row30328Orientation.signs 7 0x8073806386536372876253628052)) = box30328_28_gram298_run32 := by decide +kernel

private theorem box30328_28_gram298_run : box30328_28_gram296_right.bind (run row30328Orientation.signs 39 0x807380638653637287625362805260527632653263b882b6658386538253637265b0b3105310321063b831b7b1a5a17586738273875363726072b071b37031707120721053b7b0a772b571a5ba75) = box30328_28_gram298_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x807380638653637287625362805260527632653263b882b6658386538253637265b0b3105310321063b831b7b1a5a17586738273875363726072b071b37031707120721053b7b0a772b571a5ba75 box30328_28_gram298_run0_eq (box30328_28_gram298_run32_eq)

def box30328_28_gram298 : Tree 12 := .close 39 0x807380638653637287625362805260527632653263b882b6658386538253637265b0b3105310321063b831b7b1a5a17586738273875363726072b071b37031707120721053b7b0a772b571a5ba75
private theorem box30328_28_gram298_checked : box30328_28_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram296_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram298_run (by decide +kernel)

def box30328_28_gram296 : Tree 12 := .split 5 0x72a053103210b3703170 5 7 (-178982696418779) box30328_28_gram297 box30328_28_gram298
private theorem box30328_28_gram296_checked : box30328_28_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram294_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram296_run box30328_28_gram296_left_eq box30328_28_gram296_right_eq box30328_28_gram297_checked box30328_28_gram298_checked

def box30328_28_gram294 : Tree 12 := .split 33 0x31b771b0b3a0a37232a0a372a072b071a0513270721072b571a5a172b052b27171b072b571a5a172b052b27171b072a0712031204210a0b5b0a5b052a05140512150 0 7 (85142843986937) box30328_28_gram295 box30328_28_gram296
private theorem box30328_28_gram294_checked : box30328_28_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram288_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram294_run box30328_28_gram294_left_eq box30328_28_gram294_right_eq box30328_28_gram295_checked box30328_28_gram296_checked

def box30328_28_gram288 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (130234429369519) box30328_28_gram289 box30328_28_gram294
theorem box30328_28_gram288_checked : box30328_28_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram260_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram288_run box30328_28_gram288_left_eq box30328_28_gram288_right_eq box30328_28_gram289_checked box30328_28_gram294_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
