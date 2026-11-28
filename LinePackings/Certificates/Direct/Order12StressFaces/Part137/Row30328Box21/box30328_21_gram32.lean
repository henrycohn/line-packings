module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram12_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_21_gram32_run0 : Option (Grid 12) := box30328_21_gram32_run0Rows.map Grid.ofRows
private theorem box30328_21_gram32_run0_eq : (box30328_21_gram12_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_21_gram32_run0 := by decide +kernel

private theorem box30328_21_gram32_run : box30328_21_gram12_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_21_gram32_run0 :=
  box30328_21_gram32_run0_eq

private def box30328_21_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram32_run0 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram32_left : Option (Grid 12) := box30328_21_gram32_leftRows.map Grid.ofRows
private theorem box30328_21_gram32_left_eq : splitChild? row30328Orientation.signs box30328_21_gram32_run0 0 0 0 7 (93538505663265) false = box30328_21_gram32_left := by decide +kernel

private def box30328_21_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram32_run0 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram32_right : Option (Grid 12) := box30328_21_gram32_rightRows.map Grid.ofRows
private theorem box30328_21_gram32_right_eq : splitChild? row30328Orientation.signs box30328_21_gram32_run0 0 0 0 7 (93538505663265) true = box30328_21_gram32_right := by decide +kernel

private theorem box30328_21_gram33_run : box30328_21_gram32_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram32_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram32_left

private def box30328_21_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram32_left 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram33_left : Option (Grid 12) := box30328_21_gram33_leftRows.map Grid.ofRows
private theorem box30328_21_gram33_left_eq : splitChild? row30328Orientation.signs box30328_21_gram32_left 0 0 5 7 (-186837611313986) false = box30328_21_gram33_left := by decide +kernel

private def box30328_21_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram32_left 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram33_right : Option (Grid 12) := box30328_21_gram33_rightRows.map Grid.ofRows
private theorem box30328_21_gram33_right_eq : splitChild? row30328Orientation.signs box30328_21_gram32_left 0 0 5 7 (-186837611313986) true = box30328_21_gram33_right := by decide +kernel

private def box30328_21_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram33_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372321031b7a072b3a0712072b5a372a072b052b21072b5b271b0713270712072b5b073b271b3a07120b073a372b3a0a3703270721071a5b073a051a120b3a7a372a072a0513270721071a5b052a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram34_run0 : Option (Grid 12) := box30328_21_gram34_run0Rows.map Grid.ofRows
private theorem box30328_21_gram34_run0_eq : (box30328_21_gram33_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372321031b7a072b3a0712072b5a372a072b052b21072b5b271b0713270712072b5b073b271b3a07120b073a372b3a0a3703270721071a5b073a051a120b3a7a372a072a0513270721071a5b052a8b572b5a1b5b2a5ba75)) = box30328_21_gram34_run0 := by decide +kernel

private def box30328_21_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram34_run0.bind (run row30328Orientation.signs 15 0x53b731b7b3a0a372321031b7a072b3a0712072b5a372a072b052b21072b5))).map Grid.toRows)
private def box30328_21_gram34_run32 : Option (Grid 12) := box30328_21_gram34_run32Rows.map Grid.ofRows
private theorem box30328_21_gram34_run32_eq : (box30328_21_gram34_run0.bind (run row30328Orientation.signs 15 0x53b731b7b3a0a372321031b7a072b3a0712072b5a372a072b052b21072b5)) = box30328_21_gram34_run32 := by decide +kernel

private theorem box30328_21_gram34_run : box30328_21_gram33_left.bind (run row30328Orientation.signs 47 0x53b731b7b3a0a372321031b7a072b3a0712072b5a372a072b052b21072b5b271b0713270712072b5b073b271b3a07120b073a372b3a0a3703270721071a5b073a051a120b3a7a372a072a0513270721071a5b052a8b572b5a1b5b2a5ba75) = box30328_21_gram34_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x53b731b7b3a0a372321031b7a072b3a0712072b5a372a072b052b21072b5b271b0713270712072b5b073b271b3a07120b073a372b3a0a3703270721071a5b073a051a120b3a7a372a072a0513270721071a5b052a8b572b5a1b5b2a5ba75 box30328_21_gram34_run0_eq (box30328_21_gram34_run32_eq)

private def box30328_21_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram34_run32 0 0 0 5 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram34_left : Option (Grid 12) := box30328_21_gram34_leftRows.map Grid.ofRows
private theorem box30328_21_gram34_left_eq : splitChild? row30328Orientation.signs box30328_21_gram34_run32 0 0 0 5 (104969822908416) false = box30328_21_gram34_left := by decide +kernel

private def box30328_21_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram34_run32 0 0 0 5 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram34_right : Option (Grid 12) := box30328_21_gram34_rightRows.map Grid.ofRows
private theorem box30328_21_gram34_right_eq : splitChild? row30328Orientation.signs box30328_21_gram34_run32 0 0 0 5 (104969822908416) true = box30328_21_gram34_right := by decide +kernel

private def box30328_21_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram34_left.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253a672a3726372b352653253203120321063b882b686536372617265b0b250315053207210321086ba31b7a853a3726072b0715320712031207210321042512150))).map Grid.toRows)
private def box30328_21_gram35_run0 : Option (Grid 12) := box30328_21_gram35_run0Rows.map Grid.ofRows
private theorem box30328_21_gram35_run0_eq : (box30328_21_gram34_left.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253a672a3726372b352653253203120321063b882b686536372617265b0b250315053207210321086ba31b7a853a3726072b0715320712031207210321042512150)) = box30328_21_gram35_run0 := by decide +kernel

private def box30328_21_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram35_run0.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253))).map Grid.toRows)
private def box30328_21_gram35_run32 : Option (Grid 12) := box30328_21_gram35_run32Rows.map Grid.ofRows
private theorem box30328_21_gram35_run32_eq : (box30328_21_gram35_run0.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253)) = box30328_21_gram35_run32 := by decide +kernel

private def box30328_21_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram35_run32.bind (run row30328Orientation.signs 4 0xa64343a2a342a432))).map Grid.toRows)
private def box30328_21_gram35_run64 : Option (Grid 12) := box30328_21_gram35_run64Rows.map Grid.ofRows
private theorem box30328_21_gram35_run64_eq : (box30328_21_gram35_run32.bind (run row30328Orientation.signs 4 0xa64343a2a342a432)) = box30328_21_gram35_run64 := by decide +kernel

private theorem box30328_21_gram35_run : box30328_21_gram34_left.bind (run row30328Orientation.signs 68 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253a672a3726372b352653253203120321063b882b686536372617265b0b250315053207210321086ba31b7a853a3726072b0715320712031207210321042512150) = box30328_21_gram35_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253a672a3726372b352653253203120321063b882b686536372617265b0b250315053207210321086ba31b7a853a3726072b0715320712031207210321042512150 box30328_21_gram35_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253 box30328_21_gram35_run32_eq (box30328_21_gram35_run64_eq))

def box30328_21_gram35 : Tree 12 := .close 68 0xa64343a2a342a432643242717461436164314231748064a963b8876574838653a2538053a4824382a3728052a8328732a6326532a43242314031321063b843b882b68653a2538253a672a3726372b352653253203120321063b882b686536372617265b0b250315053207210321086ba31b7a853a3726072b0715320712031207210321042512150
private theorem box30328_21_gram35_checked : box30328_21_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram35_run (by decide +kernel)

private def box30328_21_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram34_right.bind (run row30328Orientation.signs 12 0xa0726072b3a053207120312072103210b0524251a0512150))).map Grid.toRows)
private def box30328_21_gram36_run0 : Option (Grid 12) := box30328_21_gram36_run0Rows.map Grid.ofRows
private theorem box30328_21_gram36_run0_eq : (box30328_21_gram34_right.bind (run row30328Orientation.signs 12 0xa0726072b3a053207120312072103210b0524251a0512150)) = box30328_21_gram36_run0 := by decide +kernel

private theorem box30328_21_gram36_run : box30328_21_gram34_right.bind (run row30328Orientation.signs 12 0xa0726072b3a053207120312072103210b0524251a0512150) = box30328_21_gram36_run0 :=
  box30328_21_gram36_run0_eq

private def box30328_21_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram36_run0 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram36_left : Option (Grid 12) := box30328_21_gram36_leftRows.map Grid.ofRows
private theorem box30328_21_gram36_left_eq : splitChild? row30328Orientation.signs box30328_21_gram36_run0 0 0 0 7 (82107188418114) false = box30328_21_gram36_left := by decide +kernel

private def box30328_21_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram36_run0 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram36_right : Option (Grid 12) := box30328_21_gram36_rightRows.map Grid.ofRows
private theorem box30328_21_gram36_right_eq : splitChild? row30328Orientation.signs box30328_21_gram36_run0 0 0 0 7 (82107188418114) true = box30328_21_gram36_right := by decide +kernel

private def box30328_21_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram36_left.bind (run row30328Orientation.signs 32 0xa432427174614361746064a943b8638565837483a372637260528732a4324271643142314031a6b065b0ba70b41074105310321063b843b882b687b386536572a37263726172a0726072b071403165b065a0a670b3703270317071207210))).map Grid.toRows)
private def box30328_21_gram37_run0 : Option (Grid 12) := box30328_21_gram37_run0Rows.map Grid.ofRows
private theorem box30328_21_gram37_run0_eq : (box30328_21_gram36_left.bind (run row30328Orientation.signs 32 0xa432427174614361746064a943b8638565837483a372637260528732a4324271643142314031a6b065b0ba70b41074105310321063b843b882b687b386536572a37263726172a0726072b071403165b065a0a670b3703270317071207210)) = box30328_21_gram37_run0 := by decide +kernel

private def box30328_21_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram37_run0.bind (run row30328Orientation.signs 15 0xa432427174614361746064a943b8638565837483a372637260528732a432))).map Grid.toRows)
private def box30328_21_gram37_run32 : Option (Grid 12) := box30328_21_gram37_run32Rows.map Grid.ofRows
private theorem box30328_21_gram37_run32_eq : (box30328_21_gram37_run0.bind (run row30328Orientation.signs 15 0xa432427174614361746064a943b8638565837483a372637260528732a432)) = box30328_21_gram37_run32 := by decide +kernel

private theorem box30328_21_gram37_run : box30328_21_gram36_left.bind (run row30328Orientation.signs 47 0xa432427174614361746064a943b8638565837483a372637260528732a4324271643142314031a6b065b0ba70b41074105310321063b843b882b687b386536572a37263726172a0726072b071403165b065a0a670b3703270317071207210) = box30328_21_gram37_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa432427174614361746064a943b8638565837483a372637260528732a4324271643142314031a6b065b0ba70b41074105310321063b843b882b687b386536572a37263726172a0726072b071403165b065a0a670b3703270317071207210 box30328_21_gram37_run0_eq (box30328_21_gram37_run32_eq)

def box30328_21_gram37 : Tree 12 := .close 47 0xa432427174614361746064a943b8638565837483a372637260528732a4324271643142314031a6b065b0ba70b41074105310321063b843b882b687b386536572a37263726172a0726072b071403165b065a0a670b3703270317071207210
private theorem box30328_21_gram37_checked : box30328_21_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram37_run (by decide +kernel)

private def box30328_21_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram36_right.bind (run row30328Orientation.signs 9 0x43b8a853a37265b053103210b073b3703170))).map Grid.toRows)
private def box30328_21_gram38_run0 : Option (Grid 12) := box30328_21_gram38_run0Rows.map Grid.ofRows
private theorem box30328_21_gram38_run0_eq : (box30328_21_gram36_right.bind (run row30328Orientation.signs 9 0x43b8a853a37265b053103210b073b3703170)) = box30328_21_gram38_run0 := by decide +kernel

private theorem box30328_21_gram38_run : box30328_21_gram36_right.bind (run row30328Orientation.signs 9 0x43b8a853a37265b053103210b073b3703170) = box30328_21_gram38_run0 :=
  box30328_21_gram38_run0_eq

private def box30328_21_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram38_run0 0 0 5 7 (-197344644714380) false).map Grid.toRows)
private def box30328_21_gram38_left : Option (Grid 12) := box30328_21_gram38_leftRows.map Grid.ofRows
private theorem box30328_21_gram38_left_eq : splitChild? row30328Orientation.signs box30328_21_gram38_run0 0 0 5 7 (-197344644714380) false = box30328_21_gram38_left := by decide +kernel

private def box30328_21_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram38_run0 0 0 5 7 (-197344644714380) true).map Grid.toRows)
private def box30328_21_gram38_right : Option (Grid 12) := box30328_21_gram38_rightRows.map Grid.ofRows
private theorem box30328_21_gram38_right_eq : splitChild? row30328Orientation.signs box30328_21_gram38_run0 0 0 5 7 (-197344644714380) true = box30328_21_gram38_right := by decide +kernel

private def box30328_21_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram38_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a253824382427174616431748064a963b882768765748380538672a37280528732a6326532a432803242717410321063b882b68653a2538253a3726372617242314031317082307120721086ba53b772b571a5ba7580738753))).map Grid.toRows)
private def box30328_21_gram39_run0 : Option (Grid 12) := box30328_21_gram39_run0Rows.map Grid.ofRows
private theorem box30328_21_gram39_run0_eq : (box30328_21_gram38_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a253824382427174616431748064a963b882768765748380538672a37280528732a6326532a432803242717410321063b882b68653a2538253a3726372617242314031317082307120721086ba53b772b571a5ba7580738753)) = box30328_21_gram39_run0 := by decide +kernel

private def box30328_21_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram39_run0.bind (run row30328Orientation.signs 16 0x42a34263a25343a253824382427174616431748064a963b88276876574838053))).map Grid.toRows)
private def box30328_21_gram39_run32 : Option (Grid 12) := box30328_21_gram39_run32Rows.map Grid.ofRows
private theorem box30328_21_gram39_run32_eq : (box30328_21_gram39_run0.bind (run row30328Orientation.signs 16 0x42a34263a25343a253824382427174616431748064a963b88276876574838053)) = box30328_21_gram39_run32 := by decide +kernel

private theorem box30328_21_gram39_run : box30328_21_gram38_left.bind (run row30328Orientation.signs 48 0x42a34263a25343a253824382427174616431748064a963b882768765748380538672a37280528732a6326532a432803242717410321063b882b68653a2538253a3726372617242314031317082307120721086ba53b772b571a5ba7580738753) = box30328_21_gram39_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x42a34263a25343a253824382427174616431748064a963b882768765748380538672a37280528732a6326532a432803242717410321063b882b68653a2538253a3726372617242314031317082307120721086ba53b772b571a5ba7580738753 box30328_21_gram39_run0_eq (box30328_21_gram39_run32_eq)

def box30328_21_gram39 : Tree 12 := .close 48 0x42a34263a25343a253824382427174616431748064a963b882768765748380538672a37280528732a6326532a432803242717410321063b882b68653a2538253a3726372617242314031317082307120721086ba53b772b571a5ba7580738753
private theorem box30328_21_gram39_checked : box30328_21_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram39_run (by decide +kernel)

private def box30328_21_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram38_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075))).map Grid.toRows)
private def box30328_21_gram40_run0 : Option (Grid 12) := box30328_21_gram40_run0Rows.map Grid.ofRows
private theorem box30328_21_gram40_run0_eq : (box30328_21_gram38_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075)) = box30328_21_gram40_run0 := by decide +kernel

private theorem box30328_21_gram40_run : box30328_21_gram38_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075) = box30328_21_gram40_run0 :=
  box30328_21_gram40_run0_eq

def box30328_21_gram40 : Tree 12 := .close 4 0xb0a7ba75b075a075
private theorem box30328_21_gram40_checked : box30328_21_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram40_run (by decide +kernel)

def box30328_21_gram38 : Tree 12 := .split 9 0x43b8a853a37265b053103210b073b3703170 5 7 (-197344644714380) box30328_21_gram39 box30328_21_gram40
private theorem box30328_21_gram38_checked : box30328_21_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram36_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram38_run box30328_21_gram38_left_eq box30328_21_gram38_right_eq box30328_21_gram39_checked box30328_21_gram40_checked

def box30328_21_gram36 : Tree 12 := .split 12 0xa0726072b3a053207120312072103210b0524251a0512150 0 7 (82107188418114) box30328_21_gram37 box30328_21_gram38
private theorem box30328_21_gram36_checked : box30328_21_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram34_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram36_run box30328_21_gram36_left_eq box30328_21_gram36_right_eq box30328_21_gram37_checked box30328_21_gram38_checked

def box30328_21_gram34 : Tree 12 := .split 47 0x53b731b7b3a0a372321031b7a072b3a0712072b5a372a072b052b21072b5b271b0713270712072b5b073b271b3a07120b073a372b3a0a3703270721071a5b073a051a120b3a7a372a072a0513270721071a5b052a8b572b5a1b5b2a5ba75 0 5 (104969822908416) box30328_21_gram35 box30328_21_gram36
private theorem box30328_21_gram34_checked : box30328_21_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram33_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram34_run box30328_21_gram34_left_eq box30328_21_gram34_right_eq box30328_21_gram35_checked box30328_21_gram36_checked

private def box30328_21_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram33_right.bind (run row30328Orientation.signs 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram41_run0 : Option (Grid 12) := box30328_21_gram41_run0Rows.map Grid.ofRows
private theorem box30328_21_gram41_run0_eq : (box30328_21_gram33_right.bind (run row30328Orientation.signs 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75)) = box30328_21_gram41_run0 := by decide +kernel

private theorem box30328_21_gram41_run : box30328_21_gram33_right.bind (run row30328Orientation.signs 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75) = box30328_21_gram41_run0 :=
  box30328_21_gram41_run0_eq

def box30328_21_gram41 : Tree 12 := .close 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75
private theorem box30328_21_gram41_checked : box30328_21_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram41_run (by decide +kernel)

def box30328_21_gram33 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram34 box30328_21_gram41
private theorem box30328_21_gram33_checked : box30328_21_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram32_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram33_run box30328_21_gram33_left_eq box30328_21_gram33_right_eq box30328_21_gram34_checked box30328_21_gram41_checked

private def box30328_21_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram32_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_21_gram42_run0 : Option (Grid 12) := box30328_21_gram42_run0Rows.map Grid.ofRows
private theorem box30328_21_gram42_run0_eq : (box30328_21_gram32_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_21_gram42_run0 := by decide +kernel

private theorem box30328_21_gram42_run : box30328_21_gram32_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_21_gram42_run0 :=
  box30328_21_gram42_run0_eq

private def box30328_21_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram42_run0 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram42_left : Option (Grid 12) := box30328_21_gram42_leftRows.map Grid.ofRows
private theorem box30328_21_gram42_left_eq : splitChild? row30328Orientation.signs box30328_21_gram42_run0 0 0 5 7 (-186837611313986) false = box30328_21_gram42_left := by decide +kernel

private def box30328_21_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram42_run0 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram42_right : Option (Grid 12) := box30328_21_gram42_rightRows.map Grid.ofRows
private theorem box30328_21_gram42_right_eq : splitChild? row30328Orientation.signs box30328_21_gram42_run0 0 0 5 7 (-186837611313986) true = box30328_21_gram42_right := by decide +kernel

private def box30328_21_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram42_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram43_run0 : Option (Grid 12) := box30328_21_gram43_run0Rows.map Grid.ofRows
private theorem box30328_21_gram43_run0_eq : (box30328_21_gram42_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_21_gram43_run0 := by decide +kernel

private theorem box30328_21_gram43_run : box30328_21_gram42_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_21_gram43_run0 :=
  box30328_21_gram43_run0_eq

private def box30328_21_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram43_run0 0 0 0 5 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram43_left : Option (Grid 12) := box30328_21_gram43_leftRows.map Grid.ofRows
private theorem box30328_21_gram43_left_eq : splitChild? row30328Orientation.signs box30328_21_gram43_run0 0 0 0 5 (104969822908416) false = box30328_21_gram43_left := by decide +kernel

private def box30328_21_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram43_run0 0 0 0 5 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram43_right : Option (Grid 12) := box30328_21_gram43_rightRows.map Grid.ofRows
private theorem box30328_21_gram43_right_eq : splitChild? row30328Orientation.signs box30328_21_gram43_run0 0 0 0 5 (104969822908416) true = box30328_21_gram43_right := by decide +kernel

private def box30328_21_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram43_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_21_gram44_run0 : Option (Grid 12) := box30328_21_gram44_run0Rows.map Grid.ofRows
private theorem box30328_21_gram44_run0_eq : (box30328_21_gram43_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_21_gram44_run0 := by decide +kernel

private theorem box30328_21_gram44_run : box30328_21_gram43_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_21_gram44_run0 :=
  box30328_21_gram44_run0_eq

private def box30328_21_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram44_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram44_left : Option (Grid 12) := box30328_21_gram44_leftRows.map Grid.ofRows
private theorem box30328_21_gram44_left_eq : splitChild? row30328Orientation.signs box30328_21_gram44_run0 0 0 0 7 (104969822908416) false = box30328_21_gram44_left := by decide +kernel

private def box30328_21_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram44_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram44_right : Option (Grid 12) := box30328_21_gram44_rightRows.map Grid.ofRows
private theorem box30328_21_gram44_right_eq : splitChild? row30328Orientation.signs box30328_21_gram44_run0 0 0 0 7 (104969822908416) true = box30328_21_gram44_right := by decide +kernel

private def box30328_21_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram44_left.bind (run row30328Orientation.signs 32 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b071306320532031204210321060726052403165b03150532031207210321043b853b731b787b3b073b370b31031b7b073b052b3a03120b21071a5b073b3a2a372a172a0726072327071207210))).map Grid.toRows)
private def box30328_21_gram45_run0 : Option (Grid 12) := box30328_21_gram45_run0Rows.map Grid.ofRows
private theorem box30328_21_gram45_run0_eq : (box30328_21_gram44_left.bind (run row30328Orientation.signs 32 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b071306320532031204210321060726052403165b03150532031207210321043b853b731b787b3b073b370b31031b7b073b052b3a03120b21071a5b073b3a2a372a172a0726072327071207210)) = box30328_21_gram45_run0 := by decide +kernel

private def box30328_21_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram45_run0.bind (run row30328Orientation.signs 32 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b0713063205320312042103210))).map Grid.toRows)
private def box30328_21_gram45_run32 : Option (Grid 12) := box30328_21_gram45_run32Rows.map Grid.ofRows
private theorem box30328_21_gram45_run32_eq : (box30328_21_gram45_run0.bind (run row30328Orientation.signs 32 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b0713063205320312042103210)) = box30328_21_gram45_run32 := by decide +kernel

private def box30328_21_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram45_run32.bind (run row30328Orientation.signs 20 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b882767483))).map Grid.toRows)
private def box30328_21_gram45_run64 : Option (Grid 12) := box30328_21_gram45_run64Rows.map Grid.ofRows
private theorem box30328_21_gram45_run64_eq : (box30328_21_gram45_run32.bind (run row30328Orientation.signs 20 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b882767483)) = box30328_21_gram45_run64 := by decide +kernel

private theorem box30328_21_gram45_run : box30328_21_gram44_left.bind (run row30328Orientation.signs 84 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b071306320532031204210321060726052403165b03150532031207210321043b853b731b787b3b073b370b31031b7b073b052b3a03120b21071a5b073b3a2a372a172a0726072327071207210) = box30328_21_gram45_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b071306320532031204210321060726052403165b03150532031207210321043b853b731b787b3b073b370b31031b7b073b052b3a03120b21071a5b073b3a2a372a172a0726072327071207210 box30328_21_gram45_run0_eq (run_from_eq row30328Orientation.signs 32 20 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b0713063205320312042103210 box30328_21_gram45_run32_eq (box30328_21_gram45_run64_eq))

def box30328_21_gram45 : Tree 12 := .close 84 0xa28442a3a463426343a24382a672a3726372a832a632643242716431423164a963b843b8827674837263a8538653a25343a2a37263728732a6326532a43242714231b41074107210321063b882b687538653a253a3726372617265b071306320532031204210321060726052403165b03150532031207210321043b853b731b787b3b073b370b31031b7b073b052b3a03120b21071a5b073b3a2a372a172a0726072327071207210
private theorem box30328_21_gram45_checked : box30328_21_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram45_run (by decide +kernel)

private def box30328_21_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram44_right.bind (run row30328Orientation.signs 32 0x50868065658380736073856386536372876260527632653263b8658386538253637265b0865082305320321072b531505320b210321053b731b771a5b073b3a0a12071203120b0738073b3a26572a372a072607232707230))).map Grid.toRows)
private def box30328_21_gram46_run0 : Option (Grid 12) := box30328_21_gram46_run0Rows.map Grid.ofRows
private theorem box30328_21_gram46_run0_eq : (box30328_21_gram44_right.bind (run row30328Orientation.signs 32 0x50868065658380736073856386536372876260527632653263b8658386538253637265b0865082305320321072b531505320b210321053b731b771a5b073b3a0a12071203120b0738073b3a26572a372a072607232707230)) = box30328_21_gram46_run0 := by decide +kernel

private def box30328_21_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram46_run0.bind (run row30328Orientation.signs 12 0x508680656583807360738563865363728762605276326532))).map Grid.toRows)
private def box30328_21_gram46_run32 : Option (Grid 12) := box30328_21_gram46_run32Rows.map Grid.ofRows
private theorem box30328_21_gram46_run32_eq : (box30328_21_gram46_run0.bind (run row30328Orientation.signs 12 0x508680656583807360738563865363728762605276326532)) = box30328_21_gram46_run32 := by decide +kernel

private theorem box30328_21_gram46_run : box30328_21_gram44_right.bind (run row30328Orientation.signs 44 0x50868065658380736073856386536372876260527632653263b8658386538253637265b0865082305320321072b531505320b210321053b731b771a5b073b3a0a12071203120b0738073b3a26572a372a072607232707230) = box30328_21_gram46_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x50868065658380736073856386536372876260527632653263b8658386538253637265b0865082305320321072b531505320b210321053b731b771a5b073b3a0a12071203120b0738073b3a26572a372a072607232707230 box30328_21_gram46_run0_eq (box30328_21_gram46_run32_eq)

def box30328_21_gram46 : Tree 12 := .close 44 0x50868065658380736073856386536372876260527632653263b8658386538253637265b0865082305320321072b531505320b210321053b731b771a5b073b3a0a12071203120b0738073b3a26572a372a072607232707230
private theorem box30328_21_gram46_checked : box30328_21_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram46_run (by decide +kernel)

def box30328_21_gram44 : Tree 12 := .split 3 0xb052a0512150 0 7 (104969822908416) box30328_21_gram45 box30328_21_gram46
private theorem box30328_21_gram44_checked : box30328_21_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram43_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram44_run box30328_21_gram44_left_eq box30328_21_gram44_right_eq box30328_21_gram45_checked box30328_21_gram46_checked

private def box30328_21_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram43_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_21_gram47_run0 : Option (Grid 12) := box30328_21_gram47_run0Rows.map Grid.ofRows
private theorem box30328_21_gram47_run0_eq : (box30328_21_gram43_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_21_gram47_run0 := by decide +kernel

private theorem box30328_21_gram47_run : box30328_21_gram43_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_21_gram47_run0 :=
  box30328_21_gram47_run0_eq

private def box30328_21_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram47_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram47_left : Option (Grid 12) := box30328_21_gram47_leftRows.map Grid.ofRows
private theorem box30328_21_gram47_left_eq : splitChild? row30328Orientation.signs box30328_21_gram47_run0 0 0 0 7 (104969822908416) false = box30328_21_gram47_left := by decide +kernel

private def box30328_21_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram47_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram47_right : Option (Grid 12) := box30328_21_gram47_rightRows.map Grid.ofRows
private theorem box30328_21_gram47_right_eq : splitChild? row30328Orientation.signs box30328_21_gram47_run0 0 0 0 7 (104969822908416) true = box30328_21_gram47_right := by decide +kernel

private def box30328_21_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram47_left.bind (run row30328Orientation.signs 27 0x65b043b8b370b250b0736072b052b3a072a0b210b073a372a072b052b271a051b3a032707210b3a771a5a372a172a072327071207210))).map Grid.toRows)
private def box30328_21_gram48_run0 : Option (Grid 12) := box30328_21_gram48_run0Rows.map Grid.ofRows
private theorem box30328_21_gram48_run0_eq : (box30328_21_gram47_left.bind (run row30328Orientation.signs 27 0x65b043b8b370b250b0736072b052b3a072a0b210b073a372a072b052b271a051b3a032707210b3a771a5a372a172a072327071207210)) = box30328_21_gram48_run0 := by decide +kernel

private theorem box30328_21_gram48_run : box30328_21_gram47_left.bind (run row30328Orientation.signs 27 0x65b043b8b370b250b0736072b052b3a072a0b210b073a372a072b052b271a051b3a032707210b3a771a5a372a172a072327071207210) = box30328_21_gram48_run0 :=
  box30328_21_gram48_run0_eq

private def box30328_21_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram48_run0 0 0 5 7 (-197344644714380) false).map Grid.toRows)
private def box30328_21_gram48_left : Option (Grid 12) := box30328_21_gram48_leftRows.map Grid.ofRows
private theorem box30328_21_gram48_left_eq : splitChild? row30328Orientation.signs box30328_21_gram48_run0 0 0 5 7 (-197344644714380) false = box30328_21_gram48_left := by decide +kernel

private def box30328_21_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram48_run0 0 0 5 7 (-197344644714380) true).map Grid.toRows)
private def box30328_21_gram48_right : Option (Grid 12) := box30328_21_gram48_rightRows.map Grid.ofRows
private theorem box30328_21_gram48_right_eq : splitChild? row30328Orientation.signs box30328_21_gram48_run0 0 0 5 7 (-197344644714380) true = box30328_21_gram48_right := by decide +kernel

private def box30328_21_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram48_left.bind (run row30328Orientation.signs 32 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a5876560738653a3726370652063b86073865365326370321063b86073a8538653637063b88653605265b06370865080738753657263726172607274b153b731b772b571a5))).map Grid.toRows)
private def box30328_21_gram49_run0 : Option (Grid 12) := box30328_21_gram49_run0Rows.map Grid.ofRows
private theorem box30328_21_gram49_run0_eq : (box30328_21_gram48_left.bind (run row30328Orientation.signs 32 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a5876560738653a3726370652063b86073865365326370321063b86073a8538653637063b88653605265b06370865080738753657263726172607274b153b731b772b571a5)) = box30328_21_gram49_run0 := by decide +kernel

private def box30328_21_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram49_run0.bind (run row30328Orientation.signs 32 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a587656073))).map Grid.toRows)
private def box30328_21_gram49_run32 : Option (Grid 12) := box30328_21_gram49_run32Rows.map Grid.ofRows
private theorem box30328_21_gram49_run32_eq : (box30328_21_gram49_run0.bind (run row30328Orientation.signs 32 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a587656073)) = box30328_21_gram49_run32 := by decide +kernel

private def box30328_21_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram49_run32.bind (run row30328Orientation.signs 32 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b86587827687657483807386534031))).map Grid.toRows)
private def box30328_21_gram49_run64 : Option (Grid 12) := box30328_21_gram49_run64Rows.map Grid.ofRows
private theorem box30328_21_gram49_run64_eq : (box30328_21_gram49_run32.bind (run row30328Orientation.signs 32 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b86587827687657483807386534031)) = box30328_21_gram49_run64 := by decide +kernel

private def box30328_21_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram49_run64.bind (run row30328Orientation.signs 14 0xa4324271746143616150612064a96587728676856385876565836073))).map Grid.toRows)
private def box30328_21_gram49_run96 : Option (Grid 12) := box30328_21_gram49_run96Rows.map Grid.ofRows
private theorem box30328_21_gram49_run96_eq : (box30328_21_gram49_run64.bind (run row30328Orientation.signs 14 0xa4324271746143616150612064a96587728676856385876565836073)) = box30328_21_gram49_run96 := by decide +kernel

private theorem box30328_21_gram49_run : box30328_21_gram48_left.bind (run row30328Orientation.signs 110 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a5876560738653a3726370652063b86073865365326370321063b86073a8538653637063b88653605265b06370865080738753657263726172607274b153b731b772b571a5) = box30328_21_gram49_run96 :=
  run_from_eq row30328Orientation.signs 32 78 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a5876560738653a3726370652063b86073865365326370321063b86073a8538653637063b88653605265b06370865080738753657263726172607274b153b731b772b571a5 box30328_21_gram49_run0_eq (run_from_eq row30328Orientation.signs 32 46 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a587656073 box30328_21_gram49_run32_eq (run_from_eq row30328Orientation.signs 32 14 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b86587827687657483807386534031 box30328_21_gram49_run64_eq (box30328_21_gram49_run96_eq)))

def box30328_21_gram49 : Tree 12 := .close 110 0xa4324271746143616150612064a96587728676856385876565836073a6538653a2538253a48253824382a37263726072a8328732763285326532a4324271423174808250873071304210321063b8658782768765748380738653403165b0637031708730652063b831768765607386538053a372805265b063706520321063b882b63176807360738653825363706520321063b882b631a5876560738653a3726370652063b86073865365326370321063b86073a8538653637063b88653605265b06370865080738753657263726172607274b153b731b772b571a5
private theorem box30328_21_gram49_checked : box30328_21_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram48_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram49_run (by decide +kernel)

private def box30328_21_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram48_right.bind (run row30328Orientation.signs 31 0x8063805363825382856286526352805260528532653263b882b6658386538253637265b086508230532032108073875360723170721053b731b772b571a5))).map Grid.toRows)
private def box30328_21_gram50_run0 : Option (Grid 12) := box30328_21_gram50_run0Rows.map Grid.ofRows
private theorem box30328_21_gram50_run0_eq : (box30328_21_gram48_right.bind (run row30328Orientation.signs 31 0x8063805363825382856286526352805260528532653263b882b6658386538253637265b086508230532032108073875360723170721053b731b772b571a5)) = box30328_21_gram50_run0 := by decide +kernel

private theorem box30328_21_gram50_run : box30328_21_gram48_right.bind (run row30328Orientation.signs 31 0x8063805363825382856286526352805260528532653263b882b6658386538253637265b086508230532032108073875360723170721053b731b772b571a5) = box30328_21_gram50_run0 :=
  box30328_21_gram50_run0_eq

def box30328_21_gram50 : Tree 12 := .close 31 0x8063805363825382856286526352805260528532653263b882b6658386538253637265b086508230532032108073875360723170721053b731b772b571a5
private theorem box30328_21_gram50_checked : box30328_21_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram48_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram50_run (by decide +kernel)

def box30328_21_gram48 : Tree 12 := .split 27 0x65b043b8b370b250b0736072b052b3a072a0b210b073a372a072b052b271a051b3a032707210b3a771a5a372a172a072327071207210 5 7 (-197344644714380) box30328_21_gram49 box30328_21_gram50
private theorem box30328_21_gram48_checked : box30328_21_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram48_run box30328_21_gram48_left_eq box30328_21_gram48_right_eq box30328_21_gram49_checked box30328_21_gram50_checked

private def box30328_21_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram47_right.bind (run row30328Orientation.signs 32 0x80738052825082768765658380738653873287b032a06370652080b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a0726072865053b772b5605265b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_21_gram51_run0 : Option (Grid 12) := box30328_21_gram51_run0Rows.map Grid.ofRows
private theorem box30328_21_gram51_run0_eq : (box30328_21_gram47_right.bind (run row30328Orientation.signs 32 0x80738052825082768765658380738653873287b032a06370652080b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a0726072865053b772b5605265b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230)) = box30328_21_gram51_run0 := by decide +kernel

private def box30328_21_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram51_run0.bind (run row30328Orientation.signs 24 0x80738052825082768765658380738653873287b032a06370652080b6827660738653a372873232a0873063b882b680b6))).map Grid.toRows)
private def box30328_21_gram51_run32 : Option (Grid 12) := box30328_21_gram51_run32Rows.map Grid.ofRows
private theorem box30328_21_gram51_run32_eq : (box30328_21_gram51_run0.bind (run row30328Orientation.signs 24 0x80738052825082768765658380738653873287b032a06370652080b6827660738653a372873232a0873063b882b680b6)) = box30328_21_gram51_run32 := by decide +kernel

private theorem box30328_21_gram51_run : box30328_21_gram47_right.bind (run row30328Orientation.signs 56 0x80738052825082768765658380738653873287b032a06370652080b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a0726072865053b772b5605265b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230) = box30328_21_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x80738052825082768765658380738653873287b032a06370652080b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a0726072865053b772b5605265b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230 box30328_21_gram51_run0_eq (box30328_21_gram51_run32_eq)

def box30328_21_gram51 : Tree 12 := .close 56 0x80738052825082768765658380738653873287b032a06370652080b6827660738653a372873232a0873063b882b680b68653a37265b032a0637063b8a0726072865053b772b5605265b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a3726372a0726072327072507230
private theorem box30328_21_gram51_checked : box30328_21_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram47_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram51_run (by decide +kernel)

def box30328_21_gram47 : Tree 12 := .split 3 0xb052a0512150 0 7 (104969822908416) box30328_21_gram48 box30328_21_gram51
private theorem box30328_21_gram47_checked : box30328_21_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram43_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram47_run box30328_21_gram47_left_eq box30328_21_gram47_right_eq box30328_21_gram48_checked box30328_21_gram51_checked

def box30328_21_gram43 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (104969822908416) box30328_21_gram44 box30328_21_gram47
private theorem box30328_21_gram43_checked : box30328_21_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram42_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram43_run box30328_21_gram43_left_eq box30328_21_gram43_right_eq box30328_21_gram44_checked box30328_21_gram47_checked

private def box30328_21_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram42_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram52_run0 : Option (Grid 12) := box30328_21_gram52_run0Rows.map Grid.ofRows
private theorem box30328_21_gram52_run0_eq : (box30328_21_gram42_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_21_gram52_run0 := by decide +kernel

private theorem box30328_21_gram52_run : box30328_21_gram42_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_21_gram52_run0 :=
  box30328_21_gram52_run0_eq

private def box30328_21_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram52_run0 0 0 0 5 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram52_left : Option (Grid 12) := box30328_21_gram52_leftRows.map Grid.ofRows
private theorem box30328_21_gram52_left_eq : splitChild? row30328Orientation.signs box30328_21_gram52_run0 0 0 0 5 (104969822908416) false = box30328_21_gram52_left := by decide +kernel

private def box30328_21_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram52_run0 0 0 0 5 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram52_right : Option (Grid 12) := box30328_21_gram52_rightRows.map Grid.ofRows
private theorem box30328_21_gram52_right_eq : splitChild? row30328Orientation.signs box30328_21_gram52_run0 0 0 0 5 (104969822908416) true = box30328_21_gram52_right := by decide +kernel

private def box30328_21_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram52_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_21_gram53_run0 : Option (Grid 12) := box30328_21_gram53_run0Rows.map Grid.ofRows
private theorem box30328_21_gram53_run0_eq : (box30328_21_gram52_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_21_gram53_run0 := by decide +kernel

private theorem box30328_21_gram53_run : box30328_21_gram52_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_21_gram53_run0 :=
  box30328_21_gram53_run0_eq

private def box30328_21_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram53_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram53_left : Option (Grid 12) := box30328_21_gram53_leftRows.map Grid.ofRows
private theorem box30328_21_gram53_left_eq : splitChild? row30328Orientation.signs box30328_21_gram53_run0 0 0 0 7 (104969822908416) false = box30328_21_gram53_left := by decide +kernel

private def box30328_21_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram53_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram53_right : Option (Grid 12) := box30328_21_gram53_rightRows.map Grid.ofRows
private theorem box30328_21_gram53_right_eq : splitChild? row30328Orientation.signs box30328_21_gram53_run0 0 0 0 7 (104969822908416) true = box30328_21_gram53_right := by decide +kernel

private def box30328_21_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram53_left.bind (run row30328Orientation.signs 10 0x70b5b075b073b3a2a372b052b271327071207210))).map Grid.toRows)
private def box30328_21_gram54_run0 : Option (Grid 12) := box30328_21_gram54_run0Rows.map Grid.ofRows
private theorem box30328_21_gram54_run0_eq : (box30328_21_gram53_left.bind (run row30328Orientation.signs 10 0x70b5b075b073b3a2a372b052b271327071207210)) = box30328_21_gram54_run0 := by decide +kernel

private theorem box30328_21_gram54_run : box30328_21_gram53_left.bind (run row30328Orientation.signs 10 0x70b5b075b073b3a2a372b052b271327071207210) = box30328_21_gram54_run0 :=
  box30328_21_gram54_run0_eq

def box30328_21_gram54 : Tree 12 := .close 10 0x70b5b075b073b3a2a372b052b271327071207210
private theorem box30328_21_gram54_checked : box30328_21_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram53_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram54_run (by decide +kernel)

private def box30328_21_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram53_right.bind (run row30328Orientation.signs 32 0xb2656583b273865372536372725165b053707150713053207210321053b7b073317071203120b3107210321031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210))).map Grid.toRows)
private def box30328_21_gram55_run0 : Option (Grid 12) := box30328_21_gram55_run0Rows.map Grid.ofRows
private theorem box30328_21_gram55_run0_eq : (box30328_21_gram53_right.bind (run row30328Orientation.signs 32 0xb2656583b273865372536372725165b053707150713053207210321053b7b073317071203120b3107210321031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210)) = box30328_21_gram55_run0 := by decide +kernel

private def box30328_21_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram55_run0.bind (run row30328Orientation.signs 11 0xb2656583b273865372536372725165b0537071507130))).map Grid.toRows)
private def box30328_21_gram55_run32 : Option (Grid 12) := box30328_21_gram55_run32Rows.map Grid.ofRows
private theorem box30328_21_gram55_run32_eq : (box30328_21_gram55_run0.bind (run row30328Orientation.signs 11 0xb2656583b273865372536372725165b0537071507130)) = box30328_21_gram55_run32 := by decide +kernel

private theorem box30328_21_gram55_run : box30328_21_gram53_right.bind (run row30328Orientation.signs 43 0xb2656583b273865372536372725165b053707150713053207210321053b7b073317071203120b3107210321031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210) = box30328_21_gram55_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0xb2656583b273865372536372725165b053707150713053207210321053b7b073317071203120b3107210321031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210 box30328_21_gram55_run0_eq (box30328_21_gram55_run32_eq)

def box30328_21_gram55 : Tree 12 := .close 43 0xb2656583b273865372536372725165b053707150713053207210321053b7b073317071203120b3107210321031b771a5b0736072b052b3a0a12071203120b210721071a5b073b3a2a372a172a0723270723071207210
private theorem box30328_21_gram55_checked : box30328_21_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram53_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram55_run (by decide +kernel)

def box30328_21_gram53 : Tree 12 := .split 3 0xb052a0512150 0 7 (104969822908416) box30328_21_gram54 box30328_21_gram55
private theorem box30328_21_gram53_checked : box30328_21_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram52_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram53_run box30328_21_gram53_left_eq box30328_21_gram53_right_eq box30328_21_gram54_checked box30328_21_gram55_checked

private def box30328_21_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram52_right.bind (run row30328Orientation.signs 3 0x712072102150))).map Grid.toRows)
private def box30328_21_gram56_run0 : Option (Grid 12) := box30328_21_gram56_run0Rows.map Grid.ofRows
private theorem box30328_21_gram56_run0_eq : (box30328_21_gram52_right.bind (run row30328Orientation.signs 3 0x712072102150)) = box30328_21_gram56_run0 := by decide +kernel

private theorem box30328_21_gram56_run : box30328_21_gram52_right.bind (run row30328Orientation.signs 3 0x712072102150) = box30328_21_gram56_run0 :=
  box30328_21_gram56_run0_eq

private def box30328_21_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram56_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram56_left : Option (Grid 12) := box30328_21_gram56_leftRows.map Grid.ofRows
private theorem box30328_21_gram56_left_eq : splitChild? row30328Orientation.signs box30328_21_gram56_run0 0 0 0 7 (104969822908416) false = box30328_21_gram56_left := by decide +kernel

private def box30328_21_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram56_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram56_right : Option (Grid 12) := box30328_21_gram56_rightRows.map Grid.ofRows
private theorem box30328_21_gram56_right_eq : splitChild? row30328Orientation.signs box30328_21_gram56_run0 0 0 0 7 (104969822908416) true = box30328_21_gram56_right := by decide +kernel

private def box30328_21_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram56_left.bind (run row30328Orientation.signs 32 0x8276875386538253725363726352537082305320321053b7807365b0b3703170b31031726072b071327072b571a5b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_21_gram57_run0 : Option (Grid 12) := box30328_21_gram57_run0Rows.map Grid.ofRows
private theorem box30328_21_gram57_run0_eq : (box30328_21_gram56_left.bind (run row30328Orientation.signs 32 0x8276875386538253725363726352537082305320321053b7807365b0b3703170b31031726072b071327072b571a5b073b3a2a372a172b052b271327071207210)) = box30328_21_gram57_run0 := by decide +kernel

private theorem box30328_21_gram57_run : box30328_21_gram56_left.bind (run row30328Orientation.signs 32 0x8276875386538253725363726352537082305320321053b7807365b0b3703170b31031726072b071327072b571a5b073b3a2a372a172b052b271327071207210) = box30328_21_gram57_run0 :=
  box30328_21_gram57_run0_eq

def box30328_21_gram57 : Tree 12 := .close 32 0x8276875386538253725363726352537082305320321053b7807365b0b3703170b31031726072b071327072b571a5b073b3a2a372a172b052b271327071207210
private theorem box30328_21_gram57_checked : box30328_21_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram57_run (by decide +kernel)

private def box30328_21_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram56_right.bind (run row30328Orientation.signs 32 0x653263b865838653637286505320321065b0315053b731b7b073b3a0721071a5a372a0726072b052a05132705320a1207120b210721071a5b0738073b3a26572a372a172a07232707230))).map Grid.toRows)
private def box30328_21_gram58_run0 : Option (Grid 12) := box30328_21_gram58_run0Rows.map Grid.ofRows
private theorem box30328_21_gram58_run0_eq : (box30328_21_gram56_right.bind (run row30328Orientation.signs 32 0x653263b865838653637286505320321065b0315053b731b7b073b3a0721071a5a372a0726072b052a05132705320a1207120b210721071a5b0738073b3a26572a372a172a07232707230)) = box30328_21_gram58_run0 := by decide +kernel

private def box30328_21_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram58_run0.bind (run row30328Orientation.signs 5 0x653263b8658386536372))).map Grid.toRows)
private def box30328_21_gram58_run32 : Option (Grid 12) := box30328_21_gram58_run32Rows.map Grid.ofRows
private theorem box30328_21_gram58_run32_eq : (box30328_21_gram58_run0.bind (run row30328Orientation.signs 5 0x653263b8658386536372)) = box30328_21_gram58_run32 := by decide +kernel

private theorem box30328_21_gram58_run : box30328_21_gram56_right.bind (run row30328Orientation.signs 37 0x653263b865838653637286505320321065b0315053b731b7b073b3a0721071a5a372a0726072b052a05132705320a1207120b210721071a5b0738073b3a26572a372a172a07232707230) = box30328_21_gram58_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x653263b865838653637286505320321065b0315053b731b7b073b3a0721071a5a372a0726072b052a05132705320a1207120b210721071a5b0738073b3a26572a372a172a07232707230 box30328_21_gram58_run0_eq (box30328_21_gram58_run32_eq)

def box30328_21_gram58 : Tree 12 := .close 37 0x653263b865838653637286505320321065b0315053b731b7b073b3a0721071a5a372a0726072b052a05132705320a1207120b210721071a5b0738073b3a26572a372a172a07232707230
private theorem box30328_21_gram58_checked : box30328_21_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram58_run (by decide +kernel)

def box30328_21_gram56 : Tree 12 := .split 3 0x712072102150 0 7 (104969822908416) box30328_21_gram57 box30328_21_gram58
private theorem box30328_21_gram56_checked : box30328_21_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram52_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram56_run box30328_21_gram56_left_eq box30328_21_gram56_right_eq box30328_21_gram57_checked box30328_21_gram58_checked

def box30328_21_gram52 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (104969822908416) box30328_21_gram53 box30328_21_gram56
private theorem box30328_21_gram52_checked : box30328_21_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram42_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram52_run box30328_21_gram52_left_eq box30328_21_gram52_right_eq box30328_21_gram53_checked box30328_21_gram56_checked

def box30328_21_gram42 : Tree 12 := .split 1 0x7230 5 7 (-186837611313986) box30328_21_gram43 box30328_21_gram52
private theorem box30328_21_gram42_checked : box30328_21_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram32_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram42_run box30328_21_gram42_left_eq box30328_21_gram42_right_eq box30328_21_gram43_checked box30328_21_gram52_checked

def box30328_21_gram32 : Tree 12 := .split 2 0x31202150 0 7 (93538505663265) box30328_21_gram33 box30328_21_gram42
theorem box30328_21_gram32_checked : box30328_21_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram12_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram32_run box30328_21_gram32_left_eq box30328_21_gram32_right_eq box30328_21_gram33_checked box30328_21_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
