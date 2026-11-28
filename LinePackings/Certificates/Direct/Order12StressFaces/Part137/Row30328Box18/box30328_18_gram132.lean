module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_18_gram132_run : box30328_18_gram131_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram131_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram131_left

private def box30328_18_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram131_left 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram132_left : Option (Grid 12) := box30328_18_gram132_leftRows.map Grid.ofRows
private theorem box30328_18_gram132_left_eq : splitChild? row30328Orientation.signs box30328_18_gram131_left 0 0 5 7 (-185923450892641) false = box30328_18_gram132_left := by decide +kernel

private def box30328_18_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram131_left 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram132_right : Option (Grid 12) := box30328_18_gram132_rightRows.map Grid.ofRows
private theorem box30328_18_gram132_right_eq : splitChild? row30328Orientation.signs box30328_18_gram131_left 0 0 5 7 (-185923450892641) true = box30328_18_gram132_right := by decide +kernel

private def box30328_18_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram132_left.bind (run row30328Orientation.signs 32 0xb3a0a37272a032a0ba70a372a072b071a05172a032a072b571a5b073a372a172a0726072b052b271a05171b0b3a072a0a370327072b5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram133_run0 : Option (Grid 12) := box30328_18_gram133_run0Rows.map Grid.ofRows
private theorem box30328_18_gram133_run0_eq : (box30328_18_gram132_left.bind (run row30328Orientation.signs 32 0xb3a0a37272a032a0ba70a372a072b071a05172a032a072b571a5b073a372a172a0726072b052b271a05171b0b3a072a0a370327072b5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_18_gram133_run0 := by decide +kernel

private def box30328_18_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram133_run0.bind (run row30328Orientation.signs 10 0xb3a0a37272a032a0ba70a372a072b071a05172a0))).map Grid.toRows)
private def box30328_18_gram133_run32 : Option (Grid 12) := box30328_18_gram133_run32Rows.map Grid.ofRows
private theorem box30328_18_gram133_run32_eq : (box30328_18_gram133_run0.bind (run row30328Orientation.signs 10 0xb3a0a37272a032a0ba70a372a072b071a05172a0)) = box30328_18_gram133_run32 := by decide +kernel

private theorem box30328_18_gram133_run : box30328_18_gram132_left.bind (run row30328Orientation.signs 42 0xb3a0a37272a032a0ba70a372a072b071a05172a032a072b571a5b073a372a172a0726072b052b271a05171b0b3a072a0a370327072b5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_18_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xb3a0a37272a032a0ba70a372a072b071a05172a032a072b571a5b073a372a172a0726072b052b271a05171b0b3a072a0a370327072b5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_18_gram133_run0_eq (box30328_18_gram133_run32_eq)

private def box30328_18_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram133_run32 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram133_left : Option (Grid 12) := box30328_18_gram133_leftRows.map Grid.ofRows
private theorem box30328_18_gram133_left_eq : splitChild? row30328Orientation.signs box30328_18_gram133_run32 0 0 0 5 (126806222895172) false = box30328_18_gram133_left := by decide +kernel

private def box30328_18_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram133_run32 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram133_right : Option (Grid 12) := box30328_18_gram133_rightRows.map Grid.ofRows
private theorem box30328_18_gram133_right_eq : splitChild? row30328Orientation.signs box30328_18_gram133_run32 0 0 0 5 (126806222895172) true = box30328_18_gram133_right := by decide +kernel

private def box30328_18_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram133_left.bind (run row30328Orientation.signs 13 0x43b831b7a8b565a2b07171b0a670b37031204210b052a0512150))).map Grid.toRows)
private def box30328_18_gram134_run0 : Option (Grid 12) := box30328_18_gram134_run0Rows.map Grid.ofRows
private theorem box30328_18_gram134_run0_eq : (box30328_18_gram133_left.bind (run row30328Orientation.signs 13 0x43b831b7a8b565a2b07171b0a670b37031204210b052a0512150)) = box30328_18_gram134_run0 := by decide +kernel

private theorem box30328_18_gram134_run : box30328_18_gram133_left.bind (run row30328Orientation.signs 13 0x43b831b7a8b565a2b07171b0a670b37031204210b052a0512150) = box30328_18_gram134_run0 :=
  box30328_18_gram134_run0_eq

private def box30328_18_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram134_run0 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram134_left : Option (Grid 12) := box30328_18_gram134_leftRows.map Grid.ofRows
private theorem box30328_18_gram134_left_eq : splitChild? row30328Orientation.signs box30328_18_gram134_run0 0 0 0 7 (80811193547057) false = box30328_18_gram134_left := by decide +kernel

private def box30328_18_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram134_run0 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram134_right : Option (Grid 12) := box30328_18_gram134_rightRows.map Grid.ofRows
private theorem box30328_18_gram134_right_eq : splitChild? row30328Orientation.signs box30328_18_gram134_run0 0 0 0 7 (80811193547057) true = box30328_18_gram134_right := by decide +kernel

private def box30328_18_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram134_left.bind (run row30328Orientation.signs 32 0x42a34263436164314231317064a963b843b8865363726172a4324271a6b076b065b071b072a0b4107410321053b7a372a0726072b071403132a0ba70b370a270b170317071207210))).map Grid.toRows)
private def box30328_18_gram135_run0 : Option (Grid 12) := box30328_18_gram135_run0Rows.map Grid.ofRows
private theorem box30328_18_gram135_run0_eq : (box30328_18_gram134_left.bind (run row30328Orientation.signs 32 0x42a34263436164314231317064a963b843b8865363726172a4324271a6b076b065b071b072a0b4107410321053b7a372a0726072b071403132a0ba70b370a270b170317071207210)) = box30328_18_gram135_run0 := by decide +kernel

private def box30328_18_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram135_run0.bind (run row30328Orientation.signs 4 0x42a3426343616431))).map Grid.toRows)
private def box30328_18_gram135_run32 : Option (Grid 12) := box30328_18_gram135_run32Rows.map Grid.ofRows
private theorem box30328_18_gram135_run32_eq : (box30328_18_gram135_run0.bind (run row30328Orientation.signs 4 0x42a3426343616431)) = box30328_18_gram135_run32 := by decide +kernel

private theorem box30328_18_gram135_run : box30328_18_gram134_left.bind (run row30328Orientation.signs 36 0x42a34263436164314231317064a963b843b8865363726172a4324271a6b076b065b071b072a0b4107410321053b7a372a0726072b071403132a0ba70b370a270b170317071207210) = box30328_18_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x42a34263436164314231317064a963b843b8865363726172a4324271a6b076b065b071b072a0b4107410321053b7a372a0726072b071403132a0ba70b370a270b170317071207210 box30328_18_gram135_run0_eq (box30328_18_gram135_run32_eq)

def box30328_18_gram135 : Tree 12 := .close 36 0x42a34263436164314231317064a963b843b8865363726172a4324271a6b076b065b071b072a0b4107410321053b7a372a0726072b071403132a0ba70b370a270b170317071207210
private theorem box30328_18_gram135_checked : box30328_18_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram135_run (by decide +kernel)

private def box30328_18_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram134_right.bind (run row30328Orientation.signs 10 0x607272a0a853a253a372321053b787b3b3703170))).map Grid.toRows)
private def box30328_18_gram136_run0 : Option (Grid 12) := box30328_18_gram136_run0Rows.map Grid.ofRows
private theorem box30328_18_gram136_run0_eq : (box30328_18_gram134_right.bind (run row30328Orientation.signs 10 0x607272a0a853a253a372321053b787b3b3703170)) = box30328_18_gram136_run0 := by decide +kernel

private theorem box30328_18_gram136_run : box30328_18_gram134_right.bind (run row30328Orientation.signs 10 0x607272a0a853a253a372321053b787b3b3703170) = box30328_18_gram136_run0 :=
  box30328_18_gram136_run0_eq

private def box30328_18_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram136_run0 0 0 5 7 (-196610487573508) false).map Grid.toRows)
private def box30328_18_gram136_left : Option (Grid 12) := box30328_18_gram136_leftRows.map Grid.ofRows
private theorem box30328_18_gram136_left_eq : splitChild? row30328Orientation.signs box30328_18_gram136_run0 0 0 5 7 (-196610487573508) false = box30328_18_gram136_left := by decide +kernel

private def box30328_18_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram136_run0 0 0 5 7 (-196610487573508) true).map Grid.toRows)
private def box30328_18_gram136_right : Option (Grid 12) := box30328_18_gram136_rightRows.map Grid.ofRows
private theorem box30328_18_gram136_right_eq : splitChild? row30328Orientation.signs box30328_18_gram136_run0 0 0 5 7 (-196610487573508) true = box30328_18_gram136_right := by decide +kernel

private def box30328_18_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram136_left.bind (run row30328Orientation.signs 32 0x6321316061a963b891848653538298726372917261728762815260528732a632763285326532813271b0a12063b882b692a665838653a253825397a2a672a3726372b071a6b065b071b072a0321063b892a6867382738753a253a672a3726372a0726072b071a6b0317053b772b571a5ba75))).map Grid.toRows)
private def box30328_18_gram137_run0 : Option (Grid 12) := box30328_18_gram137_run0Rows.map Grid.ofRows
private theorem box30328_18_gram137_run0_eq : (box30328_18_gram136_left.bind (run row30328Orientation.signs 32 0x6321316061a963b891848653538298726372917261728762815260528732a632763285326532813271b0a12063b882b692a665838653a253825397a2a672a3726372b071a6b065b071b072a0321063b892a6867382738753a253a672a3726372a0726072b071a6b0317053b772b571a5ba75)) = box30328_18_gram137_run0 := by decide +kernel

private def box30328_18_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram137_run0.bind (run row30328Orientation.signs 25 0x6321316061a963b891848653538298726372917261728762815260528732a632763285326532813271b0a12063b882b692a6))).map Grid.toRows)
private def box30328_18_gram137_run32 : Option (Grid 12) := box30328_18_gram137_run32Rows.map Grid.ofRows
private theorem box30328_18_gram137_run32_eq : (box30328_18_gram137_run0.bind (run row30328Orientation.signs 25 0x6321316061a963b891848653538298726372917261728762815260528732a632763285326532813271b0a12063b882b692a6)) = box30328_18_gram137_run32 := by decide +kernel

private theorem box30328_18_gram137_run : box30328_18_gram136_left.bind (run row30328Orientation.signs 57 0x6321316061a963b891848653538298726372917261728762815260528732a632763285326532813271b0a12063b882b692a665838653a253825397a2a672a3726372b071a6b065b071b072a0321063b892a6867382738753a253a672a3726372a0726072b071a6b0317053b772b571a5ba75) = box30328_18_gram137_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x6321316061a963b891848653538298726372917261728762815260528732a632763285326532813271b0a12063b882b692a665838653a253825397a2a672a3726372b071a6b065b071b072a0321063b892a6867382738753a253a672a3726372a0726072b071a6b0317053b772b571a5ba75 box30328_18_gram137_run0_eq (box30328_18_gram137_run32_eq)

def box30328_18_gram137 : Tree 12 := .close 57 0x6321316061a963b891848653538298726372917261728762815260528732a632763285326532813271b0a12063b882b692a665838653a253825397a2a672a3726372b071a6b065b071b072a0321063b892a6867382738753a253a672a3726372a0726072b071a6b0317053b772b571a5ba75
private theorem box30328_18_gram137_checked : box30328_18_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram136_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram137_run (by decide +kernel)

private def box30328_18_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram136_right.bind (run row30328Orientation.signs 22 0x86535362635285326532321063b882b6b275658386536572637265b03170721086ba53b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_18_gram138_run0 : Option (Grid 12) := box30328_18_gram138_run0Rows.map Grid.ofRows
private theorem box30328_18_gram138_run0_eq : (box30328_18_gram136_right.bind (run row30328Orientation.signs 22 0x86535362635285326532321063b882b6b275658386536572637265b03170721086ba53b7b0a772b571a5ba75)) = box30328_18_gram138_run0 := by decide +kernel

private theorem box30328_18_gram138_run : box30328_18_gram136_right.bind (run row30328Orientation.signs 22 0x86535362635285326532321063b882b6b275658386536572637265b03170721086ba53b7b0a772b571a5ba75) = box30328_18_gram138_run0 :=
  box30328_18_gram138_run0_eq

def box30328_18_gram138 : Tree 12 := .close 22 0x86535362635285326532321063b882b6b275658386536572637265b03170721086ba53b7b0a772b571a5ba75
private theorem box30328_18_gram138_checked : box30328_18_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram136_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram138_run (by decide +kernel)

def box30328_18_gram136 : Tree 12 := .split 10 0x607272a0a853a253a372321053b787b3b3703170 5 7 (-196610487573508) box30328_18_gram137 box30328_18_gram138
private theorem box30328_18_gram136_checked : box30328_18_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram136_run box30328_18_gram136_left_eq box30328_18_gram136_right_eq box30328_18_gram137_checked box30328_18_gram138_checked

def box30328_18_gram134 : Tree 12 := .split 13 0x43b831b7a8b565a2b07171b0a670b37031204210b052a0512150 0 7 (80811193547057) box30328_18_gram135 box30328_18_gram136
private theorem box30328_18_gram134_checked : box30328_18_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram134_run box30328_18_gram134_left_eq box30328_18_gram134_right_eq box30328_18_gram135_checked box30328_18_gram136_checked

private def box30328_18_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram133_right.bind (run row30328Orientation.signs 10 0x31b7a8b56072b07171b0ba70b0524251a0512150))).map Grid.toRows)
private def box30328_18_gram139_run0 : Option (Grid 12) := box30328_18_gram139_run0Rows.map Grid.ofRows
private theorem box30328_18_gram139_run0_eq : (box30328_18_gram133_right.bind (run row30328Orientation.signs 10 0x31b7a8b56072b07171b0ba70b0524251a0512150)) = box30328_18_gram139_run0 := by decide +kernel

private theorem box30328_18_gram139_run : box30328_18_gram133_right.bind (run row30328Orientation.signs 10 0x31b7a8b56072b07171b0ba70b0524251a0512150) = box30328_18_gram139_run0 :=
  box30328_18_gram139_run0_eq

private def box30328_18_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram139_run0 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram139_left : Option (Grid 12) := box30328_18_gram139_leftRows.map Grid.ofRows
private theorem box30328_18_gram139_left_eq : splitChild? row30328Orientation.signs box30328_18_gram139_run0 0 0 0 7 (80811193547057) false = box30328_18_gram139_left := by decide +kernel

private def box30328_18_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram139_run0 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram139_right : Option (Grid 12) := box30328_18_gram139_rightRows.map Grid.ofRows
private theorem box30328_18_gram139_right_eq : splitChild? row30328Orientation.signs box30328_18_gram139_run0 0 0 0 7 (80811193547057) true = box30328_18_gram139_right := by decide +kernel

private def box30328_18_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram139_left.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873287b0a6b076b0a1b071b097a082b680b692a6865390a2a6726372a0726072a6b076b065b0b2a072a05310321053b792a6a672a0726072b071a6b071b0ba70b370a270b17031707210))).map Grid.toRows)
private def box30328_18_gram140_run0 : Option (Grid 12) := box30328_18_gram140_run0Rows.map Grid.ofRows
private theorem box30328_18_gram140_run0_eq : (box30328_18_gram139_left.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873287b0a6b076b0a1b071b097a082b680b692a6865390a2a6726372a0726072a6b076b065b0b2a072a05310321053b792a6a672a0726072b071a6b071b0ba70b370a270b17031707210)) = box30328_18_gram140_run0 := by decide +kernel

private def box30328_18_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram140_run0.bind (run row30328Orientation.signs 11 0x61a991849872917281726172873287b0a6b076b0a1b0))).map Grid.toRows)
private def box30328_18_gram140_run32 : Option (Grid 12) := box30328_18_gram140_run32Rows.map Grid.ofRows
private theorem box30328_18_gram140_run32_eq : (box30328_18_gram140_run0.bind (run row30328Orientation.signs 11 0x61a991849872917281726172873287b0a6b076b0a1b0)) = box30328_18_gram140_run32 := by decide +kernel

private theorem box30328_18_gram140_run : box30328_18_gram139_left.bind (run row30328Orientation.signs 43 0x61a991849872917281726172873287b0a6b076b0a1b071b097a082b680b692a6865390a2a6726372a0726072a6b076b065b0b2a072a05310321053b792a6a672a0726072b071a6b071b0ba70b370a270b17031707210) = box30328_18_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x61a991849872917281726172873287b0a6b076b0a1b071b097a082b680b692a6865390a2a6726372a0726072a6b076b065b0b2a072a05310321053b792a6a672a0726072b071a6b071b0ba70b370a270b17031707210 box30328_18_gram140_run0_eq (box30328_18_gram140_run32_eq)

def box30328_18_gram140 : Tree 12 := .close 43 0x61a991849872917281726172873287b0a6b076b0a1b071b097a082b680b692a6865390a2a6726372a0726072a6b076b065b0b2a072a05310321053b792a6a672a0726072b071a6b071b0ba70b370a270b17031707210
private theorem box30328_18_gram140_checked : box30328_18_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram140_run (by decide +kernel)

private def box30328_18_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram139_right.bind (run row30328Orientation.signs 11 0xa853a3726072a6b072a05310321053b787b3b3703170))).map Grid.toRows)
private def box30328_18_gram141_run0 : Option (Grid 12) := box30328_18_gram141_run0Rows.map Grid.ofRows
private theorem box30328_18_gram141_run0_eq : (box30328_18_gram139_right.bind (run row30328Orientation.signs 11 0xa853a3726072a6b072a05310321053b787b3b3703170)) = box30328_18_gram141_run0 := by decide +kernel

private theorem box30328_18_gram141_run : box30328_18_gram139_right.bind (run row30328Orientation.signs 11 0xa853a3726072a6b072a05310321053b787b3b3703170) = box30328_18_gram141_run0 :=
  box30328_18_gram141_run0_eq

private def box30328_18_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram141_run0 0 0 5 7 (-196610487573508) false).map Grid.toRows)
private def box30328_18_gram141_left : Option (Grid 12) := box30328_18_gram141_leftRows.map Grid.ofRows
private theorem box30328_18_gram141_left_eq : splitChild? row30328Orientation.signs box30328_18_gram141_run0 0 0 5 7 (-196610487573508) false = box30328_18_gram141_left := by decide +kernel

private def box30328_18_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram141_run0 0 0 5 7 (-196610487573508) true).map Grid.toRows)
private def box30328_18_gram141_right : Option (Grid 12) := box30328_18_gram141_rightRows.map Grid.ofRows
private theorem box30328_18_gram141_right_eq : splitChild? row30328Orientation.signs box30328_18_gram141_run0 0 0 5 7 (-196610487573508) true = box30328_18_gram141_right := by decide +kernel

private def box30328_18_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram141_left.bind (run row30328Orientation.signs 32 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a37263726072a6b065b072a031505310321063b853b792a6a253a672a372607274b1a6b0a1b071b065a072a0b370317086ba53b772b5a0b571a5b0a5ba7582738753))).map Grid.toRows)
private def box30328_18_gram142_run0 : Option (Grid 12) := box30328_18_gram142_run0Rows.map Grid.ofRows
private theorem box30328_18_gram142_run0_eq : (box30328_18_gram141_left.bind (run row30328Orientation.signs 32 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a37263726072a6b065b072a031505310321063b853b792a6a253a672a372607274b1a6b0a1b071b065a072a0b370317086ba53b772b5a0b571a5b0a5ba7582738753)) = box30328_18_gram142_run0 := by decide +kernel

private def box30328_18_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram142_run0.bind (run row30328Orientation.signs 32 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a372))).map Grid.toRows)
private def box30328_18_gram142_run32 : Option (Grid 12) := box30328_18_gram142_run32Rows.map Grid.ofRows
private theorem box30328_18_gram142_run32_eq : (box30328_18_gram142_run0.bind (run row30328Orientation.signs 32 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a372)) = box30328_18_gram142_run32 := by decide +kernel

private def box30328_18_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram142_run32.bind (run row30328Orientation.signs 22 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a6))).map Grid.toRows)
private def box30328_18_gram142_run64 : Option (Grid 12) := box30328_18_gram142_run64Rows.map Grid.ofRows
private theorem box30328_18_gram142_run64_eq : (box30328_18_gram142_run32.bind (run row30328Orientation.signs 22 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a6)) = box30328_18_gram142_run64 := by decide +kernel

private theorem box30328_18_gram142_run : box30328_18_gram141_left.bind (run row30328Orientation.signs 86 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a37263726072a6b065b072a031505310321063b853b792a6a253a672a372607274b1a6b0a1b071b065a072a0b370317086ba53b772b5a0b571a5b0a5ba7582738753) = box30328_18_gram142_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a37263726072a6b065b072a031505310321063b853b792a6a253a672a372607274b1a6b0a1b071b065a072a0b370317086ba53b772b5a0b571a5b0a5ba7582738753 box30328_18_gram142_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a372 box30328_18_gram142_run32_eq (box30328_18_gram142_run64_eq))

def box30328_18_gram142 : Tree 12 := .close 86 0x9163914393a243924382a372937263726172936231627632927142719761726174803160873061a963b892a68276918474838073a25397a29872a6728672a37291726172876280526052873281324031a6b072a0813043b882b680b692a665838653a253825397a2a672a37263726072a6b065b072a031505310321063b853b792a6a253a672a372607274b1a6b0a1b071b065a072a0b370317086ba53b772b5a0b571a5b0a5ba7582738753
private theorem box30328_18_gram142_checked : box30328_18_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram142_run (by decide +kernel)

private def box30328_18_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram141_right.bind (run row30328Orientation.signs 32 0x86536382856253628652635285326532321063b831b782b6658386538253637265b071b072a05310321063b8867382738753a253a3726372a0726072b071a270317053b772b571a5))).map Grid.toRows)
private def box30328_18_gram143_run0 : Option (Grid 12) := box30328_18_gram143_run0Rows.map Grid.ofRows
private theorem box30328_18_gram143_run0_eq : (box30328_18_gram141_right.bind (run row30328Orientation.signs 32 0x86536382856253628652635285326532321063b831b782b6658386538253637265b071b072a05310321063b8867382738753a253a3726372a0726072b071a270317053b772b571a5)) = box30328_18_gram143_run0 := by decide +kernel

private def box30328_18_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram143_run0.bind (run row30328Orientation.signs 4 0x8653638285625362))).map Grid.toRows)
private def box30328_18_gram143_run32 : Option (Grid 12) := box30328_18_gram143_run32Rows.map Grid.ofRows
private theorem box30328_18_gram143_run32_eq : (box30328_18_gram143_run0.bind (run row30328Orientation.signs 4 0x8653638285625362)) = box30328_18_gram143_run32 := by decide +kernel

private theorem box30328_18_gram143_run : box30328_18_gram141_right.bind (run row30328Orientation.signs 36 0x86536382856253628652635285326532321063b831b782b6658386538253637265b071b072a05310321063b8867382738753a253a3726372a0726072b071a270317053b772b571a5) = box30328_18_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x86536382856253628652635285326532321063b831b782b6658386538253637265b071b072a05310321063b8867382738753a253a3726372a0726072b071a270317053b772b571a5 box30328_18_gram143_run0_eq (box30328_18_gram143_run32_eq)

def box30328_18_gram143 : Tree 12 := .close 36 0x86536382856253628652635285326532321063b831b782b6658386538253637265b071b072a05310321063b8867382738753a253a3726372a0726072b071a270317053b772b571a5
private theorem box30328_18_gram143_checked : box30328_18_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram143_run (by decide +kernel)

def box30328_18_gram141 : Tree 12 := .split 11 0xa853a3726072a6b072a05310321053b787b3b3703170 5 7 (-196610487573508) box30328_18_gram142 box30328_18_gram143
private theorem box30328_18_gram141_checked : box30328_18_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram139_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram141_run box30328_18_gram141_left_eq box30328_18_gram141_right_eq box30328_18_gram142_checked box30328_18_gram143_checked

def box30328_18_gram139 : Tree 12 := .split 10 0x31b7a8b56072b07171b0ba70b0524251a0512150 0 7 (80811193547057) box30328_18_gram140 box30328_18_gram141
private theorem box30328_18_gram139_checked : box30328_18_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram139_run box30328_18_gram139_left_eq box30328_18_gram139_right_eq box30328_18_gram140_checked box30328_18_gram141_checked

def box30328_18_gram133 : Tree 12 := .split 42 0xb3a0a37272a032a0ba70a372a072b071a05172a032a072b571a5b073a372a172a0726072b052b271a05171b0b3a072a0a370327072b5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (126806222895172) box30328_18_gram134 box30328_18_gram139
private theorem box30328_18_gram133_checked : box30328_18_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram133_run box30328_18_gram133_left_eq box30328_18_gram133_right_eq box30328_18_gram134_checked box30328_18_gram139_checked

private def box30328_18_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram132_right.bind (run row30328Orientation.signs 32 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0b3a072a032a0ba70a370a270b170217072b571a5a172a072b052b271b071a05171b0a1207210b0a771a5a172a072b052a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_18_gram144_run0 : Option (Grid 12) := box30328_18_gram144_run0Rows.map Grid.ofRows
private theorem box30328_18_gram144_run0_eq : (box30328_18_gram132_right.bind (run row30328Orientation.signs 32 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0b3a072a032a0ba70a370a270b170217072b571a5a172a072b052b271b071a05171b0a1207210b0a771a5a172a072b052a0517120721072b5a1b5b2a571a5ba75)) = box30328_18_gram144_run0 := by decide +kernel

private def box30328_18_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram144_run0.bind (run row30328Orientation.signs 32 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0))).map Grid.toRows)
private def box30328_18_gram144_run32 : Option (Grid 12) := box30328_18_gram144_run32Rows.map Grid.ofRows
private theorem box30328_18_gram144_run32_eq : (box30328_18_gram144_run0.bind (run row30328Orientation.signs 32 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0)) = box30328_18_gram144_run32 := by decide +kernel

private def box30328_18_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram144_run32.bind (run row30328Orientation.signs 4 0x9184987291728732))).map Grid.toRows)
private def box30328_18_gram144_run64 : Option (Grid 12) := box30328_18_gram144_run64Rows.map Grid.ofRows
private theorem box30328_18_gram144_run64_eq : (box30328_18_gram144_run32.bind (run row30328Orientation.signs 4 0x9184987291728732)) = box30328_18_gram144_run64 := by decide +kernel

private theorem box30328_18_gram144_run : box30328_18_gram132_right.bind (run row30328Orientation.signs 68 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0b3a072a032a0ba70a370a270b170217072b571a5a172a072b052b271b071a05171b0a1207210b0a771a5a172a072b052a0517120721072b5a1b5b2a571a5ba75) = box30328_18_gram144_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0b3a072a032a0ba70a370a270b170217072b571a5a172a072b052b271b071a05171b0a1207210b0a771a5a172a072b052a0517120721072b5a1b5b2a571a5ba75 box30328_18_gram144_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0 box30328_18_gram144_run32_eq (box30328_18_gram144_run64_eq))

def box30328_18_gram144 : Tree 12 := .close 68 0x9184987291728732813082b680b692a682738653a25397a263a2a37272a05310321053b731b792a686b58765a6b065b071b0b37063703170a672657263723172a0726072b07171b0b3a072a032a0ba70a370a270b170217072b571a5a172a072b052b271b071a05171b0a1207210b0a771a5a172a072b052a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_18_gram144_checked : box30328_18_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram132_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram144_run (by decide +kernel)

def box30328_18_gram132 : Tree 12 := .split 0 0x0 5 7 (-185923450892641) box30328_18_gram133 box30328_18_gram144
theorem box30328_18_gram132_checked : box30328_18_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram131_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram132_run box30328_18_gram132_left_eq box30328_18_gram132_right_eq box30328_18_gram133_checked box30328_18_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
