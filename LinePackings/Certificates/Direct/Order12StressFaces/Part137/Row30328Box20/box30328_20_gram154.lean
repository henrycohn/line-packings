module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_20_gram154_run : box30328_20_gram153_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram153_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram153_left

private def box30328_20_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram153_left 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram154_left : Option (Grid 12) := box30328_20_gram154_leftRows.map Grid.ofRows
private theorem box30328_20_gram154_left_eq : splitChild? row30328Orientation.signs box30328_20_gram153_left 0 0 5 7 (-186531036850064) false = box30328_20_gram154_left := by decide +kernel

private def box30328_20_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram153_left 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram154_right : Option (Grid 12) := box30328_20_gram154_rightRows.map Grid.ofRows
private theorem box30328_20_gram154_right_eq : splitChild? row30328Orientation.signs box30328_20_gram153_left 0 0 5 7 (-186531036850064) true = box30328_20_gram154_right := by decide +kernel

private def box30328_20_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram154_left.bind (run row30328Orientation.signs 32 0xa37232a0a372a072b07172a032a071a5b073a372a172a072a051b3a072a0a370327072b5a172b271a05171b072a072b571a5b0a5a172a072b052b271a05171b072a072b571a5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram155_run0 : Option (Grid 12) := box30328_20_gram155_run0Rows.map Grid.ofRows
private theorem box30328_20_gram155_run0_eq : (box30328_20_gram154_left.bind (run row30328Orientation.signs 32 0xa37232a0a372a072b07172a032a071a5b073a372a172a072a051b3a072a0a370327072b5a172b271a05171b072a072b571a5b0a5a172a072b052b271a05171b072a072b571a5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_20_gram155_run0 := by decide +kernel

private def box30328_20_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram155_run0.bind (run row30328Orientation.signs 18 0xa37232a0a372a072b07172a032a071a5b073a372a172a072a051b3a072a0a370327072b5))).map Grid.toRows)
private def box30328_20_gram155_run32 : Option (Grid 12) := box30328_20_gram155_run32Rows.map Grid.ofRows
private theorem box30328_20_gram155_run32_eq : (box30328_20_gram155_run0.bind (run row30328Orientation.signs 18 0xa37232a0a372a072b07172a032a071a5b073a372a172a072a051b3a072a0a370327072b5)) = box30328_20_gram155_run32 := by decide +kernel

private theorem box30328_20_gram155_run : box30328_20_gram154_left.bind (run row30328Orientation.signs 50 0xa37232a0a372a072b07172a032a071a5b073a372a172a072a051b3a072a0a370327072b5a172b271a05171b072a072b571a5b0a5a172a072b052b271a05171b072a072b571a5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_20_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xa37232a0a372a072b07172a032a071a5b073a372a172a072a051b3a072a0a370327072b5a172b271a05171b072a072b571a5b0a5a172a072b052b271a05171b072a072b571a5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_20_gram155_run0_eq (box30328_20_gram155_run32_eq)

private def box30328_20_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram155_run32 0 0 0 5 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram155_left : Option (Grid 12) := box30328_20_gram155_leftRows.map Grid.ofRows
private theorem box30328_20_gram155_left_eq : splitChild? row30328Orientation.signs box30328_20_gram155_run32 0 0 0 5 (127490167093844) false = box30328_20_gram155_left := by decide +kernel

private def box30328_20_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram155_run32 0 0 0 5 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram155_right : Option (Grid 12) := box30328_20_gram155_rightRows.map Grid.ofRows
private theorem box30328_20_gram155_right_eq : splitChild? row30328Orientation.signs box30328_20_gram155_run32 0 0 0 5 (127490167093844) true = box30328_20_gram155_right := by decide +kernel

private def box30328_20_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram155_left.bind (run row30328Orientation.signs 20 0x43b8b3706072b07171b072a031b7a8b5b07171b0b07171b0b3a0ba703120a372b052a05132a02150))).map Grid.toRows)
private def box30328_20_gram156_run0 : Option (Grid 12) := box30328_20_gram156_run0Rows.map Grid.ofRows
private theorem box30328_20_gram156_run0_eq : (box30328_20_gram155_left.bind (run row30328Orientation.signs 20 0x43b8b3706072b07171b072a031b7a8b5b07171b0b07171b0b3a0ba703120a372b052a05132a02150)) = box30328_20_gram156_run0 := by decide +kernel

private theorem box30328_20_gram156_run : box30328_20_gram155_left.bind (run row30328Orientation.signs 20 0x43b8b3706072b07171b072a031b7a8b5b07171b0b07171b0b3a0ba703120a372b052a05132a02150) = box30328_20_gram156_run0 :=
  box30328_20_gram156_run0_eq

private def box30328_20_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram156_run0 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram156_left : Option (Grid 12) := box30328_20_gram156_leftRows.map Grid.ofRows
private theorem box30328_20_gram156_left_eq : splitChild? row30328Orientation.signs box30328_20_gram156_run0 0 0 0 7 (81674856769580) false = box30328_20_gram156_left := by decide +kernel

private def box30328_20_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram156_run0 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram156_right : Option (Grid 12) := box30328_20_gram156_rightRows.map Grid.ofRows
private theorem box30328_20_gram156_right_eq : splitChild? row30328Orientation.signs box30328_20_gram156_run0 0 0 0 7 (81674856769580) true = box30328_20_gram156_right := by decide +kernel

private def box30328_20_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram156_left.bind (run row30328Orientation.signs 32 0x619491849872917281728732643197a064a963b8825390a2a432427182b692a68653a672a37263726172a072a6b065b071b072a0ba707410b2104210321053b7a0726072b0714031b370a270b170317071207210))).map Grid.toRows)
private def box30328_20_gram157_run0 : Option (Grid 12) := box30328_20_gram157_run0Rows.map Grid.ofRows
private theorem box30328_20_gram157_run0_eq : (box30328_20_gram156_left.bind (run row30328Orientation.signs 32 0x619491849872917281728732643197a064a963b8825390a2a432427182b692a68653a672a37263726172a072a6b065b071b072a0ba707410b2104210321053b7a0726072b0714031b370a270b170317071207210)) = box30328_20_gram157_run0 := by decide +kernel

private def box30328_20_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram157_run0.bind (run row30328Orientation.signs 10 0x619491849872917281728732643197a064a963b8))).map Grid.toRows)
private def box30328_20_gram157_run32 : Option (Grid 12) := box30328_20_gram157_run32Rows.map Grid.ofRows
private theorem box30328_20_gram157_run32_eq : (box30328_20_gram157_run0.bind (run row30328Orientation.signs 10 0x619491849872917281728732643197a064a963b8)) = box30328_20_gram157_run32 := by decide +kernel

private theorem box30328_20_gram157_run : box30328_20_gram156_left.bind (run row30328Orientation.signs 42 0x619491849872917281728732643197a064a963b8825390a2a432427182b692a68653a672a37263726172a072a6b065b071b072a0ba707410b2104210321053b7a0726072b0714031b370a270b170317071207210) = box30328_20_gram157_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x619491849872917281728732643197a064a963b8825390a2a432427182b692a68653a672a37263726172a072a6b065b071b072a0ba707410b2104210321053b7a0726072b0714031b370a270b170317071207210 box30328_20_gram157_run0_eq (box30328_20_gram157_run32_eq)

def box30328_20_gram157 : Tree 12 := .close 42 0x619491849872917281728732643197a064a963b8825390a2a432427182b692a68653a672a37263726172a072a6b065b071b072a0ba707410b2104210321053b7a0726072b0714031b370a270b170317071207210
private theorem box30328_20_gram157_checked : box30328_20_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram157_run (by decide +kernel)

private def box30328_20_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram156_right.bind (run row30328Orientation.signs 5 0x421032104031b3703170))).map Grid.toRows)
private def box30328_20_gram158_run0 : Option (Grid 12) := box30328_20_gram158_run0Rows.map Grid.ofRows
private theorem box30328_20_gram158_run0_eq : (box30328_20_gram156_right.bind (run row30328Orientation.signs 5 0x421032104031b3703170)) = box30328_20_gram158_run0 := by decide +kernel

private theorem box30328_20_gram158_run : box30328_20_gram156_right.bind (run row30328Orientation.signs 5 0x421032104031b3703170) = box30328_20_gram158_run0 :=
  box30328_20_gram158_run0_eq

private def box30328_20_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram158_run0 0 0 5 7 (-197098998505686) false).map Grid.toRows)
private def box30328_20_gram158_left : Option (Grid 12) := box30328_20_gram158_leftRows.map Grid.ofRows
private theorem box30328_20_gram158_left_eq : splitChild? row30328Orientation.signs box30328_20_gram158_run0 0 0 5 7 (-197098998505686) false = box30328_20_gram158_left := by decide +kernel

private def box30328_20_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram158_run0 0 0 5 7 (-197098998505686) true).map Grid.toRows)
private def box30328_20_gram158_right : Option (Grid 12) := box30328_20_gram158_rightRows.map Grid.ofRows
private theorem box30328_20_gram158_right_eq : splitChild? row30328Orientation.signs box30328_20_gram158_run0 0 0 5 7 (-197098998505686) true = box30328_20_gram158_right := by decide +kernel

private def box30328_20_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram158_left.bind (run row30328Orientation.signs 32 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653a253825363a2a672a3726372a0726072b071a6b065b0a1b071b065a072a0321086ba8273a8538753a253a372a0726072b0714231a6b0317053b772b571a5ba75))).map Grid.toRows)
private def box30328_20_gram159_run0 : Option (Grid 12) := box30328_20_gram159_run0Rows.map Grid.ofRows
private theorem box30328_20_gram159_run0_eq : (box30328_20_gram158_left.bind (run row30328Orientation.signs 32 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653a253825363a2a672a3726372a0726072b071a6b065b0a1b071b065a072a0321086ba8273a8538753a253a372a0726072b0714231a6b0317053b772b571a5ba75)) = box30328_20_gram159_run0 := by decide +kernel

private def box30328_20_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram159_run0.bind (run row30328Orientation.signs 32 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653))).map Grid.toRows)
private def box30328_20_gram159_run32 : Option (Grid 12) := box30328_20_gram159_run32Rows.map Grid.ofRows
private theorem box30328_20_gram159_run32_eq : (box30328_20_gram159_run0.bind (run row30328Orientation.signs 32 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653)) = box30328_20_gram159_run32 := by decide +kernel

private def box30328_20_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram159_run32.bind (run row30328Orientation.signs 12 0x64b1b471b46174616431315064a961a97685638591846583))).map Grid.toRows)
private def box30328_20_gram159_run64 : Option (Grid 12) := box30328_20_gram159_run64Rows.map Grid.ofRows
private theorem box30328_20_gram159_run64_eq : (box30328_20_gram159_run32.bind (run row30328Orientation.signs 12 0x64b1b471b46174616431315064a961a97685638591846583)) = box30328_20_gram159_run64 := by decide +kernel

private theorem box30328_20_gram159_run : box30328_20_gram158_left.bind (run row30328Orientation.signs 76 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653a253825363a2a672a3726372a0726072b071a6b065b0a1b071b065a072a0321086ba8273a8538753a253a372a0726072b0714231a6b0317053b772b571a5ba75) = box30328_20_gram159_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653a253825363a2a672a3726372a0726072b071a6b065b0a1b071b065a072a0321086ba8273a8538753a253a372a0726072b0714231a6b0317053b772b571a5ba75 box30328_20_gram159_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653 box30328_20_gram159_run32_eq (box30328_20_gram159_run64_eq))

def box30328_20_gram159 : Tree 12 := .close 76 0x64b1b471b46174616431315064a961a9768563859184658374838653a4825382438298726372917261728152a8328732a632763285326532a4328132427172a063b892a68276748397a28672a3728732a6b082b692a68653a253825363a2a672a3726372a0726072b071a6b065b0a1b071b065a072a0321086ba8273a8538753a253a372a0726072b0714231a6b0317053b772b571a5ba75
private theorem box30328_20_gram159_checked : box30328_20_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram159_run (by decide +kernel)

private def box30328_20_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram158_right.bind (run row30328Orientation.signs 32 0xa432436164a942a963b843b892a68653a253a372a4324271a6b065b05320b41074103210a253a672a37263726172a0726072b071423131707120721053b772b571a5ba75))).map Grid.toRows)
private def box30328_20_gram160_run0 : Option (Grid 12) := box30328_20_gram160_run0Rows.map Grid.ofRows
private theorem box30328_20_gram160_run0_eq : (box30328_20_gram158_right.bind (run row30328Orientation.signs 32 0xa432436164a942a963b843b892a68653a253a372a4324271a6b065b05320b41074103210a253a672a37263726172a0726072b071423131707120721053b772b571a5ba75)) = box30328_20_gram160_run0 := by decide +kernel

private def box30328_20_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram160_run0.bind (run row30328Orientation.signs 2 0xa4324361))).map Grid.toRows)
private def box30328_20_gram160_run32 : Option (Grid 12) := box30328_20_gram160_run32Rows.map Grid.ofRows
private theorem box30328_20_gram160_run32_eq : (box30328_20_gram160_run0.bind (run row30328Orientation.signs 2 0xa4324361)) = box30328_20_gram160_run32 := by decide +kernel

private theorem box30328_20_gram160_run : box30328_20_gram158_right.bind (run row30328Orientation.signs 34 0xa432436164a942a963b843b892a68653a253a372a4324271a6b065b05320b41074103210a253a672a37263726172a0726072b071423131707120721053b772b571a5ba75) = box30328_20_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xa432436164a942a963b843b892a68653a253a372a4324271a6b065b05320b41074103210a253a672a37263726172a0726072b071423131707120721053b772b571a5ba75 box30328_20_gram160_run0_eq (box30328_20_gram160_run32_eq)

def box30328_20_gram160 : Tree 12 := .close 34 0xa432436164a942a963b843b892a68653a253a372a4324271a6b065b05320b41074103210a253a672a37263726172a0726072b071423131707120721053b772b571a5ba75
private theorem box30328_20_gram160_checked : box30328_20_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram160_run (by decide +kernel)

def box30328_20_gram158 : Tree 12 := .split 5 0x421032104031b3703170 5 7 (-197098998505686) box30328_20_gram159 box30328_20_gram160
private theorem box30328_20_gram158_checked : box30328_20_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram158_run box30328_20_gram158_left_eq box30328_20_gram158_right_eq box30328_20_gram159_checked box30328_20_gram160_checked

def box30328_20_gram156 : Tree 12 := .split 20 0x43b8b3706072b07171b072a031b7a8b5b07171b0b07171b0b3a0ba703120a372b052a05132a02150 0 7 (81674856769580) box30328_20_gram157 box30328_20_gram158
private theorem box30328_20_gram156_checked : box30328_20_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram156_run box30328_20_gram156_left_eq box30328_20_gram156_right_eq box30328_20_gram157_checked box30328_20_gram158_checked

private def box30328_20_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram155_right.bind (run row30328Orientation.signs 8 0x607231b7a8b571b0b3a0b052a0512150))).map Grid.toRows)
private def box30328_20_gram161_run0 : Option (Grid 12) := box30328_20_gram161_run0Rows.map Grid.ofRows
private theorem box30328_20_gram161_run0_eq : (box30328_20_gram155_right.bind (run row30328Orientation.signs 8 0x607231b7a8b571b0b3a0b052a0512150)) = box30328_20_gram161_run0 := by decide +kernel

private theorem box30328_20_gram161_run : box30328_20_gram155_right.bind (run row30328Orientation.signs 8 0x607231b7a8b571b0b3a0b052a0512150) = box30328_20_gram161_run0 :=
  box30328_20_gram161_run0_eq

private def box30328_20_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram161_run0 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram161_left : Option (Grid 12) := box30328_20_gram161_leftRows.map Grid.ofRows
private theorem box30328_20_gram161_left_eq : splitChild? row30328Orientation.signs box30328_20_gram161_run0 0 0 0 7 (81674856769580) false = box30328_20_gram161_left := by decide +kernel

private def box30328_20_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram161_run0 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram161_right : Option (Grid 12) := box30328_20_gram161_rightRows.map Grid.ofRows
private theorem box30328_20_gram161_right_eq : splitChild? row30328Orientation.signs box30328_20_gram161_run0 0 0 0 7 (81674856769580) true = box30328_20_gram161_right := by decide +kernel

private def box30328_20_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram161_left.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873297a072a082b68653825390a263b882b692a68653a25386ba53b7a853a672a3726372a6b065b0a1b0b2a072a0b37053103210a8b5a0726072b07171b072a0ba7031707120))).map Grid.toRows)
private def box30328_20_gram162_run0 : Option (Grid 12) := box30328_20_gram162_run0Rows.map Grid.ofRows
private theorem box30328_20_gram162_run0_eq : (box30328_20_gram161_left.bind (run row30328Orientation.signs 32 0x61a991849872917281726172873297a072a082b68653825390a263b882b692a68653a25386ba53b7a853a672a3726372a6b065b0a1b0b2a072a0b37053103210a8b5a0726072b07171b072a0ba7031707120)) = box30328_20_gram162_run0 := by decide +kernel

private def box30328_20_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram162_run0.bind (run row30328Orientation.signs 9 0x61a991849872917281726172873297a072a0))).map Grid.toRows)
private def box30328_20_gram162_run32 : Option (Grid 12) := box30328_20_gram162_run32Rows.map Grid.ofRows
private theorem box30328_20_gram162_run32_eq : (box30328_20_gram162_run0.bind (run row30328Orientation.signs 9 0x61a991849872917281726172873297a072a0)) = box30328_20_gram162_run32 := by decide +kernel

private theorem box30328_20_gram162_run : box30328_20_gram161_left.bind (run row30328Orientation.signs 41 0x61a991849872917281726172873297a072a082b68653825390a263b882b692a68653a25386ba53b7a853a672a3726372a6b065b0a1b0b2a072a0b37053103210a8b5a0726072b07171b072a0ba7031707120) = box30328_20_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x61a991849872917281726172873297a072a082b68653825390a263b882b692a68653a25386ba53b7a853a672a3726372a6b065b0a1b0b2a072a0b37053103210a8b5a0726072b07171b072a0ba7031707120 box30328_20_gram162_run0_eq (box30328_20_gram162_run32_eq)

def box30328_20_gram162 : Tree 12 := .close 41 0x61a991849872917281726172873297a072a082b68653825390a263b882b692a68653a25386ba53b7a853a672a3726372a6b065b0a1b0b2a072a0b37053103210a8b5a0726072b07171b072a0ba7031707120
private theorem box30328_20_gram162_checked : box30328_20_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram162_run (by decide +kernel)

private def box30328_20_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram161_right.bind (run row30328Orientation.signs 7 0x71b05310321087b3b073b3703170))).map Grid.toRows)
private def box30328_20_gram163_run0 : Option (Grid 12) := box30328_20_gram163_run0Rows.map Grid.ofRows
private theorem box30328_20_gram163_run0_eq : (box30328_20_gram161_right.bind (run row30328Orientation.signs 7 0x71b05310321087b3b073b3703170)) = box30328_20_gram163_run0 := by decide +kernel

private theorem box30328_20_gram163_run : box30328_20_gram161_right.bind (run row30328Orientation.signs 7 0x71b05310321087b3b073b3703170) = box30328_20_gram163_run0 :=
  box30328_20_gram163_run0_eq

private def box30328_20_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram163_run0 0 0 5 7 (-197098998505686) false).map Grid.toRows)
private def box30328_20_gram163_left : Option (Grid 12) := box30328_20_gram163_leftRows.map Grid.ofRows
private theorem box30328_20_gram163_left_eq : splitChild? row30328Orientation.signs box30328_20_gram163_run0 0 0 5 7 (-197098998505686) false = box30328_20_gram163_left := by decide +kernel

private def box30328_20_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram163_run0 0 0 5 7 (-197098998505686) true).map Grid.toRows)
private def box30328_20_gram163_right : Option (Grid 12) := box30328_20_gram163_rightRows.map Grid.ofRows
private theorem box30328_20_gram163_right_eq : splitChild? row30328Orientation.signs box30328_20_gram163_run0 0 0 5 7 (-197098998505686) true = box30328_20_gram163_right := by decide +kernel

private def box30328_20_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram163_left.bind (run row30328Orientation.signs 32 0xa096607390b1b96161a963b8918490a2987286726372917261726072873287b0b9a072a0813082b697a286728052873282b692a68653a2538253a6b065b065a05310321086ba53b7a853a672a37263726072a6b0a1b071b072a0b3703170823053b772b5a0b571a5b0a5ba7580738753))).map Grid.toRows)
private def box30328_20_gram164_run0 : Option (Grid 12) := box30328_20_gram164_run0Rows.map Grid.ofRows
private theorem box30328_20_gram164_run0_eq : (box30328_20_gram163_left.bind (run row30328Orientation.signs 32 0xa096607390b1b96161a963b8918490a2987286726372917261726072873287b0b9a072a0813082b697a286728052873282b692a68653a2538253a6b065b065a05310321086ba53b7a853a672a37263726072a6b0a1b071b072a0b3703170823053b772b5a0b571a5b0a5ba7580738753)) = box30328_20_gram164_run0 := by decide +kernel

private def box30328_20_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram164_run0.bind (run row30328Orientation.signs 24 0xa096607390b1b96161a963b8918490a2987286726372917261726072873287b0b9a072a0813082b697a2867280528732))).map Grid.toRows)
private def box30328_20_gram164_run32 : Option (Grid 12) := box30328_20_gram164_run32Rows.map Grid.ofRows
private theorem box30328_20_gram164_run32_eq : (box30328_20_gram164_run0.bind (run row30328Orientation.signs 24 0xa096607390b1b96161a963b8918490a2987286726372917261726072873287b0b9a072a0813082b697a2867280528732)) = box30328_20_gram164_run32 := by decide +kernel

private theorem box30328_20_gram164_run : box30328_20_gram163_left.bind (run row30328Orientation.signs 56 0xa096607390b1b96161a963b8918490a2987286726372917261726072873287b0b9a072a0813082b697a286728052873282b692a68653a2538253a6b065b065a05310321086ba53b7a853a672a37263726072a6b0a1b071b072a0b3703170823053b772b5a0b571a5b0a5ba7580738753) = box30328_20_gram164_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xa096607390b1b96161a963b8918490a2987286726372917261726072873287b0b9a072a0813082b697a286728052873282b692a68653a2538253a6b065b065a05310321086ba53b7a853a672a37263726072a6b0a1b071b072a0b3703170823053b772b5a0b571a5b0a5ba7580738753 box30328_20_gram164_run0_eq (box30328_20_gram164_run32_eq)

def box30328_20_gram164 : Tree 12 := .close 56 0xa096607390b1b96161a963b8918490a2987286726372917261726072873287b0b9a072a0813082b697a286728052873282b692a68653a2538253a6b065b065a05310321086ba53b7a853a672a37263726072a6b0a1b071b072a0b3703170823053b772b5a0b571a5b0a5ba7580738753
private theorem box30328_20_gram164_checked : box30328_20_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram164_run (by decide +kernel)

private def box30328_20_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram163_right.bind (run row30328Orientation.signs 32 0x80767685608587656583807386535382637287626052873276328532653272a063b882b665838653a2538253a372637265b072a05310321063b853b7867382738753a253a3726372a0726072b07171b072a0b370317053b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram165_run0 : Option (Grid 12) := box30328_20_gram165_run0Rows.map Grid.ofRows
private theorem box30328_20_gram165_run0_eq : (box30328_20_gram163_right.bind (run row30328Orientation.signs 32 0x80767685608587656583807386535382637287626052873276328532653272a063b882b665838653a2538253a372637265b072a05310321063b853b7867382738753a253a3726372a0726072b07171b072a0b370317053b772b5a0b571a5b0a5ba75)) = box30328_20_gram165_run0 := by decide +kernel

private def box30328_20_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram165_run0.bind (run row30328Orientation.signs 17 0x80767685608587656583807386535382637287626052873276328532653272a063b8))).map Grid.toRows)
private def box30328_20_gram165_run32 : Option (Grid 12) := box30328_20_gram165_run32Rows.map Grid.ofRows
private theorem box30328_20_gram165_run32_eq : (box30328_20_gram165_run0.bind (run row30328Orientation.signs 17 0x80767685608587656583807386535382637287626052873276328532653272a063b8)) = box30328_20_gram165_run32 := by decide +kernel

private theorem box30328_20_gram165_run : box30328_20_gram163_right.bind (run row30328Orientation.signs 49 0x80767685608587656583807386535382637287626052873276328532653272a063b882b665838653a2538253a372637265b072a05310321063b853b7867382738753a253a3726372a0726072b07171b072a0b370317053b772b5a0b571a5b0a5ba75) = box30328_20_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x80767685608587656583807386535382637287626052873276328532653272a063b882b665838653a2538253a372637265b072a05310321063b853b7867382738753a253a3726372a0726072b07171b072a0b370317053b772b5a0b571a5b0a5ba75 box30328_20_gram165_run0_eq (box30328_20_gram165_run32_eq)

def box30328_20_gram165 : Tree 12 := .close 49 0x80767685608587656583807386535382637287626052873276328532653272a063b882b665838653a2538253a372637265b072a05310321063b853b7867382738753a253a3726372a0726072b07171b072a0b370317053b772b5a0b571a5b0a5ba75
private theorem box30328_20_gram165_checked : box30328_20_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram165_run (by decide +kernel)

def box30328_20_gram163 : Tree 12 := .split 7 0x71b05310321087b3b073b3703170 5 7 (-197098998505686) box30328_20_gram164 box30328_20_gram165
private theorem box30328_20_gram163_checked : box30328_20_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram161_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram163_run box30328_20_gram163_left_eq box30328_20_gram163_right_eq box30328_20_gram164_checked box30328_20_gram165_checked

def box30328_20_gram161 : Tree 12 := .split 8 0x607231b7a8b571b0b3a0b052a0512150 0 7 (81674856769580) box30328_20_gram162 box30328_20_gram163
private theorem box30328_20_gram161_checked : box30328_20_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram161_run box30328_20_gram161_left_eq box30328_20_gram161_right_eq box30328_20_gram162_checked box30328_20_gram163_checked

def box30328_20_gram155 : Tree 12 := .split 50 0xa37232a0a372a072b07172a032a071a5b073a372a172a072a051b3a072a0a370327072b5a172b271a05171b072a072b571a5b0a5a172a072b052b271a05171b072a072b571a5a172a072b052b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (127490167093844) box30328_20_gram156 box30328_20_gram161
private theorem box30328_20_gram155_checked : box30328_20_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram154_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram155_run box30328_20_gram155_left_eq box30328_20_gram155_right_eq box30328_20_gram156_checked box30328_20_gram161_checked

private def box30328_20_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram154_right.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a051a1b071b072a032707210b0a772b571a5a172a072b052b271a05171b072a0a120b0a771a5a072b052a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram166_run0 : Option (Grid 12) := box30328_20_gram166_run0Rows.map Grid.ofRows
private theorem box30328_20_gram166_run0_eq : (box30328_20_gram154_right.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a051a1b071b072a032707210b0a772b571a5a172a072b052b271a05171b072a0a120b0a771a5a072b052a0517120721072b5a1b5b2a571a5ba75)) = box30328_20_gram166_run0 := by decide +kernel

private def box30328_20_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram166_run0.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072))).map Grid.toRows)
private def box30328_20_gram166_run32 : Option (Grid 12) := box30328_20_gram166_run32Rows.map Grid.ofRows
private theorem box30328_20_gram166_run32_eq : (box30328_20_gram166_run0.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072)) = box30328_20_gram166_run32 := by decide +kernel

private def box30328_20_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram166_run32.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273))).map Grid.toRows)
private def box30328_20_gram166_run64 : Option (Grid 12) := box30328_20_gram166_run64Rows.map Grid.ofRows
private theorem box30328_20_gram166_run64_eq : (box30328_20_gram166_run32.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273)) = box30328_20_gram166_run64 := by decide +kernel

private def box30328_20_gram166_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram166_run64.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a2))).map Grid.toRows)
private def box30328_20_gram166_run96 : Option (Grid 12) := box30328_20_gram166_run96Rows.map Grid.ofRows
private theorem box30328_20_gram166_run96_eq : (box30328_20_gram166_run64.bind (run row30328Orientation.signs 32 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a2)) = box30328_20_gram166_run96 := by decide +kernel

private def box30328_20_gram166_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram166_run96.bind (run row30328Orientation.signs 2 0x91849163))).map Grid.toRows)
private def box30328_20_gram166_run128 : Option (Grid 12) := box30328_20_gram166_run128Rows.map Grid.ofRows
private theorem box30328_20_gram166_run128_eq : (box30328_20_gram166_run96.bind (run row30328Orientation.signs 2 0x91849163)) = box30328_20_gram166_run128 := by decide +kernel

private theorem box30328_20_gram166_run : box30328_20_gram154_right.bind (run row30328Orientation.signs 130 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a051a1b071b072a032707210b0a772b571a5a172a072b052b271a05171b072a0a120b0a771a5a072b052a0517120721072b5a1b5b2a571a5ba75) = box30328_20_gram166_run128 :=
  run_from_eq row30328Orientation.signs 32 98 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a051a1b071b072a032707210b0a772b571a5a172a072b052b271a05171b072a0a120b0a771a5a072b052a0517120721072b5a1b5b2a571a5ba75 box30328_20_gram166_run0_eq (run_from_eq row30328Orientation.signs 32 66 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072 box30328_20_gram166_run32_eq (run_from_eq row30328Orientation.signs 32 34 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273 box30328_20_gram166_run64_eq (run_from_eq row30328Orientation.signs 32 2 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a2 box30328_20_gram166_run96_eq (box30328_20_gram166_run128_eq))))

def box30328_20_gram166 : Tree 12 := .close 130 0x91849163985393a25382a372937263726172936281527632853292719761956197a093a072a061a931b76587b38753768276768563858765918465838653a253825390a253829872a3726372917281726172a0728732653271b072a063b882b692a687658653a253825397a2a3726372a6b065b0a1b05320321063b831b792a686738273a67263726072b071a6b071b072a032a0b370317053b731b787656572a372a0726072b07165b071b0b3a072a032a0ba70a270b170217072b571a5a372a0726072b052b271b071a051a1b071b072a032707210b0a772b571a5a172a072b052b271a05171b072a0a120b0a771a5a072b052a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_20_gram166_checked : box30328_20_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram166_run (by decide +kernel)

def box30328_20_gram154 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram155 box30328_20_gram166
theorem box30328_20_gram154_checked : box30328_20_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram153_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram154_run box30328_20_gram154_left_eq box30328_20_gram154_right_eq box30328_20_gram155_checked box30328_20_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
