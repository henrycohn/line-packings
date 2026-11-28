module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

/-! # Gram checks for row 12898 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram45_left.bind (run row12898Orientation.signs 2 0x61a77263))).map Grid.toRows)
private def box12898_15_gram46_run0 : Option (Grid 12) := box12898_15_gram46_run0Rows.map Grid.ofRows
private theorem box12898_15_gram46_run0_eq : (box12898_15_gram45_left.bind (run row12898Orientation.signs 2 0x61a77263)) = box12898_15_gram46_run0 := by decide +kernel

private theorem box12898_15_gram46_run : box12898_15_gram45_left.bind (run row12898Orientation.signs 2 0x61a77263) = box12898_15_gram46_run0 :=
  box12898_15_gram46_run0_eq

private def box12898_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram46_run0 0 0 7 8 (138165150853548) false).map Grid.toRows)
private def box12898_15_gram46_left : Option (Grid 12) := box12898_15_gram46_leftRows.map Grid.ofRows
private theorem box12898_15_gram46_left_eq : splitChild? row12898Orientation.signs box12898_15_gram46_run0 0 0 7 8 (138165150853548) false = box12898_15_gram46_left := by decide +kernel

private def box12898_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram46_run0 0 0 7 8 (138165150853548) true).map Grid.toRows)
private def box12898_15_gram46_right : Option (Grid 12) := box12898_15_gram46_rightRows.map Grid.ofRows
private theorem box12898_15_gram46_right_eq : splitChild? row12898Orientation.signs box12898_15_gram46_run0 0 0 7 8 (138165150853548) true = box12898_15_gram46_right := by decide +kernel

private def box12898_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram46_left.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_15_gram47_run0 : Option (Grid 12) := box12898_15_gram47_run0Rows.map Grid.ofRows
private theorem box12898_15_gram47_run0_eq : (box12898_15_gram46_left.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_15_gram47_run0 := by decide +kernel

private theorem box12898_15_gram47_run : box12898_15_gram46_left.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_15_gram47_run0 :=
  box12898_15_gram47_run0_eq

private def box12898_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram47_run0 0 0 6 7 (41115277309591) false).map Grid.toRows)
private def box12898_15_gram47_left : Option (Grid 12) := box12898_15_gram47_leftRows.map Grid.ofRows
private theorem box12898_15_gram47_left_eq : splitChild? row12898Orientation.signs box12898_15_gram47_run0 0 0 6 7 (41115277309591) false = box12898_15_gram47_left := by decide +kernel

private def box12898_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram47_run0 0 0 6 7 (41115277309591) true).map Grid.toRows)
private def box12898_15_gram47_right : Option (Grid 12) := box12898_15_gram47_rightRows.map Grid.ofRows
private theorem box12898_15_gram47_right_eq : splitChild? row12898Orientation.signs box12898_15_gram47_run0 0 0 6 7 (41115277309591) true = box12898_15_gram47_right := by decide +kernel

private def box12898_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram47_left.bind (run row12898Orientation.signs 32 0x649860988496917690766194706360329031326064986098849691769076619470636032903132606498849691766194649884969176649884966031649861978496619464988496a976937691766194649884967496978664a39783649884969386a37664a363b86498b6878496a37664a3b67361a76387a376))).map Grid.toRows)
private def box12898_15_gram48_run0 : Option (Grid 12) := box12898_15_gram48_run0Rows.map Grid.ofRows
private theorem box12898_15_gram48_run0_eq : (box12898_15_gram47_left.bind (run row12898Orientation.signs 32 0x649860988496917690766194706360329031326064986098849691769076619470636032903132606498849691766194649884969176649884966031649861978496619464988496a976937691766194649884967496978664a39783649884969386a37664a363b86498b6878496a37664a3b67361a76387a376)) = box12898_15_gram48_run0 := by decide +kernel

private def box12898_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram48_run0.bind (run row12898Orientation.signs 29 0x64986098849691769076619470636032903132606498609884969176907661947063603290313260649884969176619464988496917664988496))).map Grid.toRows)
private def box12898_15_gram48_run32 : Option (Grid 12) := box12898_15_gram48_run32Rows.map Grid.ofRows
private theorem box12898_15_gram48_run32_eq : (box12898_15_gram48_run0.bind (run row12898Orientation.signs 29 0x64986098849691769076619470636032903132606498609884969176907661947063603290313260649884969176619464988496917664988496)) = box12898_15_gram48_run32 := by decide +kernel

private theorem box12898_15_gram48_run : box12898_15_gram47_left.bind (run row12898Orientation.signs 61 0x649860988496917690766194706360329031326064986098849691769076619470636032903132606498849691766194649884969176649884966031649861978496619464988496a976937691766194649884967496978664a39783649884969386a37664a363b86498b6878496a37664a3b67361a76387a376) = box12898_15_gram48_run32 :=
  run_from_eq row12898Orientation.signs 32 29 0x649860988496917690766194706360329031326064986098849691769076619470636032903132606498849691766194649884969176649884966031649861978496619464988496a976937691766194649884967496978664a39783649884969386a37664a363b86498b6878496a37664a3b67361a76387a376 box12898_15_gram48_run0_eq (box12898_15_gram48_run32_eq)

private def box12898_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram48_run32 0 0 7 8 (127724024125882) false).map Grid.toRows)
private def box12898_15_gram48_left : Option (Grid 12) := box12898_15_gram48_leftRows.map Grid.ofRows
private theorem box12898_15_gram48_left_eq : splitChild? row12898Orientation.signs box12898_15_gram48_run32 0 0 7 8 (127724024125882) false = box12898_15_gram48_left := by decide +kernel

private def box12898_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram48_run32 0 0 7 8 (127724024125882) true).map Grid.toRows)
private def box12898_15_gram48_right : Option (Grid 12) := box12898_15_gram48_rightRows.map Grid.ofRows
private theorem box12898_15_gram48_right_eq : splitChild? row12898Orientation.signs box12898_15_gram48_run32 0 0 7 8 (127724024125882) true = box12898_15_gram48_right := by decide +kernel

private def box12898_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram48_left.bind (run row12898Orientation.signs 32 0x649364535392653293212130321053ba53b963b853b743b77496b986ba76a3769376927691762176729597a46194a574b673b46374637263716332606130213075b963b8609843b764976197b687b38774969786907697a4748370837063603290313260))).map Grid.toRows)
private def box12898_15_gram49_run0 : Option (Grid 12) := box12898_15_gram49_run0Rows.map Grid.ofRows
private theorem box12898_15_gram49_run0_eq : (box12898_15_gram48_left.bind (run row12898Orientation.signs 32 0x649364535392653293212130321053ba53b963b853b743b77496b986ba76a3769376927691762176729597a46194a574b673b46374637263716332606130213075b963b8609843b764976197b687b38774969786907697a4748370837063603290313260)) = box12898_15_gram49_run0 := by decide +kernel

private def box12898_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram49_run0.bind (run row12898Orientation.signs 18 0x649364535392653293212130321053ba53b963b853b743b77496b986ba76a37693769276))).map Grid.toRows)
private def box12898_15_gram49_run32 : Option (Grid 12) := box12898_15_gram49_run32Rows.map Grid.ofRows
private theorem box12898_15_gram49_run32_eq : (box12898_15_gram49_run0.bind (run row12898Orientation.signs 18 0x649364535392653293212130321053ba53b963b853b743b77496b986ba76a37693769276)) = box12898_15_gram49_run32 := by decide +kernel

private theorem box12898_15_gram49_run : box12898_15_gram48_left.bind (run row12898Orientation.signs 50 0x649364535392653293212130321053ba53b963b853b743b77496b986ba76a3769376927691762176729597a46194a574b673b46374637263716332606130213075b963b8609843b764976197b687b38774969786907697a4748370837063603290313260) = box12898_15_gram49_run32 :=
  run_from_eq row12898Orientation.signs 32 18 0x649364535392653293212130321053ba53b963b853b743b77496b986ba76a3769376927691762176729597a46194a574b673b46374637263716332606130213075b963b8609843b764976197b687b38774969786907697a4748370837063603290313260 box12898_15_gram49_run0_eq (box12898_15_gram49_run32_eq)

def box12898_15_gram49 : Tree 12 := .close 50 0x649364535392653293212130321053ba53b963b853b743b77496b986ba76a3769376927691762176729597a46194a574b673b46374637263716332606130213075b963b8609843b764976197b687b38774969786907697a4748370837063603290313260
private theorem box12898_15_gram49_checked : box12898_15_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram49_run (by decide +kernel)

private def box12898_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram48_right.bind (run row12898Orientation.signs 23 0x312032b8219792768276b29572958273b26372637163321075b9b98692762176726372b963b86197b687b3879786))).map Grid.toRows)
private def box12898_15_gram50_run0 : Option (Grid 12) := box12898_15_gram50_run0Rows.map Grid.ofRows
private theorem box12898_15_gram50_run0_eq : (box12898_15_gram48_right.bind (run row12898Orientation.signs 23 0x312032b8219792768276b29572958273b26372637163321075b9b98692762176726372b963b86197b687b3879786)) = box12898_15_gram50_run0 := by decide +kernel

private theorem box12898_15_gram50_run : box12898_15_gram48_right.bind (run row12898Orientation.signs 23 0x312032b8219792768276b29572958273b26372637163321075b9b98692762176726372b963b86197b687b3879786) = box12898_15_gram50_run0 :=
  box12898_15_gram50_run0_eq

def box12898_15_gram50 : Tree 12 := .close 23 0x312032b8219792768276b29572958273b26372637163321075b9b98692762176726372b963b86197b687b3879786
private theorem box12898_15_gram50_checked : box12898_15_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram50_run (by decide +kernel)

def box12898_15_gram48 : Tree 12 := .split 61 0x649860988496917690766194706360329031326064986098849691769076619470636032903132606498849691766194649884969176649884966031649861978496619464988496a976937691766194649884967496978664a39783649884969386a37664a363b86498b6878496a37664a3b67361a76387a376 7 8 (127724024125882) box12898_15_gram49 box12898_15_gram50
private theorem box12898_15_gram48_checked : box12898_15_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram48_run box12898_15_gram48_left_eq box12898_15_gram48_right_eq box12898_15_gram49_checked box12898_15_gram50_checked

private theorem box12898_15_gram51_run : box12898_15_gram47_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram47_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram47_right

private def box12898_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram47_right 0 0 7 8 (127724024125882) false).map Grid.toRows)
private def box12898_15_gram51_left : Option (Grid 12) := box12898_15_gram51_leftRows.map Grid.ofRows
private theorem box12898_15_gram51_left_eq : splitChild? row12898Orientation.signs box12898_15_gram47_right 0 0 7 8 (127724024125882) false = box12898_15_gram51_left := by decide +kernel

private def box12898_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram47_right 0 0 7 8 (127724024125882) true).map Grid.toRows)
private def box12898_15_gram51_right : Option (Grid 12) := box12898_15_gram51_rightRows.map Grid.ofRows
private theorem box12898_15_gram51_right_eq : splitChild? row12898Orientation.signs box12898_15_gram47_right 0 0 7 8 (127724024125882) true = box12898_15_gram51_right := by decide +kernel

private def box12898_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram51_left.bind (run row12898Orientation.signs 32 0xb932932121303210927691762176b295729572637163213032106197219797a6927691767295619464a3a96372633260613075b964a797a67496b986a976a3769376917664a36183b673607363b8b6879786a3769783b673613093b8b38763877083))).map Grid.toRows)
private def box12898_15_gram52_run0 : Option (Grid 12) := box12898_15_gram52_run0Rows.map Grid.ofRows
private theorem box12898_15_gram52_run0_eq : (box12898_15_gram51_left.bind (run row12898Orientation.signs 32 0xb932932121303210927691762176b295729572637163213032106197219797a6927691767295619464a3a96372633260613075b964a797a67496b986a976a3769376917664a36183b673607363b8b6879786a3769783b673613093b8b38763877083)) = box12898_15_gram52_run0 := by decide +kernel

private def box12898_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram52_run0.bind (run row12898Orientation.signs 17 0xb932932121303210927691762176b295729572637163213032106197219797a69276))).map Grid.toRows)
private def box12898_15_gram52_run32 : Option (Grid 12) := box12898_15_gram52_run32Rows.map Grid.ofRows
private theorem box12898_15_gram52_run32_eq : (box12898_15_gram52_run0.bind (run row12898Orientation.signs 17 0xb932932121303210927691762176b295729572637163213032106197219797a69276)) = box12898_15_gram52_run32 := by decide +kernel

private theorem box12898_15_gram52_run : box12898_15_gram51_left.bind (run row12898Orientation.signs 49 0xb932932121303210927691762176b295729572637163213032106197219797a6927691767295619464a3a96372633260613075b964a797a67496b986a976a3769376917664a36183b673607363b8b6879786a3769783b673613093b8b38763877083) = box12898_15_gram52_run32 :=
  run_from_eq row12898Orientation.signs 32 17 0xb932932121303210927691762176b295729572637163213032106197219797a6927691767295619464a3a96372633260613075b964a797a67496b986a976a3769376917664a36183b673607363b8b6879786a3769783b673613093b8b38763877083 box12898_15_gram52_run0_eq (box12898_15_gram52_run32_eq)

def box12898_15_gram52 : Tree 12 := .close 49 0xb932932121303210927691762176b295729572637163213032106197219797a6927691767295619464a3a96372633260613075b964a797a67496b986a976a3769376917664a36183b673607363b8b6879786a3769783b673613093b8b38763877083
private theorem box12898_15_gram52_checked : box12898_15_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram52_run (by decide +kernel)

private def box12898_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram51_right.bind (run row12898Orientation.signs 12 0x9172b986726363b8b68797869783b67393b7b38763879786))).map Grid.toRows)
private def box12898_15_gram53_run0 : Option (Grid 12) := box12898_15_gram53_run0Rows.map Grid.ofRows
private theorem box12898_15_gram53_run0_eq : (box12898_15_gram51_right.bind (run row12898Orientation.signs 12 0x9172b986726363b8b68797869783b67393b7b38763879786)) = box12898_15_gram53_run0 := by decide +kernel

private theorem box12898_15_gram53_run : box12898_15_gram51_right.bind (run row12898Orientation.signs 12 0x9172b986726363b8b68797869783b67393b7b38763879786) = box12898_15_gram53_run0 :=
  box12898_15_gram53_run0_eq

private def box12898_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram53_run0 0 0 6 7 (46734729987586) false).map Grid.toRows)
private def box12898_15_gram53_left : Option (Grid 12) := box12898_15_gram53_leftRows.map Grid.ofRows
private theorem box12898_15_gram53_left_eq : splitChild? row12898Orientation.signs box12898_15_gram53_run0 0 0 6 7 (46734729987586) false = box12898_15_gram53_left := by decide +kernel

private def box12898_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram53_run0 0 0 6 7 (46734729987586) true).map Grid.toRows)
private def box12898_15_gram53_right : Option (Grid 12) := box12898_15_gram53_rightRows.map Grid.ofRows
private theorem box12898_15_gram53_right_eq : splitChild? row12898Orientation.signs box12898_15_gram53_run0 0 0 6 7 (46734729987586) true = box12898_15_gram53_right := by decide +kernel

private def box12898_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram53_left.bind (run row12898Orientation.signs 15 0x312021979276327672957263321075b92197b9869276726363b8b6879786))).map Grid.toRows)
private def box12898_15_gram54_run0 : Option (Grid 12) := box12898_15_gram54_run0Rows.map Grid.ofRows
private theorem box12898_15_gram54_run0_eq : (box12898_15_gram53_left.bind (run row12898Orientation.signs 15 0x312021979276327672957263321075b92197b9869276726363b8b6879786)) = box12898_15_gram54_run0 := by decide +kernel

private theorem box12898_15_gram54_run : box12898_15_gram53_left.bind (run row12898Orientation.signs 15 0x312021979276327672957263321075b92197b9869276726363b8b6879786) = box12898_15_gram54_run0 :=
  box12898_15_gram54_run0_eq

def box12898_15_gram54 : Tree 12 := .close 15 0x312021979276327672957263321075b92197b9869276726363b8b6879786
private theorem box12898_15_gram54_checked : box12898_15_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram54_run (by decide +kernel)

private def box12898_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram53_right.bind (run row12898Orientation.signs 32 0x9231932121303210219792769176619472636172213032106498219784969276729564a37263321075b92197b986a37693767295726375b963b893b7b6879786))).map Grid.toRows)
private def box12898_15_gram55_run0 : Option (Grid 12) := box12898_15_gram55_run0Rows.map Grid.ofRows
private theorem box12898_15_gram55_run0_eq : (box12898_15_gram53_right.bind (run row12898Orientation.signs 32 0x9231932121303210219792769176619472636172213032106498219784969276729564a37263321075b92197b986a37693767295726375b963b893b7b6879786)) = box12898_15_gram55_run0 := by decide +kernel

private theorem box12898_15_gram55_run : box12898_15_gram53_right.bind (run row12898Orientation.signs 32 0x9231932121303210219792769176619472636172213032106498219784969276729564a37263321075b92197b986a37693767295726375b963b893b7b6879786) = box12898_15_gram55_run0 :=
  box12898_15_gram55_run0_eq

def box12898_15_gram55 : Tree 12 := .close 32 0x9231932121303210219792769176619472636172213032106498219784969276729564a37263321075b92197b986a37693767295726375b963b893b7b6879786
private theorem box12898_15_gram55_checked : box12898_15_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram55_run (by decide +kernel)

def box12898_15_gram53 : Tree 12 := .split 12 0x9172b986726363b8b68797869783b67393b7b38763879786 6 7 (46734729987586) box12898_15_gram54 box12898_15_gram55
private theorem box12898_15_gram53_checked : box12898_15_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram53_run box12898_15_gram53_left_eq box12898_15_gram53_right_eq box12898_15_gram54_checked box12898_15_gram55_checked

def box12898_15_gram51 : Tree 12 := .split 0 0x0 7 8 (127724024125882) box12898_15_gram52 box12898_15_gram53
private theorem box12898_15_gram51_checked : box12898_15_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram51_run box12898_15_gram51_left_eq box12898_15_gram51_right_eq box12898_15_gram52_checked box12898_15_gram53_checked

def box12898_15_gram47 : Tree 12 := .split 2 0x93b8b387 6 7 (41115277309591) box12898_15_gram48 box12898_15_gram51
private theorem box12898_15_gram47_checked : box12898_15_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram47_run box12898_15_gram47_left_eq box12898_15_gram47_right_eq box12898_15_gram48_checked box12898_15_gram51_checked

private def box12898_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram46_right.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_15_gram56_run0 : Option (Grid 12) := box12898_15_gram56_run0Rows.map Grid.ofRows
private theorem box12898_15_gram56_run0_eq : (box12898_15_gram46_right.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_15_gram56_run0 := by decide +kernel

private theorem box12898_15_gram56_run : box12898_15_gram46_right.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_15_gram56_run0 :=
  box12898_15_gram56_run0_eq

private def box12898_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram56_run0 0 0 6 7 (41115277309591) false).map Grid.toRows)
private def box12898_15_gram56_left : Option (Grid 12) := box12898_15_gram56_leftRows.map Grid.ofRows
private theorem box12898_15_gram56_left_eq : splitChild? row12898Orientation.signs box12898_15_gram56_run0 0 0 6 7 (41115277309591) false = box12898_15_gram56_left := by decide +kernel

private def box12898_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram56_run0 0 0 6 7 (41115277309591) true).map Grid.toRows)
private def box12898_15_gram56_right : Option (Grid 12) := box12898_15_gram56_rightRows.map Grid.ofRows
private theorem box12898_15_gram56_right_eq : splitChild? row12898Orientation.signs box12898_15_gram56_run0 0 0 6 7 (41115277309591) true = box12898_15_gram56_right := by decide +kernel

private def box12898_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram56_left.bind (run row12898Orientation.signs 8 0x649884966498849664a361a772a6a376))).map Grid.toRows)
private def box12898_15_gram57_run0 : Option (Grid 12) := box12898_15_gram57_run0Rows.map Grid.ofRows
private theorem box12898_15_gram57_run0_eq : (box12898_15_gram56_left.bind (run row12898Orientation.signs 8 0x649884966498849664a361a772a6a376)) = box12898_15_gram57_run0 := by decide +kernel

private theorem box12898_15_gram57_run : box12898_15_gram56_left.bind (run row12898Orientation.signs 8 0x649884966498849664a361a772a6a376) = box12898_15_gram57_run0 :=
  box12898_15_gram57_run0_eq

private def box12898_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram57_run0 0 0 7 8 (148606277581213) false).map Grid.toRows)
private def box12898_15_gram57_left : Option (Grid 12) := box12898_15_gram57_leftRows.map Grid.ofRows
private theorem box12898_15_gram57_left_eq : splitChild? row12898Orientation.signs box12898_15_gram57_run0 0 0 7 8 (148606277581213) false = box12898_15_gram57_left := by decide +kernel

private def box12898_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram57_run0 0 0 7 8 (148606277581213) true).map Grid.toRows)
private def box12898_15_gram57_right : Option (Grid 12) := box12898_15_gram57_rightRows.map Grid.ofRows
private theorem box12898_15_gram57_right_eq : splitChild? row12898Orientation.signs box12898_15_gram57_run0 0 0 7 8 (148606277581213) true = box12898_15_gram57_right := by decide +kernel

private def box12898_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram57_left.bind (run row12898Orientation.signs 32 0x32b7b286b29572958273726397212130321072b992762176726321303210217672632130321063b861972197b68791766194917275b972b9b697b38797869783))).map Grid.toRows)
private def box12898_15_gram58_run0 : Option (Grid 12) := box12898_15_gram58_run0Rows.map Grid.ofRows
private theorem box12898_15_gram58_run0_eq : (box12898_15_gram57_left.bind (run row12898Orientation.signs 32 0x32b7b286b29572958273726397212130321072b992762176726321303210217672632130321063b861972197b68791766194917275b972b9b697b38797869783)) = box12898_15_gram58_run0 := by decide +kernel

private theorem box12898_15_gram58_run : box12898_15_gram57_left.bind (run row12898Orientation.signs 32 0x32b7b286b29572958273726397212130321072b992762176726321303210217672632130321063b861972197b68791766194917275b972b9b697b38797869783) = box12898_15_gram58_run0 :=
  box12898_15_gram58_run0_eq

def box12898_15_gram58 : Tree 12 := .close 32 0x32b7b286b29572958273726397212130321072b992762176726321303210217672632130321063b861972197b68791766194917275b972b9b697b38797869783
private theorem box12898_15_gram58_checked : box12898_15_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram58_run (by decide +kernel)

private def box12898_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram57_right.bind (run row12898Orientation.signs 32 0x7162713272912130321072b9b2976197928691762176827372637163613221303210217672632130321021a6a27672b96197619497839376917661949783917272b963b893b764a7b687b38774a6978697837483))).map Grid.toRows)
private def box12898_15_gram59_run0 : Option (Grid 12) := box12898_15_gram59_run0Rows.map Grid.ofRows
private theorem box12898_15_gram59_run0_eq : (box12898_15_gram57_right.bind (run row12898Orientation.signs 32 0x7162713272912130321072b9b2976197928691762176827372637163613221303210217672632130321021a6a27672b96197619497839376917661949783917272b963b893b764a7b687b38774a6978697837483)) = box12898_15_gram59_run0 := by decide +kernel

private def box12898_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram59_run0.bind (run row12898Orientation.signs 10 0x7162713272912130321072b9b297619792869176))).map Grid.toRows)
private def box12898_15_gram59_run32 : Option (Grid 12) := box12898_15_gram59_run32Rows.map Grid.ofRows
private theorem box12898_15_gram59_run32_eq : (box12898_15_gram59_run0.bind (run row12898Orientation.signs 10 0x7162713272912130321072b9b297619792869176)) = box12898_15_gram59_run32 := by decide +kernel

private theorem box12898_15_gram59_run : box12898_15_gram57_right.bind (run row12898Orientation.signs 42 0x7162713272912130321072b9b2976197928691762176827372637163613221303210217672632130321021a6a27672b96197619497839376917661949783917272b963b893b764a7b687b38774a6978697837483) = box12898_15_gram59_run32 :=
  run_from_eq row12898Orientation.signs 32 10 0x7162713272912130321072b9b2976197928691762176827372637163613221303210217672632130321021a6a27672b96197619497839376917661949783917272b963b893b764a7b687b38774a6978697837483 box12898_15_gram59_run0_eq (box12898_15_gram59_run32_eq)

def box12898_15_gram59 : Tree 12 := .close 42 0x7162713272912130321072b9b2976197928691762176827372637163613221303210217672632130321021a6a27672b96197619497839376917661949783917272b963b893b764a7b687b38774a6978697837483
private theorem box12898_15_gram59_checked : box12898_15_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram59_run (by decide +kernel)

def box12898_15_gram57 : Tree 12 := .split 8 0x649884966498849664a361a772a6a376 7 8 (148606277581213) box12898_15_gram58 box12898_15_gram59
private theorem box12898_15_gram57_checked : box12898_15_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram57_run box12898_15_gram57_left_eq box12898_15_gram57_right_eq box12898_15_gram58_checked box12898_15_gram59_checked

private def box12898_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram56_right.bind (run row12898Orientation.signs 1 0x9786))).map Grid.toRows)
private def box12898_15_gram60_run0 : Option (Grid 12) := box12898_15_gram60_run0Rows.map Grid.ofRows
private theorem box12898_15_gram60_run0_eq : (box12898_15_gram56_right.bind (run row12898Orientation.signs 1 0x9786)) = box12898_15_gram60_run0 := by decide +kernel

private theorem box12898_15_gram60_run : box12898_15_gram56_right.bind (run row12898Orientation.signs 1 0x9786) = box12898_15_gram60_run0 :=
  box12898_15_gram60_run0_eq

private def box12898_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram60_run0 0 0 7 8 (148606277581213) false).map Grid.toRows)
private def box12898_15_gram60_left : Option (Grid 12) := box12898_15_gram60_leftRows.map Grid.ofRows
private theorem box12898_15_gram60_left_eq : splitChild? row12898Orientation.signs box12898_15_gram60_run0 0 0 7 8 (148606277581213) false = box12898_15_gram60_left := by decide +kernel

private def box12898_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram60_run0 0 0 7 8 (148606277581213) true).map Grid.toRows)
private def box12898_15_gram60_right : Option (Grid 12) := box12898_15_gram60_rightRows.map Grid.ofRows
private theorem box12898_15_gram60_right_eq : splitChild? row12898Orientation.signs box12898_15_gram60_run0 0 0 7 8 (148606277581213) true = box12898_15_gram60_right := by decide +kernel

private def box12898_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram60_left.bind (run row12898Orientation.signs 9 0x97839376978363b893b7b687b38797838173))).map Grid.toRows)
private def box12898_15_gram61_run0 : Option (Grid 12) := box12898_15_gram61_run0Rows.map Grid.ofRows
private theorem box12898_15_gram61_run0_eq : (box12898_15_gram60_left.bind (run row12898Orientation.signs 9 0x97839376978363b893b7b687b38797838173)) = box12898_15_gram61_run0 := by decide +kernel

private theorem box12898_15_gram61_run : box12898_15_gram60_left.bind (run row12898Orientation.signs 9 0x97839376978363b893b7b687b38797838173) = box12898_15_gram61_run0 :=
  box12898_15_gram61_run0_eq

private def box12898_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram61_run0 0 0 6 7 (46734729987586) false).map Grid.toRows)
private def box12898_15_gram61_left : Option (Grid 12) := box12898_15_gram61_leftRows.map Grid.ofRows
private theorem box12898_15_gram61_left_eq : splitChild? row12898Orientation.signs box12898_15_gram61_run0 0 0 6 7 (46734729987586) false = box12898_15_gram61_left := by decide +kernel

private def box12898_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram61_run0 0 0 6 7 (46734729987586) true).map Grid.toRows)
private def box12898_15_gram61_right : Option (Grid 12) := box12898_15_gram61_rightRows.map Grid.ofRows
private theorem box12898_15_gram61_right_eq : splitChild? row12898Orientation.signs box12898_15_gram61_run0 0 0 6 7 (46734729987586) true = box12898_15_gram61_right := by decide +kernel

private def box12898_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram61_left.bind (run row12898Orientation.signs 32 0x76323261632121306120321072b9b29792762176b295726360322130321072b9927621767263213032102176603121306197917661943260649884969176619464a3a37691766194917272b963b8639893b761a7b68772a697869376))).map Grid.toRows)
private def box12898_15_gram62_run0 : Option (Grid 12) := box12898_15_gram62_run0Rows.map Grid.ofRows
private theorem box12898_15_gram62_run0_eq : (box12898_15_gram61_left.bind (run row12898Orientation.signs 32 0x76323261632121306120321072b9b29792762176b295726360322130321072b9927621767263213032102176603121306197917661943260649884969176619464a3a37691766194917272b963b8639893b761a7b68772a697869376)) = box12898_15_gram62_run0 := by decide +kernel

private def box12898_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram62_run0.bind (run row12898Orientation.signs 14 0x76323261632121306120321072b9b29792762176b295726360322130))).map Grid.toRows)
private def box12898_15_gram62_run32 : Option (Grid 12) := box12898_15_gram62_run32Rows.map Grid.ofRows
private theorem box12898_15_gram62_run32_eq : (box12898_15_gram62_run0.bind (run row12898Orientation.signs 14 0x76323261632121306120321072b9b29792762176b295726360322130)) = box12898_15_gram62_run32 := by decide +kernel

private theorem box12898_15_gram62_run : box12898_15_gram61_left.bind (run row12898Orientation.signs 46 0x76323261632121306120321072b9b29792762176b295726360322130321072b9927621767263213032102176603121306197917661943260649884969176619464a3a37691766194917272b963b8639893b761a7b68772a697869376) = box12898_15_gram62_run32 :=
  run_from_eq row12898Orientation.signs 32 14 0x76323261632121306120321072b9b29792762176b295726360322130321072b9927621767263213032102176603121306197917661943260649884969176619464a3a37691766194917272b963b8639893b761a7b68772a697869376 box12898_15_gram62_run0_eq (box12898_15_gram62_run32_eq)

def box12898_15_gram62 : Tree 12 := .close 46 0x76323261632121306120321072b9b29792762176b295726360322130321072b9927621767263213032102176603121306197917661943260649884969176619464a3a37691766194917272b963b8639893b761a7b68772a697869376
private theorem box12898_15_gram62_checked : box12898_15_gram62.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram62_run (by decide +kernel)

private def box12898_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram61_right.bind (run row12898Orientation.signs 32 0x64a8649884969176619464a8649884969176619464a8649884969176619464a8649884969176619464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884967295918372b964a884969786a8769376))).map Grid.toRows)
private def box12898_15_gram63_run0 : Option (Grid 12) := box12898_15_gram63_run0Rows.map Grid.ofRows
private theorem box12898_15_gram63_run0_eq : (box12898_15_gram61_right.bind (run row12898Orientation.signs 32 0x64a8649884969176619464a8649884969176619464a8649884969176619464a8649884969176619464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884967295918372b964a884969786a8769376)) = box12898_15_gram63_run0 := by decide +kernel

private def box12898_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram63_run0.bind (run row12898Orientation.signs 14 0x64a8649884969176619464a8649884969176619464a8649884969176))).map Grid.toRows)
private def box12898_15_gram63_run32 : Option (Grid 12) := box12898_15_gram63_run32Rows.map Grid.ofRows
private theorem box12898_15_gram63_run32_eq : (box12898_15_gram63_run0.bind (run row12898Orientation.signs 14 0x64a8649884969176619464a8649884969176619464a8649884969176)) = box12898_15_gram63_run32 := by decide +kernel

private theorem box12898_15_gram63_run : box12898_15_gram61_right.bind (run row12898Orientation.signs 46 0x64a8649884969176619464a8649884969176619464a8649884969176619464a8649884969176619464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884967295918372b964a884969786a8769376) = box12898_15_gram63_run32 :=
  run_from_eq row12898Orientation.signs 32 14 0x64a8649884969176619464a8649884969176619464a8649884969176619464a8649884969176619464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884967295918372b964a884969786a8769376 box12898_15_gram63_run0_eq (box12898_15_gram63_run32_eq)

private def box12898_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram63_run32 0 0 7 8 (143385714217380) false).map Grid.toRows)
private def box12898_15_gram63_left : Option (Grid 12) := box12898_15_gram63_leftRows.map Grid.ofRows
private theorem box12898_15_gram63_left_eq : splitChild? row12898Orientation.signs box12898_15_gram63_run32 0 0 7 8 (143385714217380) false = box12898_15_gram63_left := by decide +kernel

private def box12898_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram63_run32 0 0 7 8 (143385714217380) true).map Grid.toRows)
private def box12898_15_gram63_right : Option (Grid 12) := box12898_15_gram63_rightRows.map Grid.ofRows
private theorem box12898_15_gram63_right_eq : splitChild? row12898Orientation.signs box12898_15_gram63_run32 0 0 7 8 (143385714217380) true = box12898_15_gram63_right := by decide +kernel

private def box12898_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram63_left.bind (run row12898Orientation.signs 15 0x632121303210217672636172213032102176726332106197219763879786))).map Grid.toRows)
private def box12898_15_gram64_run0 : Option (Grid 12) := box12898_15_gram64_run0Rows.map Grid.ofRows
private theorem box12898_15_gram64_run0_eq : (box12898_15_gram63_left.bind (run row12898Orientation.signs 15 0x632121303210217672636172213032102176726332106197219763879786)) = box12898_15_gram64_run0 := by decide +kernel

private theorem box12898_15_gram64_run : box12898_15_gram63_left.bind (run row12898Orientation.signs 15 0x632121303210217672636172213032102176726332106197219763879786) = box12898_15_gram64_run0 :=
  box12898_15_gram64_run0_eq

def box12898_15_gram64 : Tree 12 := .close 15 0x632121303210217672636172213032102176726332106197219763879786
private theorem box12898_15_gram64_checked : box12898_15_gram64.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram64_run (by decide +kernel)

private def box12898_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram63_right.bind (run row12898Orientation.signs 23 0x7652726121306120321021767263603260312130321065972176729575b972b963b86197b6879786917661949783))).map Grid.toRows)
private def box12898_15_gram65_run0 : Option (Grid 12) := box12898_15_gram65_run0Rows.map Grid.ofRows
private theorem box12898_15_gram65_run0_eq : (box12898_15_gram63_right.bind (run row12898Orientation.signs 23 0x7652726121306120321021767263603260312130321065972176729575b972b963b86197b6879786917661949783)) = box12898_15_gram65_run0 := by decide +kernel

private theorem box12898_15_gram65_run : box12898_15_gram63_right.bind (run row12898Orientation.signs 23 0x7652726121306120321021767263603260312130321065972176729575b972b963b86197b6879786917661949783) = box12898_15_gram65_run0 :=
  box12898_15_gram65_run0_eq

def box12898_15_gram65 : Tree 12 := .close 23 0x7652726121306120321021767263603260312130321065972176729575b972b963b86197b6879786917661949783
private theorem box12898_15_gram65_checked : box12898_15_gram65.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram65_run (by decide +kernel)

def box12898_15_gram63 : Tree 12 := .split 46 0x64a8649884969176619464a8649884969176619464a8649884969176619464a8649884969176619464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884967295918372b964a884969786a8769376 7 8 (143385714217380) box12898_15_gram64 box12898_15_gram65
private theorem box12898_15_gram63_checked : box12898_15_gram63.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram63_run box12898_15_gram63_left_eq box12898_15_gram63_right_eq box12898_15_gram64_checked box12898_15_gram65_checked

def box12898_15_gram61 : Tree 12 := .split 9 0x97839376978363b893b7b687b38797838173 6 7 (46734729987586) box12898_15_gram62 box12898_15_gram63
private theorem box12898_15_gram61_checked : box12898_15_gram61.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram61_run box12898_15_gram61_left_eq box12898_15_gram61_right_eq box12898_15_gram62_checked box12898_15_gram63_checked

private def box12898_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram60_right.bind (run row12898Orientation.signs 31 0x63212130321021767263617221303210217672633210217661979176619491766194917272b964a8649884967295978363b864a893b7b687b3879786a876))).map Grid.toRows)
private def box12898_15_gram66_run0 : Option (Grid 12) := box12898_15_gram66_run0Rows.map Grid.ofRows
private theorem box12898_15_gram66_run0_eq : (box12898_15_gram60_right.bind (run row12898Orientation.signs 31 0x63212130321021767263617221303210217672633210217661979176619491766194917272b964a8649884967295978363b864a893b7b687b3879786a876)) = box12898_15_gram66_run0 := by decide +kernel

private theorem box12898_15_gram66_run : box12898_15_gram60_right.bind (run row12898Orientation.signs 31 0x63212130321021767263617221303210217672633210217661979176619491766194917272b964a8649884967295978363b864a893b7b687b3879786a876) = box12898_15_gram66_run0 :=
  box12898_15_gram66_run0_eq

def box12898_15_gram66 : Tree 12 := .close 31 0x63212130321021767263617221303210217672633210217661979176619491766194917272b964a8649884967295978363b864a893b7b687b3879786a876
private theorem box12898_15_gram66_checked : box12898_15_gram66.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram66_run (by decide +kernel)

def box12898_15_gram60 : Tree 12 := .split 1 0x9786 7 8 (148606277581213) box12898_15_gram61 box12898_15_gram66
private theorem box12898_15_gram60_checked : box12898_15_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram60_run box12898_15_gram60_left_eq box12898_15_gram60_right_eq box12898_15_gram61_checked box12898_15_gram66_checked

def box12898_15_gram56 : Tree 12 := .split 2 0x93b8b387 6 7 (41115277309591) box12898_15_gram57 box12898_15_gram60
private theorem box12898_15_gram56_checked : box12898_15_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram56_run box12898_15_gram56_left_eq box12898_15_gram56_right_eq box12898_15_gram57_checked box12898_15_gram60_checked

def box12898_15_gram46 : Tree 12 := .split 2 0x61a77263 7 8 (138165150853548) box12898_15_gram47 box12898_15_gram56
theorem box12898_15_gram46_checked : box12898_15_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram46_run box12898_15_gram46_left_eq box12898_15_gram46_right_eq box12898_15_gram47_checked box12898_15_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
