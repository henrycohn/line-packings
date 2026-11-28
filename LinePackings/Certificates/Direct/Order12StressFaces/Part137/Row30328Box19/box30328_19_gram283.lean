module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_19_gram283_run : box30328_19_gram282_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram282_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram282_left

private def box30328_19_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram282_left 0 0 0 5 (184529626984456) false).map Grid.toRows)
private def box30328_19_gram283_left : Option (Grid 12) := box30328_19_gram283_leftRows.map Grid.ofRows
private theorem box30328_19_gram283_left_eq : splitChild? row30328Orientation.signs box30328_19_gram282_left 0 0 0 5 (184529626984456) false = box30328_19_gram283_left := by decide +kernel

private def box30328_19_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram282_left 0 0 0 5 (184529626984456) true).map Grid.toRows)
private def box30328_19_gram283_right : Option (Grid 12) := box30328_19_gram283_rightRows.map Grid.ofRows
private theorem box30328_19_gram283_right_eq : splitChild? row30328Orientation.signs box30328_19_gram282_left 0 0 0 5 (184529626984456) true = box30328_19_gram283_right := by decide +kernel

private theorem box30328_19_gram284_run : box30328_19_gram283_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram283_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram283_left

private def box30328_19_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram283_left 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram284_left : Option (Grid 12) := box30328_19_gram284_leftRows.map Grid.ofRows
private theorem box30328_19_gram284_left_eq : splitChild? row30328Orientation.signs box30328_19_gram283_left 0 0 0 7 (92719166090920) false = box30328_19_gram284_left := by decide +kernel

private def box30328_19_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram283_left 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram284_right : Option (Grid 12) := box30328_19_gram284_rightRows.map Grid.ofRows
private theorem box30328_19_gram284_right_eq : splitChild? row30328Orientation.signs box30328_19_gram283_left 0 0 0 7 (92719166090920) true = box30328_19_gram284_right := by decide +kernel

private theorem box30328_19_gram285_run : box30328_19_gram284_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram284_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram284_left

private def box30328_19_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram284_left 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram285_left : Option (Grid 12) := box30328_19_gram285_leftRows.map Grid.ofRows
private theorem box30328_19_gram285_left_eq : splitChild? row30328Orientation.signs box30328_19_gram284_left 0 0 5 7 (-186226320703543) false = box30328_19_gram285_left := by decide +kernel

private def box30328_19_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram284_left 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram285_right : Option (Grid 12) := box30328_19_gram285_rightRows.map Grid.ofRows
private theorem box30328_19_gram285_right_eq : splitChild? row30328Orientation.signs box30328_19_gram284_left 0 0 5 7 (-186226320703543) true = box30328_19_gram285_right := by decide +kernel

private def box30328_19_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram285_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram286_run0 : Option (Grid 12) := box30328_19_gram286_run0Rows.map Grid.ofRows
private theorem box30328_19_gram286_run0_eq : (box30328_19_gram285_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram286_run0 := by decide +kernel

private theorem box30328_19_gram286_run : box30328_19_gram285_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram286_run0 :=
  box30328_19_gram286_run0_eq

def box30328_19_gram286 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram286_checked : box30328_19_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram286_run (by decide +kernel)

private def box30328_19_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram285_right.bind (run row30328Orientation.signs 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram287_run0 : Option (Grid 12) := box30328_19_gram287_run0Rows.map Grid.ofRows
private theorem box30328_19_gram287_run0_eq : (box30328_19_gram285_right.bind (run row30328Orientation.signs 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_19_gram287_run0 := by decide +kernel

private theorem box30328_19_gram287_run : box30328_19_gram285_right.bind (run row30328Orientation.signs 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_19_gram287_run0 :=
  box30328_19_gram287_run0_eq

private def box30328_19_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram287_run0 0 0 0 5 (173053319372764) false).map Grid.toRows)
private def box30328_19_gram287_left : Option (Grid 12) := box30328_19_gram287_leftRows.map Grid.ofRows
private theorem box30328_19_gram287_left_eq : splitChild? row30328Orientation.signs box30328_19_gram287_run0 0 0 0 5 (173053319372764) false = box30328_19_gram287_left := by decide +kernel

private def box30328_19_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram287_run0 0 0 0 5 (173053319372764) true).map Grid.toRows)
private def box30328_19_gram287_right : Option (Grid 12) := box30328_19_gram287_rightRows.map Grid.ofRows
private theorem box30328_19_gram287_right_eq : splitChild? row30328Orientation.signs box30328_19_gram287_run0 0 0 0 5 (173053319372764) true = box30328_19_gram287_right := by decide +kernel

private def box30328_19_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram287_left.bind (run row30328Orientation.signs 32 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a37272a032a0a372b052a051a1b0b2a072a032706520a0b5b0a5b052a051a1b0b2a072a06072b052a0512150))).map Grid.toRows)
private def box30328_19_gram288_run0 : Option (Grid 12) := box30328_19_gram288_run0Rows.map Grid.ofRows
private theorem box30328_19_gram288_run0_eq : (box30328_19_gram287_left.bind (run row30328Orientation.signs 32 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a37272a032a0a372b052a051a1b0b2a072a032706520a0b5b0a5b052a051a1b0b2a072a06072b052a0512150)) = box30328_19_gram288_run0 := by decide +kernel

private def box30328_19_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram288_run0.bind (run row30328Orientation.signs 32 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5))).map Grid.toRows)
private def box30328_19_gram288_run32 : Option (Grid 12) := box30328_19_gram288_run32Rows.map Grid.ofRows
private theorem box30328_19_gram288_run32_eq : (box30328_19_gram288_run0.bind (run row30328Orientation.signs 32 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5)) = box30328_19_gram288_run32 := by decide +kernel

private def box30328_19_gram288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram288_run32.bind (run row30328Orientation.signs 1 0x3172))).map Grid.toRows)
private def box30328_19_gram288_run64 : Option (Grid 12) := box30328_19_gram288_run64Rows.map Grid.ofRows
private theorem box30328_19_gram288_run64_eq : (box30328_19_gram288_run32.bind (run row30328Orientation.signs 1 0x3172)) = box30328_19_gram288_run64 := by decide +kernel

private theorem box30328_19_gram288_run : box30328_19_gram287_left.bind (run row30328Orientation.signs 65 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a37272a032a0a372b052a051a1b0b2a072a032706520a0b5b0a5b052a051a1b0b2a072a06072b052a0512150) = box30328_19_gram288_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a37272a032a0a372b052a051a1b0b2a072a032706520a0b5b0a5b052a051a1b0b2a072a06072b052a0512150 box30328_19_gram288_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5 box30328_19_gram288_run32_eq (box30328_19_gram288_run64_eq))

private def box30328_19_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram288_run64 0 0 0 7 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram288_left : Option (Grid 12) := box30328_19_gram288_leftRows.map Grid.ofRows
private theorem box30328_19_gram288_left_eq : splitChild? row30328Orientation.signs box30328_19_gram288_run64 0 0 0 7 (81242858479228) false = box30328_19_gram288_left := by decide +kernel

private def box30328_19_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram288_run64 0 0 0 7 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram288_right : Option (Grid 12) := box30328_19_gram288_rightRows.map Grid.ofRows
private theorem box30328_19_gram288_right_eq : splitChild? row30328Orientation.signs box30328_19_gram288_run64 0 0 0 7 (81242858479228) true = box30328_19_gram288_right := by decide +kernel

private def box30328_19_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram288_left.bind (run row30328Orientation.signs 32 0x865353828532653265b063707630321063b831b782b66073865382536072653265b071b072a0321063b853b7867382738753a072b3706370b1703170b31053106072b052b271b07171b072a03170))).map Grid.toRows)
private def box30328_19_gram289_run0 : Option (Grid 12) := box30328_19_gram289_run0Rows.map Grid.ofRows
private theorem box30328_19_gram289_run0_eq : (box30328_19_gram288_left.bind (run row30328Orientation.signs 32 0x865353828532653265b063707630321063b831b782b66073865382536072653265b071b072a0321063b853b7867382738753a072b3706370b1703170b31053106072b052b271b07171b072a03170)) = box30328_19_gram289_run0 := by decide +kernel

private def box30328_19_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram289_run0.bind (run row30328Orientation.signs 7 0x865353828532653265b063707630))).map Grid.toRows)
private def box30328_19_gram289_run32 : Option (Grid 12) := box30328_19_gram289_run32Rows.map Grid.ofRows
private theorem box30328_19_gram289_run32_eq : (box30328_19_gram289_run0.bind (run row30328Orientation.signs 7 0x865353828532653265b063707630)) = box30328_19_gram289_run32 := by decide +kernel

private theorem box30328_19_gram289_run : box30328_19_gram288_left.bind (run row30328Orientation.signs 39 0x865353828532653265b063707630321063b831b782b66073865382536072653265b071b072a0321063b853b7867382738753a072b3706370b1703170b31053106072b052b271b07171b072a03170) = box30328_19_gram289_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x865353828532653265b063707630321063b831b782b66073865382536072653265b071b072a0321063b853b7867382738753a072b3706370b1703170b31053106072b052b271b07171b072a03170 box30328_19_gram289_run0_eq (box30328_19_gram289_run32_eq)

def box30328_19_gram289 : Tree 12 := .close 39 0x865353828532653265b063707630321063b831b782b66073865382536072653265b071b072a0321063b853b7867382738753a072b3706370b1703170b31053106072b052b271b07171b072a03170
private theorem box30328_19_gram289_checked : box30328_19_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram288_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram289_run (by decide +kernel)

private def box30328_19_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram288_right.bind (run row30328Orientation.signs 25 0x82b6b26565838653825353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321063703170))).map Grid.toRows)
private def box30328_19_gram290_run0 : Option (Grid 12) := box30328_19_gram290_run0Rows.map Grid.ofRows
private theorem box30328_19_gram290_run0_eq : (box30328_19_gram288_right.bind (run row30328Orientation.signs 25 0x82b6b26565838653825353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321063703170)) = box30328_19_gram290_run0 := by decide +kernel

private theorem box30328_19_gram290_run : box30328_19_gram288_right.bind (run row30328Orientation.signs 25 0x82b6b26565838653825353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321063703170) = box30328_19_gram290_run0 :=
  box30328_19_gram290_run0_eq

def box30328_19_gram290 : Tree 12 := .close 25 0x82b6b26565838653825353828532653263b882b686538253653263b853b7b3a5867382738753b370b3105310321063703170
private theorem box30328_19_gram290_checked : box30328_19_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram288_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram290_run (by decide +kernel)

def box30328_19_gram288 : Tree 12 := .split 65 0x317232a0a37232a0a37272a032a0a372a051a1b071b072a032a0a0b5b0a5a3726072b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a37272a032a0a372b052a051a1b0b2a072a032706520a0b5b0a5b052a051a1b0b2a072a06072b052a0512150 0 7 (81242858479228) box30328_19_gram289 box30328_19_gram290
private theorem box30328_19_gram288_checked : box30328_19_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram287_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram288_run box30328_19_gram288_left_eq box30328_19_gram288_right_eq box30328_19_gram289_checked box30328_19_gram290_checked

private def box30328_19_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram287_right.bind (run row30328Orientation.signs 16 0xa8b7a0b5b0a56072b052a051ba2187b0a1b0b2a072a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram291_run0 : Option (Grid 12) := box30328_19_gram291_run0Rows.map Grid.ofRows
private theorem box30328_19_gram291_run0_eq : (box30328_19_gram287_right.bind (run row30328Orientation.signs 16 0xa8b7a0b5b0a56072b052a051ba2187b0a1b0b2a072a0a0b5b0a5b052a0512150)) = box30328_19_gram291_run0 := by decide +kernel

private theorem box30328_19_gram291_run : box30328_19_gram287_right.bind (run row30328Orientation.signs 16 0xa8b7a0b5b0a56072b052a051ba2187b0a1b0b2a072a0a0b5b0a5b052a0512150) = box30328_19_gram291_run0 :=
  box30328_19_gram291_run0_eq

private def box30328_19_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram291_run0 0 0 0 7 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram291_left : Option (Grid 12) := box30328_19_gram291_leftRows.map Grid.ofRows
private theorem box30328_19_gram291_left_eq : splitChild? row30328Orientation.signs box30328_19_gram291_run0 0 0 0 7 (81242858479228) false = box30328_19_gram291_left := by decide +kernel

private def box30328_19_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram291_run0 0 0 0 7 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram291_right : Option (Grid 12) := box30328_19_gram291_rightRows.map Grid.ofRows
private theorem box30328_19_gram291_right_eq : splitChild? row30328Orientation.signs box30328_19_gram291_run0 0 0 0 7 (81242858479228) true = box30328_19_gram291_right := by decide +kernel

private def box30328_19_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram291_left.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5a0b5b1a5b0a586738073a85387536072b052a051a1b071b0b3a0b2a072a0a37063705370))).map Grid.toRows)
private def box30328_19_gram292_run0 : Option (Grid 12) := box30328_19_gram292_run0Rows.map Grid.ofRows
private theorem box30328_19_gram292_run0_eq : (box30328_19_gram291_left.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5a0b5b1a5b0a586738073a85387536072b052a051a1b071b0b3a0b2a072a0a37063705370)) = box30328_19_gram292_run0 := by decide +kernel

private def box30328_19_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram292_run0.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052))).map Grid.toRows)
private def box30328_19_gram292_run32 : Option (Grid 12) := box30328_19_gram292_run32Rows.map Grid.ofRows
private theorem box30328_19_gram292_run32_eq : (box30328_19_gram292_run0.bind (run row30328Orientation.signs 32 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052)) = box30328_19_gram292_run32 := by decide +kernel

private def box30328_19_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram292_run32.bind (run row30328Orientation.signs 15 0x65838653538265728532653263707630321063b882b6b3a5867387538253))).map Grid.toRows)
private def box30328_19_gram292_run64 : Option (Grid 12) := box30328_19_gram292_run64Rows.map Grid.ofRows
private theorem box30328_19_gram292_run64_eq : (box30328_19_gram292_run32.bind (run row30328Orientation.signs 15 0x65838653538265728532653263707630321063b882b6b3a5867387538253)) = box30328_19_gram292_run64 := by decide +kernel

private theorem box30328_19_gram292_run : box30328_19_gram291_left.bind (run row30328Orientation.signs 79 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5a0b5b1a5b0a586738073a85387536072b052a051a1b071b0b3a0b2a072a0a37063705370) = box30328_19_gram292_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5a0b5b1a5b0a586738073a85387536072b052a051a1b071b0b3a0b2a072a0a37063705370 box30328_19_gram292_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052 box30328_19_gram292_run32_eq (box30328_19_gram292_run64_eq))

def box30328_19_gram292 : Tree 12 := .close 79 0x65838653538265728532653263707630321063b882b6b3a5867387538253b370637031708730b3105310321063b8865386726072805271b072a0b370637031706520b31063b882b6a2b5a0b5b1a5b0a586738253b3a2a37231726072b052a051ba21a1b071b0b2a082a072a0b37063703270317063b882b6a2b5a0b5b1a5b0a586738073a85387536072b052a051a1b071b0b3a0b2a072a0a37063705370
private theorem box30328_19_gram292_checked : box30328_19_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram291_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram292_run (by decide +kernel)

private def box30328_19_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram291_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram293_run0 : Option (Grid 12) := box30328_19_gram293_run0Rows.map Grid.ofRows
private theorem box30328_19_gram293_run0_eq : (box30328_19_gram291_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram293_run0 := by decide +kernel

private theorem box30328_19_gram293_run : box30328_19_gram291_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram293_run0 :=
  box30328_19_gram293_run0_eq

def box30328_19_gram293 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram293_checked : box30328_19_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram293_run (by decide +kernel)

def box30328_19_gram291 : Tree 12 := .split 16 0xa8b7a0b5b0a56072b052a051ba2187b0a1b0b2a072a0a0b5b0a5b052a0512150 0 7 (81242858479228) box30328_19_gram292 box30328_19_gram293
private theorem box30328_19_gram291_checked : box30328_19_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram287_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram291_run box30328_19_gram291_left_eq box30328_19_gram291_right_eq box30328_19_gram292_checked box30328_19_gram293_checked

def box30328_19_gram287 : Tree 12 := .split 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (173053319372764) box30328_19_gram288 box30328_19_gram291
private theorem box30328_19_gram287_checked : box30328_19_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram287_run box30328_19_gram287_left_eq box30328_19_gram287_right_eq box30328_19_gram288_checked box30328_19_gram291_checked

def box30328_19_gram285 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram286 box30328_19_gram287
private theorem box30328_19_gram285_checked : box30328_19_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram285_run box30328_19_gram285_left_eq box30328_19_gram285_right_eq box30328_19_gram286_checked box30328_19_gram287_checked

private def box30328_19_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram284_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram294_run0 : Option (Grid 12) := box30328_19_gram294_run0Rows.map Grid.ofRows
private theorem box30328_19_gram294_run0_eq : (box30328_19_gram284_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram294_run0 := by decide +kernel

private theorem box30328_19_gram294_run : box30328_19_gram284_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram294_run0 :=
  box30328_19_gram294_run0_eq

def box30328_19_gram294 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram294_checked : box30328_19_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram284_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram294_run (by decide +kernel)

def box30328_19_gram284 : Tree 12 := .split 0 0x0 0 7 (92719166090920) box30328_19_gram285 box30328_19_gram294
private theorem box30328_19_gram284_checked : box30328_19_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram283_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram284_run box30328_19_gram284_left_eq box30328_19_gram284_right_eq box30328_19_gram285_checked box30328_19_gram294_checked

private def box30328_19_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram283_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram295_run0 : Option (Grid 12) := box30328_19_gram295_run0Rows.map Grid.ofRows
private theorem box30328_19_gram295_run0_eq : (box30328_19_gram283_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram295_run0 := by decide +kernel

private theorem box30328_19_gram295_run : box30328_19_gram283_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram295_run0 :=
  box30328_19_gram295_run0_eq

def box30328_19_gram295 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram295_checked : box30328_19_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram295_run (by decide +kernel)

def box30328_19_gram283 : Tree 12 := .split 0 0x0 0 5 (184529626984456) box30328_19_gram284 box30328_19_gram295
theorem box30328_19_gram283_checked : box30328_19_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram282_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram283_run box30328_19_gram283_left_eq box30328_19_gram283_right_eq box30328_19_gram284_checked box30328_19_gram295_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
