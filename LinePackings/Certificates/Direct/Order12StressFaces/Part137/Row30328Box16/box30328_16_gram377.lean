module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram377_run : box30328_16_gram359_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram359_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram359_right

private def box30328_16_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram359_right 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram377_left : Option (Grid 12) := box30328_16_gram377_leftRows.map Grid.ofRows
private theorem box30328_16_gram377_left_eq : splitChild? row30328Orientation.signs box30328_16_gram359_right 0 0 0 7 (137666693116435) false = box30328_16_gram377_left := by decide +kernel

private def box30328_16_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram359_right 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram377_right : Option (Grid 12) := box30328_16_gram377_rightRows.map Grid.ofRows
private theorem box30328_16_gram377_right_eq : splitChild? row30328Orientation.signs box30328_16_gram359_right 0 0 0 7 (137666693116435) true = box30328_16_gram377_right := by decide +kernel

private def box30328_16_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram377_left.bind (run row30328Orientation.signs 4 0x637272a03270a072))).map Grid.toRows)
private def box30328_16_gram378_run0 : Option (Grid 12) := box30328_16_gram378_run0Rows.map Grid.ofRows
private theorem box30328_16_gram378_run0_eq : (box30328_16_gram377_left.bind (run row30328Orientation.signs 4 0x637272a03270a072)) = box30328_16_gram378_run0 := by decide +kernel

private theorem box30328_16_gram378_run : box30328_16_gram377_left.bind (run row30328Orientation.signs 4 0x637272a03270a072) = box30328_16_gram378_run0 :=
  box30328_16_gram378_run0_eq

private def box30328_16_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram378_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram378_left : Option (Grid 12) := box30328_16_gram378_leftRows.map Grid.ofRows
private theorem box30328_16_gram378_left_eq : splitChild? row30328Orientation.signs box30328_16_gram378_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram378_left := by decide +kernel

private def box30328_16_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram378_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram378_right : Option (Grid 12) := box30328_16_gram378_rightRows.map Grid.ofRows
private theorem box30328_16_gram378_right_eq : splitChild? row30328Orientation.signs box30328_16_gram378_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram378_right := by decide +kernel

private def box30328_16_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram378_left.bind (run row30328Orientation.signs 15 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75))).map Grid.toRows)
private def box30328_16_gram379_run0 : Option (Grid 12) := box30328_16_gram379_run0Rows.map Grid.ofRows
private theorem box30328_16_gram379_run0_eq : (box30328_16_gram378_left.bind (run row30328Orientation.signs 15 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75)) = box30328_16_gram379_run0 := by decide +kernel

private theorem box30328_16_gram379_run : box30328_16_gram378_left.bind (run row30328Orientation.signs 15 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75) = box30328_16_gram379_run0 :=
  box30328_16_gram379_run0_eq

private def box30328_16_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram379_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram379_left : Option (Grid 12) := box30328_16_gram379_leftRows.map Grid.ofRows
private theorem box30328_16_gram379_left_eq : splitChild? row30328Orientation.signs box30328_16_gram379_run0 0 0 0 5 (149210258988269) false = box30328_16_gram379_left := by decide +kernel

private def box30328_16_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram379_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram379_right : Option (Grid 12) := box30328_16_gram379_rightRows.map Grid.ofRows
private theorem box30328_16_gram379_right_eq : splitChild? row30328Orientation.signs box30328_16_gram379_run0 0 0 0 5 (149210258988269) true = box30328_16_gram379_right := by decide +kernel

private def box30328_16_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram379_left.bind (run row30328Orientation.signs 32 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150))).map Grid.toRows)
private def box30328_16_gram380_run0 : Option (Grid 12) := box30328_16_gram380_run0Rows.map Grid.ofRows
private theorem box30328_16_gram380_run0_eq : (box30328_16_gram379_left.bind (run row30328Orientation.signs 32 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150)) = box30328_16_gram380_run0 := by decide +kernel

private def box30328_16_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram380_run0.bind (run row30328Orientation.signs 32 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a6726572))).map Grid.toRows)
private def box30328_16_gram380_run32 : Option (Grid 12) := box30328_16_gram380_run32Rows.map Grid.ofRows
private theorem box30328_16_gram380_run32_eq : (box30328_16_gram380_run0.bind (run row30328Orientation.signs 32 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a6726572)) = box30328_16_gram380_run32 := by decide +kernel

private def box30328_16_gram380_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram380_run32.bind (run row30328Orientation.signs 20 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a0))).map Grid.toRows)
private def box30328_16_gram380_run64 : Option (Grid 12) := box30328_16_gram380_run64Rows.map Grid.ofRows
private theorem box30328_16_gram380_run64_eq : (box30328_16_gram380_run32.bind (run row30328Orientation.signs 20 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a0)) = box30328_16_gram380_run64 := by decide +kernel

private theorem box30328_16_gram380_run : box30328_16_gram379_left.bind (run row30328Orientation.signs 84 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150) = box30328_16_gram380_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150 box30328_16_gram380_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a6726572 box30328_16_gram380_run32_eq (box30328_16_gram380_run64_eq))

def box30328_16_gram380 : Tree 12 := .close 84 0x65206587876560738732653263b882b68653637232a087306520531063b8a3b760733172805286a063b882b6a853637286a0b3a0a3b78073a8538753a8b0b3a0b2a032a05310a8b7a3b753b7b0738073875331726052b3a032a0823071305310a3b753b7a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150
private theorem box30328_16_gram380_checked : box30328_16_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram379_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram380_run (by decide +kernel)

private def box30328_16_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram379_right.bind (run row30328Orientation.signs 32 0xa8b78073a8538753531053b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b052605265a0b3a0b2a0a6726572a372605272a032a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a52150))).map Grid.toRows)
private def box30328_16_gram381_run0 : Option (Grid 12) := box30328_16_gram381_run0Rows.map Grid.ofRows
private theorem box30328_16_gram381_run0_eq : (box30328_16_gram379_right.bind (run row30328Orientation.signs 32 0xa8b78073a8538753531053b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b052605265a0b3a0b2a0a6726572a372605272a032a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a52150)) = box30328_16_gram381_run0 := by decide +kernel

private def box30328_16_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram381_run0.bind (run row30328Orientation.signs 5 0xa8b78073a85387535310))).map Grid.toRows)
private def box30328_16_gram381_run32 : Option (Grid 12) := box30328_16_gram381_run32Rows.map Grid.ofRows
private theorem box30328_16_gram381_run32_eq : (box30328_16_gram381_run0.bind (run row30328Orientation.signs 5 0xa8b78073a85387535310)) = box30328_16_gram381_run32 := by decide +kernel

private theorem box30328_16_gram381_run : box30328_16_gram379_right.bind (run row30328Orientation.signs 37 0xa8b78073a8538753531053b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b052605265a0b3a0b2a0a6726572a372605272a032a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a52150) = box30328_16_gram381_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa8b78073a8538753531053b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b052605265a0b3a0b2a0a6726572a372605272a032a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a52150 box30328_16_gram381_run0_eq (box30328_16_gram381_run32_eq)

private def box30328_16_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram381_run32 0 0 0 7 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram381_left : Option (Grid 12) := box30328_16_gram381_leftRows.map Grid.ofRows
private theorem box30328_16_gram381_left_eq : splitChild? row30328Orientation.signs box30328_16_gram381_run32 0 0 0 7 (126123127244601) false = box30328_16_gram381_left := by decide +kernel

private def box30328_16_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram381_run32 0 0 0 7 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram381_right : Option (Grid 12) := box30328_16_gram381_rightRows.map Grid.ofRows
private theorem box30328_16_gram381_right_eq : splitChild? row30328Orientation.signs box30328_16_gram381_run32 0 0 0 7 (126123127244601) true = box30328_16_gram381_right := by decide +kernel

private def box30328_16_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram381_left.bind (run row30328Orientation.signs 22 0x60736052653263b865838673637063b886738753605263705310321063b86572607286a072a0b37031707130))).map Grid.toRows)
private def box30328_16_gram382_run0 : Option (Grid 12) := box30328_16_gram382_run0Rows.map Grid.ofRows
private theorem box30328_16_gram382_run0_eq : (box30328_16_gram381_left.bind (run row30328Orientation.signs 22 0x60736052653263b865838673637063b886738753605263705310321063b86572607286a072a0b37031707130)) = box30328_16_gram382_run0 := by decide +kernel

private theorem box30328_16_gram382_run : box30328_16_gram381_left.bind (run row30328Orientation.signs 22 0x60736052653263b865838673637063b886738753605263705310321063b86572607286a072a0b37031707130) = box30328_16_gram382_run0 :=
  box30328_16_gram382_run0_eq

def box30328_16_gram382 : Tree 12 := .close 22 0x60736052653263b865838673637063b886738753605263705310321063b86572607286a072a0b37031707130
private theorem box30328_16_gram382_checked : box30328_16_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram381_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram382_run (by decide +kernel)

private def box30328_16_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram381_right.bind (run row30328Orientation.signs 30 0x652060b880b6658380736372b052605287b086a065a05310321063b8a8b7b2a7b0a5a0738073a853a6726572607287b086a053703170725071507230))).map Grid.toRows)
private def box30328_16_gram383_run0 : Option (Grid 12) := box30328_16_gram383_run0Rows.map Grid.ofRows
private theorem box30328_16_gram383_run0_eq : (box30328_16_gram381_right.bind (run row30328Orientation.signs 30 0x652060b880b6658380736372b052605287b086a065a05310321063b8a8b7b2a7b0a5a0738073a853a6726572607287b086a053703170725071507230)) = box30328_16_gram383_run0 := by decide +kernel

private theorem box30328_16_gram383_run : box30328_16_gram381_right.bind (run row30328Orientation.signs 30 0x652060b880b6658380736372b052605287b086a065a05310321063b8a8b7b2a7b0a5a0738073a853a6726572607287b086a053703170725071507230) = box30328_16_gram383_run0 :=
  box30328_16_gram383_run0_eq

def box30328_16_gram383 : Tree 12 := .close 30 0x652060b880b6658380736372b052605287b086a065a05310321063b8a8b7b2a7b0a5a0738073a853a6726572607287b086a053703170725071507230
private theorem box30328_16_gram383_checked : box30328_16_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram381_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram383_run (by decide +kernel)

def box30328_16_gram381 : Tree 12 := .split 37 0xa8b78073a8538753531053b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b052605265a0b3a0b2a0a6726572a372605272a032a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a52150 0 7 (126123127244601) box30328_16_gram382 box30328_16_gram383
private theorem box30328_16_gram381_checked : box30328_16_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram379_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram381_run box30328_16_gram381_left_eq box30328_16_gram381_right_eq box30328_16_gram382_checked box30328_16_gram383_checked

def box30328_16_gram379 : Tree 12 := .split 15 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75 0 5 (149210258988269) box30328_16_gram380 box30328_16_gram381
private theorem box30328_16_gram379_checked : box30328_16_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram378_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram379_run box30328_16_gram379_left_eq box30328_16_gram379_right_eq box30328_16_gram380_checked box30328_16_gram381_checked

private def box30328_16_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram378_right.bind (run row30328Orientation.signs 5 0x65a7b3a787b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram384_run0 : Option (Grid 12) := box30328_16_gram384_run0Rows.map Grid.ofRows
private theorem box30328_16_gram384_run0_eq : (box30328_16_gram378_right.bind (run row30328Orientation.signs 5 0x65a7b3a787b5b2a5ba75)) = box30328_16_gram384_run0 := by decide +kernel

private theorem box30328_16_gram384_run : box30328_16_gram378_right.bind (run row30328Orientation.signs 5 0x65a7b3a787b5b2a5ba75) = box30328_16_gram384_run0 :=
  box30328_16_gram384_run0_eq

private def box30328_16_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram384_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram384_left : Option (Grid 12) := box30328_16_gram384_leftRows.map Grid.ofRows
private theorem box30328_16_gram384_left_eq : splitChild? row30328Orientation.signs box30328_16_gram384_run0 0 0 0 5 (149210258988269) false = box30328_16_gram384_left := by decide +kernel

private def box30328_16_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram384_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram384_right : Option (Grid 12) := box30328_16_gram384_rightRows.map Grid.ofRows
private theorem box30328_16_gram384_right_eq : splitChild? row30328Orientation.signs box30328_16_gram384_run0 0 0 0 5 (149210258988269) true = box30328_16_gram384_right := by decide +kernel

private def box30328_16_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram384_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150))).map Grid.toRows)
private def box30328_16_gram385_run0 : Option (Grid 12) := box30328_16_gram385_run0Rows.map Grid.ofRows
private theorem box30328_16_gram385_run0_eq : (box30328_16_gram384_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150)) = box30328_16_gram385_run0 := by decide +kernel

private theorem box30328_16_gram385_run : box30328_16_gram384_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150) = box30328_16_gram385_run0 :=
  box30328_16_gram385_run0_eq

private def box30328_16_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram385_run0 0 0 0 7 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram385_left : Option (Grid 12) := box30328_16_gram385_leftRows.map Grid.ofRows
private theorem box30328_16_gram385_left_eq : splitChild? row30328Orientation.signs box30328_16_gram385_run0 0 0 0 7 (126123127244601) false = box30328_16_gram385_left := by decide +kernel

private def box30328_16_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram385_run0 0 0 0 7 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram385_right : Option (Grid 12) := box30328_16_gram385_rightRows.map Grid.ofRows
private theorem box30328_16_gram385_right_eq : splitChild? row30328Orientation.signs box30328_16_gram385_run0 0 0 0 7 (126123127244601) true = box30328_16_gram385_right := by decide +kernel

private def box30328_16_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram385_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a372a1723172b052b271b3a072a032a071a5b0a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_16_gram386_run0 : Option (Grid 12) := box30328_16_gram386_run0Rows.map Grid.ofRows
private theorem box30328_16_gram386_run0_eq : (box30328_16_gram385_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a372a1723172b052b271b3a072a032a071a5b0a5a372a172a072b052b27172a032707120)) = box30328_16_gram386_run0 := by decide +kernel

private def box30328_16_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram386_run0.bind (run row30328Orientation.signs 11 0x763063b860b880b6b0738073865365726372607272a0))).map Grid.toRows)
private def box30328_16_gram386_run32 : Option (Grid 12) := box30328_16_gram386_run32Rows.map Grid.ofRows
private theorem box30328_16_gram386_run32_eq : (box30328_16_gram386_run0.bind (run row30328Orientation.signs 11 0x763063b860b880b6b0738073865365726372607272a0)) = box30328_16_gram386_run32 := by decide +kernel

private theorem box30328_16_gram386_run : box30328_16_gram385_left.bind (run row30328Orientation.signs 43 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a372a1723172b052b271b3a072a032a071a5b0a5a372a172a072b052b27172a032707120) = box30328_16_gram386_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a372a1723172b052b271b3a072a032a071a5b0a5a372a172a072b052b27172a032707120 box30328_16_gram386_run0_eq (box30328_16_gram386_run32_eq)

def box30328_16_gram386 : Tree 12 := .close 43 0x763063b860b880b6b0738073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b5b1a58675b27587656572a372a1723172b052b271b3a072a032a071a5b0a5a372a172a072b052b27172a032707120
private theorem box30328_16_gram386_checked : box30328_16_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram385_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram386_run (by decide +kernel)

private def box30328_16_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram385_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b07380738653657263726072b052b271b3a072a032a08650531063b853a7b3a571a587656572a372a1723172a0726072b05272a08650532071203120b210b0a5a0738073a072607232707230))).map Grid.toRows)
private def box30328_16_gram387_run0 : Option (Grid 12) := box30328_16_gram387_run0Rows.map Grid.ofRows
private theorem box30328_16_gram387_run0_eq : (box30328_16_gram385_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b07380738653657263726072b052b271b3a072a032a08650531063b853a7b3a571a587656572a372a1723172a0726072b05272a08650532071203120b210b0a5a0738073a072607232707230)) = box30328_16_gram387_run0 := by decide +kernel

private def box30328_16_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram387_run0.bind (run row30328Orientation.signs 10 0x763063b860b880b6b07380738653657263726072))).map Grid.toRows)
private def box30328_16_gram387_run32 : Option (Grid 12) := box30328_16_gram387_run32Rows.map Grid.ofRows
private theorem box30328_16_gram387_run32_eq : (box30328_16_gram387_run0.bind (run row30328Orientation.signs 10 0x763063b860b880b6b07380738653657263726072)) = box30328_16_gram387_run32 := by decide +kernel

private theorem box30328_16_gram387_run : box30328_16_gram385_right.bind (run row30328Orientation.signs 42 0x763063b860b880b6b07380738653657263726072b052b271b3a072a032a08650531063b853a7b3a571a587656572a372a1723172a0726072b05272a08650532071203120b210b0a5a0738073a072607232707230) = box30328_16_gram387_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x763063b860b880b6b07380738653657263726072b052b271b3a072a032a08650531063b853a7b3a571a587656572a372a1723172a0726072b05272a08650532071203120b210b0a5a0738073a072607232707230 box30328_16_gram387_run0_eq (box30328_16_gram387_run32_eq)

def box30328_16_gram387 : Tree 12 := .close 42 0x763063b860b880b6b07380738653657263726072b052b271b3a072a032a08650531063b853a7b3a571a587656572a372a1723172a0726072b05272a08650532071203120b210b0a5a0738073a072607232707230
private theorem box30328_16_gram387_checked : box30328_16_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram385_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram387_run (by decide +kernel)

def box30328_16_gram385 : Tree 12 := .split 4 0x72a0a0b5b0522150 0 7 (126123127244601) box30328_16_gram386 box30328_16_gram387
private theorem box30328_16_gram385_checked : box30328_16_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram384_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram385_run box30328_16_gram385_left_eq box30328_16_gram385_right_eq box30328_16_gram386_checked box30328_16_gram387_checked

private def box30328_16_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram384_right.bind (run row30328Orientation.signs 32 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_16_gram388_run0 : Option (Grid 12) := box30328_16_gram388_run0Rows.map Grid.ofRows
private theorem box30328_16_gram388_run0_eq : (box30328_16_gram384_right.bind (run row30328Orientation.signs 32 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150)) = box30328_16_gram388_run0 := by decide +kernel

private def box30328_16_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram388_run0.bind (run row30328Orientation.signs 32 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052))).map Grid.toRows)
private def box30328_16_gram388_run32 : Option (Grid 12) := box30328_16_gram388_run32Rows.map Grid.ofRows
private theorem box30328_16_gram388_run32_eq : (box30328_16_gram388_run0.bind (run row30328Orientation.signs 32 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052)) = box30328_16_gram388_run32 := by decide +kernel

private def box30328_16_gram388_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram388_run32.bind (run row30328Orientation.signs 15 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5))).map Grid.toRows)
private def box30328_16_gram388_run64 : Option (Grid 12) := box30328_16_gram388_run64Rows.map Grid.ofRows
private theorem box30328_16_gram388_run64_eq : (box30328_16_gram388_run32.bind (run row30328Orientation.signs 15 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5)) = box30328_16_gram388_run64 := by decide +kernel

private theorem box30328_16_gram388_run : box30328_16_gram384_right.bind (run row30328Orientation.signs 79 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150) = box30328_16_gram388_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 box30328_16_gram388_run0_eq (run_from_eq row30328Orientation.signs 32 15 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052 box30328_16_gram388_run32_eq (box30328_16_gram388_run64_eq))

private def box30328_16_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram388_run64 0 0 0 7 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram388_left : Option (Grid 12) := box30328_16_gram388_leftRows.map Grid.ofRows
private theorem box30328_16_gram388_left_eq : splitChild? row30328Orientation.signs box30328_16_gram388_run64 0 0 0 7 (126123127244601) false = box30328_16_gram388_left := by decide +kernel

private def box30328_16_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram388_run64 0 0 0 7 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram388_right : Option (Grid 12) := box30328_16_gram388_rightRows.map Grid.ofRows
private theorem box30328_16_gram388_right_eq : splitChild? row30328Orientation.signs box30328_16_gram388_run64 0 0 0 7 (126123127244601) true = box30328_16_gram388_right := by decide +kernel

private def box30328_16_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram388_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b853a782b680b6a2b58073607386536572a372b3a072a032a06370531063b853a78675b27587656572a3723172a0726072b052b271b3a072a032a082307130))).map Grid.toRows)
private def box30328_16_gram389_run0 : Option (Grid 12) := box30328_16_gram389_run0Rows.map Grid.ofRows
private theorem box30328_16_gram389_run0_eq : (box30328_16_gram388_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b853a782b680b6a2b58073607386536572a372b3a072a032a06370531063b853a78675b27587656572a3723172a0726072b052b271b3a072a032a082307130)) = box30328_16_gram389_run0 := by decide +kernel

private def box30328_16_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram389_run0.bind (run row30328Orientation.signs 5 0x76535382653232a08250))).map Grid.toRows)
private def box30328_16_gram389_run32 : Option (Grid 12) := box30328_16_gram389_run32Rows.map Grid.ofRows
private theorem box30328_16_gram389_run32_eq : (box30328_16_gram389_run0.bind (run row30328Orientation.signs 5 0x76535382653232a08250)) = box30328_16_gram389_run32 := by decide +kernel

private theorem box30328_16_gram389_run : box30328_16_gram388_left.bind (run row30328Orientation.signs 37 0x76535382653232a0825063b853a782b680b6a2b58073607386536572a372b3a072a032a06370531063b853a78675b27587656572a3723172a0726072b052b271b3a072a032a082307130) = box30328_16_gram389_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x76535382653232a0825063b853a782b680b6a2b58073607386536572a372b3a072a032a06370531063b853a78675b27587656572a3723172a0726072b052b271b3a072a032a082307130 box30328_16_gram389_run0_eq (box30328_16_gram389_run32_eq)

def box30328_16_gram389 : Tree 12 := .close 37 0x76535382653232a0825063b853a782b680b6a2b58073607386536572a372b3a072a032a06370531063b853a78675b27587656572a3723172a0726072b052b271b3a072a032a082307130
private theorem box30328_16_gram389_checked : box30328_16_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram388_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram389_run (by decide +kernel)

private def box30328_16_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram388_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b275b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a2b5a0b571a5b0a5a073a372a1723172b052b2a072a032a072307130))).map Grid.toRows)
private def box30328_16_gram390_run0 : Option (Grid 12) := box30328_16_gram390_run0Rows.map Grid.ofRows
private theorem box30328_16_gram390_run0_eq : (box30328_16_gram388_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b275b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a2b5a0b571a5b0a5a073a372a1723172b052b2a072a032a072307130)) = box30328_16_gram390_run0 := by decide +kernel

private def box30328_16_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram390_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b275b26565837263865363727632))).map Grid.toRows)
private def box30328_16_gram390_run32 : Option (Grid 12) := box30328_16_gram390_run32Rows.map Grid.ofRows
private theorem box30328_16_gram390_run32_eq : (box30328_16_gram390_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b275b26565837263865363727632)) = box30328_16_gram390_run32 := by decide +kernel

private theorem box30328_16_gram390_run : box30328_16_gram388_right.bind (run row30328Orientation.signs 43 0x327676b572b56385b275b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a2b5a0b571a5b0a5a073a372a1723172b052b2a072a032a072307130) = box30328_16_gram390_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x327676b572b56385b275b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a2b5a0b571a5b0a5a073a372a1723172b052b2a072a032a072307130 box30328_16_gram390_run0_eq (box30328_16_gram390_run32_eq)

def box30328_16_gram390 : Tree 12 := .close 43 0x327676b572b56385b275b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a2b5a0b571a5b0a5a073a372a1723172b052b2a072a032a072307130
private theorem box30328_16_gram390_checked : box30328_16_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram388_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram390_run (by decide +kernel)

def box30328_16_gram388 : Tree 12 := .split 79 0xa3b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b5b0733172b052b3a0b2a0a3b7a0b571a5b073b052a1b0b3a0b2a0a3b7a0b5b073b052b3a0b2a0a3b7a0b5b052b3a0b2a0a3b7b052b3a0b2a0a3b7a0b5b0a5b052b3a0b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 0 7 (126123127244601) box30328_16_gram389 box30328_16_gram390
private theorem box30328_16_gram388_checked : box30328_16_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram384_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram388_run box30328_16_gram388_left_eq box30328_16_gram388_right_eq box30328_16_gram389_checked box30328_16_gram390_checked

def box30328_16_gram384 : Tree 12 := .split 5 0x65a7b3a787b5b2a5ba75 0 5 (149210258988269) box30328_16_gram385 box30328_16_gram388
private theorem box30328_16_gram384_checked : box30328_16_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram378_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram384_run box30328_16_gram384_left_eq box30328_16_gram384_right_eq box30328_16_gram385_checked box30328_16_gram388_checked

def box30328_16_gram378 : Tree 12 := .split 4 0x637272a03270a072 5 7 (-142113432226200) box30328_16_gram379 box30328_16_gram384
private theorem box30328_16_gram378_checked : box30328_16_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram377_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram378_run box30328_16_gram378_left_eq box30328_16_gram378_right_eq box30328_16_gram379_checked box30328_16_gram384_checked

private def box30328_16_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram377_right.bind (run row30328Orientation.signs 14 0xb076657272a0a072605272a0a072a850a07380736372327072507230))).map Grid.toRows)
private def box30328_16_gram391_run0 : Option (Grid 12) := box30328_16_gram391_run0Rows.map Grid.ofRows
private theorem box30328_16_gram391_run0_eq : (box30328_16_gram377_right.bind (run row30328Orientation.signs 14 0xb076657272a0a072605272a0a072a850a07380736372327072507230)) = box30328_16_gram391_run0 := by decide +kernel

private theorem box30328_16_gram391_run : box30328_16_gram377_right.bind (run row30328Orientation.signs 14 0xb076657272a0a072605272a0a072a850a07380736372327072507230) = box30328_16_gram391_run0 :=
  box30328_16_gram391_run0_eq

private def box30328_16_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram391_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram391_left : Option (Grid 12) := box30328_16_gram391_leftRows.map Grid.ofRows
private theorem box30328_16_gram391_left_eq : splitChild? row30328Orientation.signs box30328_16_gram391_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram391_left := by decide +kernel

private def box30328_16_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram391_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram391_right : Option (Grid 12) := box30328_16_gram391_rightRows.map Grid.ofRows
private theorem box30328_16_gram391_right_eq : splitChild? row30328Orientation.signs box30328_16_gram391_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram391_right := by decide +kernel

private def box30328_16_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram391_left.bind (run row30328Orientation.signs 25 0x85708760856086508730652060b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75b075a672657260527250))).map Grid.toRows)
private def box30328_16_gram392_run0 : Option (Grid 12) := box30328_16_gram392_run0Rows.map Grid.ofRows
private theorem box30328_16_gram392_run0_eq : (box30328_16_gram391_left.bind (run row30328Orientation.signs 25 0x85708760856086508730652060b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75b075a672657260527250)) = box30328_16_gram392_run0 := by decide +kernel

private theorem box30328_16_gram392_run : box30328_16_gram391_left.bind (run row30328Orientation.signs 25 0x85708760856086508730652060b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75b075a672657260527250) = box30328_16_gram392_run0 :=
  box30328_16_gram392_run0_eq

def box30328_16_gram392 : Tree 12 := .close 25 0x85708760856086508730652060b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75b075a672657260527250
private theorem box30328_16_gram392_checked : box30328_16_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram391_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram392_run (by decide +kernel)

private def box30328_16_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram391_right.bind (run row30328Orientation.signs 32 0x652065876073873232a063708250873063b882b680b6a0b5b052605286a0b3a0b2a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_16_gram393_run0 : Option (Grid 12) := box30328_16_gram393_run0Rows.map Grid.ofRows
private theorem box30328_16_gram393_run0_eq : (box30328_16_gram391_right.bind (run row30328Orientation.signs 32 0x652065876073873232a063708250873063b882b680b6a0b5b052605286a0b3a0b2a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba75)) = box30328_16_gram393_run0 := by decide +kernel

private def box30328_16_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram393_run0.bind (run row30328Orientation.signs 7 0x652065876073873232a063708250))).map Grid.toRows)
private def box30328_16_gram393_run32 : Option (Grid 12) := box30328_16_gram393_run32Rows.map Grid.ofRows
private theorem box30328_16_gram393_run32_eq : (box30328_16_gram393_run0.bind (run row30328Orientation.signs 7 0x652065876073873232a063708250)) = box30328_16_gram393_run32 := by decide +kernel

private theorem box30328_16_gram393_run : box30328_16_gram391_right.bind (run row30328Orientation.signs 39 0x652065876073873232a063708250873063b882b680b6a0b5b052605286a0b3a0b2a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba75) = box30328_16_gram393_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x652065876073873232a063708250873063b882b680b6a0b5b052605286a0b3a0b2a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba75 box30328_16_gram393_run0_eq (box30328_16_gram393_run32_eq)

def box30328_16_gram393 : Tree 12 := .close 39 0x652065876073873232a063708250873063b882b680b6a0b5b052605286a0b3a0b2a08230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b2a5b0a5ba75
private theorem box30328_16_gram393_checked : box30328_16_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram391_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram393_run (by decide +kernel)

def box30328_16_gram391 : Tree 12 := .split 14 0xb076657272a0a072605272a0a072a850a07380736372327072507230 5 7 (-142113432226200) box30328_16_gram392 box30328_16_gram393
private theorem box30328_16_gram391_checked : box30328_16_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram377_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram391_run box30328_16_gram391_left_eq box30328_16_gram391_right_eq box30328_16_gram392_checked box30328_16_gram393_checked

def box30328_16_gram377 : Tree 12 := .split 0 0x0 0 7 (137666693116435) box30328_16_gram378 box30328_16_gram391
theorem box30328_16_gram377_checked : box30328_16_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram359_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram377_run box30328_16_gram377_left_eq box30328_16_gram377_right_eq box30328_16_gram378_checked box30328_16_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
