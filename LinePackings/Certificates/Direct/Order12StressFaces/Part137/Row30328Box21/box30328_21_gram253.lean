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
private theorem box30328_21_gram253_run : box30328_21_gram245_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram245_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram245_right

private def box30328_21_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram245_right 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram253_left : Option (Grid 12) := box30328_21_gram253_leftRows.map Grid.ofRows
private theorem box30328_21_gram253_left_eq : splitChild? row30328Orientation.signs box30328_21_gram245_right 0 0 5 7 (-144809477712410) false = box30328_21_gram253_left := by decide +kernel

private def box30328_21_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram245_right 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram253_right : Option (Grid 12) := box30328_21_gram253_rightRows.map Grid.ofRows
private theorem box30328_21_gram253_right_eq : splitChild? row30328Orientation.signs box30328_21_gram245_right 0 0 5 7 (-144809477712410) true = box30328_21_gram253_right := by decide +kernel

private def box30328_21_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram253_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram254_run0 : Option (Grid 12) := box30328_21_gram254_run0Rows.map Grid.ofRows
private theorem box30328_21_gram254_run0_eq : (box30328_21_gram253_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_21_gram254_run0 := by decide +kernel

private theorem box30328_21_gram254_run : box30328_21_gram253_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_21_gram254_run0 :=
  box30328_21_gram254_run0_eq

private def box30328_21_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram254_run0 0 0 0 5 (150695091889019) false).map Grid.toRows)
private def box30328_21_gram254_left : Option (Grid 12) := box30328_21_gram254_leftRows.map Grid.ofRows
private theorem box30328_21_gram254_left_eq : splitChild? row30328Orientation.signs box30328_21_gram254_run0 0 0 0 5 (150695091889019) false = box30328_21_gram254_left := by decide +kernel

private def box30328_21_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram254_run0 0 0 0 5 (150695091889019) true).map Grid.toRows)
private def box30328_21_gram254_right : Option (Grid 12) := box30328_21_gram254_rightRows.map Grid.ofRows
private theorem box30328_21_gram254_right_eq : splitChild? row30328Orientation.signs box30328_21_gram254_run0 0 0 0 5 (150695091889019) true = box30328_21_gram254_right := by decide +kernel

private def box30328_21_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram254_left.bind (run row30328Orientation.signs 32 0x8230a8b7807387535310321053b7b3a03170a3723172a07271b072a032a0a372a072b071a05171b072b571a5a172b052b27171b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_21_gram255_run0 : Option (Grid 12) := box30328_21_gram255_run0Rows.map Grid.ofRows
private theorem box30328_21_gram255_run0_eq : (box30328_21_gram254_left.bind (run row30328Orientation.signs 32 0x8230a8b7807387535310321053b7b3a03170a3723172a07271b072a032a0a372a072b071a05171b072b571a5a172b052b27171b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_21_gram255_run0 := by decide +kernel

private def box30328_21_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram255_run0.bind (run row30328Orientation.signs 29 0x8230a8b7807387535310321053b7b3a03170a3723172a07271b072a032a0a372a072b071a05171b072b571a5a172b052b27171b072a032a0a370))).map Grid.toRows)
private def box30328_21_gram255_run32 : Option (Grid 12) := box30328_21_gram255_run32Rows.map Grid.ofRows
private theorem box30328_21_gram255_run32_eq : (box30328_21_gram255_run0.bind (run row30328Orientation.signs 29 0x8230a8b7807387535310321053b7b3a03170a3723172a07271b072a032a0a372a072b071a05171b072b571a5a172b052b27171b072a032a0a370)) = box30328_21_gram255_run32 := by decide +kernel

private theorem box30328_21_gram255_run : box30328_21_gram254_left.bind (run row30328Orientation.signs 61 0x8230a8b7807387535310321053b7b3a03170a3723172a07271b072a032a0a372a072b071a05171b072b571a5a172b052b27171b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_21_gram255_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x8230a8b7807387535310321053b7b3a03170a3723172a07271b072a032a0a372a072b071a05171b072b571a5a172b052b27171b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_21_gram255_run0_eq (box30328_21_gram255_run32_eq)

private def box30328_21_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram255_run32 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram255_left : Option (Grid 12) := box30328_21_gram255_leftRows.map Grid.ofRows
private theorem box30328_21_gram255_left_eq : splitChild? row30328Orientation.signs box30328_21_gram255_run32 0 0 0 7 (104969822908416) false = box30328_21_gram255_left := by decide +kernel

private def box30328_21_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram255_run32 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram255_right : Option (Grid 12) := box30328_21_gram255_rightRows.map Grid.ofRows
private theorem box30328_21_gram255_right_eq : splitChild? row30328Orientation.signs box30328_21_gram255_run32 0 0 0 7 (104969822908416) true = box30328_21_gram255_right := by decide +kernel

private def box30328_21_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram255_left.bind (run row30328Orientation.signs 32 0x8753538287628562853272a0321031b782b665838653a25382536572a372637271b086a072a0b37053103210a2b5b1a5b275a17582a380a3a853a672a372a0726072b07171b072a03170))).map Grid.toRows)
private def box30328_21_gram256_run0 : Option (Grid 12) := box30328_21_gram256_run0Rows.map Grid.ofRows
private theorem box30328_21_gram256_run0_eq : (box30328_21_gram255_left.bind (run row30328Orientation.signs 32 0x8753538287628562853272a0321031b782b665838653a25382536572a372637271b086a072a0b37053103210a2b5b1a5b275a17582a380a3a853a672a372a0726072b07171b072a03170)) = box30328_21_gram256_run0 := by decide +kernel

private def box30328_21_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram256_run0.bind (run row30328Orientation.signs 5 0x87535382876285628532))).map Grid.toRows)
private def box30328_21_gram256_run32 : Option (Grid 12) := box30328_21_gram256_run32Rows.map Grid.ofRows
private theorem box30328_21_gram256_run32_eq : (box30328_21_gram256_run0.bind (run row30328Orientation.signs 5 0x87535382876285628532)) = box30328_21_gram256_run32 := by decide +kernel

private theorem box30328_21_gram256_run : box30328_21_gram255_left.bind (run row30328Orientation.signs 37 0x8753538287628562853272a0321031b782b665838653a25382536572a372637271b086a072a0b37053103210a2b5b1a5b275a17582a380a3a853a672a372a0726072b07171b072a03170) = box30328_21_gram256_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x8753538287628562853272a0321031b782b665838653a25382536572a372637271b086a072a0b37053103210a2b5b1a5b275a17582a380a3a853a672a372a0726072b07171b072a03170 box30328_21_gram256_run0_eq (box30328_21_gram256_run32_eq)

def box30328_21_gram256 : Tree 12 := .close 37 0x8753538287628562853272a0321031b782b665838653a25382536572a372637271b086a072a0b37053103210a2b5b1a5b275a17582a380a3a853a672a372a0726072b07171b072a03170
private theorem box30328_21_gram256_checked : box30328_21_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram255_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram256_run (by decide +kernel)

private def box30328_21_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram255_right.bind (run row30328Orientation.signs 32 0x652060b865838073538263728762805265b063b882b686a072a08073a8538753a2538253a672a372a072607272a0823053103210b0738073a253a37272a03170))).map Grid.toRows)
private def box30328_21_gram257_run0 : Option (Grid 12) := box30328_21_gram257_run0Rows.map Grid.ofRows
private theorem box30328_21_gram257_run0_eq : (box30328_21_gram255_right.bind (run row30328Orientation.signs 32 0x652060b865838073538263728762805265b063b882b686a072a08073a8538753a2538253a672a372a072607272a0823053103210b0738073a253a37272a03170)) = box30328_21_gram257_run0 := by decide +kernel

private theorem box30328_21_gram257_run : box30328_21_gram255_right.bind (run row30328Orientation.signs 32 0x652060b865838073538263728762805265b063b882b686a072a08073a8538753a2538253a672a372a072607272a0823053103210b0738073a253a37272a03170) = box30328_21_gram257_run0 :=
  box30328_21_gram257_run0_eq

def box30328_21_gram257 : Tree 12 := .close 32 0x652060b865838073538263728762805265b063b882b686a072a08073a8538753a2538253a672a372a072607272a0823053103210b0738073a253a37272a03170
private theorem box30328_21_gram257_checked : box30328_21_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram255_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram257_run (by decide +kernel)

def box30328_21_gram255 : Tree 12 := .split 61 0x8230a8b7807387535310321053b7b3a03170a3723172a07271b072a032a0a372a072b071a05171b072b571a5a172b052b27171b072a032a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (104969822908416) box30328_21_gram256 box30328_21_gram257
private theorem box30328_21_gram255_checked : box30328_21_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram255_run box30328_21_gram255_left_eq box30328_21_gram255_right_eq box30328_21_gram256_checked box30328_21_gram257_checked

private def box30328_21_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram254_right.bind (run row30328Orientation.signs 32 0xa372317232a0a37232a0a37272a032a0a0b5a3726072b052a051a1b071b0b2a072a032a0712072b5a0b571a5b0a5a6726372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a072a0a370327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_21_gram258_run0 : Option (Grid 12) := box30328_21_gram258_run0Rows.map Grid.ofRows
private theorem box30328_21_gram258_run0_eq : (box30328_21_gram254_right.bind (run row30328Orientation.signs 32 0xa372317232a0a37232a0a37272a032a0a0b5a3726072b052a051a1b071b0b2a072a032a0712072b5a0b571a5b0a5a6726372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a072a0a370327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150)) = box30328_21_gram258_run0 := by decide +kernel

private def box30328_21_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram258_run0.bind (run row30328Orientation.signs 19 0xa372317232a0a37232a0a37272a032a0a0b5a3726072b052a051a1b071b0b2a072a032a07120))).map Grid.toRows)
private def box30328_21_gram258_run32 : Option (Grid 12) := box30328_21_gram258_run32Rows.map Grid.ofRows
private theorem box30328_21_gram258_run32_eq : (box30328_21_gram258_run0.bind (run row30328Orientation.signs 19 0xa372317232a0a37232a0a37272a032a0a0b5a3726072b052a051a1b071b0b2a072a032a07120)) = box30328_21_gram258_run32 := by decide +kernel

private theorem box30328_21_gram258_run : box30328_21_gram254_right.bind (run row30328Orientation.signs 51 0xa372317232a0a37232a0a37272a032a0a0b5a3726072b052a051a1b071b0b2a072a032a0712072b5a0b571a5b0a5a6726372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a072a0a370327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150) = box30328_21_gram258_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0xa372317232a0a37232a0a37272a032a0a0b5a3726072b052a051a1b071b0b2a072a032a0712072b5a0b571a5b0a5a6726372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a072a0a370327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150 box30328_21_gram258_run0_eq (box30328_21_gram258_run32_eq)

private def box30328_21_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram258_run32 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram258_left : Option (Grid 12) := box30328_21_gram258_leftRows.map Grid.ofRows
private theorem box30328_21_gram258_left_eq : splitChild? row30328Orientation.signs box30328_21_gram258_run32 0 0 0 7 (104969822908416) false = box30328_21_gram258_left := by decide +kernel

private def box30328_21_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram258_run32 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram258_right : Option (Grid 12) := box30328_21_gram258_rightRows.map Grid.ofRows
private theorem box30328_21_gram258_right_eq : splitChild? row30328Orientation.signs box30328_21_gram258_run32 0 0 0 7 (104969822908416) true = box30328_21_gram258_right := by decide +kernel

private def box30328_21_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram258_left.bind (run row30328Orientation.signs 32 0x652060b865878073867260728762b05280528732b271b07171b072a082b6b1a5867387538253a17263b853b786738273875363a2a072b370637053103210a2b56072b052b271b07171b0b3a072a03170))).map Grid.toRows)
private def box30328_21_gram259_run0 : Option (Grid 12) := box30328_21_gram259_run0Rows.map Grid.ofRows
private theorem box30328_21_gram259_run0_eq : (box30328_21_gram258_left.bind (run row30328Orientation.signs 32 0x652060b865878073867260728762b05280528732b271b07171b072a082b6b1a5867387538253a17263b853b786738273875363a2a072b370637053103210a2b56072b052b271b07171b0b3a072a03170)) = box30328_21_gram259_run0 := by decide +kernel

private def box30328_21_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram259_run0.bind (run row30328Orientation.signs 8 0x652060b865878073867260728762b052))).map Grid.toRows)
private def box30328_21_gram259_run32 : Option (Grid 12) := box30328_21_gram259_run32Rows.map Grid.ofRows
private theorem box30328_21_gram259_run32_eq : (box30328_21_gram259_run0.bind (run row30328Orientation.signs 8 0x652060b865878073867260728762b052)) = box30328_21_gram259_run32 := by decide +kernel

private theorem box30328_21_gram259_run : box30328_21_gram258_left.bind (run row30328Orientation.signs 40 0x652060b865878073867260728762b05280528732b271b07171b072a082b6b1a5867387538253a17263b853b786738273875363a2a072b370637053103210a2b56072b052b271b07171b0b3a072a03170) = box30328_21_gram259_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x652060b865878073867260728762b05280528732b271b07171b072a082b6b1a5867387538253a17263b853b786738273875363a2a072b370637053103210a2b56072b052b271b07171b0b3a072a03170 box30328_21_gram259_run0_eq (box30328_21_gram259_run32_eq)

def box30328_21_gram259 : Tree 12 := .close 40 0x652060b865878073867260728762b05280528732b271b07171b072a082b6b1a5867387538253a17263b853b786738273875363a2a072b370637053103210a2b56072b052b271b07171b0b3a072a03170
private theorem box30328_21_gram259_checked : box30328_21_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram258_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram259_run (by decide +kernel)

private def box30328_21_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram258_right.bind (run row30328Orientation.signs 32 0x3076768563856583607386535382605285326532873063b8658782b686728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a3725310321063703170))).map Grid.toRows)
private def box30328_21_gram260_run0 : Option (Grid 12) := box30328_21_gram260_run0Rows.map Grid.ofRows
private theorem box30328_21_gram260_run0_eq : (box30328_21_gram258_right.bind (run row30328Orientation.signs 32 0x3076768563856583607386535382605285326532873063b8658782b686728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a3725310321063703170)) = box30328_21_gram260_run0 := by decide +kernel

private def box30328_21_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram260_run0.bind (run row30328Orientation.signs 3 0x307676856385))).map Grid.toRows)
private def box30328_21_gram260_run32 : Option (Grid 12) := box30328_21_gram260_run32Rows.map Grid.ofRows
private theorem box30328_21_gram260_run32_eq : (box30328_21_gram260_run0.bind (run row30328Orientation.signs 3 0x307676856385)) = box30328_21_gram260_run32 := by decide +kernel

private theorem box30328_21_gram260_run : box30328_21_gram258_right.bind (run row30328Orientation.signs 35 0x3076768563856583607386535382605285326532873063b8658782b686728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a3725310321063703170) = box30328_21_gram260_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x3076768563856583607386535382605285326532873063b8658782b686728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a3725310321063703170 box30328_21_gram260_run0_eq (box30328_21_gram260_run32_eq)

def box30328_21_gram260 : Tree 12 := .close 35 0x3076768563856583607386535382605285326532873063b8658782b686728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a3725310321063703170
private theorem box30328_21_gram260_checked : box30328_21_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram258_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram260_run (by decide +kernel)

def box30328_21_gram258 : Tree 12 := .split 51 0xa372317232a0a37232a0a37272a032a0a0b5a3726072b052a051a1b071b0b2a072a032a0712072b5a0b571a5b0a5a6726372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a072a0a370327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b0522150 0 7 (104969822908416) box30328_21_gram259 box30328_21_gram260
private theorem box30328_21_gram258_checked : box30328_21_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram254_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram258_run box30328_21_gram258_left_eq box30328_21_gram258_right_eq box30328_21_gram259_checked box30328_21_gram260_checked

def box30328_21_gram254 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (150695091889019) box30328_21_gram255 box30328_21_gram258
private theorem box30328_21_gram254_checked : box30328_21_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram253_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram254_run box30328_21_gram254_left_eq box30328_21_gram254_right_eq box30328_21_gram255_checked box30328_21_gram258_checked

private def box30328_21_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram253_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75))).map Grid.toRows)
private def box30328_21_gram261_run0 : Option (Grid 12) := box30328_21_gram261_run0Rows.map Grid.ofRows
private theorem box30328_21_gram261_run0_eq : (box30328_21_gram253_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75)) = box30328_21_gram261_run0 := by decide +kernel

private theorem box30328_21_gram261_run : box30328_21_gram253_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75) = box30328_21_gram261_run0 :=
  box30328_21_gram261_run0_eq

private def box30328_21_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram261_run0 0 0 0 5 (150695091889019) false).map Grid.toRows)
private def box30328_21_gram261_left : Option (Grid 12) := box30328_21_gram261_leftRows.map Grid.ofRows
private theorem box30328_21_gram261_left_eq : splitChild? row30328Orientation.signs box30328_21_gram261_run0 0 0 0 5 (150695091889019) false = box30328_21_gram261_left := by decide +kernel

private def box30328_21_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram261_run0 0 0 0 5 (150695091889019) true).map Grid.toRows)
private def box30328_21_gram261_right : Option (Grid 12) := box30328_21_gram261_rightRows.map Grid.ofRows
private theorem box30328_21_gram261_right_eq : splitChild? row30328Orientation.signs box30328_21_gram261_run0 0 0 0 5 (150695091889019) true = box30328_21_gram261_right := by decide +kernel

private def box30328_21_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram261_left.bind (run row30328Orientation.signs 8 0xa0b7b052b2a6a67272a0a0b5b0522150))).map Grid.toRows)
private def box30328_21_gram262_run0 : Option (Grid 12) := box30328_21_gram262_run0Rows.map Grid.ofRows
private theorem box30328_21_gram262_run0_eq : (box30328_21_gram261_left.bind (run row30328Orientation.signs 8 0xa0b7b052b2a6a67272a0a0b5b0522150)) = box30328_21_gram262_run0 := by decide +kernel

private theorem box30328_21_gram262_run : box30328_21_gram261_left.bind (run row30328Orientation.signs 8 0xa0b7b052b2a6a67272a0a0b5b0522150) = box30328_21_gram262_run0 :=
  box30328_21_gram262_run0_eq

private def box30328_21_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram262_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram262_left : Option (Grid 12) := box30328_21_gram262_leftRows.map Grid.ofRows
private theorem box30328_21_gram262_left_eq : splitChild? row30328Orientation.signs box30328_21_gram262_run0 0 0 0 7 (104969822908416) false = box30328_21_gram262_left := by decide +kernel

private def box30328_21_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram262_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram262_right : Option (Grid 12) := box30328_21_gram262_rightRows.map Grid.ofRows
private theorem box30328_21_gram262_right_eq : splitChild? row30328Orientation.signs box30328_21_gram262_run0 0 0 0 7 (104969822908416) true = box30328_21_gram262_right := by decide +kernel

private def box30328_21_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram262_left.bind (run row30328Orientation.signs 8 0xb0a7b075b052a051a120b210a0b7b0a7))).map Grid.toRows)
private def box30328_21_gram263_run0 : Option (Grid 12) := box30328_21_gram263_run0Rows.map Grid.ofRows
private theorem box30328_21_gram263_run0_eq : (box30328_21_gram262_left.bind (run row30328Orientation.signs 8 0xb0a7b075b052a051a120b210a0b7b0a7)) = box30328_21_gram263_run0 := by decide +kernel

private theorem box30328_21_gram263_run : box30328_21_gram262_left.bind (run row30328Orientation.signs 8 0xb0a7b075b052a051a120b210a0b7b0a7) = box30328_21_gram263_run0 :=
  box30328_21_gram263_run0_eq

def box30328_21_gram263 : Tree 12 := .close 8 0xb0a7b075b052a051a120b210a0b7b0a7
private theorem box30328_21_gram263_checked : box30328_21_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram262_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram263_run (by decide +kernel)

private def box30328_21_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram262_right.bind (run row30328Orientation.signs 32 0x7653538263728532653282a032a0531063b8a8b7a3b753b7a0b782b6a2b58675b275876587b380736572b05287b065b072a0b3703170b310b21031b7b0a7a2b572b5b1a571a56072b052b271a05171b0b3a072a0a370a120a0b7a2b572b571a5a172b05272a071203120b210b0a7a07380737230))).map Grid.toRows)
private def box30328_21_gram264_run0 : Option (Grid 12) := box30328_21_gram264_run0Rows.map Grid.ofRows
private theorem box30328_21_gram264_run0_eq : (box30328_21_gram262_right.bind (run row30328Orientation.signs 32 0x7653538263728532653282a032a0531063b8a8b7a3b753b7a0b782b6a2b58675b275876587b380736572b05287b065b072a0b3703170b310b21031b7b0a7a2b572b5b1a571a56072b052b271a05171b0b3a072a0a370a120a0b7a2b572b571a5a172b05272a071203120b210b0a7a07380737230)) = box30328_21_gram264_run0 := by decide +kernel

private def box30328_21_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram264_run0.bind (run row30328Orientation.signs 26 0x7653538263728532653282a032a0531063b8a8b7a3b753b7a0b782b6a2b58675b275876587b380736572b05287b065b072a0b370))).map Grid.toRows)
private def box30328_21_gram264_run32 : Option (Grid 12) := box30328_21_gram264_run32Rows.map Grid.ofRows
private theorem box30328_21_gram264_run32_eq : (box30328_21_gram264_run0.bind (run row30328Orientation.signs 26 0x7653538263728532653282a032a0531063b8a8b7a3b753b7a0b782b6a2b58675b275876587b380736572b05287b065b072a0b370)) = box30328_21_gram264_run32 := by decide +kernel

private theorem box30328_21_gram264_run : box30328_21_gram262_right.bind (run row30328Orientation.signs 58 0x7653538263728532653282a032a0531063b8a8b7a3b753b7a0b782b6a2b58675b275876587b380736572b05287b065b072a0b3703170b310b21031b7b0a7a2b572b5b1a571a56072b052b271a05171b0b3a072a0a370a120a0b7a2b572b571a5a172b05272a071203120b210b0a7a07380737230) = box30328_21_gram264_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x7653538263728532653282a032a0531063b8a8b7a3b753b7a0b782b6a2b58675b275876587b380736572b05287b065b072a0b3703170b310b21031b7b0a7a2b572b5b1a571a56072b052b271a05171b0b3a072a0a370a120a0b7a2b572b571a5a172b05272a071203120b210b0a7a07380737230 box30328_21_gram264_run0_eq (box30328_21_gram264_run32_eq)

def box30328_21_gram264 : Tree 12 := .close 58 0x7653538263728532653282a032a0531063b8a8b7a3b753b7a0b782b6a2b58675b275876587b380736572b05287b065b072a0b3703170b310b21031b7b0a7a2b572b5b1a571a56072b052b271a05171b0b3a072a0a370a120a0b7a2b572b571a5a172b05272a071203120b210b0a7a07380737230
private theorem box30328_21_gram264_checked : box30328_21_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram262_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram264_run (by decide +kernel)

def box30328_21_gram262 : Tree 12 := .split 8 0xa0b7b052b2a6a67272a0a0b5b0522150 0 7 (104969822908416) box30328_21_gram263 box30328_21_gram264
private theorem box30328_21_gram262_checked : box30328_21_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram261_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram262_run box30328_21_gram262_left_eq box30328_21_gram262_right_eq box30328_21_gram263_checked box30328_21_gram264_checked

private def box30328_21_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram261_right.bind (run row30328Orientation.signs 6 0xb052b2a6a67272a0a0b52150))).map Grid.toRows)
private def box30328_21_gram265_run0 : Option (Grid 12) := box30328_21_gram265_run0Rows.map Grid.ofRows
private theorem box30328_21_gram265_run0_eq : (box30328_21_gram261_right.bind (run row30328Orientation.signs 6 0xb052b2a6a67272a0a0b52150)) = box30328_21_gram265_run0 := by decide +kernel

private theorem box30328_21_gram265_run : box30328_21_gram261_right.bind (run row30328Orientation.signs 6 0xb052b2a6a67272a0a0b52150) = box30328_21_gram265_run0 :=
  box30328_21_gram265_run0_eq

private def box30328_21_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram265_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram265_left : Option (Grid 12) := box30328_21_gram265_leftRows.map Grid.ofRows
private theorem box30328_21_gram265_left_eq : splitChild? row30328Orientation.signs box30328_21_gram265_run0 0 0 0 7 (104969822908416) false = box30328_21_gram265_left := by decide +kernel

private def box30328_21_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram265_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram265_right : Option (Grid 12) := box30328_21_gram265_rightRows.map Grid.ofRows
private theorem box30328_21_gram265_right_eq : splitChild? row30328Orientation.signs box30328_21_gram265_run0 0 0 0 7 (104969822908416) true = box30328_21_gram265_right := by decide +kernel

private def box30328_21_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram265_left.bind (run row30328Orientation.signs 32 0x87608730762060b8b0a780b6807386536572637253726072b052a05172a032a0531063b8a2b572b58675b275a17587656572a3723172a051a1b0b3a072a0a37032707120b2107210a0b7b0a772b571a5b052a051b2a0a120a0b7b052b210b0a7))).map Grid.toRows)
private def box30328_21_gram266_run0 : Option (Grid 12) := box30328_21_gram266_run0Rows.map Grid.ofRows
private theorem box30328_21_gram266_run0_eq : (box30328_21_gram265_left.bind (run row30328Orientation.signs 32 0x87608730762060b8b0a780b6807386536572637253726072b052a05172a032a0531063b8a2b572b58675b275a17587656572a3723172a051a1b0b3a072a0a37032707120b2107210a0b7b0a772b571a5b052a051b2a0a120a0b7b052b210b0a7)) = box30328_21_gram266_run0 := by decide +kernel

private def box30328_21_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram266_run0.bind (run row30328Orientation.signs 16 0x87608730762060b8b0a780b6807386536572637253726072b052a05172a032a0))).map Grid.toRows)
private def box30328_21_gram266_run32 : Option (Grid 12) := box30328_21_gram266_run32Rows.map Grid.ofRows
private theorem box30328_21_gram266_run32_eq : (box30328_21_gram266_run0.bind (run row30328Orientation.signs 16 0x87608730762060b8b0a780b6807386536572637253726072b052a05172a032a0)) = box30328_21_gram266_run32 := by decide +kernel

private theorem box30328_21_gram266_run : box30328_21_gram265_left.bind (run row30328Orientation.signs 48 0x87608730762060b8b0a780b6807386536572637253726072b052a05172a032a0531063b8a2b572b58675b275a17587656572a3723172a051a1b0b3a072a0a37032707120b2107210a0b7b0a772b571a5b052a051b2a0a120a0b7b052b210b0a7) = box30328_21_gram266_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x87608730762060b8b0a780b6807386536572637253726072b052a05172a032a0531063b8a2b572b58675b275a17587656572a3723172a051a1b0b3a072a0a37032707120b2107210a0b7b0a772b571a5b052a051b2a0a120a0b7b052b210b0a7 box30328_21_gram266_run0_eq (box30328_21_gram266_run32_eq)

def box30328_21_gram266 : Tree 12 := .close 48 0x87608730762060b8b0a780b6807386536572637253726072b052a05172a032a0531063b8a2b572b58675b275a17587656572a3723172a051a1b0b3a072a0a37032707120b2107210a0b7b0a772b571a5b052a051b2a0a120a0b7b052b210b0a7
private theorem box30328_21_gram266_checked : box30328_21_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram265_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram266_run (by decide +kernel)

private def box30328_21_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram265_right.bind (run row30328Orientation.signs 24 0xb2a772b571a5a1b072a0a0b7b2a7b05272a0b2a7a0b5b05272a0b2a7a0b5b05272a0b210b0a7a0b5a073637232707230))).map Grid.toRows)
private def box30328_21_gram267_run0 : Option (Grid 12) := box30328_21_gram267_run0Rows.map Grid.ofRows
private theorem box30328_21_gram267_run0_eq : (box30328_21_gram265_right.bind (run row30328Orientation.signs 24 0xb2a772b571a5a1b072a0a0b7b2a7b05272a0b2a7a0b5b05272a0b2a7a0b5b05272a0b210b0a7a0b5a073637232707230)) = box30328_21_gram267_run0 := by decide +kernel

private theorem box30328_21_gram267_run : box30328_21_gram265_right.bind (run row30328Orientation.signs 24 0xb2a772b571a5a1b072a0a0b7b2a7b05272a0b2a7a0b5b05272a0b2a7a0b5b05272a0b210b0a7a0b5a073637232707230) = box30328_21_gram267_run0 :=
  box30328_21_gram267_run0_eq

private def box30328_21_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram267_run0 0 0 5 7 (-134302444312016) false).map Grid.toRows)
private def box30328_21_gram267_left : Option (Grid 12) := box30328_21_gram267_leftRows.map Grid.ofRows
private theorem box30328_21_gram267_left_eq : splitChild? row30328Orientation.signs box30328_21_gram267_run0 0 0 5 7 (-134302444312016) false = box30328_21_gram267_left := by decide +kernel

private def box30328_21_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram267_run0 0 0 5 7 (-134302444312016) true).map Grid.toRows)
private def box30328_21_gram267_right : Option (Grid 12) := box30328_21_gram267_rightRows.map Grid.ofRows
private theorem box30328_21_gram267_right_eq : splitChild? row30328Orientation.signs box30328_21_gram267_run0 0 0 5 7 (-134302444312016) true = box30328_21_gram267_right := by decide +kernel

private def box30328_21_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram267_left.bind (run row30328Orientation.signs 32 0x852082b680b6b0738073607386538253653282a0b3706370b3105310321063b8a8b7a8758675876565726072b052b3a072a0a370317082307120a0b7b0a7a2b572b5b1a571a5b27580733172b052a051a1b0b2a072a032707120b3a7b0a787b572b5a0b571a5ba75a172b0527120))).map Grid.toRows)
private def box30328_21_gram268_run0 : Option (Grid 12) := box30328_21_gram268_run0Rows.map Grid.ofRows
private theorem box30328_21_gram268_run0_eq : (box30328_21_gram267_left.bind (run row30328Orientation.signs 32 0x852082b680b6b0738073607386538253653282a0b3706370b3105310321063b8a8b7a8758675876565726072b052b3a072a0a370317082307120a0b7b0a7a2b572b5b1a571a5b27580733172b052a051a1b0b2a072a032707120b3a7b0a787b572b5a0b571a5ba75a172b0527120)) = box30328_21_gram268_run0 := by decide +kernel

private def box30328_21_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram268_run0.bind (run row30328Orientation.signs 23 0x852082b680b6b0738073607386538253653282a0b3706370b3105310321063b8a8b7a8758675876565726072b052))).map Grid.toRows)
private def box30328_21_gram268_run32 : Option (Grid 12) := box30328_21_gram268_run32Rows.map Grid.ofRows
private theorem box30328_21_gram268_run32_eq : (box30328_21_gram268_run0.bind (run row30328Orientation.signs 23 0x852082b680b6b0738073607386538253653282a0b3706370b3105310321063b8a8b7a8758675876565726072b052)) = box30328_21_gram268_run32 := by decide +kernel

private theorem box30328_21_gram268_run : box30328_21_gram267_left.bind (run row30328Orientation.signs 55 0x852082b680b6b0738073607386538253653282a0b3706370b3105310321063b8a8b7a8758675876565726072b052b3a072a0a370317082307120a0b7b0a7a2b572b5b1a571a5b27580733172b052a051a1b0b2a072a032707120b3a7b0a787b572b5a0b571a5ba75a172b0527120) = box30328_21_gram268_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x852082b680b6b0738073607386538253653282a0b3706370b3105310321063b8a8b7a8758675876565726072b052b3a072a0a370317082307120a0b7b0a7a2b572b5b1a571a5b27580733172b052a051a1b0b2a072a032707120b3a7b0a787b572b5a0b571a5ba75a172b0527120 box30328_21_gram268_run0_eq (box30328_21_gram268_run32_eq)

def box30328_21_gram268 : Tree 12 := .close 55 0x852082b680b6b0738073607386538253653282a0b3706370b3105310321063b8a8b7a8758675876565726072b052b3a072a0a370317082307120a0b7b0a7a2b572b5b1a571a5b27580733172b052a051a1b0b2a072a032707120b3a7b0a787b572b5a0b571a5ba75a172b0527120
private theorem box30328_21_gram268_checked : box30328_21_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram268_run (by decide +kernel)

private def box30328_21_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram267_right.bind (run row30328Orientation.signs 32 0x80767685867587658073876363a260a2a37287326532a6b082a072a032a0a3708730531063b8a8b753b7a0b782b680b6a2b572b58675b2758765807365723172b0526052a051a1b0b3a0b2a072a032a0a37065b7a0b7b3a7b0a7a2b572b5ba75b052))).map Grid.toRows)
private def box30328_21_gram269_run0 : Option (Grid 12) := box30328_21_gram269_run0Rows.map Grid.ofRows
private theorem box30328_21_gram269_run0_eq : (box30328_21_gram267_right.bind (run row30328Orientation.signs 32 0x80767685867587658073876363a260a2a37287326532a6b082a072a032a0a3708730531063b8a8b753b7a0b782b680b6a2b572b58675b2758765807365723172b0526052a051a1b0b3a0b2a072a032a0a37065b7a0b7b3a7b0a7a2b572b5ba75b052)) = box30328_21_gram269_run0 := by decide +kernel

private def box30328_21_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram269_run0.bind (run row30328Orientation.signs 17 0x80767685867587658073876363a260a2a37287326532a6b082a072a032a0a3708730))).map Grid.toRows)
private def box30328_21_gram269_run32 : Option (Grid 12) := box30328_21_gram269_run32Rows.map Grid.ofRows
private theorem box30328_21_gram269_run32_eq : (box30328_21_gram269_run0.bind (run row30328Orientation.signs 17 0x80767685867587658073876363a260a2a37287326532a6b082a072a032a0a3708730)) = box30328_21_gram269_run32 := by decide +kernel

private theorem box30328_21_gram269_run : box30328_21_gram267_right.bind (run row30328Orientation.signs 49 0x80767685867587658073876363a260a2a37287326532a6b082a072a032a0a3708730531063b8a8b753b7a0b782b680b6a2b572b58675b2758765807365723172b0526052a051a1b0b3a0b2a072a032a0a37065b7a0b7b3a7b0a7a2b572b5ba75b052) = box30328_21_gram269_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x80767685867587658073876363a260a2a37287326532a6b082a072a032a0a3708730531063b8a8b753b7a0b782b680b6a2b572b58675b2758765807365723172b0526052a051a1b0b3a0b2a072a032a0a37065b7a0b7b3a7b0a7a2b572b5ba75b052 box30328_21_gram269_run0_eq (box30328_21_gram269_run32_eq)

def box30328_21_gram269 : Tree 12 := .close 49 0x80767685867587658073876363a260a2a37287326532a6b082a072a032a0a3708730531063b8a8b753b7a0b782b680b6a2b572b58675b2758765807365723172b0526052a051a1b0b3a0b2a072a032a0a37065b7a0b7b3a7b0a7a2b572b5ba75b052
private theorem box30328_21_gram269_checked : box30328_21_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram269_run (by decide +kernel)

def box30328_21_gram267 : Tree 12 := .split 24 0xb2a772b571a5a1b072a0a0b7b2a7b05272a0b2a7a0b5b05272a0b2a7a0b5b05272a0b210b0a7a0b5a073637232707230 5 7 (-134302444312016) box30328_21_gram268 box30328_21_gram269
private theorem box30328_21_gram267_checked : box30328_21_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram265_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram267_run box30328_21_gram267_left_eq box30328_21_gram267_right_eq box30328_21_gram268_checked box30328_21_gram269_checked

def box30328_21_gram265 : Tree 12 := .split 6 0xb052b2a6a67272a0a0b52150 0 7 (104969822908416) box30328_21_gram266 box30328_21_gram267
private theorem box30328_21_gram265_checked : box30328_21_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram261_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram265_run box30328_21_gram265_left_eq box30328_21_gram265_right_eq box30328_21_gram266_checked box30328_21_gram267_checked

def box30328_21_gram261 : Tree 12 := .split 4 0x71a5b3a7a1b5ba75 0 5 (150695091889019) box30328_21_gram262 box30328_21_gram265
private theorem box30328_21_gram261_checked : box30328_21_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram253_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram261_run box30328_21_gram261_left_eq box30328_21_gram261_right_eq box30328_21_gram262_checked box30328_21_gram265_checked

def box30328_21_gram253 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram254 box30328_21_gram261
theorem box30328_21_gram253_checked : box30328_21_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram245_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram253_run box30328_21_gram253_left_eq box30328_21_gram253_right_eq box30328_21_gram254_checked box30328_21_gram261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
