module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram280_run : box30328_25_gram244_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram244_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram244_right

private def box30328_25_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram244_right 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram280_left : Option (Grid 12) := box30328_25_gram280_leftRows.map Grid.ofRows
private theorem box30328_25_gram280_left_eq : splitChild? row30328Orientation.signs box30328_25_gram244_right 0 0 5 7 (-188082736438698) false = box30328_25_gram280_left := by decide +kernel

private def box30328_25_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram244_right 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram280_right : Option (Grid 12) := box30328_25_gram280_rightRows.map Grid.ofRows
private theorem box30328_25_gram280_right_eq : splitChild? row30328Orientation.signs box30328_25_gram244_right 0 0 5 7 (-188082736438698) true = box30328_25_gram280_right := by decide +kernel

private def box30328_25_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram280_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram281_run0 : Option (Grid 12) := box30328_25_gram281_run0Rows.map Grid.ofRows
private theorem box30328_25_gram281_run0_eq : (box30328_25_gram280_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram281_run0 := by decide +kernel

private theorem box30328_25_gram281_run : box30328_25_gram280_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram281_run0 :=
  box30328_25_gram281_run0_eq

def box30328_25_gram281 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram281_checked : box30328_25_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram280_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram281_run (by decide +kernel)

private def box30328_25_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram280_right.bind (run row30328Orientation.signs 32 0x6372a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram282_run0 : Option (Grid 12) := box30328_25_gram282_run0Rows.map Grid.ofRows
private theorem box30328_25_gram282_run0_eq : (box30328_25_gram280_right.bind (run row30328Orientation.signs 32 0x6372a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_25_gram282_run0 := by decide +kernel

private theorem box30328_25_gram282_run : box30328_25_gram280_right.bind (run row30328Orientation.signs 32 0x6372a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_25_gram282_run0 :=
  box30328_25_gram282_run0_eq

private def box30328_25_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram282_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram282_left : Option (Grid 12) := box30328_25_gram282_leftRows.map Grid.ofRows
private theorem box30328_25_gram282_left_eq : splitChild? row30328Orientation.signs box30328_25_gram282_run0 0 0 0 7 (106521794291261) false = box30328_25_gram282_left := by decide +kernel

private def box30328_25_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram282_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram282_right : Option (Grid 12) := box30328_25_gram282_rightRows.map Grid.ofRows
private theorem box30328_25_gram282_right_eq : splitChild? row30328Orientation.signs box30328_25_gram282_run0 0 0 0 7 (106521794291261) true = box30328_25_gram282_right := by decide +kernel

private theorem box30328_25_gram283_run : box30328_25_gram282_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram282_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram282_left

private def box30328_25_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram282_left 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram283_left : Option (Grid 12) := box30328_25_gram283_leftRows.map Grid.ofRows
private theorem box30328_25_gram283_left_eq : splitChild? row30328Orientation.signs box30328_25_gram282_left 0 0 0 5 (151885685685651) false = box30328_25_gram283_left := by decide +kernel

private def box30328_25_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram282_left 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram283_right : Option (Grid 12) := box30328_25_gram283_rightRows.map Grid.ofRows
private theorem box30328_25_gram283_right_eq : splitChild? row30328Orientation.signs box30328_25_gram282_left 0 0 0 5 (151885685685651) true = box30328_25_gram283_right := by decide +kernel

private def box30328_25_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram283_left.bind (run row30328Orientation.signs 10 0xb37071b0b3a0a3703120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_25_gram284_run0 : Option (Grid 12) := box30328_25_gram284_run0Rows.map Grid.ofRows
private theorem box30328_25_gram284_run0_eq : (box30328_25_gram283_left.bind (run row30328Orientation.signs 10 0xb37071b0b3a0a3703120a0b5b0a5b052a0512150)) = box30328_25_gram284_run0 := by decide +kernel

private theorem box30328_25_gram284_run : box30328_25_gram283_left.bind (run row30328Orientation.signs 10 0xb37071b0b3a0a3703120a0b5b0a5b052a0512150) = box30328_25_gram284_run0 :=
  box30328_25_gram284_run0_eq

private def box30328_25_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram284_run0 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram284_left : Option (Grid 12) := box30328_25_gram284_leftRows.map Grid.ofRows
private theorem box30328_25_gram284_left_eq : splitChild? row30328Orientation.signs box30328_25_gram284_run0 0 0 5 7 (-177828829693727) false = box30328_25_gram284_left := by decide +kernel

private def box30328_25_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram284_run0 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram284_right : Option (Grid 12) := box30328_25_gram284_rightRows.map Grid.ofRows
private theorem box30328_25_gram284_right_eq : splitChild? row30328Orientation.signs box30328_25_gram284_run0 0 0 5 7 (-177828829693727) true = box30328_25_gram284_right := by decide +kernel

private def box30328_25_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram284_left.bind (run row30328Orientation.signs 32 0x80738052853287b082768052873286b082b6807386536372607287626532321063b882b672b58253637286a031505310321053b78073a8538753a6726072b2a082a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba758073a8538753537072507150))).map Grid.toRows)
private def box30328_25_gram285_run0 : Option (Grid 12) := box30328_25_gram285_run0Rows.map Grid.ofRows
private theorem box30328_25_gram285_run0_eq : (box30328_25_gram284_left.bind (run row30328Orientation.signs 32 0x80738052853287b082768052873286b082b6807386536372607287626532321063b882b672b58253637286a031505310321053b78073a8538753a6726072b2a082a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba758073a8538753537072507150)) = box30328_25_gram285_run0 := by decide +kernel

private def box30328_25_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram285_run0.bind (run row30328Orientation.signs 19 0x80738052853287b082768052873286b082b6807386536372607287626532321063b882b672b5))).map Grid.toRows)
private def box30328_25_gram285_run32 : Option (Grid 12) := box30328_25_gram285_run32Rows.map Grid.ofRows
private theorem box30328_25_gram285_run32_eq : (box30328_25_gram285_run0.bind (run row30328Orientation.signs 19 0x80738052853287b082768052873286b082b6807386536372607287626532321063b882b672b5)) = box30328_25_gram285_run32 := by decide +kernel

private theorem box30328_25_gram285_run : box30328_25_gram284_left.bind (run row30328Orientation.signs 51 0x80738052853287b082768052873286b082b6807386536372607287626532321063b882b672b58253637286a031505310321053b78073a8538753a6726072b2a082a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba758073a8538753537072507150) = box30328_25_gram285_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x80738052853287b082768052873286b082b6807386536372607287626532321063b882b672b58253637286a031505310321053b78073a8538753a6726072b2a082a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba758073a8538753537072507150 box30328_25_gram285_run0_eq (box30328_25_gram285_run32_eq)

def box30328_25_gram285 : Tree 12 := .close 51 0x80738052853287b082768052873286b082b6807386536372607287626532321063b882b672b58253637286a031505310321053b78073a8538753a6726072b2a082a0b37031708230a8b7a3b753b731b772b5a0b571a5b0a5ba758073a8538753537072507150
private theorem box30328_25_gram285_checked : box30328_25_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram284_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram285_run (by decide +kernel)

private def box30328_25_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram284_right.bind (run row30328Orientation.signs 31 0x805282b68073867287628732b2a072a082b6a2538253a37286a08230531032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_25_gram286_run0 : Option (Grid 12) := box30328_25_gram286_run0Rows.map Grid.ofRows
private theorem box30328_25_gram286_run0_eq : (box30328_25_gram284_right.bind (run row30328Orientation.signs 31 0x805282b68073867287628732b2a072a082b6a2538253a37286a08230531032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75)) = box30328_25_gram286_run0 := by decide +kernel

private theorem box30328_25_gram286_run : box30328_25_gram284_right.bind (run row30328Orientation.signs 31 0x805282b68073867287628732b2a072a082b6a2538253a37286a08230531032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75) = box30328_25_gram286_run0 :=
  box30328_25_gram286_run0_eq

def box30328_25_gram286 : Tree 12 := .close 31 0x805282b68073867287628732b2a072a082b6a2538253a37286a08230531032108073a8538753a672607272a03170a3b753b731b7a8b572b5a0b571a5ba75
private theorem box30328_25_gram286_checked : box30328_25_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram284_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram286_run (by decide +kernel)

def box30328_25_gram284 : Tree 12 := .split 10 0xb37071b0b3a0a3703120a0b5b0a5b052a0512150 5 7 (-177828829693727) box30328_25_gram285 box30328_25_gram286
private theorem box30328_25_gram284_checked : box30328_25_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram283_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram284_run box30328_25_gram284_left_eq box30328_25_gram284_right_eq box30328_25_gram285_checked box30328_25_gram286_checked

private def box30328_25_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram283_right.bind (run row30328Orientation.signs 24 0xb370b3a0a370a0b5b0a5b052a051a1b0b2a082a0a8b7a0b5b0a582738073a8538753b052a05153703270725071502150))).map Grid.toRows)
private def box30328_25_gram287_run0 : Option (Grid 12) := box30328_25_gram287_run0Rows.map Grid.ofRows
private theorem box30328_25_gram287_run0_eq : (box30328_25_gram283_right.bind (run row30328Orientation.signs 24 0xb370b3a0a370a0b5b0a5b052a051a1b0b2a082a0a8b7a0b5b0a582738073a8538753b052a05153703270725071502150)) = box30328_25_gram287_run0 := by decide +kernel

private theorem box30328_25_gram287_run : box30328_25_gram283_right.bind (run row30328Orientation.signs 24 0xb370b3a0a370a0b5b0a5b052a051a1b0b2a082a0a8b7a0b5b0a582738073a8538753b052a05153703270725071502150) = box30328_25_gram287_run0 :=
  box30328_25_gram287_run0_eq

private def box30328_25_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram287_run0 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram287_left : Option (Grid 12) := box30328_25_gram287_leftRows.map Grid.ofRows
private theorem box30328_25_gram287_left_eq : splitChild? row30328Orientation.signs box30328_25_gram287_run0 0 0 5 7 (-177828829693727) false = box30328_25_gram287_left := by decide +kernel

private def box30328_25_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram287_run0 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram287_right : Option (Grid 12) := box30328_25_gram287_rightRows.map Grid.ofRows
private theorem box30328_25_gram287_right_eq : splitChild? row30328Orientation.signs box30328_25_gram287_run0 0 0 5 7 (-177828829693727) true = box30328_25_gram287_right := by decide +kernel

private def box30328_25_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram287_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram288_run0 : Option (Grid 12) := box30328_25_gram288_run0Rows.map Grid.ofRows
private theorem box30328_25_gram288_run0_eq : (box30328_25_gram287_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram288_run0 := by decide +kernel

private theorem box30328_25_gram288_run : box30328_25_gram287_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram288_run0 :=
  box30328_25_gram288_run0_eq

def box30328_25_gram288 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram288_checked : box30328_25_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram287_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram288_run (by decide +kernel)

private def box30328_25_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram287_right.bind (run row30328Orientation.signs 32 0x852082b6807382538762805286b086708730321053b782b680b672b5b0a5807387538253b052605286a065a0b2a0b37031505310321053b7a2b5a67265726072b052a051a8b0a1b0b2a0b370317031b7a2b572b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_25_gram289_run0 : Option (Grid 12) := box30328_25_gram289_run0Rows.map Grid.ofRows
private theorem box30328_25_gram289_run0_eq : (box30328_25_gram287_right.bind (run row30328Orientation.signs 32 0x852082b6807382538762805286b086708730321053b782b680b672b5b0a5807387538253b052605286a065a0b2a0b37031505310321053b7a2b5a67265726072b052a051a8b0a1b0b2a0b370317031b7a2b572b5a0b571a5b0a5ba758073a85387535370)) = box30328_25_gram289_run0 := by decide +kernel

private def box30328_25_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram289_run0.bind (run row30328Orientation.signs 18 0x852082b6807382538762805286b086708730321053b782b680b672b5b0a5807387538253))).map Grid.toRows)
private def box30328_25_gram289_run32 : Option (Grid 12) := box30328_25_gram289_run32Rows.map Grid.ofRows
private theorem box30328_25_gram289_run32_eq : (box30328_25_gram289_run0.bind (run row30328Orientation.signs 18 0x852082b6807382538762805286b086708730321053b782b680b672b5b0a5807387538253)) = box30328_25_gram289_run32 := by decide +kernel

private theorem box30328_25_gram289_run : box30328_25_gram287_right.bind (run row30328Orientation.signs 50 0x852082b6807382538762805286b086708730321053b782b680b672b5b0a5807387538253b052605286a065a0b2a0b37031505310321053b7a2b5a67265726072b052a051a8b0a1b0b2a0b370317031b7a2b572b5a0b571a5b0a5ba758073a85387535370) = box30328_25_gram289_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x852082b6807382538762805286b086708730321053b782b680b672b5b0a5807387538253b052605286a065a0b2a0b37031505310321053b7a2b5a67265726072b052a051a8b0a1b0b2a0b370317031b7a2b572b5a0b571a5b0a5ba758073a85387535370 box30328_25_gram289_run0_eq (box30328_25_gram289_run32_eq)

def box30328_25_gram289 : Tree 12 := .close 50 0x852082b6807382538762805286b086708730321053b782b680b672b5b0a5807387538253b052605286a065a0b2a0b37031505310321053b7a2b5a67265726072b052a051a8b0a1b0b2a0b370317031b7a2b572b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_25_gram289_checked : box30328_25_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram287_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram289_run (by decide +kernel)

def box30328_25_gram287 : Tree 12 := .split 24 0xb370b3a0a370a0b5b0a5b052a051a1b0b2a082a0a8b7a0b5b0a582738073a8538753b052a05153703270725071502150 5 7 (-177828829693727) box30328_25_gram288 box30328_25_gram289
private theorem box30328_25_gram287_checked : box30328_25_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram283_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram287_run box30328_25_gram287_left_eq box30328_25_gram287_right_eq box30328_25_gram288_checked box30328_25_gram289_checked

def box30328_25_gram283 : Tree 12 := .split 0 0x0 0 5 (151885685685651) box30328_25_gram284 box30328_25_gram287
private theorem box30328_25_gram283_checked : box30328_25_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram282_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram283_run box30328_25_gram283_left_eq box30328_25_gram283_right_eq box30328_25_gram284_checked box30328_25_gram287_checked

private def box30328_25_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram282_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_25_gram290_run0 : Option (Grid 12) := box30328_25_gram290_run0Rows.map Grid.ofRows
private theorem box30328_25_gram290_run0_eq : (box30328_25_gram282_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_25_gram290_run0 := by decide +kernel

private theorem box30328_25_gram290_run : box30328_25_gram282_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_25_gram290_run0 :=
  box30328_25_gram290_run0_eq

private def box30328_25_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram290_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram290_left : Option (Grid 12) := box30328_25_gram290_leftRows.map Grid.ofRows
private theorem box30328_25_gram290_left_eq : splitChild? row30328Orientation.signs box30328_25_gram290_run0 0 0 0 5 (151885685685651) false = box30328_25_gram290_left := by decide +kernel

private def box30328_25_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram290_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram290_right : Option (Grid 12) := box30328_25_gram290_rightRows.map Grid.ofRows
private theorem box30328_25_gram290_right_eq : splitChild? row30328Orientation.signs box30328_25_gram290_run0 0 0 0 5 (151885685685651) true = box30328_25_gram290_right := by decide +kernel

private def box30328_25_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram290_left.bind (run row30328Orientation.signs 12 0x6052b3a03120a6726572a372b052a0513270725071502150))).map Grid.toRows)
private def box30328_25_gram291_run0 : Option (Grid 12) := box30328_25_gram291_run0Rows.map Grid.ofRows
private theorem box30328_25_gram291_run0_eq : (box30328_25_gram290_left.bind (run row30328Orientation.signs 12 0x6052b3a03120a6726572a372b052a0513270725071502150)) = box30328_25_gram291_run0 := by decide +kernel

private theorem box30328_25_gram291_run : box30328_25_gram290_left.bind (run row30328Orientation.signs 12 0x6052b3a03120a6726572a372b052a0513270725071502150) = box30328_25_gram291_run0 :=
  box30328_25_gram291_run0_eq

private def box30328_25_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram291_run0 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram291_left : Option (Grid 12) := box30328_25_gram291_leftRows.map Grid.ofRows
private theorem box30328_25_gram291_left_eq : splitChild? row30328Orientation.signs box30328_25_gram291_run0 0 0 5 7 (-177828829693727) false = box30328_25_gram291_left := by decide +kernel

private def box30328_25_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram291_run0 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram291_right : Option (Grid 12) := box30328_25_gram291_rightRows.map Grid.ofRows
private theorem box30328_25_gram291_right_eq : splitChild? row30328Orientation.signs box30328_25_gram291_run0 0 0 5 7 (-177828829693727) true = box30328_25_gram291_right := by decide +kernel

private def box30328_25_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram291_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram292_run0 : Option (Grid 12) := box30328_25_gram292_run0Rows.map Grid.ofRows
private theorem box30328_25_gram292_run0_eq : (box30328_25_gram291_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram292_run0 := by decide +kernel

private theorem box30328_25_gram292_run : box30328_25_gram291_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram292_run0 :=
  box30328_25_gram292_run0_eq

def box30328_25_gram292 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram292_checked : box30328_25_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram291_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram292_run (by decide +kernel)

private def box30328_25_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram291_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786538732653287b087305310321063b882b680b6865386a065a06370317063b853b7a85331726052a8b0a6b086a0b370a8b753b7a0b571a5b0a5ba758073a853875365725370))).map Grid.toRows)
private def box30328_25_gram293_run0 : Option (Grid 12) := box30328_25_gram293_run0Rows.map Grid.ofRows
private theorem box30328_25_gram293_run0_eq : (box30328_25_gram291_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786538732653287b087305310321063b882b680b6865386a065a06370317063b853b7a85331726052a8b0a6b086a0b370a8b753b7a0b571a5b0a5ba758073a853875365725370)) = box30328_25_gram293_run0 := by decide +kernel

private def box30328_25_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram293_run0.bind (run row30328Orientation.signs 7 0x7063605263b86587865387326532))).map Grid.toRows)
private def box30328_25_gram293_run32 : Option (Grid 12) := box30328_25_gram293_run32Rows.map Grid.ofRows
private theorem box30328_25_gram293_run32_eq : (box30328_25_gram293_run0.bind (run row30328Orientation.signs 7 0x7063605263b86587865387326532)) = box30328_25_gram293_run32 := by decide +kernel

private theorem box30328_25_gram293_run : box30328_25_gram291_right.bind (run row30328Orientation.signs 39 0x7063605263b8658786538732653287b087305310321063b882b680b6865386a065a06370317063b853b7a85331726052a8b0a6b086a0b370a8b753b7a0b571a5b0a5ba758073a853875365725370) = box30328_25_gram293_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x7063605263b8658786538732653287b087305310321063b882b680b6865386a065a06370317063b853b7a85331726052a8b0a6b086a0b370a8b753b7a0b571a5b0a5ba758073a853875365725370 box30328_25_gram293_run0_eq (box30328_25_gram293_run32_eq)

def box30328_25_gram293 : Tree 12 := .close 39 0x7063605263b8658786538732653287b087305310321063b882b680b6865386a065a06370317063b853b7a85331726052a8b0a6b086a0b370a8b753b7a0b571a5b0a5ba758073a853875365725370
private theorem box30328_25_gram293_checked : box30328_25_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram293_run (by decide +kernel)

def box30328_25_gram291 : Tree 12 := .split 12 0x6052b3a03120a6726572a372b052a0513270725071502150 5 7 (-177828829693727) box30328_25_gram292 box30328_25_gram293
private theorem box30328_25_gram291_checked : box30328_25_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram290_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram291_run box30328_25_gram291_left_eq box30328_25_gram291_right_eq box30328_25_gram292_checked box30328_25_gram293_checked

private def box30328_25_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram290_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram294_run0 : Option (Grid 12) := box30328_25_gram294_run0Rows.map Grid.ofRows
private theorem box30328_25_gram294_run0_eq : (box30328_25_gram290_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram294_run0 := by decide +kernel

private theorem box30328_25_gram294_run : box30328_25_gram290_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram294_run0 :=
  box30328_25_gram294_run0_eq

def box30328_25_gram294 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram294_checked : box30328_25_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram290_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram294_run (by decide +kernel)

def box30328_25_gram290 : Tree 12 := .split 1 0x7230 0 5 (151885685685651) box30328_25_gram291 box30328_25_gram294
private theorem box30328_25_gram290_checked : box30328_25_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram282_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram290_run box30328_25_gram290_left_eq box30328_25_gram290_right_eq box30328_25_gram291_checked box30328_25_gram294_checked

def box30328_25_gram282 : Tree 12 := .split 32 0x6372a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 7 (106521794291261) box30328_25_gram283 box30328_25_gram290
private theorem box30328_25_gram282_checked : box30328_25_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram280_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram282_run box30328_25_gram282_left_eq box30328_25_gram282_right_eq box30328_25_gram283_checked box30328_25_gram290_checked

def box30328_25_gram280 : Tree 12 := .split 0 0x0 5 7 (-188082736438698) box30328_25_gram281 box30328_25_gram282
theorem box30328_25_gram280_checked : box30328_25_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram280_run box30328_25_gram280_left_eq box30328_25_gram280_right_eq box30328_25_gram281_checked box30328_25_gram282_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
