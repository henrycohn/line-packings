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
private theorem box30328_21_gram495_run : box30328_21_gram443_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram443_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram443_right

private def box30328_21_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram443_right 0 0 0 7 (162126409134170) false).map Grid.toRows)
private def box30328_21_gram495_left : Option (Grid 12) := box30328_21_gram495_leftRows.map Grid.ofRows
private theorem box30328_21_gram495_left_eq : splitChild? row30328Orientation.signs box30328_21_gram443_right 0 0 0 7 (162126409134170) false = box30328_21_gram495_left := by decide +kernel

private def box30328_21_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram443_right 0 0 0 7 (162126409134170) true).map Grid.toRows)
private def box30328_21_gram495_right : Option (Grid 12) := box30328_21_gram495_rightRows.map Grid.ofRows
private theorem box30328_21_gram495_right_eq : splitChild? row30328Orientation.signs box30328_21_gram443_right 0 0 0 7 (162126409134170) true = box30328_21_gram495_right := by decide +kernel

private def box30328_21_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram495_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_21_gram496_run0 : Option (Grid 12) := box30328_21_gram496_run0Rows.map Grid.ofRows
private theorem box30328_21_gram496_run0_eq : (box30328_21_gram495_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_21_gram496_run0 := by decide +kernel

private theorem box30328_21_gram496_run : box30328_21_gram495_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_21_gram496_run0 :=
  box30328_21_gram496_run0_eq

private def box30328_21_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram496_run0 0 0 5 7 (-165823544513198) false).map Grid.toRows)
private def box30328_21_gram496_left : Option (Grid 12) := box30328_21_gram496_leftRows.map Grid.ofRows
private theorem box30328_21_gram496_left_eq : splitChild? row30328Orientation.signs box30328_21_gram496_run0 0 0 5 7 (-165823544513198) false = box30328_21_gram496_left := by decide +kernel

private def box30328_21_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram496_run0 0 0 5 7 (-165823544513198) true).map Grid.toRows)
private def box30328_21_gram496_right : Option (Grid 12) := box30328_21_gram496_rightRows.map Grid.ofRows
private theorem box30328_21_gram496_right_eq : splitChild? row30328Orientation.signs box30328_21_gram496_run0 0 0 5 7 (-165823544513198) true = box30328_21_gram496_right := by decide +kernel

private def box30328_21_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram496_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram497_run0 : Option (Grid 12) := box30328_21_gram497_run0Rows.map Grid.ofRows
private theorem box30328_21_gram497_run0_eq : (box30328_21_gram496_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram497_run0 := by decide +kernel

private theorem box30328_21_gram497_run : box30328_21_gram496_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram497_run0 :=
  box30328_21_gram497_run0_eq

def box30328_21_gram497 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram497_checked : box30328_21_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram496_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram497_run (by decide +kernel)

private def box30328_21_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram496_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_21_gram498_run0 : Option (Grid 12) := box30328_21_gram498_run0Rows.map Grid.ofRows
private theorem box30328_21_gram498_run0_eq : (box30328_21_gram496_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_21_gram498_run0 := by decide +kernel

private theorem box30328_21_gram498_run : box30328_21_gram496_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_21_gram498_run0 :=
  box30328_21_gram498_run0_eq

private def box30328_21_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram498_run0 0 0 0 5 (184989043624472) false).map Grid.toRows)
private def box30328_21_gram498_left : Option (Grid 12) := box30328_21_gram498_leftRows.map Grid.ofRows
private theorem box30328_21_gram498_left_eq : splitChild? row30328Orientation.signs box30328_21_gram498_run0 0 0 0 5 (184989043624472) false = box30328_21_gram498_left := by decide +kernel

private def box30328_21_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram498_run0 0 0 0 5 (184989043624472) true).map Grid.toRows)
private def box30328_21_gram498_right : Option (Grid 12) := box30328_21_gram498_rightRows.map Grid.ofRows
private theorem box30328_21_gram498_right_eq : splitChild? row30328Orientation.signs box30328_21_gram498_run0 0 0 0 5 (184989043624472) true = box30328_21_gram498_right := by decide +kernel

private theorem box30328_21_gram499_run : box30328_21_gram498_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram498_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram498_left

private def box30328_21_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram498_left 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram499_left : Option (Grid 12) := box30328_21_gram499_leftRows.map Grid.ofRows
private theorem box30328_21_gram499_left_eq : splitChild? row30328Orientation.signs box30328_21_gram498_left 0 0 0 7 (139263774643868) false = box30328_21_gram499_left := by decide +kernel

private def box30328_21_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram498_left 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram499_right : Option (Grid 12) := box30328_21_gram499_rightRows.map Grid.ofRows
private theorem box30328_21_gram499_right_eq : splitChild? row30328Orientation.signs box30328_21_gram498_left 0 0 0 7 (139263774643868) true = box30328_21_gram499_right := by decide +kernel

private def box30328_21_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram499_left.bind (run row30328Orientation.signs 1 0xa0b5))).map Grid.toRows)
private def box30328_21_gram500_run0 : Option (Grid 12) := box30328_21_gram500_run0Rows.map Grid.ofRows
private theorem box30328_21_gram500_run0_eq : (box30328_21_gram499_left.bind (run row30328Orientation.signs 1 0xa0b5)) = box30328_21_gram500_run0 := by decide +kernel

private theorem box30328_21_gram500_run : box30328_21_gram499_left.bind (run row30328Orientation.signs 1 0xa0b5) = box30328_21_gram500_run0 :=
  box30328_21_gram500_run0_eq

private def box30328_21_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram500_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram500_left : Option (Grid 12) := box30328_21_gram500_leftRows.map Grid.ofRows
private theorem box30328_21_gram500_left_eq : splitChild? row30328Orientation.signs box30328_21_gram500_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram500_left := by decide +kernel

private def box30328_21_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram500_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram500_right : Option (Grid 12) := box30328_21_gram500_rightRows.map Grid.ofRows
private theorem box30328_21_gram500_right_eq : splitChild? row30328Orientation.signs box30328_21_gram500_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram500_right := by decide +kernel

private def box30328_21_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram500_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram501_run0 : Option (Grid 12) := box30328_21_gram501_run0Rows.map Grid.ofRows
private theorem box30328_21_gram501_run0_eq : (box30328_21_gram500_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram501_run0 := by decide +kernel

private theorem box30328_21_gram501_run : box30328_21_gram500_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram501_run0 :=
  box30328_21_gram501_run0_eq

def box30328_21_gram501 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram501_checked : box30328_21_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram500_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram501_run (by decide +kernel)

private def box30328_21_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram500_right.bind (run row30328Orientation.signs 32 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a37253726072b052a8b087b0b2a072a032a0a2b5a0b5b0a582738073a372b05287b0b2a072a032a0a370b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_21_gram502_run0 : Option (Grid 12) := box30328_21_gram502_run0Rows.map Grid.ofRows
private theorem box30328_21_gram502_run0_eq : (box30328_21_gram500_right.bind (run row30328Orientation.signs 32 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a37253726072b052a8b087b0b2a072a032a0a2b5a0b5b0a582738073a372b05287b0b2a072a032a0a370b3a7b0a7a0b5b0a5ba75b075)) = box30328_21_gram502_run0 := by decide +kernel

private def box30328_21_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram502_run0.bind (run row30328Orientation.signs 32 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7))).map Grid.toRows)
private def box30328_21_gram502_run32 : Option (Grid 12) := box30328_21_gram502_run32Rows.map Grid.ofRows
private theorem box30328_21_gram502_run32_eq : (box30328_21_gram502_run0.bind (run row30328Orientation.signs 32 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7)) = box30328_21_gram502_run32 := by decide +kernel

private def box30328_21_gram502_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram502_run32.bind (run row30328Orientation.signs 20 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b0))).map Grid.toRows)
private def box30328_21_gram502_run64 : Option (Grid 12) := box30328_21_gram502_run64Rows.map Grid.ofRows
private theorem box30328_21_gram502_run64_eq : (box30328_21_gram502_run32.bind (run row30328Orientation.signs 20 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b0)) = box30328_21_gram502_run64 := by decide +kernel

private theorem box30328_21_gram502_run : box30328_21_gram500_right.bind (run row30328Orientation.signs 84 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a37253726072b052a8b087b0b2a072a032a0a2b5a0b5b0a582738073a372b05287b0b2a072a032a0a370b3a7b0a7a0b5b0a5ba75b075) = box30328_21_gram502_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a37253726072b052a8b087b0b2a072a032a0a2b5a0b5b0a582738073a372b05287b0b2a072a032a0a370b3a7b0a7a0b5b0a5ba75b075 box30328_21_gram502_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7 box30328_21_gram502_run32_eq (box30328_21_gram502_run64_eq))

def box30328_21_gram502 : Tree 12 := .close 84 0x50626587876560738732653232a08730652063b853a782b686736073b3a26572a3726372805287b072a032a063b882b6a2b5a0b5b0a58673b3a2a3726372b0528052b2a082a072a032a063b882b6a2b5a0b58073b3a2a372b052a8b087b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a672a37253726072b052a8b087b0b2a072a032a0a2b5a0b5b0a582738073a372b05287b0b2a072a032a0a370b3a7b0a7a0b5b0a5ba75b075
private theorem box30328_21_gram502_checked : box30328_21_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram500_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram502_run (by decide +kernel)

def box30328_21_gram500 : Tree 12 := .split 1 0xa0b5 5 7 (-144809477712410) box30328_21_gram501 box30328_21_gram502
private theorem box30328_21_gram500_checked : box30328_21_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram499_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram500_run box30328_21_gram500_left_eq box30328_21_gram500_right_eq box30328_21_gram501_checked box30328_21_gram502_checked

private def box30328_21_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram499_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram503_run0 : Option (Grid 12) := box30328_21_gram503_run0Rows.map Grid.ofRows
private theorem box30328_21_gram503_run0_eq : (box30328_21_gram499_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram503_run0 := by decide +kernel

private theorem box30328_21_gram503_run : box30328_21_gram499_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram503_run0 :=
  box30328_21_gram503_run0_eq

def box30328_21_gram503 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram503_checked : box30328_21_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram499_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram503_run (by decide +kernel)

def box30328_21_gram499 : Tree 12 := .split 0 0x0 0 7 (139263774643868) box30328_21_gram500 box30328_21_gram503
private theorem box30328_21_gram499_checked : box30328_21_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram498_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram499_run box30328_21_gram499_left_eq box30328_21_gram499_right_eq box30328_21_gram500_checked box30328_21_gram503_checked

private def box30328_21_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram498_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram504_run0 : Option (Grid 12) := box30328_21_gram504_run0Rows.map Grid.ofRows
private theorem box30328_21_gram504_run0_eq : (box30328_21_gram498_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram504_run0 := by decide +kernel

private theorem box30328_21_gram504_run : box30328_21_gram498_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram504_run0 :=
  box30328_21_gram504_run0_eq

def box30328_21_gram504 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram504_checked : box30328_21_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram498_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram504_run (by decide +kernel)

def box30328_21_gram498 : Tree 12 := .split 1 0xba75 0 5 (184989043624472) box30328_21_gram499 box30328_21_gram504
private theorem box30328_21_gram498_checked : box30328_21_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram496_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram498_run box30328_21_gram498_left_eq box30328_21_gram498_right_eq box30328_21_gram499_checked box30328_21_gram504_checked

def box30328_21_gram496 : Tree 12 := .split 1 0x8073 5 7 (-165823544513198) box30328_21_gram497 box30328_21_gram498
private theorem box30328_21_gram496_checked : box30328_21_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram495_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram496_run box30328_21_gram496_left_eq box30328_21_gram496_right_eq box30328_21_gram497_checked box30328_21_gram498_checked

private def box30328_21_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram495_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram505_run0 : Option (Grid 12) := box30328_21_gram505_run0Rows.map Grid.ofRows
private theorem box30328_21_gram505_run0_eq : (box30328_21_gram495_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram505_run0 := by decide +kernel

private theorem box30328_21_gram505_run : box30328_21_gram495_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram505_run0 :=
  box30328_21_gram505_run0_eq

def box30328_21_gram505 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram505_checked : box30328_21_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram495_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram505_run (by decide +kernel)

def box30328_21_gram495 : Tree 12 := .split 0 0x0 0 7 (162126409134170) box30328_21_gram496 box30328_21_gram505
theorem box30328_21_gram495_checked : box30328_21_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram443_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram495_run box30328_21_gram495_left_eq box30328_21_gram495_right_eq box30328_21_gram496_checked box30328_21_gram505_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
