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
private theorem box30328_21_gram329_run : box30328_21_gram328_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram328_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram328_left

private def box30328_21_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram328_left 0 0 0 5 (184989043624472) false).map Grid.toRows)
private def box30328_21_gram329_left : Option (Grid 12) := box30328_21_gram329_leftRows.map Grid.ofRows
private theorem box30328_21_gram329_left_eq : splitChild? row30328Orientation.signs box30328_21_gram328_left 0 0 0 5 (184989043624472) false = box30328_21_gram329_left := by decide +kernel

private def box30328_21_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram328_left 0 0 0 5 (184989043624472) true).map Grid.toRows)
private def box30328_21_gram329_right : Option (Grid 12) := box30328_21_gram329_rightRows.map Grid.ofRows
private theorem box30328_21_gram329_right_eq : splitChild? row30328Orientation.signs box30328_21_gram328_left 0 0 0 5 (184989043624472) true = box30328_21_gram329_right := by decide +kernel

private theorem box30328_21_gram330_run : box30328_21_gram329_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram329_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram329_left

private def box30328_21_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram329_left 0 0 0 7 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram330_left : Option (Grid 12) := box30328_21_gram330_leftRows.map Grid.ofRows
private theorem box30328_21_gram330_left_eq : splitChild? row30328Orientation.signs box30328_21_gram329_left 0 0 0 7 (93538505663265) false = box30328_21_gram330_left := by decide +kernel

private def box30328_21_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram329_left 0 0 0 7 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram330_right : Option (Grid 12) := box30328_21_gram330_rightRows.map Grid.ofRows
private theorem box30328_21_gram330_right_eq : splitChild? row30328Orientation.signs box30328_21_gram329_left 0 0 0 7 (93538505663265) true = box30328_21_gram330_right := by decide +kernel

private theorem box30328_21_gram331_run : box30328_21_gram330_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram330_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram330_left

private def box30328_21_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram330_left 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram331_left : Option (Grid 12) := box30328_21_gram331_leftRows.map Grid.ofRows
private theorem box30328_21_gram331_left_eq : splitChild? row30328Orientation.signs box30328_21_gram330_left 0 0 5 7 (-186837611313986) false = box30328_21_gram331_left := by decide +kernel

private def box30328_21_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram330_left 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram331_right : Option (Grid 12) := box30328_21_gram331_rightRows.map Grid.ofRows
private theorem box30328_21_gram331_right_eq : splitChild? row30328Orientation.signs box30328_21_gram330_left 0 0 5 7 (-186837611313986) true = box30328_21_gram331_right := by decide +kernel

private def box30328_21_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram331_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram332_run0 : Option (Grid 12) := box30328_21_gram332_run0Rows.map Grid.ofRows
private theorem box30328_21_gram332_run0_eq : (box30328_21_gram331_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram332_run0 := by decide +kernel

private theorem box30328_21_gram332_run : box30328_21_gram331_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram332_run0 :=
  box30328_21_gram332_run0_eq

def box30328_21_gram332 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram332_checked : box30328_21_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram331_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram332_run (by decide +kernel)

private def box30328_21_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram331_right.bind (run row30328Orientation.signs 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b052b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram333_run0 : Option (Grid 12) := box30328_21_gram333_run0Rows.map Grid.ofRows
private theorem box30328_21_gram333_run0_eq : (box30328_21_gram331_right.bind (run row30328Orientation.signs 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b052b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_21_gram333_run0 := by decide +kernel

private theorem box30328_21_gram333_run : box30328_21_gram331_right.bind (run row30328Orientation.signs 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b052b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_21_gram333_run0 :=
  box30328_21_gram333_run0_eq

private def box30328_21_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram333_run0 0 0 0 5 (173557726379321) false).map Grid.toRows)
private def box30328_21_gram333_left : Option (Grid 12) := box30328_21_gram333_leftRows.map Grid.ofRows
private theorem box30328_21_gram333_left_eq : splitChild? row30328Orientation.signs box30328_21_gram333_run0 0 0 0 5 (173557726379321) false = box30328_21_gram333_left := by decide +kernel

private def box30328_21_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram333_run0 0 0 0 5 (173557726379321) true).map Grid.toRows)
private def box30328_21_gram333_right : Option (Grid 12) := box30328_21_gram333_rightRows.map Grid.ofRows
private theorem box30328_21_gram333_right_eq : splitChild? row30328Orientation.signs box30328_21_gram333_run0 0 0 0 5 (173557726379321) true = box30328_21_gram333_right := by decide +kernel

private def box30328_21_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram333_left.bind (run row30328Orientation.signs 32 0x71b0b2a0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_21_gram334_run0 : Option (Grid 12) := box30328_21_gram334_run0Rows.map Grid.ofRows
private theorem box30328_21_gram334_run0_eq : (box30328_21_gram333_left.bind (run row30328Orientation.signs 32 0x71b0b2a0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_21_gram334_run0 := by decide +kernel

private def box30328_21_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram334_run0.bind (run row30328Orientation.signs 7 0x71b0b2a0a0b5b0a56072b052a051))).map Grid.toRows)
private def box30328_21_gram334_run32 : Option (Grid 12) := box30328_21_gram334_run32Rows.map Grid.ofRows
private theorem box30328_21_gram334_run32_eq : (box30328_21_gram334_run0.bind (run row30328Orientation.signs 7 0x71b0b2a0a0b5b0a56072b052a051)) = box30328_21_gram334_run32 := by decide +kernel

private theorem box30328_21_gram334_run : box30328_21_gram333_left.bind (run row30328Orientation.signs 39 0x71b0b2a0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_21_gram334_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x71b0b2a0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_21_gram334_run0_eq (box30328_21_gram334_run32_eq)

private def box30328_21_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram334_run32 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram334_left : Option (Grid 12) := box30328_21_gram334_leftRows.map Grid.ofRows
private theorem box30328_21_gram334_left_eq : splitChild? row30328Orientation.signs box30328_21_gram334_run32 0 0 0 7 (82107188418114) false = box30328_21_gram334_left := by decide +kernel

private def box30328_21_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram334_run32 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram334_right : Option (Grid 12) := box30328_21_gram334_rightRows.map Grid.ofRows
private theorem box30328_21_gram334_right_eq : splitChild? row30328Orientation.signs box30328_21_gram334_run32 0 0 0 7 (82107188418114) true = box30328_21_gram334_right := by decide +kernel

private def box30328_21_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram334_left.bind (run row30328Orientation.signs 25 0x807387628052853282b686538253653263b853b7867382738753b3706370b31053103210317031726072b07171b072a03270))).map Grid.toRows)
private def box30328_21_gram335_run0 : Option (Grid 12) := box30328_21_gram335_run0Rows.map Grid.ofRows
private theorem box30328_21_gram335_run0_eq : (box30328_21_gram334_left.bind (run row30328Orientation.signs 25 0x807387628052853282b686538253653263b853b7867382738753b3706370b31053103210317031726072b07171b072a03270)) = box30328_21_gram335_run0 := by decide +kernel

private theorem box30328_21_gram335_run : box30328_21_gram334_left.bind (run row30328Orientation.signs 25 0x807387628052853282b686538253653263b853b7867382738753b3706370b31053103210317031726072b07171b072a03270) = box30328_21_gram335_run0 :=
  box30328_21_gram335_run0_eq

def box30328_21_gram335 : Tree 12 := .close 25 0x807387628052853282b686538253653263b853b7867382738753b3706370b31053103210317031726072b07171b072a03270
private theorem box30328_21_gram335_checked : box30328_21_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram334_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram335_run (by decide +kernel)

private def box30328_21_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram334_right.bind (run row30328Orientation.signs 32 0x63b8867387b063b886738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867363b8867382a08230312063b8a8b786738073a8538753b3a0a370637053703270))).map Grid.toRows)
private def box30328_21_gram336_run0 : Option (Grid 12) := box30328_21_gram336_run0Rows.map Grid.ofRows
private theorem box30328_21_gram336_run0_eq : (box30328_21_gram334_right.bind (run row30328Orientation.signs 32 0x63b8867387b063b886738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867363b8867382a08230312063b8a8b786738073a8538753b3a0a370637053703270)) = box30328_21_gram336_run0 := by decide +kernel

private def box30328_21_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram336_run0.bind (run row30328Orientation.signs 21 0x63b8867387b063b886738073805287b082a063b882b686738073805287b082a063b882b6867380738052))).map Grid.toRows)
private def box30328_21_gram336_run32 : Option (Grid 12) := box30328_21_gram336_run32Rows.map Grid.ofRows
private theorem box30328_21_gram336_run32_eq : (box30328_21_gram336_run0.bind (run row30328Orientation.signs 21 0x63b8867387b063b886738073805287b082a063b882b686738073805287b082a063b882b6867380738052)) = box30328_21_gram336_run32 := by decide +kernel

private theorem box30328_21_gram336_run : box30328_21_gram334_right.bind (run row30328Orientation.signs 53 0x63b8867387b063b886738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867363b8867382a08230312063b8a8b786738073a8538753b3a0a370637053703270) = box30328_21_gram336_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x63b8867387b063b886738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867363b8867382a08230312063b8a8b786738073a8538753b3a0a370637053703270 box30328_21_gram336_run0_eq (box30328_21_gram336_run32_eq)

private def box30328_21_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram336_run32 0 0 5 7 (-176330577913592) false).map Grid.toRows)
private def box30328_21_gram336_left : Option (Grid 12) := box30328_21_gram336_leftRows.map Grid.ofRows
private theorem box30328_21_gram336_left_eq : splitChild? row30328Orientation.signs box30328_21_gram336_run32 0 0 5 7 (-176330577913592) false = box30328_21_gram336_left := by decide +kernel

private def box30328_21_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram336_run32 0 0 5 7 (-176330577913592) true).map Grid.toRows)
private def box30328_21_gram336_right : Option (Grid 12) := box30328_21_gram336_rightRows.map Grid.ofRows
private theorem box30328_21_gram336_right_eq : splitChild? row30328Orientation.signs box30328_21_gram336_run32 0 0 5 7 (-176330577913592) true = box30328_21_gram336_right := by decide +kernel

private def box30328_21_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram336_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram337_run0 : Option (Grid 12) := box30328_21_gram337_run0Rows.map Grid.ofRows
private theorem box30328_21_gram337_run0_eq : (box30328_21_gram336_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram337_run0 := by decide +kernel

private theorem box30328_21_gram337_run : box30328_21_gram336_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram337_run0 :=
  box30328_21_gram337_run0_eq

def box30328_21_gram337 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram337_checked : box30328_21_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram336_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram337_run (by decide +kernel)

private def box30328_21_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram336_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653538265728532653272a063705310321063b882b6a2b5a0b58653825365b26072b052a051a1b0b2a082a072a0b3703270317063b8a2b572b5a0b5b1a571a5b0a5ba75867387535370))).map Grid.toRows)
private def box30328_21_gram338_run0 : Option (Grid 12) := box30328_21_gram338_run0Rows.map Grid.ofRows
private theorem box30328_21_gram338_run0_eq : (box30328_21_gram336_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653538265728532653272a063705310321063b882b6a2b5a0b58653825365b26072b052a051a1b0b2a082a072a0b3703270317063b8a2b572b5a0b5b1a571a5b0a5ba75867387535370)) = box30328_21_gram338_run0 := by decide +kernel

private def box30328_21_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram338_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b265658386535382657285326532))).map Grid.toRows)
private def box30328_21_gram338_run32 : Option (Grid 12) := box30328_21_gram338_run32Rows.map Grid.ofRows
private theorem box30328_21_gram338_run32_eq : (box30328_21_gram338_run0.bind (run row30328Orientation.signs 11 0x327676b572b56385b265658386535382657285326532)) = box30328_21_gram338_run32 := by decide +kernel

private theorem box30328_21_gram338_run : box30328_21_gram336_right.bind (run row30328Orientation.signs 43 0x327676b572b56385b26565838653538265728532653272a063705310321063b882b6a2b5a0b58653825365b26072b052a051a1b0b2a082a072a0b3703270317063b8a2b572b5a0b5b1a571a5b0a5ba75867387535370) = box30328_21_gram338_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x327676b572b56385b26565838653538265728532653272a063705310321063b882b6a2b5a0b58653825365b26072b052a051a1b0b2a082a072a0b3703270317063b8a2b572b5a0b5b1a571a5b0a5ba75867387535370 box30328_21_gram338_run0_eq (box30328_21_gram338_run32_eq)

def box30328_21_gram338 : Tree 12 := .close 43 0x327676b572b56385b26565838653538265728532653272a063705310321063b882b6a2b5a0b58653825365b26072b052a051a1b0b2a082a072a0b3703270317063b8a2b572b5a0b5b1a571a5b0a5ba75867387535370
private theorem box30328_21_gram338_checked : box30328_21_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram336_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram338_run (by decide +kernel)

def box30328_21_gram336 : Tree 12 := .split 53 0x63b8867387b063b886738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867363b8867363b8867382a08230312063b8a8b786738073a8538753b3a0a370637053703270 5 7 (-176330577913592) box30328_21_gram337 box30328_21_gram338
private theorem box30328_21_gram336_checked : box30328_21_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram334_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram336_run box30328_21_gram336_left_eq box30328_21_gram336_right_eq box30328_21_gram337_checked box30328_21_gram338_checked

def box30328_21_gram334 : Tree 12 := .split 39 0x71b0b2a0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (82107188418114) box30328_21_gram335 box30328_21_gram336
private theorem box30328_21_gram334_checked : box30328_21_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram333_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram334_run box30328_21_gram334_left_eq box30328_21_gram334_right_eq box30328_21_gram335_checked box30328_21_gram336_checked

private def box30328_21_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram333_right.bind (run row30328Orientation.signs 17 0xa8b7b0a5b052a051a1b0b2a0a0b5b0a587536072b052b271a0515370725071502150))).map Grid.toRows)
private def box30328_21_gram339_run0 : Option (Grid 12) := box30328_21_gram339_run0Rows.map Grid.ofRows
private theorem box30328_21_gram339_run0_eq : (box30328_21_gram333_right.bind (run row30328Orientation.signs 17 0xa8b7b0a5b052a051a1b0b2a0a0b5b0a587536072b052b271a0515370725071502150)) = box30328_21_gram339_run0 := by decide +kernel

private theorem box30328_21_gram339_run : box30328_21_gram333_right.bind (run row30328Orientation.signs 17 0xa8b7b0a5b052a051a1b0b2a0a0b5b0a587536072b052b271a0515370725071502150) = box30328_21_gram339_run0 :=
  box30328_21_gram339_run0_eq

private def box30328_21_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram339_run0 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram339_left : Option (Grid 12) := box30328_21_gram339_leftRows.map Grid.ofRows
private theorem box30328_21_gram339_left_eq : splitChild? row30328Orientation.signs box30328_21_gram339_run0 0 0 0 7 (82107188418114) false = box30328_21_gram339_left := by decide +kernel

private def box30328_21_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram339_run0 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram339_right : Option (Grid 12) := box30328_21_gram339_rightRows.map Grid.ofRows
private theorem box30328_21_gram339_right_eq : splitChild? row30328Orientation.signs box30328_21_gram339_run0 0 0 0 7 (82107188418114) true = box30328_21_gram339_right := by decide +kernel

private def box30328_21_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram339_left.bind (run row30328Orientation.signs 32 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072b052a051ba21a1b071b0b2a082a072a06370327063b882b6a0b5b0a586738073a8538753b3a26072b052a051ba21a1b0b2a072a0b370a3706370537032707250))).map Grid.toRows)
private def box30328_21_gram340_run0 : Option (Grid 12) := box30328_21_gram340_run0Rows.map Grid.ofRows
private theorem box30328_21_gram340_run0_eq : (box30328_21_gram339_left.bind (run row30328Orientation.signs 32 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072b052a051ba21a1b071b0b2a082a072a06370327063b882b6a0b5b0a586738073a8538753b3a26072b052a051ba21a1b0b2a072a0b370a3706370537032707250)) = box30328_21_gram340_run0 := by decide +kernel

private def box30328_21_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram340_run0.bind (run row30328Orientation.signs 32 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072))).map Grid.toRows)
private def box30328_21_gram340_run32 : Option (Grid 12) := box30328_21_gram340_run32Rows.map Grid.ofRows
private theorem box30328_21_gram340_run32_eq : (box30328_21_gram340_run0.bind (run row30328Orientation.signs 32 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072)) = box30328_21_gram340_run32 := by decide +kernel

private def box30328_21_gram340_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram340_run32.bind (run row30328Orientation.signs 30 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b310))).map Grid.toRows)
private def box30328_21_gram340_run64 : Option (Grid 12) := box30328_21_gram340_run64Rows.map Grid.ofRows
private theorem box30328_21_gram340_run64_eq : (box30328_21_gram340_run32.bind (run row30328Orientation.signs 30 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b310)) = box30328_21_gram340_run64 := by decide +kernel

private theorem box30328_21_gram340_run : box30328_21_gram339_left.bind (run row30328Orientation.signs 94 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072b052a051ba21a1b071b0b2a082a072a06370327063b882b6a0b5b0a586738073a8538753b3a26072b052a051ba21a1b0b2a072a0b370a3706370537032707250) = box30328_21_gram340_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072b052a051ba21a1b071b0b2a082a072a06370327063b882b6a0b5b0a586738073a8538753b3a26072b052a051ba21a1b0b2a072a0b370a3706370537032707250 box30328_21_gram340_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072 box30328_21_gram340_run32_eq (box30328_21_gram340_run64_eq))

def box30328_21_gram340 : Tree 12 := .close 94 0x6320327676b572b56385b2656583607372638653538265728532653263707630321063b882b6b3a5867387538253607272a0b370637031708730b3105310321063b8a2b5b0a58653b3a26072b0528052a051ba21a1b071b0b2a072a0b370a3706370327031706520312063b882b6a2b5a0b5b1a5b0a58673b3a26072b052a051ba21a1b071b0b2a082a072a06370327063b882b6a0b5b0a586738073a8538753b3a26072b052a051ba21a1b0b2a072a0b370a3706370537032707250
private theorem box30328_21_gram340_checked : box30328_21_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram339_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram340_run (by decide +kernel)

private def box30328_21_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram339_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram341_run0 : Option (Grid 12) := box30328_21_gram341_run0Rows.map Grid.ofRows
private theorem box30328_21_gram341_run0_eq : (box30328_21_gram339_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram341_run0 := by decide +kernel

private theorem box30328_21_gram341_run : box30328_21_gram339_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram341_run0 :=
  box30328_21_gram341_run0_eq

def box30328_21_gram341 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram341_checked : box30328_21_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram341_run (by decide +kernel)

def box30328_21_gram339 : Tree 12 := .split 17 0xa8b7b0a5b052a051a1b0b2a0a0b5b0a587536072b052b271a0515370725071502150 0 7 (82107188418114) box30328_21_gram340 box30328_21_gram341
private theorem box30328_21_gram339_checked : box30328_21_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram333_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram339_run box30328_21_gram339_left_eq box30328_21_gram339_right_eq box30328_21_gram340_checked box30328_21_gram341_checked

def box30328_21_gram333 : Tree 12 := .split 24 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b052b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (173557726379321) box30328_21_gram334 box30328_21_gram339
private theorem box30328_21_gram333_checked : box30328_21_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram331_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram333_run box30328_21_gram333_left_eq box30328_21_gram333_right_eq box30328_21_gram334_checked box30328_21_gram339_checked

def box30328_21_gram331 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram332 box30328_21_gram333
private theorem box30328_21_gram331_checked : box30328_21_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram330_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram331_run box30328_21_gram331_left_eq box30328_21_gram331_right_eq box30328_21_gram332_checked box30328_21_gram333_checked

private def box30328_21_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram330_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram342_run0 : Option (Grid 12) := box30328_21_gram342_run0Rows.map Grid.ofRows
private theorem box30328_21_gram342_run0_eq : (box30328_21_gram330_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram342_run0 := by decide +kernel

private theorem box30328_21_gram342_run : box30328_21_gram330_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram342_run0 :=
  box30328_21_gram342_run0_eq

def box30328_21_gram342 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram342_checked : box30328_21_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram330_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram342_run (by decide +kernel)

def box30328_21_gram330 : Tree 12 := .split 0 0x0 0 7 (93538505663265) box30328_21_gram331 box30328_21_gram342
private theorem box30328_21_gram330_checked : box30328_21_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram330_run box30328_21_gram330_left_eq box30328_21_gram330_right_eq box30328_21_gram331_checked box30328_21_gram342_checked

private def box30328_21_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram329_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram343_run0 : Option (Grid 12) := box30328_21_gram343_run0Rows.map Grid.ofRows
private theorem box30328_21_gram343_run0_eq : (box30328_21_gram329_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram343_run0 := by decide +kernel

private theorem box30328_21_gram343_run : box30328_21_gram329_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram343_run0 :=
  box30328_21_gram343_run0_eq

def box30328_21_gram343 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram343_checked : box30328_21_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram343_run (by decide +kernel)

def box30328_21_gram329 : Tree 12 := .split 0 0x0 0 5 (184989043624472) box30328_21_gram330 box30328_21_gram343
theorem box30328_21_gram329_checked : box30328_21_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram329_run box30328_21_gram329_left_eq box30328_21_gram329_right_eq box30328_21_gram330_checked box30328_21_gram343_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
