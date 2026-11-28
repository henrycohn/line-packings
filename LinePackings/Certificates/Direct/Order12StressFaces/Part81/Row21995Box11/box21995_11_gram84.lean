module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_11_gram84_run : box21995_11_gram72_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram72_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram72_right

private def box21995_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram72_right 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box21995_11_gram84_left : Option (Grid 12) := box21995_11_gram84_leftRows.map Grid.ofRows
private theorem box21995_11_gram84_left_eq : splitChild? row21995Orientation.signs box21995_11_gram72_right 0 0 0 5 (197479361566427) false = box21995_11_gram84_left := by decide +kernel

private def box21995_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram72_right 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box21995_11_gram84_right : Option (Grid 12) := box21995_11_gram84_rightRows.map Grid.ofRows
private theorem box21995_11_gram84_right_eq : splitChild? row21995Orientation.signs box21995_11_gram72_right 0 0 0 5 (197479361566427) true = box21995_11_gram84_right := by decide +kernel

private theorem box21995_11_gram85_run : box21995_11_gram84_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram84_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram84_left

private def box21995_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram84_left 0 0 1 11 (87066100680973) false).map Grid.toRows)
private def box21995_11_gram85_left : Option (Grid 12) := box21995_11_gram85_leftRows.map Grid.ofRows
private theorem box21995_11_gram85_left_eq : splitChild? row21995Orientation.signs box21995_11_gram84_left 0 0 1 11 (87066100680973) false = box21995_11_gram85_left := by decide +kernel

private def box21995_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram84_left 0 0 1 11 (87066100680973) true).map Grid.toRows)
private def box21995_11_gram85_right : Option (Grid 12) := box21995_11_gram85_rightRows.map Grid.ofRows
private theorem box21995_11_gram85_right_eq : splitChild? row21995Orientation.signs box21995_11_gram84_left 0 0 1 11 (87066100680973) true = box21995_11_gram85_right := by decide +kernel

private def box21995_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram85_left.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_11_gram86_run0 : Option (Grid 12) := box21995_11_gram86_run0Rows.map Grid.ofRows
private theorem box21995_11_gram86_run0_eq : (box21995_11_gram85_left.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_11_gram86_run0 := by decide +kernel

private theorem box21995_11_gram86_run : box21995_11_gram85_left.bind (run row21995Orientation.signs 1 0x85b1) = box21995_11_gram86_run0 :=
  box21995_11_gram86_run0_eq

private def box21995_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram86_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram86_left : Option (Grid 12) := box21995_11_gram86_leftRows.map Grid.ofRows
private theorem box21995_11_gram86_left_eq : splitChild? row21995Orientation.signs box21995_11_gram86_run0 0 0 0 5 (192108485338787) false = box21995_11_gram86_left := by decide +kernel

private def box21995_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram86_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram86_right : Option (Grid 12) := box21995_11_gram86_rightRows.map Grid.ofRows
private theorem box21995_11_gram86_right_eq : splitChild? row21995Orientation.signs box21995_11_gram86_run0 0 0 0 5 (192108485338787) true = box21995_11_gram86_right := by decide +kernel

private def box21995_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram86_left.bind (run row21995Orientation.signs 32 0xb261b62161a4a6b1a1b861a4a164a8b1a891a6b0a1b8a164a0b1a891a6b0a1b8a164a0b3a132a6b091b061b0b690a3b8a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram87_run0 : Option (Grid 12) := box21995_11_gram87_run0Rows.map Grid.ofRows
private theorem box21995_11_gram87_run0_eq : (box21995_11_gram86_left.bind (run row21995Orientation.signs 32 0xb261b62161a4a6b1a1b861a4a164a8b1a891a6b0a1b8a164a0b1a891a6b0a1b8a164a0b3a132a6b091b061b0b690a3b8a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310)) = box21995_11_gram87_run0 := by decide +kernel

private def box21995_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram87_run0.bind (run row21995Orientation.signs 9 0xb261b62161a4a6b1a1b861a4a164a8b1a891))).map Grid.toRows)
private def box21995_11_gram87_run32 : Option (Grid 12) := box21995_11_gram87_run32Rows.map Grid.ofRows
private theorem box21995_11_gram87_run32_eq : (box21995_11_gram87_run0.bind (run row21995Orientation.signs 9 0xb261b62161a4a6b1a1b861a4a164a8b1a891)) = box21995_11_gram87_run32 := by decide +kernel

private theorem box21995_11_gram87_run : box21995_11_gram86_left.bind (run row21995Orientation.signs 41 0xb261b62161a4a6b1a1b861a4a164a8b1a891a6b0a1b8a164a0b1a891a6b0a1b8a164a0b3a132a6b091b061b0b690a3b8a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310) = box21995_11_gram87_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb261b62161a4a6b1a1b861a4a164a8b1a891a6b0a1b8a164a0b1a891a6b0a1b8a164a0b3a132a6b091b061b0b690a3b8a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310 box21995_11_gram87_run0_eq (box21995_11_gram87_run32_eq)

def box21995_11_gram87 : Tree 12 := .close 41 0xb261b62161a4a6b1a1b861a4a164a8b1a891a6b0a1b8a164a0b1a891a6b0a1b8a164a0b3a132a6b091b061b0b690a3b8a2b3a0b39083a8b2a3b898b382538053a8b2a3b2a0b2b351b251b051325021505310
private theorem box21995_11_gram87_checked : box21995_11_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram87_run (by decide +kernel)

private def box21995_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram86_right.bind (run row21995Orientation.signs 32 0xb481b490946084baa8b140b1b481b490946084baa1b884b140b1a8918491b4a0b4609460a164a0b38493908343a242b140b1a6b043b091b061b0b4a0b690b4909460a3b898b3a0b39083a132b3103210a3b898b38053a8b2a3b2a0b2a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram88_run0 : Option (Grid 12) := box21995_11_gram88_run0Rows.map Grid.ofRows
private theorem box21995_11_gram88_run0_eq : (box21995_11_gram86_right.bind (run row21995Orientation.signs 32 0xb481b490946084baa8b140b1b481b490946084baa1b884b140b1a8918491b4a0b4609460a164a0b38493908343a242b140b1a6b043b091b061b0b4a0b690b4909460a3b898b3a0b39083a132b3103210a3b898b38053a8b2a3b2a0b2a2b1b351b251b05121505310)) = box21995_11_gram88_run0 := by decide +kernel

private def box21995_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram88_run0.bind (run row21995Orientation.signs 20 0xb481b490946084baa8b140b1b481b490946084baa1b884b140b1a8918491b4a0b4609460a164a0b3))).map Grid.toRows)
private def box21995_11_gram88_run32 : Option (Grid 12) := box21995_11_gram88_run32Rows.map Grid.ofRows
private theorem box21995_11_gram88_run32_eq : (box21995_11_gram88_run0.bind (run row21995Orientation.signs 20 0xb481b490946084baa8b140b1b481b490946084baa1b884b140b1a8918491b4a0b4609460a164a0b3)) = box21995_11_gram88_run32 := by decide +kernel

private theorem box21995_11_gram88_run : box21995_11_gram86_right.bind (run row21995Orientation.signs 52 0xb481b490946084baa8b140b1b481b490946084baa1b884b140b1a8918491b4a0b4609460a164a0b38493908343a242b140b1a6b043b091b061b0b4a0b690b4909460a3b898b3a0b39083a132b3103210a3b898b38053a8b2a3b2a0b2a2b1b351b251b05121505310) = box21995_11_gram88_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb481b490946084baa8b140b1b481b490946084baa1b884b140b1a8918491b4a0b4609460a164a0b38493908343a242b140b1a6b043b091b061b0b4a0b690b4909460a3b898b3a0b39083a132b3103210a3b898b38053a8b2a3b2a0b2a2b1b351b251b05121505310 box21995_11_gram88_run0_eq (box21995_11_gram88_run32_eq)

def box21995_11_gram88 : Tree 12 := .close 52 0xb481b490946084baa8b140b1b481b490946084baa1b884b140b1a8918491b4a0b4609460a164a0b38493908343a242b140b1a6b043b091b061b0b4a0b690b4909460a3b898b3a0b39083a132b3103210a3b898b38053a8b2a3b2a0b2a2b1b351b251b05121505310
private theorem box21995_11_gram88_checked : box21995_11_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram88_run (by decide +kernel)

def box21995_11_gram86 : Tree 12 := .split 1 0x85b1 0 5 (192108485338787) box21995_11_gram87 box21995_11_gram88
private theorem box21995_11_gram86_checked : box21995_11_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram86_run box21995_11_gram86_left_eq box21995_11_gram86_right_eq box21995_11_gram87_checked box21995_11_gram88_checked

private def box21995_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram85_right.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_11_gram89_run0 : Option (Grid 12) := box21995_11_gram89_run0Rows.map Grid.ofRows
private theorem box21995_11_gram89_run0_eq : (box21995_11_gram85_right.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_11_gram89_run0 := by decide +kernel

private theorem box21995_11_gram89_run : box21995_11_gram85_right.bind (run row21995Orientation.signs 1 0x85b1) = box21995_11_gram89_run0 :=
  box21995_11_gram89_run0_eq

private def box21995_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram89_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram89_left : Option (Grid 12) := box21995_11_gram89_leftRows.map Grid.ofRows
private theorem box21995_11_gram89_left_eq : splitChild? row21995Orientation.signs box21995_11_gram89_run0 0 0 0 5 (192108485338787) false = box21995_11_gram89_left := by decide +kernel

private def box21995_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram89_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram89_right : Option (Grid 12) := box21995_11_gram89_rightRows.map Grid.ofRows
private theorem box21995_11_gram89_right_eq : splitChild? row21995Orientation.signs box21995_11_gram89_run0 0 0 0 5 (192108485338787) true = box21995_11_gram89_right := by decide +kernel

private def box21995_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram89_left.bind (run row21995Orientation.signs 24 0xa16461b2a132a6b0b690a2b3a0b39083a3b898b3a8b2b310321082538053a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram90_run0 : Option (Grid 12) := box21995_11_gram90_run0Rows.map Grid.ofRows
private theorem box21995_11_gram90_run0_eq : (box21995_11_gram89_left.bind (run row21995Orientation.signs 24 0xa16461b2a132a6b0b690a2b3a0b39083a3b898b3a8b2b310321082538053a3b2a0b27032b351b251b051325021505310)) = box21995_11_gram90_run0 := by decide +kernel

private theorem box21995_11_gram90_run : box21995_11_gram89_left.bind (run row21995Orientation.signs 24 0xa16461b2a132a6b0b690a2b3a0b39083a3b898b3a8b2b310321082538053a3b2a0b27032b351b251b051325021505310) = box21995_11_gram90_run0 :=
  box21995_11_gram90_run0_eq

private def box21995_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram90_run0 0 0 1 11 (89864742966240) false).map Grid.toRows)
private def box21995_11_gram90_left : Option (Grid 12) := box21995_11_gram90_leftRows.map Grid.ofRows
private theorem box21995_11_gram90_left_eq : splitChild? row21995Orientation.signs box21995_11_gram90_run0 0 0 1 11 (89864742966240) false = box21995_11_gram90_left := by decide +kernel

private def box21995_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram90_run0 0 0 1 11 (89864742966240) true).map Grid.toRows)
private def box21995_11_gram90_right : Option (Grid 12) := box21995_11_gram90_rightRows.map Grid.ofRows
private theorem box21995_11_gram90_right_eq : splitChild? row21995Orientation.signs box21995_11_gram90_run0 0 0 1 11 (89864742966240) true = box21995_11_gram90_right := by decide +kernel

private def box21995_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram90_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271b261b621b690712071baa1b861a4a1649083b732a8b1a6b061b0b690a1b87385a16498b3a0b39083a8327532a0b1a6b0a3b0b310a3b87385a16498b3a2b38253a8b261b285b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram91_run0 : Option (Grid 12) := box21995_11_gram91_run0Rows.map Grid.ofRows
private theorem box21995_11_gram91_run0_eq : (box21995_11_gram90_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271b261b621b690712071baa1b861a4a1649083b732a8b1a6b061b0b690a1b87385a16498b3a0b39083a8327532a0b1a6b0a3b0b310a3b87385a16498b3a2b38253a8b261b285b1a0b1b351b251b051)) = box21995_11_gram91_run0 := by decide +kernel

private def box21995_11_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram91_run0.bind (run row21995Orientation.signs 11 0xa072a2b1a0b1a271b261b621b690712071baa1b861a4))).map Grid.toRows)
private def box21995_11_gram91_run32 : Option (Grid 12) := box21995_11_gram91_run32Rows.map Grid.ofRows
private theorem box21995_11_gram91_run32_eq : (box21995_11_gram91_run0.bind (run row21995Orientation.signs 11 0xa072a2b1a0b1a271b261b621b690712071baa1b861a4)) = box21995_11_gram91_run32 := by decide +kernel

private theorem box21995_11_gram91_run : box21995_11_gram90_left.bind (run row21995Orientation.signs 43 0xa072a2b1a0b1a271b261b621b690712071baa1b861a4a1649083b732a8b1a6b061b0b690a1b87385a16498b3a0b39083a8327532a0b1a6b0a3b0b310a3b87385a16498b3a2b38253a8b261b285b1a0b1b351b251b051) = box21995_11_gram91_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa072a2b1a0b1a271b261b621b690712071baa1b861a4a1649083b732a8b1a6b061b0b690a1b87385a16498b3a0b39083a8327532a0b1a6b0a3b0b310a3b87385a16498b3a2b38253a8b261b285b1a0b1b351b251b051 box21995_11_gram91_run0_eq (box21995_11_gram91_run32_eq)

def box21995_11_gram91 : Tree 12 := .close 43 0xa072a2b1a0b1a271b261b621b690712071baa1b861a4a1649083b732a8b1a6b061b0b690a1b87385a16498b3a0b39083a8327532a0b1a6b0a3b0b310a3b87385a16498b3a2b38253a8b261b285b1a0b1b351b251b051
private theorem box21995_11_gram91_checked : box21995_11_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram91_run (by decide +kernel)

private def box21995_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram90_right.bind (run row21995Orientation.signs 32 0x219661a492a39283825361b2a132a2b1a9b0a6b0a3b091b0b690a3b8a1b8a287a0b39083a8b1a0b1a891a3b8a16498b382b361b2a832a6b0a3b091b0b310a2b3a0b3a0b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram92_run0 : Option (Grid 12) := box21995_11_gram92_run0Rows.map Grid.ofRows
private theorem box21995_11_gram92_run0_eq : (box21995_11_gram90_right.bind (run row21995Orientation.signs 32 0x219661a492a39283825361b2a132a2b1a9b0a6b0a3b091b0b690a3b8a1b8a287a0b39083a8b1a0b1a891a3b8a16498b382b361b2a832a6b0a3b091b0b310a2b3a0b3a0b1b351b251b051)) = box21995_11_gram92_run0 := by decide +kernel

private def box21995_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram92_run0.bind (run row21995Orientation.signs 5 0x219661a492a392838253))).map Grid.toRows)
private def box21995_11_gram92_run32 : Option (Grid 12) := box21995_11_gram92_run32Rows.map Grid.ofRows
private theorem box21995_11_gram92_run32_eq : (box21995_11_gram92_run0.bind (run row21995Orientation.signs 5 0x219661a492a392838253)) = box21995_11_gram92_run32 := by decide +kernel

private theorem box21995_11_gram92_run : box21995_11_gram90_right.bind (run row21995Orientation.signs 37 0x219661a492a39283825361b2a132a2b1a9b0a6b0a3b091b0b690a3b8a1b8a287a0b39083a8b1a0b1a891a3b8a16498b382b361b2a832a6b0a3b091b0b310a2b3a0b3a0b1b351b251b051) = box21995_11_gram92_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x219661a492a39283825361b2a132a2b1a9b0a6b0a3b091b0b690a3b8a1b8a287a0b39083a8b1a0b1a891a3b8a16498b382b361b2a832a6b0a3b091b0b310a2b3a0b3a0b1b351b251b051 box21995_11_gram92_run0_eq (box21995_11_gram92_run32_eq)

def box21995_11_gram92 : Tree 12 := .close 37 0x219661a492a39283825361b2a132a2b1a9b0a6b0a3b091b0b690a3b8a1b8a287a0b39083a8b1a0b1a891a3b8a16498b382b361b2a832a6b0a3b091b0b310a2b3a0b3a0b1b351b251b051
private theorem box21995_11_gram92_checked : box21995_11_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram92_run (by decide +kernel)

def box21995_11_gram90 : Tree 12 := .split 24 0xa16461b2a132a6b0b690a2b3a0b39083a3b898b3a8b2b310321082538053a3b2a0b27032b351b251b051325021505310 1 11 (89864742966240) box21995_11_gram91 box21995_11_gram92
private theorem box21995_11_gram90_checked : box21995_11_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram90_run box21995_11_gram90_left_eq box21995_11_gram90_right_eq box21995_11_gram91_checked box21995_11_gram92_checked

private def box21995_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram89_right.bind (run row21995Orientation.signs 32 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b39083a1324091a6b091b061b0b6909460a3b898b3a2b3a0b390838253a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram93_run0 : Option (Grid 12) := box21995_11_gram93_run0Rows.map Grid.ofRows
private theorem box21995_11_gram93_run0_eq : (box21995_11_gram89_right.bind (run row21995Orientation.signs 32 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b39083a1324091a6b091b061b0b6909460a3b898b3a2b3a0b390838253a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_11_gram93_run0 := by decide +kernel

private def box21995_11_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram93_run0.bind (run row21995Orientation.signs 32 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b3))).map Grid.toRows)
private def box21995_11_gram93_run32 : Option (Grid 12) := box21995_11_gram93_run32Rows.map Grid.ofRows
private theorem box21995_11_gram93_run32_eq : (box21995_11_gram93_run0.bind (run row21995Orientation.signs 32 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b3)) = box21995_11_gram93_run32 := by decide +kernel

private def box21995_11_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram93_run32.bind (run row21995Orientation.signs 32 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8))).map Grid.toRows)
private def box21995_11_gram93_run64 : Option (Grid 12) := box21995_11_gram93_run64Rows.map Grid.ofRows
private theorem box21995_11_gram93_run64_eq : (box21995_11_gram93_run32.bind (run row21995Orientation.signs 32 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8)) = box21995_11_gram93_run64 := by decide +kernel

private def box21995_11_gram93_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram93_run64.bind (run row21995Orientation.signs 8 0x906490a360a2a072a0b140b1b481a271))).map Grid.toRows)
private def box21995_11_gram93_run96 : Option (Grid 12) := box21995_11_gram93_run96Rows.map Grid.ofRows
private theorem box21995_11_gram93_run96_eq : (box21995_11_gram93_run64.bind (run row21995Orientation.signs 8 0x906490a360a2a072a0b140b1b481a271)) = box21995_11_gram93_run96 := by decide +kernel

private theorem box21995_11_gram93_run : box21995_11_gram89_right.bind (run row21995Orientation.signs 104 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b39083a1324091a6b091b061b0b6909460a3b898b3a2b3a0b390838253a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_11_gram93_run96 :=
  run_from_eq row21995Orientation.signs 32 72 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b39083a1324091a6b091b061b0b6909460a3b898b3a2b3a0b390838253a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310 box21995_11_gram93_run0_eq (run_from_eq row21995Orientation.signs 32 40 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b3 box21995_11_gram93_run32_eq (run_from_eq row21995Orientation.signs 32 8 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8 box21995_11_gram93_run64_eq (box21995_11_gram93_run96_eq)))

def box21995_11_gram93 : Tree 12 := .close 104 0x906490a360a2a072a0b140b1b481a271a341a23194b0b4909460a64084ba71ba43b8a1b8a1b481b440b1b781b4814351b46084ba81baa164a0b3a8b184b154b140b1b4a18491a690b46084baa3b8a1b8b7a8a164a0b3a8b1a0b140b1b4a1a891a690b4609460a3b8a1b8a164a832a132a0b140b1a3b0b4a0a690b460a164a0b140b1a6b061b0b690b460a164a2b3a0b39083a1324091a6b091b061b0b6909460a3b898b3a2b3a0b390838253a8b27120b3103210a3b898b382538053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_11_gram93_checked : box21995_11_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram93_run (by decide +kernel)

def box21995_11_gram89 : Tree 12 := .split 1 0x85b1 0 5 (192108485338787) box21995_11_gram90 box21995_11_gram93
private theorem box21995_11_gram89_checked : box21995_11_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram89_run box21995_11_gram89_left_eq box21995_11_gram89_right_eq box21995_11_gram90_checked box21995_11_gram93_checked

def box21995_11_gram85 : Tree 12 := .split 0 0x0 1 11 (87066100680973) box21995_11_gram86 box21995_11_gram89
private theorem box21995_11_gram85_checked : box21995_11_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram84_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram85_run box21995_11_gram85_left_eq box21995_11_gram85_right_eq box21995_11_gram86_checked box21995_11_gram89_checked

private def box21995_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram84_right.bind (run row21995Orientation.signs 4 0x2153325021505310))).map Grid.toRows)
private def box21995_11_gram94_run0 : Option (Grid 12) := box21995_11_gram94_run0Rows.map Grid.ofRows
private theorem box21995_11_gram94_run0_eq : (box21995_11_gram84_right.bind (run row21995Orientation.signs 4 0x2153325021505310)) = box21995_11_gram94_run0 := by decide +kernel

private theorem box21995_11_gram94_run : box21995_11_gram84_right.bind (run row21995Orientation.signs 4 0x2153325021505310) = box21995_11_gram94_run0 :=
  box21995_11_gram94_run0_eq

private def box21995_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram94_run0 0 0 1 11 (87066100680973) false).map Grid.toRows)
private def box21995_11_gram94_left : Option (Grid 12) := box21995_11_gram94_leftRows.map Grid.ofRows
private theorem box21995_11_gram94_left_eq : splitChild? row21995Orientation.signs box21995_11_gram94_run0 0 0 1 11 (87066100680973) false = box21995_11_gram94_left := by decide +kernel

private def box21995_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram94_run0 0 0 1 11 (87066100680973) true).map Grid.toRows)
private def box21995_11_gram94_right : Option (Grid 12) := box21995_11_gram94_rightRows.map Grid.ofRows
private theorem box21995_11_gram94_right_eq : splitChild? row21995Orientation.signs box21995_11_gram94_run0 0 0 1 11 (87066100680973) true = box21995_11_gram94_right := by decide +kernel

private def box21995_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram94_left.bind (run row21995Orientation.signs 17 0x8493435154b140b1439191b0b4609460b690a3b8908398b38053a8b2b351b251b051))).map Grid.toRows)
private def box21995_11_gram95_run0 : Option (Grid 12) := box21995_11_gram95_run0Rows.map Grid.ofRows
private theorem box21995_11_gram95_run0_eq : (box21995_11_gram94_left.bind (run row21995Orientation.signs 17 0x8493435154b140b1439191b0b4609460b690a3b8908398b38053a8b2b351b251b051)) = box21995_11_gram95_run0 := by decide +kernel

private theorem box21995_11_gram95_run : box21995_11_gram94_left.bind (run row21995Orientation.signs 17 0x8493435154b140b1439191b0b4609460b690a3b8908398b38053a8b2b351b251b051) = box21995_11_gram95_run0 :=
  box21995_11_gram95_run0_eq

private def box21995_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram95_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram95_left : Option (Grid 12) := box21995_11_gram95_leftRows.map Grid.ofRows
private theorem box21995_11_gram95_left_eq : splitChild? row21995Orientation.signs box21995_11_gram95_run0 0 0 0 5 (202850237794067) false = box21995_11_gram95_left := by decide +kernel

private def box21995_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram95_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram95_right : Option (Grid 12) := box21995_11_gram95_rightRows.map Grid.ofRows
private theorem box21995_11_gram95_right_eq : splitChild? row21995Orientation.signs box21995_11_gram95_run0 0 0 0 5 (202850237794067) true = box21995_11_gram95_right := by decide +kernel

private def box21995_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram95_left.bind (run row21995Orientation.signs 32 0xa1b5a1b4b1a4a58484b154b1b481b490946084baa1b8a85490838153a5b185b184b154b140b1849194b0b4a0b490946084baa1b8a16498b3a0b390838153a13285b140b1a6b061b0b4a0b690b4909460b310a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_11_gram96_run0 : Option (Grid 12) := box21995_11_gram96_run0Rows.map Grid.ofRows
private theorem box21995_11_gram96_run0_eq : (box21995_11_gram95_left.bind (run row21995Orientation.signs 32 0xa1b5a1b4b1a4a58484b154b1b481b490946084baa1b8a85490838153a5b185b184b154b140b1849194b0b4a0b490946084baa1b8a16498b3a0b390838153a13285b140b1a6b061b0b4a0b690b4909460b310a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b490b46021505310)) = box21995_11_gram96_run0 := by decide +kernel

private def box21995_11_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram96_run0.bind (run row21995Orientation.signs 27 0xa1b5a1b4b1a4a58484b154b1b481b490946084baa1b8a85490838153a5b185b184b154b140b1849194b0b4a0b490946084baa1b8a164))).map Grid.toRows)
private def box21995_11_gram96_run32 : Option (Grid 12) := box21995_11_gram96_run32Rows.map Grid.ofRows
private theorem box21995_11_gram96_run32_eq : (box21995_11_gram96_run0.bind (run row21995Orientation.signs 27 0xa1b5a1b4b1a4a58484b154b1b481b490946084baa1b8a85490838153a5b185b184b154b140b1849194b0b4a0b490946084baa1b8a164)) = box21995_11_gram96_run32 := by decide +kernel

private theorem box21995_11_gram96_run : box21995_11_gram95_left.bind (run row21995Orientation.signs 59 0xa1b5a1b4b1a4a58484b154b1b481b490946084baa1b8a85490838153a5b185b184b154b140b1849194b0b4a0b490946084baa1b8a16498b3a0b390838153a13285b140b1a6b061b0b4a0b690b4909460b310a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b490b46021505310) = box21995_11_gram96_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xa1b5a1b4b1a4a58484b154b1b481b490946084baa1b8a85490838153a5b185b184b154b140b1849194b0b4a0b490946084baa1b8a16498b3a0b390838153a13285b140b1a6b061b0b4a0b690b4909460b310a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b490b46021505310 box21995_11_gram96_run0_eq (box21995_11_gram96_run32_eq)

def box21995_11_gram96 : Tree 12 := .close 59 0xa1b5a1b4b1a4a58484b154b1b481b490946084baa1b8a85490838153a5b185b184b154b140b1849194b0b4a0b490946084baa1b8a16498b3a0b390838153a13285b140b1a6b061b0b4a0b690b4909460b310a3b898b3a2b3a0b3908381538053a8b2a3b2a0b240b1b351b251b051b490b46021505310
private theorem box21995_11_gram96_checked : box21995_11_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram96_run (by decide +kernel)

private def box21995_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram95_right.bind (run row21995Orientation.signs 32 0xa19494b091b0b4a09460a1b8a164a0b390838153805385b140b1a6b061b0b4a0b690a3b8a1b598b3a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram97_run0 : Option (Grid 12) := box21995_11_gram97_run0Rows.map Grid.ofRows
private theorem box21995_11_gram97_run0_eq : (box21995_11_gram95_right.bind (run row21995Orientation.signs 32 0xa19494b091b0b4a09460a1b8a164a0b390838153805385b140b1a6b061b0b4a0b690a3b8a1b598b3a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310)) = box21995_11_gram97_run0 := by decide +kernel

private def box21995_11_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram97_run0.bind (run row21995Orientation.signs 1 0xa194))).map Grid.toRows)
private def box21995_11_gram97_run32 : Option (Grid 12) := box21995_11_gram97_run32Rows.map Grid.ofRows
private theorem box21995_11_gram97_run32_eq : (box21995_11_gram97_run0.bind (run row21995Orientation.signs 1 0xa194)) = box21995_11_gram97_run32 := by decide +kernel

private theorem box21995_11_gram97_run : box21995_11_gram95_right.bind (run row21995Orientation.signs 33 0xa19494b091b0b4a09460a1b8a164a0b390838153805385b140b1a6b061b0b4a0b690a3b8a1b598b3a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310) = box21995_11_gram97_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa19494b091b0b4a09460a1b8a164a0b390838153805385b140b1a6b061b0b4a0b690a3b8a1b598b3a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310 box21995_11_gram97_run0_eq (box21995_11_gram97_run32_eq)

def box21995_11_gram97 : Tree 12 := .close 33 0xa19494b091b0b4a09460a1b8a164a0b390838153805385b140b1a6b061b0b4a0b690a3b8a1b598b3a5b3a0b3908381538053a8b2a0b240b1b351b251b05121505310
private theorem box21995_11_gram97_checked : box21995_11_gram97.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram97_run (by decide +kernel)

def box21995_11_gram95 : Tree 12 := .split 17 0x8493435154b140b1439191b0b4609460b690a3b8908398b38053a8b2b351b251b051 0 5 (202850237794067) box21995_11_gram96 box21995_11_gram97
private theorem box21995_11_gram95_checked : box21995_11_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram95_run box21995_11_gram95_left_eq box21995_11_gram95_right_eq box21995_11_gram96_checked box21995_11_gram97_checked

private def box21995_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram94_right.bind (run row21995Orientation.signs 10 0xb460b6909083a3b898b38053a8b2b351b251b051))).map Grid.toRows)
private def box21995_11_gram98_run0 : Option (Grid 12) := box21995_11_gram98_run0Rows.map Grid.ofRows
private theorem box21995_11_gram98_run0_eq : (box21995_11_gram94_right.bind (run row21995Orientation.signs 10 0xb460b6909083a3b898b38053a8b2b351b251b051)) = box21995_11_gram98_run0 := by decide +kernel

private theorem box21995_11_gram98_run : box21995_11_gram94_right.bind (run row21995Orientation.signs 10 0xb460b6909083a3b898b38053a8b2b351b251b051) = box21995_11_gram98_run0 :=
  box21995_11_gram98_run0_eq

private def box21995_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram98_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram98_left : Option (Grid 12) := box21995_11_gram98_leftRows.map Grid.ofRows
private theorem box21995_11_gram98_left_eq : splitChild? row21995Orientation.signs box21995_11_gram98_run0 0 0 0 5 (202850237794067) false = box21995_11_gram98_left := by decide +kernel

private def box21995_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram98_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram98_right : Option (Grid 12) := box21995_11_gram98_rightRows.map Grid.ofRows
private theorem box21995_11_gram98_right_eq : splitChild? row21995Orientation.signs box21995_11_gram98_run0 0 0 0 5 (202850237794067) true = box21995_11_gram98_right := by decide +kernel

private def box21995_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram98_left.bind (run row21995Orientation.signs 32 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908382538153703285b154b140b1439191b0b490b4609460b7207120b3103210a3b898b3908381538053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram99_run0 : Option (Grid 12) := box21995_11_gram99_run0Rows.map Grid.ofRows
private theorem box21995_11_gram99_run0_eq : (box21995_11_gram98_left.bind (run row21995Orientation.signs 32 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908382538153703285b154b140b1439191b0b490b4609460b7207120b3103210a3b898b3908381538053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_11_gram99_run0 := by decide +kernel

private def box21995_11_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram99_run0.bind (run row21995Orientation.signs 32 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3))).map Grid.toRows)
private def box21995_11_gram99_run32 : Option (Grid 12) := box21995_11_gram99_run32Rows.map Grid.ofRows
private theorem box21995_11_gram99_run32_eq : (box21995_11_gram99_run0.bind (run row21995Orientation.signs 32 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3)) = box21995_11_gram99_run32 := by decide +kernel

private def box21995_11_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram99_run32.bind (run row21995Orientation.signs 32 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b1))).map Grid.toRows)
private def box21995_11_gram99_run64 : Option (Grid 12) := box21995_11_gram99_run64Rows.map Grid.ofRows
private theorem box21995_11_gram99_run64_eq : (box21995_11_gram99_run32.bind (run row21995Orientation.signs 32 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b1)) = box21995_11_gram99_run64 := by decide +kernel

private def box21995_11_gram99_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram99_run64.bind (run row21995Orientation.signs 14 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621))).map Grid.toRows)
private def box21995_11_gram99_run96 : Option (Grid 12) := box21995_11_gram99_run96Rows.map Grid.ofRows
private theorem box21995_11_gram99_run96_eq : (box21995_11_gram99_run64.bind (run row21995Orientation.signs 14 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621)) = box21995_11_gram99_run96 := by decide +kernel

private theorem box21995_11_gram99_run : box21995_11_gram98_left.bind (run row21995Orientation.signs 110 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908382538153703285b154b140b1439191b0b490b4609460b7207120b3103210a3b898b3908381538053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_11_gram99_run96 :=
  run_from_eq row21995Orientation.signs 32 78 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908382538153703285b154b140b1439191b0b490b4609460b7207120b3103210a3b898b3908381538053a8b2a3b2a0b27032b351b251b051325021505310 box21995_11_gram99_run0_eq (run_from_eq row21995Orientation.signs 32 46 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3 box21995_11_gram99_run32_eq (run_from_eq row21995Orientation.signs 32 14 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b1 box21995_11_gram99_run64_eq (box21995_11_gram99_run96_eq)))

def box21995_11_gram99 : Tree 12 := .close 110 0x54a3a583a382a872a8b1a5b185b1a2b182b1a271b2614351a341b621712081ba43b8a1b8219691a471a461a4a194a16492a38153a8b185b184b174b154b1b4814351a3b0b4a094a0a690b490946084baa1b8a1b4a094a8548153a5b185b184b154b1a0b140b18491b4a0b690b460946084baa164a5b3a0b38493928390838153a13285b140b14351a6b091b061b0b4a0b690b4909460a3b898b3a2b3a0b3908382538153703285b154b140b1439191b0b490b4609460b7207120b3103210a3b898b3908381538053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_11_gram99_checked : box21995_11_gram99.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram99_run (by decide +kernel)

private def box21995_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram98_right.bind (run row21995Orientation.signs 32 0xa941a93194a0a3909460a3b8a1b891a4a194a094a1648153a84285b184b142b1a0b140b18491a6b094b091b061b0b4a0b690b490946084baa1b8a0b38493908382538153a13285b140b143b0b4a0b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram100_run0 : Option (Grid 12) := box21995_11_gram100_run0Rows.map Grid.ofRows
private theorem box21995_11_gram100_run0_eq : (box21995_11_gram98_right.bind (run row21995Orientation.signs 32 0xa941a93194a0a3909460a3b8a1b891a4a194a094a1648153a84285b184b142b1a0b140b18491a6b094b091b061b0b4a0b690b490946084baa1b8a0b38493908382538153a13285b140b143b0b4a0b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310)) = box21995_11_gram100_run0 := by decide +kernel

private def box21995_11_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram100_run0.bind (run row21995Orientation.signs 27 0xa941a93194a0a3909460a3b8a1b891a4a194a094a1648153a84285b184b142b1a0b140b18491a6b094b091b061b0b4a0b690b4909460))).map Grid.toRows)
private def box21995_11_gram100_run32 : Option (Grid 12) := box21995_11_gram100_run32Rows.map Grid.ofRows
private theorem box21995_11_gram100_run32_eq : (box21995_11_gram100_run0.bind (run row21995Orientation.signs 27 0xa941a93194a0a3909460a3b8a1b891a4a194a094a1648153a84285b184b142b1a0b140b18491a6b094b091b061b0b4a0b690b4909460)) = box21995_11_gram100_run32 := by decide +kernel

private theorem box21995_11_gram100_run : box21995_11_gram98_right.bind (run row21995Orientation.signs 59 0xa941a93194a0a3909460a3b8a1b891a4a194a094a1648153a84285b184b142b1a0b140b18491a6b094b091b061b0b4a0b690b490946084baa1b8a0b38493908382538153a13285b140b143b0b4a0b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310) = box21995_11_gram100_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xa941a93194a0a3909460a3b8a1b891a4a194a094a1648153a84285b184b142b1a0b140b18491a6b094b091b061b0b4a0b690b490946084baa1b8a0b38493908382538153a13285b140b143b0b4a0b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310 box21995_11_gram100_run0_eq (box21995_11_gram100_run32_eq)

def box21995_11_gram100 : Tree 12 := .close 59 0xa941a93194a0a3909460a3b8a1b891a4a194a094a1648153a84285b184b142b1a0b140b18491a6b094b091b061b0b4a0b690b490946084baa1b8a0b38493908382538153a13285b140b143b0b4a0b49094603210a3b898b3a2b3a0b380b3908381538053a8b2a3b2a0b240b1b351b251b05121505310
private theorem box21995_11_gram100_checked : box21995_11_gram100.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram100_run (by decide +kernel)

def box21995_11_gram98 : Tree 12 := .split 10 0xb460b6909083a3b898b38053a8b2b351b251b051 0 5 (202850237794067) box21995_11_gram99 box21995_11_gram100
private theorem box21995_11_gram98_checked : box21995_11_gram98.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram94_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram98_run box21995_11_gram98_left_eq box21995_11_gram98_right_eq box21995_11_gram99_checked box21995_11_gram100_checked

def box21995_11_gram94 : Tree 12 := .split 4 0x2153325021505310 1 11 (87066100680973) box21995_11_gram95 box21995_11_gram98
private theorem box21995_11_gram94_checked : box21995_11_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram84_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram94_run box21995_11_gram94_left_eq box21995_11_gram94_right_eq box21995_11_gram95_checked box21995_11_gram98_checked

def box21995_11_gram84 : Tree 12 := .split 0 0x0 0 5 (197479361566427) box21995_11_gram85 box21995_11_gram94
theorem box21995_11_gram84_checked : box21995_11_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram84_run box21995_11_gram84_left_eq box21995_11_gram84_right_eq box21995_11_gram85_checked box21995_11_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
