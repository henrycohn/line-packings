module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_7_gram92_run : box21995_7_gram91_left.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram91_left :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram91_left

private def box21995_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram91_left 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram92_left : Option (Grid 12) := box21995_7_gram92_leftRows.map Grid.ofRows
private theorem box21995_7_gram92_left_eq : splitChild? row21995Orientation.signs box21995_7_gram91_left 0 0 0 5 (195988626297236) false = box21995_7_gram92_left := by decide +kernel

private def box21995_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram91_left 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram92_right : Option (Grid 12) := box21995_7_gram92_rightRows.map Grid.ofRows
private theorem box21995_7_gram92_right_eq : splitChild? row21995Orientation.signs box21995_7_gram91_left 0 0 0 5 (195988626297236) true = box21995_7_gram92_right := by decide +kernel

private def box21995_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram92_left.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_7_gram93_run0 : Option (Grid 12) := box21995_7_gram93_run0Rows.map Grid.ofRows
private theorem box21995_7_gram93_run0_eq : (box21995_7_gram92_left.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_7_gram93_run0 := by decide +kernel

private theorem box21995_7_gram93_run : box21995_7_gram92_left.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_7_gram93_run0 :=
  box21995_7_gram93_run0_eq

private def box21995_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram93_run0 0 0 1 11 (96545288847015) false).map Grid.toRows)
private def box21995_7_gram93_left : Option (Grid 12) := box21995_7_gram93_leftRows.map Grid.ofRows
private theorem box21995_7_gram93_left_eq : splitChild? row21995Orientation.signs box21995_7_gram93_run0 0 0 1 11 (96545288847015) false = box21995_7_gram93_left := by decide +kernel

private def box21995_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram93_run0 0 0 1 11 (96545288847015) true).map Grid.toRows)
private def box21995_7_gram93_right : Option (Grid 12) := box21995_7_gram93_rightRows.map Grid.ofRows
private theorem box21995_7_gram93_right_eq : splitChild? row21995Orientation.signs box21995_7_gram93_run0 0 0 1 11 (96545288847015) true = box21995_7_gram93_right := by decide +kernel

private def box21995_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram93_left.bind (run row21995Orientation.signs 7 0x73857532738575327385825385b1))).map Grid.toRows)
private def box21995_7_gram94_run0 : Option (Grid 12) := box21995_7_gram94_run0Rows.map Grid.ofRows
private theorem box21995_7_gram94_run0_eq : (box21995_7_gram93_left.bind (run row21995Orientation.signs 7 0x73857532738575327385825385b1)) = box21995_7_gram94_run0 := by decide +kernel

private theorem box21995_7_gram94_run : box21995_7_gram93_left.bind (run row21995Orientation.signs 7 0x73857532738575327385825385b1) = box21995_7_gram94_run0 :=
  box21995_7_gram94_run0_eq

private def box21995_7_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram94_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram94_left : Option (Grid 12) := box21995_7_gram94_leftRows.map Grid.ofRows
private theorem box21995_7_gram94_left_eq : splitChild? row21995Orientation.signs box21995_7_gram94_run0 0 0 0 5 (190611254248866) false = box21995_7_gram94_left := by decide +kernel

private def box21995_7_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram94_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram94_right : Option (Grid 12) := box21995_7_gram94_rightRows.map Grid.ofRows
private theorem box21995_7_gram94_right_eq : splitChild? row21995Orientation.signs box21995_7_gram94_run0 0 0 0 5 (190611254248866) true = box21995_7_gram94_right := by decide +kernel

private def box21995_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram94_left.bind (run row21995Orientation.signs 32 0xb753b3827352753275b1b781b281827171ba7385a194a16461b2b73275327132b781a6b091b0b6909460a087738590837053a8b2b732753271323210738598b382538053a0b27532b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram95_run0 : Option (Grid 12) := box21995_7_gram95_run0Rows.map Grid.ofRows
private theorem box21995_7_gram95_run0_eq : (box21995_7_gram94_left.bind (run row21995Orientation.signs 32 0xb753b3827352753275b1b781b281827171ba7385a194a16461b2b73275327132b781a6b091b0b6909460a087738590837053a8b2b732753271323210738598b382538053a0b27532b351b251b05121505310)) = box21995_7_gram95_run0 := by decide +kernel

private def box21995_7_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram95_run0.bind (run row21995Orientation.signs 9 0xb753b3827352753275b1b781b281827171ba))).map Grid.toRows)
private def box21995_7_gram95_run32 : Option (Grid 12) := box21995_7_gram95_run32Rows.map Grid.ofRows
private theorem box21995_7_gram95_run32_eq : (box21995_7_gram95_run0.bind (run row21995Orientation.signs 9 0xb753b3827352753275b1b781b281827171ba)) = box21995_7_gram95_run32 := by decide +kernel

private theorem box21995_7_gram95_run : box21995_7_gram94_left.bind (run row21995Orientation.signs 41 0xb753b3827352753275b1b781b281827171ba7385a194a16461b2b73275327132b781a6b091b0b6909460a087738590837053a8b2b732753271323210738598b382538053a0b27532b351b251b05121505310) = box21995_7_gram95_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb753b3827352753275b1b781b281827171ba7385a194a16461b2b73275327132b781a6b091b0b6909460a087738590837053a8b2b732753271323210738598b382538053a0b27532b351b251b05121505310 box21995_7_gram95_run0_eq (box21995_7_gram95_run32_eq)

def box21995_7_gram95 : Tree 12 := .close 41 0xb753b3827352753275b1b781b281827171ba7385a194a16461b2b73275327132b781a6b091b0b6909460a087738590837053a8b2b732753271323210738598b382538053a0b27532b351b251b05121505310
private theorem box21995_7_gram95_checked : box21995_7_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram94_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram95_run (by decide +kernel)

private def box21995_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram94_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b14091a271b460946071baa194a164b732a13271324091b781a6b091b061b0b6909460a3b87385a2b3a0b390837053a8b2753271323210a3b8738598b382538053a8b2a3b2a0b2b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram96_run0 : Option (Grid 12) := box21995_7_gram96_run0Rows.map Grid.ofRows
private theorem box21995_7_gram96_run0_eq : (box21995_7_gram94_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b14091a271b460946071baa194a164b732a13271324091b781a6b091b061b0b6909460a3b87385a2b3a0b390837053a8b2753271323210a3b8738598b382538053a8b2a3b2a0b2b7327532b351b251b051325021505310)) = box21995_7_gram96_run0 := by decide +kernel

private def box21995_7_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram96_run0.bind (run row21995Orientation.signs 14 0xb0a4a072a2b14091a271b460946071baa194a164b732a13271324091))).map Grid.toRows)
private def box21995_7_gram96_run32 : Option (Grid 12) := box21995_7_gram96_run32Rows.map Grid.ofRows
private theorem box21995_7_gram96_run32_eq : (box21995_7_gram96_run0.bind (run row21995Orientation.signs 14 0xb0a4a072a2b14091a271b460946071baa194a164b732a13271324091)) = box21995_7_gram96_run32 := by decide +kernel

private theorem box21995_7_gram96_run : box21995_7_gram94_right.bind (run row21995Orientation.signs 46 0xb0a4a072a2b14091a271b460946071baa194a164b732a13271324091b781a6b091b061b0b6909460a3b87385a2b3a0b390837053a8b2753271323210a3b8738598b382538053a8b2a3b2a0b2b7327532b351b251b051325021505310) = box21995_7_gram96_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb0a4a072a2b14091a271b460946071baa194a164b732a13271324091b781a6b091b061b0b6909460a3b87385a2b3a0b390837053a8b2753271323210a3b8738598b382538053a8b2a3b2a0b2b7327532b351b251b051325021505310 box21995_7_gram96_run0_eq (box21995_7_gram96_run32_eq)

def box21995_7_gram96 : Tree 12 := .close 46 0xb0a4a072a2b14091a271b460946071baa194a164b732a13271324091b781a6b091b061b0b6909460a3b87385a2b3a0b390837053a8b2753271323210a3b8738598b382538053a8b2a3b2a0b2b7327532b351b251b051325021505310
private theorem box21995_7_gram96_checked : box21995_7_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram94_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram96_run (by decide +kernel)

def box21995_7_gram94 : Tree 12 := .split 7 0x73857532738575327385825385b1 0 5 (190611254248866) box21995_7_gram95 box21995_7_gram96
private theorem box21995_7_gram94_checked : box21995_7_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram93_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram94_run box21995_7_gram94_left_eq box21995_7_gram94_right_eq box21995_7_gram95_checked box21995_7_gram96_checked

private def box21995_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram93_right.bind (run row21995Orientation.signs 3 0x7385825385b1))).map Grid.toRows)
private def box21995_7_gram97_run0 : Option (Grid 12) := box21995_7_gram97_run0Rows.map Grid.ofRows
private theorem box21995_7_gram97_run0_eq : (box21995_7_gram93_right.bind (run row21995Orientation.signs 3 0x7385825385b1)) = box21995_7_gram97_run0 := by decide +kernel

private theorem box21995_7_gram97_run : box21995_7_gram93_right.bind (run row21995Orientation.signs 3 0x7385825385b1) = box21995_7_gram97_run0 :=
  box21995_7_gram97_run0_eq

private def box21995_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram97_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram97_left : Option (Grid 12) := box21995_7_gram97_leftRows.map Grid.ofRows
private theorem box21995_7_gram97_left_eq : splitChild? row21995Orientation.signs box21995_7_gram97_run0 0 0 0 5 (190611254248866) false = box21995_7_gram97_left := by decide +kernel

private def box21995_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram97_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram97_right : Option (Grid 12) := box21995_7_gram97_rightRows.map Grid.ofRows
private theorem box21995_7_gram97_right_eq : splitChild? row21995Orientation.signs box21995_7_gram97_run0 0 0 0 5 (190611254248866) true = box21995_7_gram97_right := by decide +kernel

private def box21995_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram97_left.bind (run row21995Orientation.signs 32 0x974194b0946074ba71ba97b8b4a7a164713274b1b781b741b721a6b0b46074ba71baa0877385a164705361b2b73275327132a091b781a6b091b0b690b460a0877385a16490837053a8b261b2b73275327132a6b0b6903210a087738598b380b3825380537053a8b2a0b2753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram98_run0 : Option (Grid 12) := box21995_7_gram98_run0Rows.map Grid.ofRows
private theorem box21995_7_gram98_run0_eq : (box21995_7_gram97_left.bind (run row21995Orientation.signs 32 0x974194b0946074ba71ba97b8b4a7a164713274b1b781b741b721a6b0b46074ba71baa0877385a164705361b2b73275327132a091b781a6b091b0b690b460a0877385a16490837053a8b261b2b73275327132a6b0b6903210a087738598b380b3825380537053a8b2a0b2753282b1b351b251b051325021505310)) = box21995_7_gram98_run0 := by decide +kernel

private def box21995_7_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram98_run0.bind (run row21995Orientation.signs 29 0x974194b0946074ba71ba97b8b4a7a164713274b1b781b741b721a6b0b46074ba71baa0877385a164705361b2b73275327132a091b781a6b091b0))).map Grid.toRows)
private def box21995_7_gram98_run32 : Option (Grid 12) := box21995_7_gram98_run32Rows.map Grid.ofRows
private theorem box21995_7_gram98_run32_eq : (box21995_7_gram98_run0.bind (run row21995Orientation.signs 29 0x974194b0946074ba71ba97b8b4a7a164713274b1b781b741b721a6b0b46074ba71baa0877385a164705361b2b73275327132a091b781a6b091b0)) = box21995_7_gram98_run32 := by decide +kernel

private theorem box21995_7_gram98_run : box21995_7_gram97_left.bind (run row21995Orientation.signs 61 0x974194b0946074ba71ba97b8b4a7a164713274b1b781b741b721a6b0b46074ba71baa0877385a164705361b2b73275327132a091b781a6b091b0b690b460a0877385a16490837053a8b261b2b73275327132a6b0b6903210a087738598b380b3825380537053a8b2a0b2753282b1b351b251b051325021505310) = box21995_7_gram98_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x974194b0946074ba71ba97b8b4a7a164713274b1b781b741b721a6b0b46074ba71baa0877385a164705361b2b73275327132a091b781a6b091b0b690b460a0877385a16490837053a8b261b2b73275327132a6b0b6903210a087738598b380b3825380537053a8b2a0b2753282b1b351b251b051325021505310 box21995_7_gram98_run0_eq (box21995_7_gram98_run32_eq)

def box21995_7_gram98 : Tree 12 := .close 61 0x974194b0946074ba71ba97b8b4a7a164713274b1b781b741b721a6b0b46074ba71baa0877385a164705361b2b73275327132a091b781a6b091b0b690b460a0877385a16490837053a8b261b2b73275327132a6b0b6903210a087738598b380b3825380537053a8b2a0b2753282b1b351b251b051325021505310
private theorem box21995_7_gram98_checked : box21995_7_gram98.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram97_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram98_run (by decide +kernel)

private def box21995_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram97_right.bind (run row21995Orientation.signs 32 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b261b27052b732753271324091a6b092b091b0b690b49094607385a0b3908375323210a3b8738598b380537053a8b2a0b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram99_run0 : Option (Grid 12) := box21995_7_gram99_run0Rows.map Grid.ofRows
private theorem box21995_7_gram99_run0_eq : (box21995_7_gram97_right.bind (run row21995Orientation.signs 32 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b261b27052b732753271324091a6b092b091b0b690b49094607385a0b3908375323210a3b8738598b380537053a8b2a0b275327032b351b251b051325021505310)) = box21995_7_gram99_run0 := by decide +kernel

private def box21995_7_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram99_run0.bind (run row21995Orientation.signs 32 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b2))).map Grid.toRows)
private def box21995_7_gram99_run32 : Option (Grid 12) := box21995_7_gram99_run32Rows.map Grid.ofRows
private theorem box21995_7_gram99_run32_eq : (box21995_7_gram99_run0.bind (run row21995Orientation.signs 32 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b2)) = box21995_7_gram99_run32 := by decide +kernel

private def box21995_7_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram99_run32.bind (run row21995Orientation.signs 2 0x71a4a174))).map Grid.toRows)
private def box21995_7_gram99_run64 : Option (Grid 12) := box21995_7_gram99_run64Rows.map Grid.ofRows
private theorem box21995_7_gram99_run64_eq : (box21995_7_gram99_run32.bind (run row21995Orientation.signs 2 0x71a4a174)) = box21995_7_gram99_run64 := by decide +kernel

private theorem box21995_7_gram99_run : box21995_7_gram97_right.bind (run row21995Orientation.signs 66 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b261b27052b732753271324091a6b092b091b0b690b49094607385a0b3908375323210a3b8738598b380537053a8b2a0b275327032b351b251b051325021505310) = box21995_7_gram99_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b261b27052b732753271324091a6b092b091b0b690b49094607385a0b3908375323210a3b8738598b380537053a8b2a0b275327032b351b251b051325021505310 box21995_7_gram99_run0_eq (run_from_eq row21995Orientation.signs 32 2 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b2 box21995_7_gram99_run32_eq (box21995_7_gram99_run64_eq))

def box21995_7_gram99 : Tree 12 := .close 66 0x71a4a174a1647453437254714351a69074baa187a08773857194a09497627652b7327532713254b142b1a8917491a09140919781b460946074ba71ba97b87385a16465b261b27052b732753271324091a6b092b091b0b690b49094607385a0b3908375323210a3b8738598b380537053a8b2a0b275327032b351b251b051325021505310
private theorem box21995_7_gram99_checked : box21995_7_gram99.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram97_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram99_run (by decide +kernel)

def box21995_7_gram97 : Tree 12 := .split 3 0x7385825385b1 0 5 (190611254248866) box21995_7_gram98 box21995_7_gram99
private theorem box21995_7_gram97_checked : box21995_7_gram97.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram93_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram97_run box21995_7_gram97_left_eq box21995_7_gram97_right_eq box21995_7_gram98_checked box21995_7_gram99_checked

def box21995_7_gram93 : Tree 12 := .split 3 0x321021505310 1 11 (96545288847015) box21995_7_gram94 box21995_7_gram97
private theorem box21995_7_gram93_checked : box21995_7_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram92_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram93_run box21995_7_gram93_left_eq box21995_7_gram93_right_eq box21995_7_gram94_checked box21995_7_gram97_checked

private def box21995_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram92_right.bind (run row21995Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box21995_7_gram100_run0 : Option (Grid 12) := box21995_7_gram100_run0Rows.map Grid.ofRows
private theorem box21995_7_gram100_run0_eq : (box21995_7_gram92_right.bind (run row21995Orientation.signs 2 0x21505310)) = box21995_7_gram100_run0 := by decide +kernel

private theorem box21995_7_gram100_run : box21995_7_gram92_right.bind (run row21995Orientation.signs 2 0x21505310) = box21995_7_gram100_run0 :=
  box21995_7_gram100_run0_eq

private def box21995_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram100_run0 0 0 1 11 (96545288847015) false).map Grid.toRows)
private def box21995_7_gram100_left : Option (Grid 12) := box21995_7_gram100_leftRows.map Grid.ofRows
private theorem box21995_7_gram100_left_eq : splitChild? row21995Orientation.signs box21995_7_gram100_run0 0 0 1 11 (96545288847015) false = box21995_7_gram100_left := by decide +kernel

private def box21995_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram100_run0 0 0 1 11 (96545288847015) true).map Grid.toRows)
private def box21995_7_gram100_right : Option (Grid 12) := box21995_7_gram100_rightRows.map Grid.ofRows
private theorem box21995_7_gram100_right_eq : splitChild? row21995Orientation.signs box21995_7_gram100_run0 0 0 1 11 (96545288847015) true = box21995_7_gram100_right := by decide +kernel

private def box21995_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram100_left.bind (run row21995Orientation.signs 11 0xb6909083a3b8738598b38053a8b285b1b351b251b051))).map Grid.toRows)
private def box21995_7_gram101_run0 : Option (Grid 12) := box21995_7_gram101_run0Rows.map Grid.ofRows
private theorem box21995_7_gram101_run0_eq : (box21995_7_gram100_left.bind (run row21995Orientation.signs 11 0xb6909083a3b8738598b38053a8b285b1b351b251b051)) = box21995_7_gram101_run0 := by decide +kernel

private theorem box21995_7_gram101_run : box21995_7_gram100_left.bind (run row21995Orientation.signs 11 0xb6909083a3b8738598b38053a8b285b1b351b251b051) = box21995_7_gram101_run0 :=
  box21995_7_gram101_run0_eq

private def box21995_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram101_run0 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram101_left : Option (Grid 12) := box21995_7_gram101_leftRows.map Grid.ofRows
private theorem box21995_7_gram101_left_eq : splitChild? row21995Orientation.signs box21995_7_gram101_run0 0 0 0 5 (201365998345606) false = box21995_7_gram101_left := by decide +kernel

private def box21995_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram101_run0 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram101_right : Option (Grid 12) := box21995_7_gram101_rightRows.map Grid.ofRows
private theorem box21995_7_gram101_right_eq : splitChild? row21995Orientation.signs box21995_7_gram101_run0 0 0 0 5 (201365998345606) true = box21995_7_gram101_right := by decide +kernel

private def box21995_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram101_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a18771a4a194a164b732a132713274b1a3b1a8917491a6b091b0b4909460b72074baa3b87385a164a2b3a0b397839083a8b2b7327532a1327132409191b061b0b690a690b4909460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_7_gram102_run0 : Option (Grid 12) := box21995_7_gram102_run0Rows.map Grid.ofRows
private theorem box21995_7_gram102_run0_eq : (box21995_7_gram101_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a18771a4a194a164b732a132713274b1a3b1a8917491a6b091b0b4909460b72074baa3b87385a164a2b3a0b397839083a8b2b7327532a1327132409191b061b0b690a690b4909460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b460325021505310)) = box21995_7_gram102_run0 := by decide +kernel

private def box21995_7_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram102_run0.bind (run row21995Orientation.signs 28 0xa271a23171baa3b8a18771a4a194a164b732a132713274b1a3b1a8917491a6b091b0b4909460b72074baa3b87385a164a2b3a0b397839083))).map Grid.toRows)
private def box21995_7_gram102_run32 : Option (Grid 12) := box21995_7_gram102_run32Rows.map Grid.ofRows
private theorem box21995_7_gram102_run32_eq : (box21995_7_gram102_run0.bind (run row21995Orientation.signs 28 0xa271a23171baa3b8a18771a4a194a164b732a132713274b1a3b1a8917491a6b091b0b4909460b72074baa3b87385a164a2b3a0b397839083)) = box21995_7_gram102_run32 := by decide +kernel

private theorem box21995_7_gram102_run : box21995_7_gram101_left.bind (run row21995Orientation.signs 60 0xa271a23171baa3b8a18771a4a194a164b732a132713274b1a3b1a8917491a6b091b0b4909460b72074baa3b87385a164a2b3a0b397839083a8b2b7327532a1327132409191b061b0b690a690b4909460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b460325021505310) = box21995_7_gram102_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa271a23171baa3b8a18771a4a194a164b732a132713274b1a3b1a8917491a6b091b0b4909460b72074baa3b87385a164a2b3a0b397839083a8b2b7327532a1327132409191b061b0b690a690b4909460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b460325021505310 box21995_7_gram102_run0_eq (box21995_7_gram102_run32_eq)

def box21995_7_gram102 : Tree 12 := .close 60 0xa271a23171baa3b8a18771a4a194a164b732a132713274b1a3b1a8917491a6b091b0b4909460b72074baa3b87385a164a2b3a0b397839083a8b2b7327532a1327132409191b061b0b690a690b4909460b3103210a3b898b3a2b3a0b3908382538053a8b2a3b2a0b240b1b351b251b051b460325021505310
private theorem box21995_7_gram102_checked : box21995_7_gram102.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram101_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram102_run (by decide +kernel)

private def box21995_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram101_right.bind (run row21995Orientation.signs 32 0xa072a0b170b1a271a23171baa1b5a194a164a5b3b78191b061b0b690a6909460b720a3b8a0b390838053a8b2a0b27132a2b140b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_7_gram103_run0 : Option (Grid 12) := box21995_7_gram103_run0Rows.map Grid.ofRows
private theorem box21995_7_gram103_run0_eq : (box21995_7_gram101_right.bind (run row21995Orientation.signs 32 0xa072a0b170b1a271a23171baa1b5a194a164a5b3b78191b061b0b690a6909460b720a3b8a0b390838053a8b2a0b27132a2b140b1b351b251b051b460325021505310)) = box21995_7_gram103_run0 := by decide +kernel

private def box21995_7_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram103_run0.bind (run row21995Orientation.signs 1 0xa072))).map Grid.toRows)
private def box21995_7_gram103_run32 : Option (Grid 12) := box21995_7_gram103_run32Rows.map Grid.ofRows
private theorem box21995_7_gram103_run32_eq : (box21995_7_gram103_run0.bind (run row21995Orientation.signs 1 0xa072)) = box21995_7_gram103_run32 := by decide +kernel

private theorem box21995_7_gram103_run : box21995_7_gram101_right.bind (run row21995Orientation.signs 33 0xa072a0b170b1a271a23171baa1b5a194a164a5b3b78191b061b0b690a6909460b720a3b8a0b390838053a8b2a0b27132a2b140b1b351b251b051b460325021505310) = box21995_7_gram103_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa072a0b170b1a271a23171baa1b5a194a164a5b3b78191b061b0b690a6909460b720a3b8a0b390838053a8b2a0b27132a2b140b1b351b251b051b460325021505310 box21995_7_gram103_run0_eq (box21995_7_gram103_run32_eq)

def box21995_7_gram103 : Tree 12 := .close 33 0xa072a0b170b1a271a23171baa1b5a194a164a5b3b78191b061b0b690a6909460b720a3b8a0b390838053a8b2a0b27132a2b140b1b351b251b051b460325021505310
private theorem box21995_7_gram103_checked : box21995_7_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram101_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram103_run (by decide +kernel)

def box21995_7_gram101 : Tree 12 := .split 11 0xb6909083a3b8738598b38053a8b285b1b351b251b051 0 5 (201365998345606) box21995_7_gram102 box21995_7_gram103
private theorem box21995_7_gram101_checked : box21995_7_gram101.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram100_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram101_run box21995_7_gram101_left_eq box21995_7_gram101_right_eq box21995_7_gram102_checked box21995_7_gram103_checked

private def box21995_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram100_right.bind (run row21995Orientation.signs 7 0xa3b898b38253a8b285b1b351b251))).map Grid.toRows)
private def box21995_7_gram104_run0 : Option (Grid 12) := box21995_7_gram104_run0Rows.map Grid.ofRows
private theorem box21995_7_gram104_run0_eq : (box21995_7_gram100_right.bind (run row21995Orientation.signs 7 0xa3b898b38253a8b285b1b351b251)) = box21995_7_gram104_run0 := by decide +kernel

private theorem box21995_7_gram104_run : box21995_7_gram100_right.bind (run row21995Orientation.signs 7 0xa3b898b38253a8b285b1b351b251) = box21995_7_gram104_run0 :=
  box21995_7_gram104_run0_eq

private def box21995_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram104_run0 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram104_left : Option (Grid 12) := box21995_7_gram104_leftRows.map Grid.ofRows
private theorem box21995_7_gram104_left_eq : splitChild? row21995Orientation.signs box21995_7_gram104_run0 0 0 0 5 (201365998345606) false = box21995_7_gram104_left := by decide +kernel

private def box21995_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram104_run0 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram104_right : Option (Grid 12) := box21995_7_gram104_rightRows.map Grid.ofRows
private theorem box21995_7_gram104_right_eq : splitChild? row21995Orientation.signs box21995_7_gram104_run0 0 0 0 5 (201365998345606) true = box21995_7_gram104_right := by decide +kernel

private def box21995_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram104_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a18771a4a194a164a13274b1a3b1a891b781a6b0946074ba71baa164a0b361b2b732a1324091a6b091b0b690b4909460a3b8a2b3a0b39083a8b271203210a3b8738598b3825380537053a8b2a3b2a0b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram105_run0 : Option (Grid 12) := box21995_7_gram105_run0Rows.map Grid.ofRows
private theorem box21995_7_gram105_run0_eq : (box21995_7_gram104_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a18771a4a194a164a13274b1a3b1a891b781a6b0946074ba71baa164a0b361b2b732a1324091a6b091b0b690b4909460a3b8a2b3a0b39083a8b271203210a3b8738598b3825380537053a8b2a3b2a0b27032b351b251b05121505310)) = box21995_7_gram105_run0 := by decide +kernel

private def box21995_7_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram105_run0.bind (run row21995Orientation.signs 18 0xa271a23171baa3b8a18771a4a194a164a13274b1a3b1a891b781a6b0946074ba71baa164))).map Grid.toRows)
private def box21995_7_gram105_run32 : Option (Grid 12) := box21995_7_gram105_run32Rows.map Grid.ofRows
private theorem box21995_7_gram105_run32_eq : (box21995_7_gram105_run0.bind (run row21995Orientation.signs 18 0xa271a23171baa3b8a18771a4a194a164a13274b1a3b1a891b781a6b0946074ba71baa164)) = box21995_7_gram105_run32 := by decide +kernel

private theorem box21995_7_gram105_run : box21995_7_gram104_left.bind (run row21995Orientation.signs 50 0xa271a23171baa3b8a18771a4a194a164a13274b1a3b1a891b781a6b0946074ba71baa164a0b361b2b732a1324091a6b091b0b690b4909460a3b8a2b3a0b39083a8b271203210a3b8738598b3825380537053a8b2a3b2a0b27032b351b251b05121505310) = box21995_7_gram105_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xa271a23171baa3b8a18771a4a194a164a13274b1a3b1a891b781a6b0946074ba71baa164a0b361b2b732a1324091a6b091b0b690b4909460a3b8a2b3a0b39083a8b271203210a3b8738598b3825380537053a8b2a3b2a0b27032b351b251b05121505310 box21995_7_gram105_run0_eq (box21995_7_gram105_run32_eq)

def box21995_7_gram105 : Tree 12 := .close 50 0xa271a23171baa3b8a18771a4a194a164a13274b1a3b1a891b781a6b0946074ba71baa164a0b361b2b732a1324091a6b091b0b690b4909460a3b8a2b3a0b39083a8b271203210a3b8738598b3825380537053a8b2a3b2a0b27032b351b251b05121505310
private theorem box21995_7_gram105_checked : box21995_7_gram105.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram104_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram105_run (by decide +kernel)

private def box21995_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram104_right.bind (run row21995Orientation.signs 32 0xa751a531a321a53071baa3b8a18771a4a194a094a164a8917491a09191b061b0b6909460b72074baa1b5a164a5b3a2b3978390838153b7327132409191b061b0b690a690b49094603210a3b8738598b3a0b390838053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram106_run0 : Option (Grid 12) := box21995_7_gram106_run0Rows.map Grid.ofRows
private theorem box21995_7_gram106_run0_eq : (box21995_7_gram104_right.bind (run row21995Orientation.signs 32 0xa751a531a321a53071baa3b8a18771a4a194a094a164a8917491a09191b061b0b6909460b72074baa1b5a164a5b3a2b3978390838153b7327132409191b061b0b690a690b49094603210a3b8738598b3a0b390838053a8b2a0b2b351b251b05121505310)) = box21995_7_gram106_run0 := by decide +kernel

private def box21995_7_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram106_run0.bind (run row21995Orientation.signs 18 0xa751a531a321a53071baa3b8a18771a4a194a094a164a8917491a09191b061b0b6909460))).map Grid.toRows)
private def box21995_7_gram106_run32 : Option (Grid 12) := box21995_7_gram106_run32Rows.map Grid.ofRows
private theorem box21995_7_gram106_run32_eq : (box21995_7_gram106_run0.bind (run row21995Orientation.signs 18 0xa751a531a321a53071baa3b8a18771a4a194a094a164a8917491a09191b061b0b6909460)) = box21995_7_gram106_run32 := by decide +kernel

private theorem box21995_7_gram106_run : box21995_7_gram104_right.bind (run row21995Orientation.signs 50 0xa751a531a321a53071baa3b8a18771a4a194a094a164a8917491a09191b061b0b6909460b72074baa1b5a164a5b3a2b3978390838153b7327132409191b061b0b690a690b49094603210a3b8738598b3a0b390838053a8b2a0b2b351b251b05121505310) = box21995_7_gram106_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xa751a531a321a53071baa3b8a18771a4a194a094a164a8917491a09191b061b0b6909460b72074baa1b5a164a5b3a2b3978390838153b7327132409191b061b0b690a690b49094603210a3b8738598b3a0b390838053a8b2a0b2b351b251b05121505310 box21995_7_gram106_run0_eq (box21995_7_gram106_run32_eq)

def box21995_7_gram106 : Tree 12 := .close 50 0xa751a531a321a53071baa3b8a18771a4a194a094a164a8917491a09191b061b0b6909460b72074baa1b5a164a5b3a2b3978390838153b7327132409191b061b0b690a690b49094603210a3b8738598b3a0b390838053a8b2a0b2b351b251b05121505310
private theorem box21995_7_gram106_checked : box21995_7_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram104_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram106_run (by decide +kernel)

def box21995_7_gram104 : Tree 12 := .split 7 0xa3b898b38253a8b285b1b351b251 0 5 (201365998345606) box21995_7_gram105 box21995_7_gram106
private theorem box21995_7_gram104_checked : box21995_7_gram104.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram100_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram104_run box21995_7_gram104_left_eq box21995_7_gram104_right_eq box21995_7_gram105_checked box21995_7_gram106_checked

def box21995_7_gram100 : Tree 12 := .split 2 0x21505310 1 11 (96545288847015) box21995_7_gram101 box21995_7_gram104
private theorem box21995_7_gram100_checked : box21995_7_gram100.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram92_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram100_run box21995_7_gram100_left_eq box21995_7_gram100_right_eq box21995_7_gram101_checked box21995_7_gram104_checked

def box21995_7_gram92 : Tree 12 := .split 0 0x0 0 5 (195988626297236) box21995_7_gram93 box21995_7_gram100
theorem box21995_7_gram92_checked : box21995_7_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram91_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram92_run box21995_7_gram92_left_eq box21995_7_gram92_right_eq box21995_7_gram93_checked box21995_7_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
