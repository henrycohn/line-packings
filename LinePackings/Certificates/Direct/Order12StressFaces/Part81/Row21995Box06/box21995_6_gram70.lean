module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_6_gram70_run : box21995_6_gram69_left.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram69_left :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram69_left

private def box21995_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram69_left 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram70_left : Option (Grid 12) := box21995_6_gram70_leftRows.map Grid.ofRows
private theorem box21995_6_gram70_left_eq : splitChild? row21995Orientation.signs box21995_6_gram69_left 0 0 0 5 (195613790125226) false = box21995_6_gram70_left := by decide +kernel

private def box21995_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram69_left 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram70_right : Option (Grid 12) := box21995_6_gram70_rightRows.map Grid.ofRows
private theorem box21995_6_gram70_right_eq : splitChild? row21995Orientation.signs box21995_6_gram69_left 0 0 0 5 (195613790125226) true = box21995_6_gram70_right := by decide +kernel

private def box21995_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram70_left.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_6_gram71_run0 : Option (Grid 12) := box21995_6_gram71_run0Rows.map Grid.ofRows
private theorem box21995_6_gram71_run0_eq : (box21995_6_gram70_left.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_6_gram71_run0 := by decide +kernel

private theorem box21995_6_gram71_run : box21995_6_gram70_left.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_6_gram71_run0 :=
  box21995_6_gram71_run0_eq

private def box21995_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram71_run0 0 0 1 11 (95752475061410) false).map Grid.toRows)
private def box21995_6_gram71_left : Option (Grid 12) := box21995_6_gram71_leftRows.map Grid.ofRows
private theorem box21995_6_gram71_left_eq : splitChild? row21995Orientation.signs box21995_6_gram71_run0 0 0 1 11 (95752475061410) false = box21995_6_gram71_left := by decide +kernel

private def box21995_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram71_run0 0 0 1 11 (95752475061410) true).map Grid.toRows)
private def box21995_6_gram71_right : Option (Grid 12) := box21995_6_gram71_rightRows.map Grid.ofRows
private theorem box21995_6_gram71_right_eq : splitChild? row21995Orientation.signs box21995_6_gram71_run0 0 0 1 11 (95752475061410) true = box21995_6_gram71_right := by decide +kernel

private def box21995_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram71_left.bind (run row21995Orientation.signs 13 0xb46073857532b690738590837532738598b3b310825385b1b051))).map Grid.toRows)
private def box21995_6_gram72_run0 : Option (Grid 12) := box21995_6_gram72_run0Rows.map Grid.ofRows
private theorem box21995_6_gram72_run0_eq : (box21995_6_gram71_left.bind (run row21995Orientation.signs 13 0xb46073857532b690738590837532738598b3b310825385b1b051)) = box21995_6_gram72_run0 := by decide +kernel

private theorem box21995_6_gram72_run : box21995_6_gram71_left.bind (run row21995Orientation.signs 13 0xb46073857532b690738590837532738598b3b310825385b1b051) = box21995_6_gram72_run0 :=
  box21995_6_gram72_run0_eq

private def box21995_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram72_run0 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram72_left : Option (Grid 12) := box21995_6_gram72_leftRows.map Grid.ofRows
private theorem box21995_6_gram72_left_eq : splitChild? row21995Orientation.signs box21995_6_gram72_run0 0 0 0 5 (190233717944317) false = box21995_6_gram72_left := by decide +kernel

private def box21995_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram72_run0 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram72_right : Option (Grid 12) := box21995_6_gram72_rightRows.map Grid.ofRows
private theorem box21995_6_gram72_right_eq : splitChild? row21995Orientation.signs box21995_6_gram72_run0 0 0 0 5 (190233717944317) true = box21995_6_gram72_right := by decide +kernel

private def box21995_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram72_left.bind (run row21995Orientation.signs 32 0x40b6b475b4537453437275324091b7815471427174514351b7414231b72143b091b0b690b490946074ba71ba73854375a164908361b2b7327532713254b1a6b0b690b460321074baa087738598b380b3908380537053a8b2a0b2b732753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram73_run0 : Option (Grid 12) := box21995_6_gram73_run0Rows.map Grid.ofRows
private theorem box21995_6_gram73_run0_eq : (box21995_6_gram72_left.bind (run row21995Orientation.signs 32 0x40b6b475b4537453437275324091b7815471427174514351b7414231b72143b091b0b690b490946074ba71ba73854375a164908361b2b7327532713254b1a6b0b690b460321074baa087738598b380b3908380537053a8b2a0b2b732753282b1b351b251b051325021505310)) = box21995_6_gram73_run0 := by decide +kernel

private def box21995_6_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram73_run0.bind (run row21995Orientation.signs 22 0x40b6b475b4537453437275324091b7815471427174514351b7414231b72143b091b0b690b490946074ba71ba))).map Grid.toRows)
private def box21995_6_gram73_run32 : Option (Grid 12) := box21995_6_gram73_run32Rows.map Grid.ofRows
private theorem box21995_6_gram73_run32_eq : (box21995_6_gram73_run0.bind (run row21995Orientation.signs 22 0x40b6b475b4537453437275324091b7815471427174514351b7414231b72143b091b0b690b490946074ba71ba)) = box21995_6_gram73_run32 := by decide +kernel

private theorem box21995_6_gram73_run : box21995_6_gram72_left.bind (run row21995Orientation.signs 54 0x40b6b475b4537453437275324091b7815471427174514351b7414231b72143b091b0b690b490946074ba71ba73854375a164908361b2b7327532713254b1a6b0b690b460321074baa087738598b380b3908380537053a8b2a0b2b732753282b1b351b251b051325021505310) = box21995_6_gram73_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x40b6b475b4537453437275324091b7815471427174514351b7414231b72143b091b0b690b490946074ba71ba73854375a164908361b2b7327532713254b1a6b0b690b460321074baa087738598b380b3908380537053a8b2a0b2b732753282b1b351b251b051325021505310 box21995_6_gram73_run0_eq (box21995_6_gram73_run32_eq)

def box21995_6_gram73 : Tree 12 := .close 54 0x40b6b475b4537453437275324091b7815471427174514351b7414231b72143b091b0b690b490946074ba71ba73854375a164908361b2b7327532713254b1a6b0b690b460321074baa087738598b380b3908380537053a8b2a0b2b732753282b1b351b251b051325021505310
private theorem box21995_6_gram73_checked : box21995_6_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram72_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram73_run (by decide +kernel)

private def box21995_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram72_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a1327132a3b1a8917491978191b0b490946074ba71baa3b87385a164a2b39083a8b261b297627652b732753271324091a6b092b091b0b690b46094603210a3b8a087738598b380b39083825380537053a8b265b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_6_gram74_run0 : Option (Grid 12) := box21995_6_gram74_run0Rows.map Grid.ofRows
private theorem box21995_6_gram74_run0_eq : (box21995_6_gram72_right.bind (run row21995Orientation.signs 32 0x41baa1b881a771a4a194a1327132a3b1a8917491978191b0b490946074ba71baa3b87385a164a2b39083a8b261b297627652b732753271324091a6b092b091b0b690b46094603210a3b8a087738598b380b39083825380537053a8b265b2a0b2b351b251b05121505310)) = box21995_6_gram74_run0 := by decide +kernel

private def box21995_6_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram74_run0.bind (run row21995Orientation.signs 21 0x41baa1b881a771a4a194a1327132a3b1a8917491978191b0b490946074ba71baa3b87385a164a2b39083))).map Grid.toRows)
private def box21995_6_gram74_run32 : Option (Grid 12) := box21995_6_gram74_run32Rows.map Grid.ofRows
private theorem box21995_6_gram74_run32_eq : (box21995_6_gram74_run0.bind (run row21995Orientation.signs 21 0x41baa1b881a771a4a194a1327132a3b1a8917491978191b0b490946074ba71baa3b87385a164a2b39083)) = box21995_6_gram74_run32 := by decide +kernel

private theorem box21995_6_gram74_run : box21995_6_gram72_right.bind (run row21995Orientation.signs 53 0x41baa1b881a771a4a194a1327132a3b1a8917491978191b0b490946074ba71baa3b87385a164a2b39083a8b261b297627652b732753271324091a6b092b091b0b690b46094603210a3b8a087738598b380b39083825380537053a8b265b2a0b2b351b251b05121505310) = box21995_6_gram74_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x41baa1b881a771a4a194a1327132a3b1a8917491978191b0b490946074ba71baa3b87385a164a2b39083a8b261b297627652b732753271324091a6b092b091b0b690b46094603210a3b8a087738598b380b39083825380537053a8b265b2a0b2b351b251b05121505310 box21995_6_gram74_run0_eq (box21995_6_gram74_run32_eq)

def box21995_6_gram74 : Tree 12 := .close 53 0x41baa1b881a771a4a194a1327132a3b1a8917491978191b0b490946074ba71baa3b87385a164a2b39083a8b261b297627652b732753271324091a6b092b091b0b690b46094603210a3b8a087738598b380b39083825380537053a8b265b2a0b2b351b251b05121505310
private theorem box21995_6_gram74_checked : box21995_6_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram72_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram74_run (by decide +kernel)

def box21995_6_gram72 : Tree 12 := .split 13 0xb46073857532b690738590837532738598b3b310825385b1b051 0 5 (190233717944317) box21995_6_gram73 box21995_6_gram74
private theorem box21995_6_gram72_checked : box21995_6_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram72_run box21995_6_gram72_left_eq box21995_6_gram72_right_eq box21995_6_gram73_checked box21995_6_gram74_checked

private def box21995_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram71_right.bind (run row21995Orientation.signs 11 0x7385753273857532b690738598b3825385b1b351b051))).map Grid.toRows)
private def box21995_6_gram75_run0 : Option (Grid 12) := box21995_6_gram75_run0Rows.map Grid.ofRows
private theorem box21995_6_gram75_run0_eq : (box21995_6_gram71_right.bind (run row21995Orientation.signs 11 0x7385753273857532b690738598b3825385b1b351b051)) = box21995_6_gram75_run0 := by decide +kernel

private theorem box21995_6_gram75_run : box21995_6_gram71_right.bind (run row21995Orientation.signs 11 0x7385753273857532b690738598b3825385b1b351b051) = box21995_6_gram75_run0 :=
  box21995_6_gram75_run0_eq

private def box21995_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram75_run0 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram75_left : Option (Grid 12) := box21995_6_gram75_leftRows.map Grid.ofRows
private theorem box21995_6_gram75_left_eq : splitChild? row21995Orientation.signs box21995_6_gram75_run0 0 0 0 5 (190233717944317) false = box21995_6_gram75_left := by decide +kernel

private def box21995_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram75_run0 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram75_right : Option (Grid 12) := box21995_6_gram75_rightRows.map Grid.ofRows
private theorem box21995_6_gram75_right_eq : splitChild? row21995Orientation.signs box21995_6_gram75_run0 0 0 0 5 (190233717944317) true = box21995_6_gram75_right := by decide +kernel

private def box21995_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram75_left.bind (run row21995Orientation.signs 32 0xb1a7a1b5a1947194a574a164b781978154717451b741a6b091b0b690b490946074ba71baa164908361b297627652b7327532713254b1a6b092b0b690b4603210a087738598b380b380537053a8b265b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_6_gram76_run0 : Option (Grid 12) := box21995_6_gram76_run0Rows.map Grid.ofRows
private theorem box21995_6_gram76_run0_eq : (box21995_6_gram75_left.bind (run row21995Orientation.signs 32 0xb1a7a1b5a1947194a574a164b781978154717451b741a6b091b0b690b490946074ba71baa164908361b297627652b7327532713254b1a6b092b0b690b4603210a087738598b380b380537053a8b265b2a0b2b351b251b05121505310)) = box21995_6_gram76_run0 := by decide +kernel

private def box21995_6_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram76_run0.bind (run row21995Orientation.signs 14 0xb1a7a1b5a1947194a574a164b781978154717451b741a6b091b0b690))).map Grid.toRows)
private def box21995_6_gram76_run32 : Option (Grid 12) := box21995_6_gram76_run32Rows.map Grid.ofRows
private theorem box21995_6_gram76_run32_eq : (box21995_6_gram76_run0.bind (run row21995Orientation.signs 14 0xb1a7a1b5a1947194a574a164b781978154717451b741a6b091b0b690)) = box21995_6_gram76_run32 := by decide +kernel

private theorem box21995_6_gram76_run : box21995_6_gram75_left.bind (run row21995Orientation.signs 46 0xb1a7a1b5a1947194a574a164b781978154717451b741a6b091b0b690b490946074ba71baa164908361b297627652b7327532713254b1a6b092b0b690b4603210a087738598b380b380537053a8b265b2a0b2b351b251b05121505310) = box21995_6_gram76_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb1a7a1b5a1947194a574a164b781978154717451b741a6b091b0b690b490946074ba71baa164908361b297627652b7327532713254b1a6b092b0b690b4603210a087738598b380b380537053a8b265b2a0b2b351b251b05121505310 box21995_6_gram76_run0_eq (box21995_6_gram76_run32_eq)

def box21995_6_gram76 : Tree 12 := .close 46 0xb1a7a1b5a1947194a574a164b781978154717451b741a6b091b0b690b490946074ba71baa164908361b297627652b7327532713254b1a6b092b0b690b4603210a087738598b380b380537053a8b265b2a0b2b351b251b05121505310
private theorem box21995_6_gram76_checked : box21995_6_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram76_run (by decide +kernel)

private def box21995_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram75_right.bind (run row21995Orientation.signs 32 0x71baa187a194a164b7327132a891b781a6b091b0b690946071ba7385a164908361b2b73275327132a6b0b6903210a087738598b380b3908380537053a8b2a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram77_run0 : Option (Grid 12) := box21995_6_gram77_run0Rows.map Grid.ofRows
private theorem box21995_6_gram77_run0_eq : (box21995_6_gram75_right.bind (run row21995Orientation.signs 32 0x71baa187a194a164b7327132a891b781a6b091b0b690946071ba7385a164908361b2b73275327132a6b0b6903210a087738598b380b3908380537053a8b2a0b27532b351b251b051325021505310)) = box21995_6_gram77_run0 := by decide +kernel

private def box21995_6_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram77_run0.bind (run row21995Orientation.signs 7 0x71baa187a194a164b7327132a891))).map Grid.toRows)
private def box21995_6_gram77_run32 : Option (Grid 12) := box21995_6_gram77_run32Rows.map Grid.ofRows
private theorem box21995_6_gram77_run32_eq : (box21995_6_gram77_run0.bind (run row21995Orientation.signs 7 0x71baa187a194a164b7327132a891)) = box21995_6_gram77_run32 := by decide +kernel

private theorem box21995_6_gram77_run : box21995_6_gram75_right.bind (run row21995Orientation.signs 39 0x71baa187a194a164b7327132a891b781a6b091b0b690946071ba7385a164908361b2b73275327132a6b0b6903210a087738598b380b3908380537053a8b2a0b27532b351b251b051325021505310) = box21995_6_gram77_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x71baa187a194a164b7327132a891b781a6b091b0b690946071ba7385a164908361b2b73275327132a6b0b6903210a087738598b380b3908380537053a8b2a0b27532b351b251b051325021505310 box21995_6_gram77_run0_eq (box21995_6_gram77_run32_eq)

def box21995_6_gram77 : Tree 12 := .close 39 0x71baa187a194a164b7327132a891b781a6b091b0b690946071ba7385a164908361b2b73275327132a6b0b6903210a087738598b380b3908380537053a8b2a0b27532b351b251b051325021505310
private theorem box21995_6_gram77_checked : box21995_6_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram77_run (by decide +kernel)

def box21995_6_gram75 : Tree 12 := .split 11 0x7385753273857532b690738598b3825385b1b351b051 0 5 (190233717944317) box21995_6_gram76 box21995_6_gram77
private theorem box21995_6_gram75_checked : box21995_6_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram75_run box21995_6_gram75_left_eq box21995_6_gram75_right_eq box21995_6_gram76_checked box21995_6_gram77_checked

def box21995_6_gram71 : Tree 12 := .split 3 0x321021505310 1 11 (95752475061410) box21995_6_gram72 box21995_6_gram75
private theorem box21995_6_gram71_checked : box21995_6_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram71_run box21995_6_gram71_left_eq box21995_6_gram71_right_eq box21995_6_gram72_checked box21995_6_gram75_checked

private def box21995_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram70_right.bind (run row21995Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box21995_6_gram78_run0 : Option (Grid 12) := box21995_6_gram78_run0Rows.map Grid.ofRows
private theorem box21995_6_gram78_run0_eq : (box21995_6_gram70_right.bind (run row21995Orientation.signs 2 0x21505310)) = box21995_6_gram78_run0 := by decide +kernel

private theorem box21995_6_gram78_run : box21995_6_gram70_right.bind (run row21995Orientation.signs 2 0x21505310) = box21995_6_gram78_run0 :=
  box21995_6_gram78_run0_eq

private def box21995_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram78_run0 0 0 1 11 (95752475061410) false).map Grid.toRows)
private def box21995_6_gram78_left : Option (Grid 12) := box21995_6_gram78_leftRows.map Grid.ofRows
private theorem box21995_6_gram78_left_eq : splitChild? row21995Orientation.signs box21995_6_gram78_run0 0 0 1 11 (95752475061410) false = box21995_6_gram78_left := by decide +kernel

private def box21995_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram78_run0 0 0 1 11 (95752475061410) true).map Grid.toRows)
private def box21995_6_gram78_right : Option (Grid 12) := box21995_6_gram78_rightRows.map Grid.ofRows
private theorem box21995_6_gram78_right_eq : splitChild? row21995Orientation.signs box21995_6_gram78_run0 0 0 1 11 (95752475061410) true = box21995_6_gram78_right := by decide +kernel

private def box21995_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram78_left.bind (run row21995Orientation.signs 6 0xa3b898b3a8b285b1b351b251))).map Grid.toRows)
private def box21995_6_gram79_run0 : Option (Grid 12) := box21995_6_gram79_run0Rows.map Grid.ofRows
private theorem box21995_6_gram79_run0_eq : (box21995_6_gram78_left.bind (run row21995Orientation.signs 6 0xa3b898b3a8b285b1b351b251)) = box21995_6_gram79_run0 := by decide +kernel

private theorem box21995_6_gram79_run : box21995_6_gram78_left.bind (run row21995Orientation.signs 6 0xa3b898b3a8b285b1b351b251) = box21995_6_gram79_run0 :=
  box21995_6_gram79_run0_eq

private def box21995_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram79_run0 0 0 0 5 (200993862306134) false).map Grid.toRows)
private def box21995_6_gram79_left : Option (Grid 12) := box21995_6_gram79_leftRows.map Grid.ofRows
private theorem box21995_6_gram79_left_eq : splitChild? row21995Orientation.signs box21995_6_gram79_run0 0 0 0 5 (200993862306134) false = box21995_6_gram79_left := by decide +kernel

private def box21995_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram79_run0 0 0 0 5 (200993862306134) true).map Grid.toRows)
private def box21995_6_gram79_right : Option (Grid 12) := box21995_6_gram79_rightRows.map Grid.ofRows
private theorem box21995_6_gram79_right_eq : splitChild? row21995Orientation.signs box21995_6_gram79_run0 0 0 0 5 (200993862306134) true = box21995_6_gram79_right := by decide +kernel

private def box21995_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram79_left.bind (run row21995Orientation.signs 32 0xa072a0b170b1a091a271a23171baa3b8a194a164a2b3a8b2b732713291b061b0b690a6909460b72032107385a0b3908382538053a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_6_gram80_run0 : Option (Grid 12) := box21995_6_gram80_run0Rows.map Grid.ofRows
private theorem box21995_6_gram80_run0_eq : (box21995_6_gram79_left.bind (run row21995Orientation.signs 32 0xa072a0b170b1a091a271a23171baa3b8a194a164a2b3a8b2b732713291b061b0b690a6909460b72032107385a0b3908382538053a0b2b351b251b05121505310)) = box21995_6_gram80_run0 := by decide +kernel

private theorem box21995_6_gram80_run : box21995_6_gram79_left.bind (run row21995Orientation.signs 32 0xa072a0b170b1a091a271a23171baa3b8a194a164a2b3a8b2b732713291b061b0b690a6909460b72032107385a0b3908382538053a0b2b351b251b05121505310) = box21995_6_gram80_run0 :=
  box21995_6_gram80_run0_eq

def box21995_6_gram80 : Tree 12 := .close 32 0xa072a0b170b1a091a271a23171baa3b8a194a164a2b3a8b2b732713291b061b0b690a6909460b72032107385a0b3908382538053a0b2b351b251b05121505310
private theorem box21995_6_gram80_checked : box21995_6_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram80_run (by decide +kernel)

private def box21995_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram79_right.bind (run row21995Orientation.signs 31 0xa271a23171baa3b8a194a164a8b2b732a132713291b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a3b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram81_run0 : Option (Grid 12) := box21995_6_gram81_run0Rows.map Grid.ofRows
private theorem box21995_6_gram81_run0_eq : (box21995_6_gram79_right.bind (run row21995Orientation.signs 31 0xa271a23171baa3b8a194a164a8b2b732a132713291b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a3b2a0b2b351b251b051325021505310)) = box21995_6_gram81_run0 := by decide +kernel

private theorem box21995_6_gram81_run : box21995_6_gram79_right.bind (run row21995Orientation.signs 31 0xa271a23171baa3b8a194a164a8b2b732a132713291b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a3b2a0b2b351b251b051325021505310) = box21995_6_gram81_run0 :=
  box21995_6_gram81_run0_eq

def box21995_6_gram81 : Tree 12 := .close 31 0xa271a23171baa3b8a194a164a8b2b732a132713291b061b0b690a6909460b7203210a3b87385a2b3a0b390838053a3b2a0b2b351b251b051325021505310
private theorem box21995_6_gram81_checked : box21995_6_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram81_run (by decide +kernel)

def box21995_6_gram79 : Tree 12 := .split 6 0xa3b898b3a8b285b1b351b251 0 5 (200993862306134) box21995_6_gram80 box21995_6_gram81
private theorem box21995_6_gram79_checked : box21995_6_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram79_run box21995_6_gram79_left_eq box21995_6_gram79_right_eq box21995_6_gram80_checked box21995_6_gram81_checked

private def box21995_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram78_right.bind (run row21995Orientation.signs 11 0xb690a3b89083a8b298b38253805385b1b351b251b051))).map Grid.toRows)
private def box21995_6_gram82_run0 : Option (Grid 12) := box21995_6_gram82_run0Rows.map Grid.ofRows
private theorem box21995_6_gram82_run0_eq : (box21995_6_gram78_right.bind (run row21995Orientation.signs 11 0xb690a3b89083a8b298b38253805385b1b351b251b051)) = box21995_6_gram82_run0 := by decide +kernel

private theorem box21995_6_gram82_run : box21995_6_gram78_right.bind (run row21995Orientation.signs 11 0xb690a3b89083a8b298b38253805385b1b351b251b051) = box21995_6_gram82_run0 :=
  box21995_6_gram82_run0_eq

private def box21995_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram82_run0 0 0 0 5 (200993862306134) false).map Grid.toRows)
private def box21995_6_gram82_left : Option (Grid 12) := box21995_6_gram82_leftRows.map Grid.ofRows
private theorem box21995_6_gram82_left_eq : splitChild? row21995Orientation.signs box21995_6_gram82_run0 0 0 0 5 (200993862306134) false = box21995_6_gram82_left := by decide +kernel

private def box21995_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram82_run0 0 0 0 5 (200993862306134) true).map Grid.toRows)
private def box21995_6_gram82_right : Option (Grid 12) := box21995_6_gram82_rightRows.map Grid.ofRows
private theorem box21995_6_gram82_right_eq : splitChild? row21995Orientation.signs box21995_6_gram82_run0 0 0 0 5 (200993862306134) true = box21995_6_gram82_right := by decide +kernel

private def box21995_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram82_left.bind (run row21995Orientation.signs 32 0xa751a531a321a53071baa3b8a18771a4a194a094a164b7327532a132713274b1a3b1a8917491a09191b0a690b4909460b72074baa3b8a1b57385a164a5b3a2b397839083a8b2b73275327132409191b061b0b690a690b46094603210a3b8738598b3a0b3908382538053a8b2a0b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_6_gram83_run0 : Option (Grid 12) := box21995_6_gram83_run0Rows.map Grid.ofRows
private theorem box21995_6_gram83_run0_eq : (box21995_6_gram82_left.bind (run row21995Orientation.signs 32 0xa751a531a321a53071baa3b8a18771a4a194a094a164b7327532a132713274b1a3b1a8917491a09191b0a690b4909460b72074baa3b8a1b57385a164a5b3a2b397839083a8b2b73275327132409191b061b0b690a690b46094603210a3b8738598b3a0b3908382538053a8b2a0b240b1b351b251b051b46021505310)) = box21995_6_gram83_run0 := by decide +kernel

private def box21995_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram83_run0.bind (run row21995Orientation.signs 30 0xa751a531a321a53071baa3b8a18771a4a194a094a164b7327532a132713274b1a3b1a8917491a09191b0a690b4909460b72074baa3b8a1b57385a164))).map Grid.toRows)
private def box21995_6_gram83_run32 : Option (Grid 12) := box21995_6_gram83_run32Rows.map Grid.ofRows
private theorem box21995_6_gram83_run32_eq : (box21995_6_gram83_run0.bind (run row21995Orientation.signs 30 0xa751a531a321a53071baa3b8a18771a4a194a094a164b7327532a132713274b1a3b1a8917491a09191b0a690b4909460b72074baa3b8a1b57385a164)) = box21995_6_gram83_run32 := by decide +kernel

private theorem box21995_6_gram83_run : box21995_6_gram82_left.bind (run row21995Orientation.signs 62 0xa751a531a321a53071baa3b8a18771a4a194a094a164b7327532a132713274b1a3b1a8917491a09191b0a690b4909460b72074baa3b8a1b57385a164a5b3a2b397839083a8b2b73275327132409191b061b0b690a690b46094603210a3b8738598b3a0b3908382538053a8b2a0b240b1b351b251b051b46021505310) = box21995_6_gram83_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xa751a531a321a53071baa3b8a18771a4a194a094a164b7327532a132713274b1a3b1a8917491a09191b0a690b4909460b72074baa3b8a1b57385a164a5b3a2b397839083a8b2b73275327132409191b061b0b690a690b46094603210a3b8738598b3a0b3908382538053a8b2a0b240b1b351b251b051b46021505310 box21995_6_gram83_run0_eq (box21995_6_gram83_run32_eq)

def box21995_6_gram83 : Tree 12 := .close 62 0xa751a531a321a53071baa3b8a18771a4a194a094a164b7327532a132713274b1a3b1a8917491a09191b0a690b4909460b72074baa3b8a1b57385a164a5b3a2b397839083a8b2b73275327132409191b061b0b690a690b46094603210a3b8738598b3a0b3908382538053a8b2a0b240b1b351b251b051b46021505310
private theorem box21995_6_gram83_checked : box21995_6_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram83_run (by decide +kernel)

private def box21995_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram82_right.bind (run row21995Orientation.signs 32 0xba81a871a82171baa1b5a194a164a5b3b732713291b061b0b690a6909460b7203210a3b87385a0b3908381538053a8b2a0b2a2b140b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_6_gram84_run0 : Option (Grid 12) := box21995_6_gram84_run0Rows.map Grid.ofRows
private theorem box21995_6_gram84_run0_eq : (box21995_6_gram82_right.bind (run row21995Orientation.signs 32 0xba81a871a82171baa1b5a194a164a5b3b732713291b061b0b690a6909460b7203210a3b87385a0b3908381538053a8b2a0b2a2b140b1b351b251b051b46021505310)) = box21995_6_gram84_run0 := by decide +kernel

private def box21995_6_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram84_run0.bind (run row21995Orientation.signs 1 0xba81))).map Grid.toRows)
private def box21995_6_gram84_run32 : Option (Grid 12) := box21995_6_gram84_run32Rows.map Grid.ofRows
private theorem box21995_6_gram84_run32_eq : (box21995_6_gram84_run0.bind (run row21995Orientation.signs 1 0xba81)) = box21995_6_gram84_run32 := by decide +kernel

private theorem box21995_6_gram84_run : box21995_6_gram82_right.bind (run row21995Orientation.signs 33 0xba81a871a82171baa1b5a194a164a5b3b732713291b061b0b690a6909460b7203210a3b87385a0b3908381538053a8b2a0b2a2b140b1b351b251b051b46021505310) = box21995_6_gram84_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xba81a871a82171baa1b5a194a164a5b3b732713291b061b0b690a6909460b7203210a3b87385a0b3908381538053a8b2a0b2a2b140b1b351b251b051b46021505310 box21995_6_gram84_run0_eq (box21995_6_gram84_run32_eq)

def box21995_6_gram84 : Tree 12 := .close 33 0xba81a871a82171baa1b5a194a164a5b3b732713291b061b0b690a6909460b7203210a3b87385a0b3908381538053a8b2a0b2a2b140b1b351b251b051b46021505310
private theorem box21995_6_gram84_checked : box21995_6_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram84_run (by decide +kernel)

def box21995_6_gram82 : Tree 12 := .split 11 0xb690a3b89083a8b298b38253805385b1b351b251b051 0 5 (200993862306134) box21995_6_gram83 box21995_6_gram84
private theorem box21995_6_gram82_checked : box21995_6_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram82_run box21995_6_gram82_left_eq box21995_6_gram82_right_eq box21995_6_gram83_checked box21995_6_gram84_checked

def box21995_6_gram78 : Tree 12 := .split 2 0x21505310 1 11 (95752475061410) box21995_6_gram79 box21995_6_gram82
private theorem box21995_6_gram78_checked : box21995_6_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram78_run box21995_6_gram78_left_eq box21995_6_gram78_right_eq box21995_6_gram79_checked box21995_6_gram82_checked

def box21995_6_gram70 : Tree 12 := .split 0 0x0 0 5 (195613790125226) box21995_6_gram71 box21995_6_gram78
theorem box21995_6_gram70_checked : box21995_6_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram70_run box21995_6_gram70_left_eq box21995_6_gram70_right_eq box21995_6_gram71_checked box21995_6_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
