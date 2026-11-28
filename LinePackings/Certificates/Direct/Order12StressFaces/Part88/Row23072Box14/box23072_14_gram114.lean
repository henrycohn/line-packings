module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

/-! # Gram checks for row 23072 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram113_left.bind (run row23072Orientation.signs 16 0xa16461b0b4906490b960b7207120705376a260527032b261b051325021505310))).map Grid.toRows)
private def box23072_14_gram114_run0 : Option (Grid 12) := box23072_14_gram114_run0Rows.map Grid.ofRows
private theorem box23072_14_gram114_run0_eq : (box23072_14_gram113_left.bind (run row23072Orientation.signs 16 0xa16461b0b4906490b960b7207120705376a260527032b261b051325021505310)) = box23072_14_gram114_run0 := by decide +kernel

private theorem box23072_14_gram114_run : box23072_14_gram113_left.bind (run row23072Orientation.signs 16 0xa16461b0b4906490b960b7207120705376a260527032b261b051325021505310) = box23072_14_gram114_run0 :=
  box23072_14_gram114_run0_eq

private def box23072_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram114_run0 0 0 1 11 (120686569490052) false).map Grid.toRows)
private def box23072_14_gram114_left : Option (Grid 12) := box23072_14_gram114_leftRows.map Grid.ofRows
private theorem box23072_14_gram114_left_eq : splitChild? row23072Orientation.signs box23072_14_gram114_run0 0 0 1 11 (120686569490052) false = box23072_14_gram114_left := by decide +kernel

private def box23072_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram114_run0 0 0 1 11 (120686569490052) true).map Grid.toRows)
private def box23072_14_gram114_right : Option (Grid 12) := box23072_14_gram114_rightRows.map Grid.ofRows
private theorem box23072_14_gram114_right_eq : splitChild? row23072Orientation.signs box23072_14_gram114_run0 0 0 1 11 (120686569490052) true = box23072_14_gram114_right := by decide +kernel

private def box23072_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram114_left.bind (run row23072Orientation.signs 32 0x74baa187a164716465b174614061762161b0b4906490b96074ba7164605265b18671a86174614061762161b0b490649074baa1647164605265b14061762161b0b49064907164605265b174614061762161b0649074ba71baa164605286b165b161b0b4906490b960b72061b5605265b1b781b051))).map Grid.toRows)
private def box23072_14_gram115_run0 : Option (Grid 12) := box23072_14_gram115_run0Rows.map Grid.ofRows
private theorem box23072_14_gram115_run0_eq : (box23072_14_gram114_left.bind (run row23072Orientation.signs 32 0x74baa187a164716465b174614061762161b0b4906490b96074ba7164605265b18671a86174614061762161b0b490649074baa1647164605265b14061762161b0b49064907164605265b174614061762161b0649074ba71baa164605286b165b161b0b4906490b960b72061b5605265b1b781b051)) = box23072_14_gram115_run0 := by decide +kernel

private def box23072_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram115_run0.bind (run row23072Orientation.signs 26 0x74baa187a164716465b174614061762161b0b4906490b96074ba7164605265b18671a86174614061762161b0b490649074baa164))).map Grid.toRows)
private def box23072_14_gram115_run32 : Option (Grid 12) := box23072_14_gram115_run32Rows.map Grid.ofRows
private theorem box23072_14_gram115_run32_eq : (box23072_14_gram115_run0.bind (run row23072Orientation.signs 26 0x74baa187a164716465b174614061762161b0b4906490b96074ba7164605265b18671a86174614061762161b0b490649074baa164)) = box23072_14_gram115_run32 := by decide +kernel

private theorem box23072_14_gram115_run : box23072_14_gram114_left.bind (run row23072Orientation.signs 58 0x74baa187a164716465b174614061762161b0b4906490b96074ba7164605265b18671a86174614061762161b0b490649074baa1647164605265b14061762161b0b49064907164605265b174614061762161b0649074ba71baa164605286b165b161b0b4906490b960b72061b5605265b1b781b051) = box23072_14_gram115_run32 :=
  run_from_eq row23072Orientation.signs 32 26 0x74baa187a164716465b174614061762161b0b4906490b96074ba7164605265b18671a86174614061762161b0b490649074baa1647164605265b14061762161b0b49064907164605265b174614061762161b0649074ba71baa164605286b165b161b0b4906490b960b72061b5605265b1b781b051 box23072_14_gram115_run0_eq (box23072_14_gram115_run32_eq)

private def box23072_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram115_run32 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box23072_14_gram115_left : Option (Grid 12) := box23072_14_gram115_leftRows.map Grid.ofRows
private theorem box23072_14_gram115_left_eq : splitChild? row23072Orientation.signs box23072_14_gram115_run32 0 0 0 5 (193216745072153) false = box23072_14_gram115_left := by decide +kernel

private def box23072_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram115_run32 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box23072_14_gram115_right : Option (Grid 12) := box23072_14_gram115_rightRows.map Grid.ofRows
private theorem box23072_14_gram115_right_eq : splitChild? row23072Orientation.signs box23072_14_gram115_run32 0 0 0 5 (193216745072153) true = box23072_14_gram115_right := by decide +kernel

private def box23072_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram115_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b1a271a26171baa187b7a4a1647164a86174614061b7217621a6b061b0b4906490b960b4607120716490b3a0726052a2b1a0b1b261b351b251b051762121505310))).map Grid.toRows)
private def box23072_14_gram116_run0 : Option (Grid 12) := box23072_14_gram116_run0Rows.map Grid.ofRows
private theorem box23072_14_gram116_run0_eq : (box23072_14_gram115_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b1a271a26171baa187b7a4a1647164a86174614061b7217621a6b061b0b4906490b960b4607120716490b3a0726052a2b1a0b1b261b351b251b051762121505310)) = box23072_14_gram116_run0 := by decide +kernel

private def box23072_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram116_run0.bind (run row23072Orientation.signs 3 0xb0a4a072a2b1))).map Grid.toRows)
private def box23072_14_gram116_run32 : Option (Grid 12) := box23072_14_gram116_run32Rows.map Grid.ofRows
private theorem box23072_14_gram116_run32_eq : (box23072_14_gram116_run0.bind (run row23072Orientation.signs 3 0xb0a4a072a2b1)) = box23072_14_gram116_run32 := by decide +kernel

private theorem box23072_14_gram116_run : box23072_14_gram115_left.bind (run row23072Orientation.signs 35 0xb0a4a072a2b1a271a26171baa187b7a4a1647164a86174614061b7217621a6b061b0b4906490b960b4607120716490b3a0726052a2b1a0b1b261b351b251b051762121505310) = box23072_14_gram116_run32 :=
  run_from_eq row23072Orientation.signs 32 3 0xb0a4a072a2b1a271a26171baa187b7a4a1647164a86174614061b7217621a6b061b0b4906490b960b4607120716490b3a0726052a2b1a0b1b261b351b251b051762121505310 box23072_14_gram116_run0_eq (box23072_14_gram116_run32_eq)

def box23072_14_gram116 : Tree 12 := .close 35 0xb0a4a072a2b1a271a26171baa187b7a4a1647164a86174614061b7217621a6b061b0b4906490b960b4607120716490b3a0726052a2b1a0b1b261b351b251b051762121505310
private theorem box23072_14_gram116_checked : box23072_14_gram116.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram116_run (by decide +kernel)

private def box23072_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram115_right.bind (run row23072Orientation.signs 32 0x70627641649074ba40b1b47174617641b721b4a0b4906490b96074baa087b7a47164706490b374614061b721762161b0b4906490b960b46074ba71baa187b7a4a16471646052a86174614061b721762161b0b4906490b960b46071207164805365b260527461b261b351b251b051762121505310))).map Grid.toRows)
private def box23072_14_gram117_run0 : Option (Grid 12) := box23072_14_gram117_run0Rows.map Grid.ofRows
private theorem box23072_14_gram117_run0_eq : (box23072_14_gram115_right.bind (run row23072Orientation.signs 32 0x70627641649074ba40b1b47174617641b721b4a0b4906490b96074baa087b7a47164706490b374614061b721762161b0b4906490b960b46074ba71baa187b7a4a16471646052a86174614061b721762161b0b4906490b960b46071207164805365b260527461b261b351b251b051762121505310)) = box23072_14_gram117_run0 := by decide +kernel

private def box23072_14_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram117_run0.bind (run row23072Orientation.signs 26 0x70627641649074ba40b1b47174617641b721b4a0b4906490b96074baa087b7a47164706490b374614061b721762161b0b4906490))).map Grid.toRows)
private def box23072_14_gram117_run32 : Option (Grid 12) := box23072_14_gram117_run32Rows.map Grid.ofRows
private theorem box23072_14_gram117_run32_eq : (box23072_14_gram117_run0.bind (run row23072Orientation.signs 26 0x70627641649074ba40b1b47174617641b721b4a0b4906490b96074baa087b7a47164706490b374614061b721762161b0b4906490)) = box23072_14_gram117_run32 := by decide +kernel

private theorem box23072_14_gram117_run : box23072_14_gram115_right.bind (run row23072Orientation.signs 58 0x70627641649074ba40b1b47174617641b721b4a0b4906490b96074baa087b7a47164706490b374614061b721762161b0b4906490b960b46074ba71baa187b7a4a16471646052a86174614061b721762161b0b4906490b960b46071207164805365b260527461b261b351b251b051762121505310) = box23072_14_gram117_run32 :=
  run_from_eq row23072Orientation.signs 32 26 0x70627641649074ba40b1b47174617641b721b4a0b4906490b96074baa087b7a47164706490b374614061b721762161b0b4906490b960b46074ba71baa187b7a4a16471646052a86174614061b721762161b0b4906490b960b46071207164805365b260527461b261b351b251b051762121505310 box23072_14_gram117_run0_eq (box23072_14_gram117_run32_eq)

def box23072_14_gram117 : Tree 12 := .close 58 0x70627641649074ba40b1b47174617641b721b4a0b4906490b96074baa087b7a47164706490b374614061b721762161b0b4906490b960b46074ba71baa187b7a4a16471646052a86174614061b721762161b0b4906490b960b46071207164805365b260527461b261b351b251b051762121505310
private theorem box23072_14_gram117_checked : box23072_14_gram117.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram115_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram117_run (by decide +kernel)

def box23072_14_gram115 : Tree 12 := .split 58 0x74baa187a164716465b174614061762161b0b4906490b96074ba7164605265b18671a86174614061762161b0b490649074baa1647164605265b14061762161b0b49064907164605265b174614061762161b0649074ba71baa164605286b165b161b0b4906490b960b72061b5605265b1b781b051 0 5 (193216745072153) box23072_14_gram116 box23072_14_gram117
private theorem box23072_14_gram115_checked : box23072_14_gram115.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram115_run box23072_14_gram115_left_eq box23072_14_gram115_right_eq box23072_14_gram116_checked box23072_14_gram117_checked

private def box23072_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram114_right.bind (run row23072Orientation.signs 32 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71ba61b5605265b1b7814061b05161b0))).map Grid.toRows)
private def box23072_14_gram118_run0 : Option (Grid 12) := box23072_14_gram118_run0Rows.map Grid.ofRows
private theorem box23072_14_gram118_run0_eq : (box23072_14_gram114_right.bind (run row23072Orientation.signs 32 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71ba61b5605265b1b7814061b05161b0)) = box23072_14_gram118_run0 := by decide +kernel

private def box23072_14_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram118_run0.bind (run row23072Orientation.signs 32 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0))).map Grid.toRows)
private def box23072_14_gram118_run32 : Option (Grid 12) := box23072_14_gram118_run32Rows.map Grid.ofRows
private theorem box23072_14_gram118_run32_eq : (box23072_14_gram118_run0.bind (run row23072Orientation.signs 32 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0)) = box23072_14_gram118_run32 := by decide +kernel

private def box23072_14_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram118_run32.bind (run row23072Orientation.signs 32 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba7164))).map Grid.toRows)
private def box23072_14_gram118_run64 : Option (Grid 12) := box23072_14_gram118_run64Rows.map Grid.ofRows
private theorem box23072_14_gram118_run64_eq : (box23072_14_gram118_run32.bind (run row23072Orientation.signs 32 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba7164)) = box23072_14_gram118_run64 := by decide +kernel

private def box23072_14_gram118_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram118_run64.bind (run row23072Orientation.signs 8 0x74ba70614061b7517621716474617621))).map Grid.toRows)
private def box23072_14_gram118_run96 : Option (Grid 12) := box23072_14_gram118_run96Rows.map Grid.ofRows
private theorem box23072_14_gram118_run96_eq : (box23072_14_gram118_run64.bind (run row23072Orientation.signs 8 0x74ba70614061b7517621716474617621)) = box23072_14_gram118_run96 := by decide +kernel

private theorem box23072_14_gram118_run : box23072_14_gram114_right.bind (run row23072Orientation.signs 104 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71ba61b5605265b1b7814061b05161b0) = box23072_14_gram118_run96 :=
  run_from_eq row23072Orientation.signs 32 72 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71ba61b5605265b1b7814061b05161b0 box23072_14_gram118_run0_eq (run_from_eq row23072Orientation.signs 32 40 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0 box23072_14_gram118_run32_eq (run_from_eq row23072Orientation.signs 32 8 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba7164 box23072_14_gram118_run64_eq (box23072_14_gram118_run96_eq)))

private def box23072_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram118_run96 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box23072_14_gram118_left : Option (Grid 12) := box23072_14_gram118_leftRows.map Grid.ofRows
private theorem box23072_14_gram118_left_eq : splitChild? row23072Orientation.signs box23072_14_gram118_run96 0 0 0 5 (193216745072153) false = box23072_14_gram118_left := by decide +kernel

private def box23072_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram118_run96 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box23072_14_gram118_right : Option (Grid 12) := box23072_14_gram118_rightRows.map Grid.ofRows
private theorem box23072_14_gram118_right_eq : splitChild? row23072Orientation.signs box23072_14_gram118_run96 0 0 0 5 (193216745072153) true = box23072_14_gram118_right := by decide +kernel

private def box23072_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram118_left.bind (run row23072Orientation.signs 3 0x764171607640))).map Grid.toRows)
private def box23072_14_gram119_run0 : Option (Grid 12) := box23072_14_gram119_run0Rows.map Grid.ofRows
private theorem box23072_14_gram119_run0_eq : (box23072_14_gram118_left.bind (run row23072Orientation.signs 3 0x764171607640)) = box23072_14_gram119_run0 := by decide +kernel

private theorem box23072_14_gram119_run : box23072_14_gram118_left.bind (run row23072Orientation.signs 3 0x764171607640) = box23072_14_gram119_run0 :=
  box23072_14_gram119_run0_eq

def box23072_14_gram119 : Tree 12 := .close 3 0x764171607640
private theorem box23072_14_gram119_checked : box23072_14_gram119.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram119_run (by decide +kernel)

private def box23072_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram118_right.bind (run row23072Orientation.signs 3 0x764171607640))).map Grid.toRows)
private def box23072_14_gram120_run0 : Option (Grid 12) := box23072_14_gram120_run0Rows.map Grid.ofRows
private theorem box23072_14_gram120_run0_eq : (box23072_14_gram118_right.bind (run row23072Orientation.signs 3 0x764171607640)) = box23072_14_gram120_run0 := by decide +kernel

private theorem box23072_14_gram120_run : box23072_14_gram118_right.bind (run row23072Orientation.signs 3 0x764171607640) = box23072_14_gram120_run0 :=
  box23072_14_gram120_run0_eq

def box23072_14_gram120 : Tree 12 := .close 3 0x764171607640
private theorem box23072_14_gram120_checked : box23072_14_gram120.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram120_run (by decide +kernel)

def box23072_14_gram118 : Tree 12 := .split 104 0x74ba70614061b751762171647461762161b0b490649074ba7164605265b174614061b751762161b0b490649074ba7164605265b17461b7517621649074ba71644061b751762161b0b490649074ba716474614061b751762174ba7164605265b17461b751762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71ba61b5605265b1b7814061b05161b0 0 5 (193216745072153) box23072_14_gram119 box23072_14_gram120
private theorem box23072_14_gram118_checked : box23072_14_gram118.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram118_run box23072_14_gram118_left_eq box23072_14_gram118_right_eq box23072_14_gram119_checked box23072_14_gram120_checked

def box23072_14_gram114 : Tree 12 := .split 16 0xa16461b0b4906490b960b7207120705376a260527032b261b051325021505310 1 11 (120686569490052) box23072_14_gram115 box23072_14_gram118
theorem box23072_14_gram114_checked : box23072_14_gram114.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram114_run box23072_14_gram114_left_eq box23072_14_gram114_right_eq box23072_14_gram115_checked box23072_14_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
