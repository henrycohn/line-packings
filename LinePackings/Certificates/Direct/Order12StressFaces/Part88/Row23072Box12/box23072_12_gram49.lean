module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram37_right.bind (run row23072Orientation.signs 5 0x61b5651061b561b0b051))).map Grid.toRows)
private def box23072_12_gram49_run0 : Option (Grid 12) := box23072_12_gram49_run0Rows.map Grid.ofRows
private theorem box23072_12_gram49_run0_eq : (box23072_12_gram37_right.bind (run row23072Orientation.signs 5 0x61b5651061b561b0b051)) = box23072_12_gram49_run0 := by decide +kernel

private theorem box23072_12_gram49_run : box23072_12_gram37_right.bind (run row23072Orientation.signs 5 0x61b5651061b561b0b051) = box23072_12_gram49_run0 :=
  box23072_12_gram49_run0_eq

private def box23072_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram49_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23072_12_gram49_left : Option (Grid 12) := box23072_12_gram49_leftRows.map Grid.ofRows
private theorem box23072_12_gram49_left_eq : splitChild? row23072Orientation.signs box23072_12_gram49_run0 0 0 0 5 (197849766060296) false = box23072_12_gram49_left := by decide +kernel

private def box23072_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram49_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23072_12_gram49_right : Option (Grid 12) := box23072_12_gram49_rightRows.map Grid.ofRows
private theorem box23072_12_gram49_right_eq : splitChild? row23072Orientation.signs box23072_12_gram49_run0 0 0 0 5 (197849766060296) true = box23072_12_gram49_right := by decide +kernel

private def box23072_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram49_left.bind (run row23072Orientation.signs 14 0xb4906490406161b06490b9607120705360527032b051325021505310))).map Grid.toRows)
private def box23072_12_gram50_run0 : Option (Grid 12) := box23072_12_gram50_run0Rows.map Grid.ofRows
private theorem box23072_12_gram50_run0_eq : (box23072_12_gram49_left.bind (run row23072Orientation.signs 14 0xb4906490406161b06490b9607120705360527032b051325021505310)) = box23072_12_gram50_run0 := by decide +kernel

private theorem box23072_12_gram50_run : box23072_12_gram49_left.bind (run row23072Orientation.signs 14 0xb4906490406161b06490b9607120705360527032b051325021505310) = box23072_12_gram50_run0 :=
  box23072_12_gram50_run0_eq

private def box23072_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram50_run0 0 0 1 11 (109600109298412) false).map Grid.toRows)
private def box23072_12_gram50_left : Option (Grid 12) := box23072_12_gram50_leftRows.map Grid.ofRows
private theorem box23072_12_gram50_left_eq : splitChild? row23072Orientation.signs box23072_12_gram50_run0 0 0 1 11 (109600109298412) false = box23072_12_gram50_left := by decide +kernel

private def box23072_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram50_run0 0 0 1 11 (109600109298412) true).map Grid.toRows)
private def box23072_12_gram50_right : Option (Grid 12) := box23072_12_gram50_rightRows.map Grid.ofRows
private theorem box23072_12_gram50_right_eq : splitChild? row23072Orientation.signs box23072_12_gram50_run0 0 0 1 11 (109600109298412) true = box23072_12_gram50_right := by decide +kernel

private def box23072_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram50_left.bind (run row23072Orientation.signs 29 0xa1b8a164a8b1a861b4906490a1877164605286b165b1a86174614061762161b074ba71baa164b490b960b72061b5738576a285b1b781b251b051))).map Grid.toRows)
private def box23072_12_gram51_run0 : Option (Grid 12) := box23072_12_gram51_run0Rows.map Grid.ofRows
private theorem box23072_12_gram51_run0_eq : (box23072_12_gram50_left.bind (run row23072Orientation.signs 29 0xa1b8a164a8b1a861b4906490a1877164605286b165b1a86174614061762161b074ba71baa164b490b960b72061b5738576a285b1b781b251b051)) = box23072_12_gram51_run0 := by decide +kernel

private theorem box23072_12_gram51_run : box23072_12_gram50_left.bind (run row23072Orientation.signs 29 0xa1b8a164a8b1a861b4906490a1877164605286b165b1a86174614061762161b074ba71baa164b490b960b72061b5738576a285b1b781b251b051) = box23072_12_gram51_run0 :=
  box23072_12_gram51_run0_eq

private def box23072_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram51_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box23072_12_gram51_left : Option (Grid 12) := box23072_12_gram51_leftRows.map Grid.ofRows
private theorem box23072_12_gram51_left_eq : splitChild? row23072Orientation.signs box23072_12_gram51_run0 0 0 0 5 (192479374126124) false = box23072_12_gram51_left := by decide +kernel

private def box23072_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram51_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box23072_12_gram51_right : Option (Grid 12) := box23072_12_gram51_rightRows.map Grid.ofRows
private theorem box23072_12_gram51_right_eq : splitChild? row23072Orientation.signs box23072_12_gram51_run0 0 0 0 5 (192479374126124) true = box23072_12_gram51_right := by decide +kernel

private def box23072_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram51_left.bind (run row23072Orientation.signs 32 0x764074ba70646052764242b140b17461b721762161b0b4a0b4906490b960712074ba71bab7a865b2a0726052b732a8b1a2b1a261b351b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram52_run0 : Option (Grid 12) := box23072_12_gram52_run0Rows.map Grid.ofRows
private theorem box23072_12_gram52_run0_eq : (box23072_12_gram51_left.bind (run row23072Orientation.signs 32 0x764074ba70646052764242b140b17461b721762161b0b4a0b4906490b960712074ba71bab7a865b2a0726052b732a8b1a2b1a261b351b251b051325021505310)) = box23072_12_gram52_run0 := by decide +kernel

private theorem box23072_12_gram52_run : box23072_12_gram51_left.bind (run row23072Orientation.signs 32 0x764074ba70646052764242b140b17461b721762161b0b4a0b4906490b960712074ba71bab7a865b2a0726052b732a8b1a2b1a261b351b251b051325021505310) = box23072_12_gram52_run0 :=
  box23072_12_gram52_run0_eq

def box23072_12_gram52 : Tree 12 := .close 32 0x764074ba70646052764242b140b17461b721762161b0b4a0b4906490b960712074ba71bab7a865b2a0726052b732a8b1a2b1a261b351b251b051325021505310
private theorem box23072_12_gram52_checked : box23072_12_gram52.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram52_run (by decide +kernel)

private def box23072_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram51_right.bind (run row23072Orientation.signs 30 0xb0a4a072a2b140b1a271a261b4a0b490a18771a4a164813240b174617621a6b0b4a0b4906490b9607120321082a7a0726052a2b1a0b1b251b0512150))).map Grid.toRows)
private def box23072_12_gram53_run0 : Option (Grid 12) := box23072_12_gram53_run0Rows.map Grid.ofRows
private theorem box23072_12_gram53_run0_eq : (box23072_12_gram51_right.bind (run row23072Orientation.signs 30 0xb0a4a072a2b140b1a271a261b4a0b490a18771a4a164813240b174617621a6b0b4a0b4906490b9607120321082a7a0726052a2b1a0b1b251b0512150)) = box23072_12_gram53_run0 := by decide +kernel

private theorem box23072_12_gram53_run : box23072_12_gram51_right.bind (run row23072Orientation.signs 30 0xb0a4a072a2b140b1a271a261b4a0b490a18771a4a164813240b174617621a6b0b4a0b4906490b9607120321082a7a0726052a2b1a0b1b251b0512150) = box23072_12_gram53_run0 :=
  box23072_12_gram53_run0_eq

def box23072_12_gram53 : Tree 12 := .close 30 0xb0a4a072a2b140b1a271a261b4a0b490a18771a4a164813240b174617621a6b0b4a0b4906490b9607120321082a7a0726052a2b1a0b1b251b0512150
private theorem box23072_12_gram53_checked : box23072_12_gram53.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram53_run (by decide +kernel)

def box23072_12_gram51 : Tree 12 := .split 29 0xa1b8a164a8b1a861b4906490a1877164605286b165b1a86174614061762161b074ba71baa164b490b960b72061b5738576a285b1b781b251b051 0 5 (192479374126124) box23072_12_gram52 box23072_12_gram53
private theorem box23072_12_gram51_checked : box23072_12_gram51.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram51_run box23072_12_gram51_left_eq box23072_12_gram51_right_eq box23072_12_gram52_checked box23072_12_gram53_checked

private def box23072_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram50_right.bind (run row23072Orientation.signs 32 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074baa1647164605265b1867174614061762161b0b490649074ba7164605265b17461406161b0b4906490b96074ba61b576a2605265b1a2b1b7814061b251b05161b0))).map Grid.toRows)
private def box23072_12_gram54_run0 : Option (Grid 12) := box23072_12_gram54_run0Rows.map Grid.ofRows
private theorem box23072_12_gram54_run0_eq : (box23072_12_gram50_right.bind (run row23072Orientation.signs 32 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074baa1647164605265b1867174614061762161b0b490649074ba7164605265b17461406161b0b4906490b96074ba61b576a2605265b1a2b1b7814061b251b05161b0)) = box23072_12_gram54_run0 := by decide +kernel

private def box23072_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram54_run0.bind (run row23072Orientation.signs 32 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074ba))).map Grid.toRows)
private def box23072_12_gram54_run32 : Option (Grid 12) := box23072_12_gram54_run32Rows.map Grid.ofRows
private theorem box23072_12_gram54_run32_eq : (box23072_12_gram54_run0.bind (run row23072Orientation.signs 32 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074ba)) = box23072_12_gram54_run32 := by decide +kernel

private def box23072_12_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram54_run32.bind (run row23072Orientation.signs 8 0x764074ba40b1b4a1b751705171baa187))).map Grid.toRows)
private def box23072_12_gram54_run64 : Option (Grid 12) := box23072_12_gram54_run64Rows.map Grid.ofRows
private theorem box23072_12_gram54_run64_eq : (box23072_12_gram54_run32.bind (run row23072Orientation.signs 8 0x764074ba40b1b4a1b751705171baa187)) = box23072_12_gram54_run64 := by decide +kernel

private theorem box23072_12_gram54_run : box23072_12_gram50_right.bind (run row23072Orientation.signs 72 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074baa1647164605265b1867174614061762161b0b490649074ba7164605265b17461406161b0b4906490b96074ba61b576a2605265b1a2b1b7814061b251b05161b0) = box23072_12_gram54_run64 :=
  run_from_eq row23072Orientation.signs 32 40 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074baa1647164605265b1867174614061762161b0b490649074ba7164605265b17461406161b0b4906490b96074ba61b576a2605265b1a2b1b7814061b251b05161b0 box23072_12_gram54_run0_eq (run_from_eq row23072Orientation.signs 32 8 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074ba box23072_12_gram54_run32_eq (box23072_12_gram54_run64_eq))

def box23072_12_gram54 : Tree 12 := .close 72 0x764074ba40b1b4a1b751705171baa187b7a4a1647164b4a17461b7517621b490649074ba71baa187b7a471a4605265b1b4a174614061b751762174baa187a1647164a8617461762161b0b490649074baa1647164605265b1867174614061762161b0b490649074ba7164605265b17461406161b0b4906490b96074ba61b576a2605265b1a2b1b7814061b251b05161b0
private theorem box23072_12_gram54_checked : box23072_12_gram54.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram54_run (by decide +kernel)

def box23072_12_gram50 : Tree 12 := .split 14 0xb4906490406161b06490b9607120705360527032b051325021505310 1 11 (109600109298412) box23072_12_gram51 box23072_12_gram54
private theorem box23072_12_gram50_checked : box23072_12_gram50.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram50_run box23072_12_gram50_left_eq box23072_12_gram50_right_eq box23072_12_gram51_checked box23072_12_gram54_checked

private def box23072_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram49_right.bind (run row23072Orientation.signs 10 0xa164a194867191b0b96071207032b05121505310))).map Grid.toRows)
private def box23072_12_gram55_run0 : Option (Grid 12) := box23072_12_gram55_run0Rows.map Grid.ofRows
private theorem box23072_12_gram55_run0_eq : (box23072_12_gram49_right.bind (run row23072Orientation.signs 10 0xa164a194867191b0b96071207032b05121505310)) = box23072_12_gram55_run0 := by decide +kernel

private theorem box23072_12_gram55_run : box23072_12_gram49_right.bind (run row23072Orientation.signs 10 0xa164a194867191b0b96071207032b05121505310) = box23072_12_gram55_run0 :=
  box23072_12_gram55_run0_eq

private def box23072_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram55_run0 0 0 1 11 (109600109298412) false).map Grid.toRows)
private def box23072_12_gram55_left : Option (Grid 12) := box23072_12_gram55_leftRows.map Grid.ofRows
private theorem box23072_12_gram55_left_eq : splitChild? row23072Orientation.signs box23072_12_gram55_run0 0 0 1 11 (109600109298412) false = box23072_12_gram55_left := by decide +kernel

private def box23072_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram55_run0 0 0 1 11 (109600109298412) true).map Grid.toRows)
private def box23072_12_gram55_right : Option (Grid 12) := box23072_12_gram55_rightRows.map Grid.ofRows
private theorem box23072_12_gram55_right_eq : splitChild? row23072Orientation.signs box23072_12_gram55_run0 0 0 1 11 (109600109298412) true = box23072_12_gram55_right := by decide +kernel

private def box23072_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram55_left.bind (run row23072Orientation.signs 15 0xa86154b1b490b460a3b8a16440b1a861b490b960b46061b586b1b351b051))).map Grid.toRows)
private def box23072_12_gram56_run0 : Option (Grid 12) := box23072_12_gram56_run0Rows.map Grid.ofRows
private theorem box23072_12_gram56_run0_eq : (box23072_12_gram55_left.bind (run row23072Orientation.signs 15 0xa86154b1b490b460a3b8a16440b1a861b490b960b46061b586b1b351b051)) = box23072_12_gram56_run0 := by decide +kernel

private theorem box23072_12_gram56_run : box23072_12_gram55_left.bind (run row23072Orientation.signs 15 0xa86154b1b490b460a3b8a16440b1a861b490b960b46061b586b1b351b051) = box23072_12_gram56_run0 :=
  box23072_12_gram56_run0_eq

private def box23072_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram56_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box23072_12_gram56_left : Option (Grid 12) := box23072_12_gram56_leftRows.map Grid.ofRows
private theorem box23072_12_gram56_left_eq : splitChild? row23072Orientation.signs box23072_12_gram56_run0 0 0 0 5 (203220157994468) false = box23072_12_gram56_left := by decide +kernel

private def box23072_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram56_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box23072_12_gram56_right : Option (Grid 12) := box23072_12_gram56_rightRows.map Grid.ofRows
private theorem box23072_12_gram56_right_eq : splitChild? row23072Orientation.signs box23072_12_gram56_run0 0 0 0 5 (203220157994468) true = box23072_12_gram56_right := by decide +kernel

private def box23072_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram56_left.bind (run row23072Orientation.signs 32 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71baa164a0b36052a13254b140b1b781a3b061b0b4a0b4906490b960b72071203210a3b8a2b3a0b38153805365b260527032a0b140b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram57_run0 : Option (Grid 12) := box23072_12_gram57_run0Rows.map Grid.ofRows
private theorem box23072_12_gram57_run0_eq : (box23072_12_gram56_left.bind (run row23072Orientation.signs 32 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71baa164a0b36052a13254b140b1b781a3b061b0b4a0b4906490b960b72071203210a3b8a2b3a0b38153805365b260527032a0b140b1b351b251b051325021505310)) = box23072_12_gram57_run0 := by decide +kernel

private def box23072_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram57_run0.bind (run row23072Orientation.signs 32 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71ba))).map Grid.toRows)
private def box23072_12_gram57_run32 : Option (Grid 12) := box23072_12_gram57_run32Rows.map Grid.ofRows
private theorem box23072_12_gram57_run32_eq : (box23072_12_gram57_run0.bind (run row23072Orientation.signs 32 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71ba)) = box23072_12_gram57_run32 := by decide +kernel

private def box23072_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram57_run32.bind (run row23072Orientation.signs 6 0xb0a4a072a271a187a1b471a4))).map Grid.toRows)
private def box23072_12_gram57_run64 : Option (Grid 12) := box23072_12_gram57_run64Rows.map Grid.ofRows
private theorem box23072_12_gram57_run64_eq : (box23072_12_gram57_run32.bind (run row23072Orientation.signs 6 0xb0a4a072a271a187a1b471a4)) = box23072_12_gram57_run64 := by decide +kernel

private theorem box23072_12_gram57_run : box23072_12_gram56_left.bind (run row23072Orientation.signs 70 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71baa164a0b36052a13254b140b1b781a3b061b0b4a0b4906490b960b72071203210a3b8a2b3a0b38153805365b260527032a0b140b1b351b251b051325021505310) = box23072_12_gram57_run64 :=
  run_from_eq row23072Orientation.signs 32 38 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71baa164a0b36052a13254b140b1b781a3b061b0b4a0b4906490b960b72071203210a3b8a2b3a0b38153805365b260527032a0b140b1b351b251b051325021505310 box23072_12_gram57_run0_eq (run_from_eq row23072Orientation.signs 32 6 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71ba box23072_12_gram57_run32_eq (box23072_12_gram57_run64_eq))

def box23072_12_gram57 : Tree 12 := .close 70 0xb0a4a072a271a187a1b471a4a164a2538153a5b185b140b17461a341a6b0b4a0b490649074ba43baa187a087a16471647064a0b140b1746143517621a6b061b0b4a0b4906490b96074ba71baa164a0b36052a13254b140b1b781a3b061b0b4a0b4906490b960b72071203210a3b8a2b3a0b38153805365b260527032a0b140b1b351b251b051325021505310
private theorem box23072_12_gram57_checked : box23072_12_gram57.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram57_run (by decide +kernel)

private def box23072_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram56_right.bind (run row23072Orientation.signs 32 0xa53232a1a271a531a231a18771a4a194a9b3b9a391a37461a341762164b0b4a0a94074ba43ba71baa1b891a4a164a354a9b3a0b38153a132a5b154b140b1b781a6b0a3b0a1b091b061b0b4a0b4906490b960b72071203210a3b885b3a2b3a0b381537032a2b1a0b140b1b3514351b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram58_run0 : Option (Grid 12) := box23072_12_gram58_run0Rows.map Grid.ofRows
private theorem box23072_12_gram58_run0_eq : (box23072_12_gram56_right.bind (run row23072Orientation.signs 32 0xa53232a1a271a531a231a18771a4a194a9b3b9a391a37461a341762164b0b4a0a94074ba43ba71baa1b891a4a164a354a9b3a0b38153a132a5b154b140b1b781a6b0a3b0a1b091b061b0b4a0b4906490b960b72071203210a3b885b3a2b3a0b381537032a2b1a0b140b1b3514351b251b051325021505310)) = box23072_12_gram58_run0 := by decide +kernel

private def box23072_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram58_run0.bind (run row23072Orientation.signs 28 0xa53232a1a271a531a231a18771a4a194a9b3b9a391a37461a341762164b0b4a0a94074ba43ba71baa1b891a4a164a354a9b3a0b38153a132))).map Grid.toRows)
private def box23072_12_gram58_run32 : Option (Grid 12) := box23072_12_gram58_run32Rows.map Grid.ofRows
private theorem box23072_12_gram58_run32_eq : (box23072_12_gram58_run0.bind (run row23072Orientation.signs 28 0xa53232a1a271a531a231a18771a4a194a9b3b9a391a37461a341762164b0b4a0a94074ba43ba71baa1b891a4a164a354a9b3a0b38153a132)) = box23072_12_gram58_run32 := by decide +kernel

private theorem box23072_12_gram58_run : box23072_12_gram56_right.bind (run row23072Orientation.signs 60 0xa53232a1a271a531a231a18771a4a194a9b3b9a391a37461a341762164b0b4a0a94074ba43ba71baa1b891a4a164a354a9b3a0b38153a132a5b154b140b1b781a6b0a3b0a1b091b061b0b4a0b4906490b960b72071203210a3b885b3a2b3a0b381537032a2b1a0b140b1b3514351b251b051325021505310) = box23072_12_gram58_run32 :=
  run_from_eq row23072Orientation.signs 32 28 0xa53232a1a271a531a231a18771a4a194a9b3b9a391a37461a341762164b0b4a0a94074ba43ba71baa1b891a4a164a354a9b3a0b38153a132a5b154b140b1b781a6b0a3b0a1b091b061b0b4a0b4906490b960b72071203210a3b885b3a2b3a0b381537032a2b1a0b140b1b3514351b251b051325021505310 box23072_12_gram58_run0_eq (box23072_12_gram58_run32_eq)

def box23072_12_gram58 : Tree 12 := .close 60 0xa53232a1a271a531a231a18771a4a194a9b3b9a391a37461a341762164b0b4a0a94074ba43ba71baa1b891a4a164a354a9b3a0b38153a132a5b154b140b1b781a6b0a3b0a1b091b061b0b4a0b4906490b960b72071203210a3b885b3a2b3a0b381537032a2b1a0b140b1b3514351b251b051325021505310
private theorem box23072_12_gram58_checked : box23072_12_gram58.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram58_run (by decide +kernel)

def box23072_12_gram56 : Tree 12 := .split 15 0xa86154b1b490b460a3b8a16440b1a861b490b960b46061b586b1b351b051 0 5 (203220157994468) box23072_12_gram57 box23072_12_gram58
private theorem box23072_12_gram56_checked : box23072_12_gram56.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram56_run box23072_12_gram56_left_eq box23072_12_gram56_right_eq box23072_12_gram57_checked box23072_12_gram58_checked

private def box23072_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram55_right.bind (run row23072Orientation.signs 17 0xa16440b1b490b460a3b840b1a86161b0b490b960b46061b586b18671b351b05161b0))).map Grid.toRows)
private def box23072_12_gram59_run0 : Option (Grid 12) := box23072_12_gram59_run0Rows.map Grid.ofRows
private theorem box23072_12_gram59_run0_eq : (box23072_12_gram55_right.bind (run row23072Orientation.signs 17 0xa16440b1b490b460a3b840b1a86161b0b490b960b46061b586b18671b351b05161b0)) = box23072_12_gram59_run0 := by decide +kernel

private theorem box23072_12_gram59_run : box23072_12_gram55_right.bind (run row23072Orientation.signs 17 0xa16440b1b490b460a3b840b1a86161b0b490b960b46061b586b18671b351b05161b0) = box23072_12_gram59_run0 :=
  box23072_12_gram59_run0_eq

private def box23072_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram59_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box23072_12_gram59_left : Option (Grid 12) := box23072_12_gram59_leftRows.map Grid.ofRows
private theorem box23072_12_gram59_left_eq : splitChild? row23072Orientation.signs box23072_12_gram59_run0 0 0 0 5 (203220157994468) false = box23072_12_gram59_left := by decide +kernel

private def box23072_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram59_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box23072_12_gram59_right : Option (Grid 12) := box23072_12_gram59_rightRows.map Grid.ofRows
private theorem box23072_12_gram59_right_eq : splitChild? row23072Orientation.signs box23072_12_gram59_run0 0 0 0 5 (203220157994468) true = box23072_12_gram59_right := by decide +kernel

private def box23072_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram59_left.bind (run row23072Orientation.signs 32 0x764074ba40b1b4a1b751b4906490a187a164716440b17461762161b0b4a06490b96074ba71baa164a0b36052a13240b1b781a3b0b4906490b960b460b7207120a3b8a2b3815365b260527032b351b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram60_run0 : Option (Grid 12) := box23072_12_gram60_run0Rows.map Grid.ofRows
private theorem box23072_12_gram60_run0_eq : (box23072_12_gram59_left.bind (run row23072Orientation.signs 32 0x764074ba40b1b4a1b751b4906490a187a164716440b17461762161b0b4a06490b96074ba71baa164a0b36052a13240b1b781a3b0b4906490b960b460b7207120a3b8a2b3815365b260527032b351b251b051325021505310)) = box23072_12_gram60_run0 := by decide +kernel

private def box23072_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram60_run0.bind (run row23072Orientation.signs 12 0x764074ba40b1b4a1b751b4906490a187a164716440b17461))).map Grid.toRows)
private def box23072_12_gram60_run32 : Option (Grid 12) := box23072_12_gram60_run32Rows.map Grid.ofRows
private theorem box23072_12_gram60_run32_eq : (box23072_12_gram60_run0.bind (run row23072Orientation.signs 12 0x764074ba40b1b4a1b751b4906490a187a164716440b17461)) = box23072_12_gram60_run32 := by decide +kernel

private theorem box23072_12_gram60_run : box23072_12_gram59_left.bind (run row23072Orientation.signs 44 0x764074ba40b1b4a1b751b4906490a187a164716440b17461762161b0b4a06490b96074ba71baa164a0b36052a13240b1b781a3b0b4906490b960b460b7207120a3b8a2b3815365b260527032b351b251b051325021505310) = box23072_12_gram60_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0x764074ba40b1b4a1b751b4906490a187a164716440b17461762161b0b4a06490b96074ba71baa164a0b36052a13240b1b781a3b0b4906490b960b460b7207120a3b8a2b3815365b260527032b351b251b051325021505310 box23072_12_gram60_run0_eq (box23072_12_gram60_run32_eq)

def box23072_12_gram60 : Tree 12 := .close 44 0x764074ba40b1b4a1b751b4906490a187a164716440b17461762161b0b4a06490b96074ba71baa164a0b36052a13240b1b781a3b0b4906490b960b460b7207120a3b8a2b3815365b260527032b351b251b051325021505310
private theorem box23072_12_gram60_checked : box23072_12_gram60.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram60_run (by decide +kernel)

private def box23072_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram59_right.bind (run row23072Orientation.signs 32 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052a5b154b140b1b781a3b0b4a0b4906490b960b72071203210a3b8a1b57385a5b385b3a2b3a0b3b2538153805365b27032a0b140b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_12_gram61_run0 : Option (Grid 12) := box23072_12_gram61_run0Rows.map Grid.ofRows
private theorem box23072_12_gram61_run0_eq : (box23072_12_gram59_right.bind (run row23072Orientation.signs 32 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052a5b154b140b1b781a3b0b4a0b4906490b960b72071203210a3b8a1b57385a5b385b3a2b3a0b3b2538153805365b27032a0b140b1b351b251b051325021505310)) = box23072_12_gram61_run0 := by decide +kernel

private def box23072_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram61_run0.bind (run row23072Orientation.signs 32 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052))).map Grid.toRows)
private def box23072_12_gram61_run32 : Option (Grid 12) := box23072_12_gram61_run32Rows.map Grid.ofRows
private theorem box23072_12_gram61_run32_eq : (box23072_12_gram61_run0.bind (run row23072Orientation.signs 32 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052)) = box23072_12_gram61_run32 := by decide +kernel

private def box23072_12_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram61_run32.bind (run row23072Orientation.signs 15 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087))).map Grid.toRows)
private def box23072_12_gram61_run64 : Option (Grid 12) := box23072_12_gram61_run64Rows.map Grid.ofRows
private theorem box23072_12_gram61_run64_eq : (box23072_12_gram61_run32.bind (run row23072Orientation.signs 15 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087)) = box23072_12_gram61_run64 := by decide +kernel

private theorem box23072_12_gram61_run : box23072_12_gram59_right.bind (run row23072Orientation.signs 79 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052a5b154b140b1b781a3b0b4a0b4906490b960b72071203210a3b8a1b57385a5b385b3a2b3a0b3b2538153805365b27032a0b140b1b351b251b051325021505310) = box23072_12_gram61_run64 :=
  run_from_eq row23072Orientation.signs 32 47 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052a5b154b140b1b781a3b0b4a0b4906490b960b72071203210a3b8a1b57385a5b385b3a2b3a0b3b2538153805365b27032a0b140b1b351b251b051325021505310 box23072_12_gram61_run0_eq (run_from_eq row23072Orientation.signs 32 15 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052 box23072_12_gram61_run32_eq (box23072_12_gram61_run64_eq))

def box23072_12_gram61 : Tree 12 := .close 79 0xa19691a4a194a9b3b9a3a132a2b1a271a341a6b0b960a94043baa187a087a1b471a4a1647064a3546052a5b154b1a0b140b1746143517621a6b064b091b061b0b4a0b4906490b96074ba71baa1b8a164a8b3a0b3a273a853815365b26052a5b154b140b1b781a3b0b4a0b4906490b960b72071203210a3b8a1b57385a5b385b3a2b3a0b3b2538153805365b27032a0b140b1b351b251b051325021505310
private theorem box23072_12_gram61_checked : box23072_12_gram61.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram61_run (by decide +kernel)

def box23072_12_gram59 : Tree 12 := .split 17 0xa16440b1b490b460a3b840b1a86161b0b490b960b46061b586b18671b351b05161b0 0 5 (203220157994468) box23072_12_gram60 box23072_12_gram61
private theorem box23072_12_gram59_checked : box23072_12_gram59.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram59_run box23072_12_gram59_left_eq box23072_12_gram59_right_eq box23072_12_gram60_checked box23072_12_gram61_checked

def box23072_12_gram55 : Tree 12 := .split 10 0xa164a194867191b0b96071207032b05121505310 1 11 (109600109298412) box23072_12_gram56 box23072_12_gram59
private theorem box23072_12_gram55_checked : box23072_12_gram55.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram55_run box23072_12_gram55_left_eq box23072_12_gram55_right_eq box23072_12_gram56_checked box23072_12_gram59_checked

def box23072_12_gram49 : Tree 12 := .split 5 0x61b5651061b561b0b051 0 5 (197849766060296) box23072_12_gram50 box23072_12_gram55
theorem box23072_12_gram49_checked : box23072_12_gram49.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram49_run box23072_12_gram49_left_eq box23072_12_gram49_right_eq box23072_12_gram50_checked box23072_12_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
