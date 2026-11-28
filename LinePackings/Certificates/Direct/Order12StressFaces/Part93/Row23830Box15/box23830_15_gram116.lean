module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15.Bounds

/-! # Gram checks for row 23830 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram115_left.bind (run row23830Orientation.signs 3 0xb690b0518051))).map Grid.toRows)
private def box23830_15_gram116_run0 : Option (Grid 12) := box23830_15_gram116_run0Rows.map Grid.ofRows
private theorem box23830_15_gram116_run0_eq : (box23830_15_gram115_left.bind (run row23830Orientation.signs 3 0xb690b0518051)) = box23830_15_gram116_run0 := by decide +kernel

private theorem box23830_15_gram116_run : box23830_15_gram115_left.bind (run row23830Orientation.signs 3 0xb690b0518051) = box23830_15_gram116_run0 :=
  box23830_15_gram116_run0_eq

private def box23830_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram116_run0 0 0 1 11 (134990265392419) false).map Grid.toRows)
private def box23830_15_gram116_left : Option (Grid 12) := box23830_15_gram116_leftRows.map Grid.ofRows
private theorem box23830_15_gram116_left_eq : splitChild? row23830Orientation.signs box23830_15_gram116_run0 0 0 1 11 (134990265392419) false = box23830_15_gram116_left := by decide +kernel

private def box23830_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram116_run0 0 0 1 11 (134990265392419) true).map Grid.toRows)
private def box23830_15_gram116_right : Option (Grid 12) := box23830_15_gram116_rightRows.map Grid.ofRows
private theorem box23830_15_gram116_right_eq : splitChild? row23830Orientation.signs box23830_15_gram116_run0 0 0 1 11 (134990265392419) true = box23830_15_gram116_right := by decide +kernel

private def box23830_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram116_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_15_gram117_run0 : Option (Grid 12) := box23830_15_gram117_run0Rows.map Grid.ofRows
private theorem box23830_15_gram117_run0_eq : (box23830_15_gram116_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_15_gram117_run0 := by decide +kernel

private theorem box23830_15_gram117_run : box23830_15_gram116_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_15_gram117_run0 :=
  box23830_15_gram117_run0_eq

private def box23830_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram117_run0 0 0 0 5 (177467398948010) false).map Grid.toRows)
private def box23830_15_gram117_left : Option (Grid 12) := box23830_15_gram117_leftRows.map Grid.ofRows
private theorem box23830_15_gram117_left_eq : splitChild? row23830Orientation.signs box23830_15_gram117_run0 0 0 0 5 (177467398948010) false = box23830_15_gram117_left := by decide +kernel

private def box23830_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram117_run0 0 0 0 5 (177467398948010) true).map Grid.toRows)
private def box23830_15_gram117_right : Option (Grid 12) := box23830_15_gram117_rightRows.map Grid.ofRows
private theorem box23830_15_gram117_right_eq : splitChild? row23830Orientation.signs box23830_15_gram117_run0 0 0 0 5 (177467398948010) true = box23830_15_gram117_right := by decide +kernel

private def box23830_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram117_left.bind (run row23830Orientation.signs 26 0x9283825332107385a3727532213032107385a243a372753270324251213032107385a39494b0213032104351b051405121505310))).map Grid.toRows)
private def box23830_15_gram118_run0 : Option (Grid 12) := box23830_15_gram118_run0Rows.map Grid.ofRows
private theorem box23830_15_gram118_run0_eq : (box23830_15_gram117_left.bind (run row23830Orientation.signs 26 0x9283825332107385a3727532213032107385a243a372753270324251213032107385a39494b0213032104351b051405121505310)) = box23830_15_gram118_run0 := by decide +kernel

private theorem box23830_15_gram118_run : box23830_15_gram117_left.bind (run row23830Orientation.signs 26 0x9283825332107385a3727532213032107385a243a372753270324251213032107385a39494b0213032104351b051405121505310) = box23830_15_gram118_run0 :=
  box23830_15_gram118_run0_eq

private def box23830_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram118_run0 0 0 1 11 (124478876048537) false).map Grid.toRows)
private def box23830_15_gram118_left : Option (Grid 12) := box23830_15_gram118_leftRows.map Grid.ofRows
private theorem box23830_15_gram118_left_eq : splitChild? row23830Orientation.signs box23830_15_gram118_run0 0 0 1 11 (124478876048537) false = box23830_15_gram118_left := by decide +kernel

private def box23830_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram118_run0 0 0 1 11 (124478876048537) true).map Grid.toRows)
private def box23830_15_gram118_right : Option (Grid 12) := box23830_15_gram118_rightRows.map Grid.ofRows
private theorem box23830_15_gram118_right_eq : splitChild? row23830Orientation.signs box23830_15_gram118_run0 0 0 1 11 (124478876048537) true = box23830_15_gram118_right := by decide +kernel

private def box23830_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram118_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a962924092a642a6a296a243a37264a0a940a296a072a940a296a243a372a072a940a296a243a372a072a940a243a372a07294b064b0b690a2439043a372435142514051a24354b142b1b251b051))).map Grid.toRows)
private def box23830_15_gram119_run0 : Option (Grid 12) := box23830_15_gram119_run0Rows.map Grid.ofRows
private theorem box23830_15_gram119_run0_eq : (box23830_15_gram118_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a962924092a642a6a296a243a37264a0a940a296a072a940a296a243a372a072a940a296a243a372a072a940a243a372a07294b064b0b690a2439043a372435142514051a24354b142b1b251b051)) = box23830_15_gram119_run0 := by decide +kernel

private def box23830_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram119_run0.bind (run row23830Orientation.signs 10 0x60a4a094a072a962924092a642a6a296a243a372))).map Grid.toRows)
private def box23830_15_gram119_run32 : Option (Grid 12) := box23830_15_gram119_run32Rows.map Grid.ofRows
private theorem box23830_15_gram119_run32_eq : (box23830_15_gram119_run0.bind (run row23830Orientation.signs 10 0x60a4a094a072a962924092a642a6a296a243a372)) = box23830_15_gram119_run32 := by decide +kernel

private theorem box23830_15_gram119_run : box23830_15_gram118_left.bind (run row23830Orientation.signs 42 0x60a4a094a072a962924092a642a6a296a243a37264a0a940a296a072a940a296a243a372a072a940a296a243a372a072a940a243a372a07294b064b0b690a2439043a372435142514051a24354b142b1b251b051) = box23830_15_gram119_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x60a4a094a072a962924092a642a6a296a243a37264a0a940a296a072a940a296a243a372a072a940a296a243a372a072a940a243a372a07294b064b0b690a2439043a372435142514051a24354b142b1b251b051 box23830_15_gram119_run0_eq (box23830_15_gram119_run32_eq)

def box23830_15_gram119 : Tree 12 := .close 42 0x60a4a094a072a962924092a642a6a296a243a37264a0a940a296a072a940a296a243a372a072a940a296a243a372a072a940a243a372a07294b064b0b690a2439043a372435142514051a24354b142b1b251b051
private theorem box23830_15_gram119_checked : box23830_15_gram119.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram119_run (by decide +kernel)

private def box23830_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram118_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264b064a0b690a296a24360b2a372a07264b0b690a940a24360b2a372a07294b0b6904390a394a24360b243514251405142b0b690439054b190b1b251b051))).map Grid.toRows)
private def box23830_15_gram120_run0 : Option (Grid 12) := box23830_15_gram120_run0Rows.map Grid.ofRows
private theorem box23830_15_gram120_run0_eq : (box23830_15_gram118_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264b064a0b690a296a24360b2a372a07264b0b690a940a24360b2a372a07294b0b6904390a394a24360b243514251405142b0b690439054b190b1b251b051)) = box23830_15_gram120_run0 := by decide +kernel

private def box23830_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram120_run0.bind (run row23830Orientation.signs 3 0x60a4a094a964))).map Grid.toRows)
private def box23830_15_gram120_run32 : Option (Grid 12) := box23830_15_gram120_run32Rows.map Grid.ofRows
private theorem box23830_15_gram120_run32_eq : (box23830_15_gram120_run0.bind (run row23830Orientation.signs 3 0x60a4a094a964)) = box23830_15_gram120_run32 := by decide +kernel

private theorem box23830_15_gram120_run : box23830_15_gram118_right.bind (run row23830Orientation.signs 35 0x60a4a094a964a07264b064a0b690a296a24360b2a372a07264b0b690a940a24360b2a372a07294b0b6904390a394a24360b243514251405142b0b690439054b190b1b251b051) = box23830_15_gram120_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x60a4a094a964a07264b064a0b690a296a24360b2a372a07264b0b690a940a24360b2a372a07294b0b6904390a394a24360b243514251405142b0b690439054b190b1b251b051 box23830_15_gram120_run0_eq (box23830_15_gram120_run32_eq)

def box23830_15_gram120 : Tree 12 := .close 35 0x60a4a094a964a07264b064a0b690a296a24360b2a372a07264b0b690a940a24360b2a372a07294b0b6904390a394a24360b243514251405142b0b690439054b190b1b251b051
private theorem box23830_15_gram120_checked : box23830_15_gram120.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram120_run (by decide +kernel)

def box23830_15_gram118 : Tree 12 := .split 26 0x9283825332107385a3727532213032107385a243a372753270324251213032107385a39494b0213032104351b051405121505310 1 11 (124478876048537) box23830_15_gram119 box23830_15_gram120
private theorem box23830_15_gram118_checked : box23830_15_gram118.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram118_run box23830_15_gram118_left_eq box23830_15_gram118_right_eq box23830_15_gram119_checked box23830_15_gram120_checked

private def box23830_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram117_right.bind (run row23830Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23830_15_gram121_run0 : Option (Grid 12) := box23830_15_gram121_run0Rows.map Grid.ofRows
private theorem box23830_15_gram121_run0_eq : (box23830_15_gram117_right.bind (run row23830Orientation.signs 4 0x3210738521505310)) = box23830_15_gram121_run0 := by decide +kernel

private theorem box23830_15_gram121_run : box23830_15_gram117_right.bind (run row23830Orientation.signs 4 0x3210738521505310) = box23830_15_gram121_run0 :=
  box23830_15_gram121_run0_eq

private def box23830_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram121_run0 0 0 1 11 (124478876048537) false).map Grid.toRows)
private def box23830_15_gram121_left : Option (Grid 12) := box23830_15_gram121_leftRows.map Grid.ofRows
private theorem box23830_15_gram121_left_eq : splitChild? row23830Orientation.signs box23830_15_gram121_run0 0 0 1 11 (124478876048537) false = box23830_15_gram121_left := by decide +kernel

private def box23830_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram121_run0 0 0 1 11 (124478876048537) true).map Grid.toRows)
private def box23830_15_gram121_right : Option (Grid 12) := box23830_15_gram121_rightRows.map Grid.ofRows
private theorem box23830_15_gram121_right_eq : splitChild? row23830Orientation.signs box23830_15_gram121_run0 0 0 1 11 (124478876048537) true = box23830_15_gram121_right := by decide +kernel

private def box23830_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram121_left.bind (run row23830Orientation.signs 9 0xa243a372a243a394a37243514251405154b1))).map Grid.toRows)
private def box23830_15_gram122_run0 : Option (Grid 12) := box23830_15_gram122_run0Rows.map Grid.ofRows
private theorem box23830_15_gram122_run0_eq : (box23830_15_gram121_left.bind (run row23830Orientation.signs 9 0xa243a372a243a394a37243514251405154b1)) = box23830_15_gram122_run0 := by decide +kernel

private theorem box23830_15_gram122_run : box23830_15_gram121_left.bind (run row23830Orientation.signs 9 0xa243a372a243a394a37243514251405154b1) = box23830_15_gram122_run0 :=
  box23830_15_gram122_run0_eq

private def box23830_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram122_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23830_15_gram122_left : Option (Grid 12) := box23830_15_gram122_leftRows.map Grid.ofRows
private theorem box23830_15_gram122_left_eq : splitChild? row23830Orientation.signs box23830_15_gram122_run0 0 0 0 5 (182839308731581) false = box23830_15_gram122_left := by decide +kernel

private def box23830_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram122_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23830_15_gram122_right : Option (Grid 12) := box23830_15_gram122_rightRows.map Grid.ofRows
private theorem box23830_15_gram122_right_eq : splitChild? row23830Orientation.signs box23830_15_gram122_run0 0 0 0 5 (182839308731581) true = box23830_15_gram122_right := by decide +kernel

private def box23830_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram122_left.bind (run row23830Orientation.signs 32 0x60a4a07264b064a0b690a296a243a04360b2a372a0727052753264b0a3b0b690ba40a94092838253a243a072703294b0321090838053a243a372b3514351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram123_run0 : Option (Grid 12) := box23830_15_gram123_run0Rows.map Grid.ofRows
private theorem box23830_15_gram123_run0_eq : (box23830_15_gram122_left.bind (run row23830Orientation.signs 32 0x60a4a07264b064a0b690a296a243a04360b2a372a0727052753264b0a3b0b690ba40a94092838253a243a072703294b0321090838053a243a372b3514351b2514251b0514051325021505310)) = box23830_15_gram123_run0 := by decide +kernel

private def box23830_15_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram123_run0.bind (run row23830Orientation.signs 6 0x60a4a07264b064a0b690a296))).map Grid.toRows)
private def box23830_15_gram123_run32 : Option (Grid 12) := box23830_15_gram123_run32Rows.map Grid.ofRows
private theorem box23830_15_gram123_run32_eq : (box23830_15_gram123_run0.bind (run row23830Orientation.signs 6 0x60a4a07264b064a0b690a296)) = box23830_15_gram123_run32 := by decide +kernel

private theorem box23830_15_gram123_run : box23830_15_gram122_left.bind (run row23830Orientation.signs 38 0x60a4a07264b064a0b690a296a243a04360b2a372a0727052753264b0a3b0b690ba40a94092838253a243a072703294b0321090838053a243a372b3514351b2514251b0514051325021505310) = box23830_15_gram123_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x60a4a07264b064a0b690a296a243a04360b2a372a0727052753264b0a3b0b690ba40a94092838253a243a072703294b0321090838053a243a372b3514351b2514251b0514051325021505310 box23830_15_gram123_run0_eq (box23830_15_gram123_run32_eq)

def box23830_15_gram123 : Tree 12 := .close 38 0x60a4a07264b064a0b690a296a243a04360b2a372a0727052753264b0a3b0b690ba40a94092838253a243a072703294b0321090838053a243a372b3514351b2514251b0514051325021505310
private theorem box23830_15_gram123_checked : box23830_15_gram123.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram122_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram123_run (by decide +kernel)

private def box23830_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram122_right.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a296a094a24360b2a372b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a3724351b2514251b051325021505310))).map Grid.toRows)
private def box23830_15_gram124_run0 : Option (Grid 12) := box23830_15_gram124_run0Rows.map Grid.ofRows
private theorem box23830_15_gram124_run0_eq : (box23830_15_gram122_right.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a296a094a24360b2a372b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a3724351b2514251b051325021505310)) = box23830_15_gram124_run0 := by decide +kernel

private def box23830_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram124_run0.bind (run row23830Orientation.signs 8 0x60a4a07264b0b690a296a094a24360b2))).map Grid.toRows)
private def box23830_15_gram124_run32 : Option (Grid 12) := box23830_15_gram124_run32Rows.map Grid.ofRows
private theorem box23830_15_gram124_run32_eq : (box23830_15_gram124_run0.bind (run row23830Orientation.signs 8 0x60a4a07264b0b690a296a094a24360b2)) = box23830_15_gram124_run32 := by decide +kernel

private theorem box23830_15_gram124_run : box23830_15_gram122_right.bind (run row23830Orientation.signs 40 0x60a4a07264b0b690a296a094a24360b2a372b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a3724351b2514251b051325021505310) = box23830_15_gram124_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x60a4a07264b0b690a296a094a24360b2a372b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a3724351b2514251b051325021505310 box23830_15_gram124_run0_eq (box23830_15_gram124_run32_eq)

def box23830_15_gram124 : Tree 12 := .close 40 0x60a4a07264b0b690a296a094a24360b2a372b690a960a9407385a96492838253a24360b2a372a07270527532703294b064b0b6903210738590838053a2439043a3724351b2514251b051325021505310
private theorem box23830_15_gram124_checked : box23830_15_gram124.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram124_run (by decide +kernel)

def box23830_15_gram122 : Tree 12 := .split 9 0xa243a372a243a394a37243514251405154b1 0 5 (182839308731581) box23830_15_gram123 box23830_15_gram124
private theorem box23830_15_gram122_checked : box23830_15_gram122.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram122_run box23830_15_gram122_left_eq box23830_15_gram122_right_eq box23830_15_gram123_checked box23830_15_gram124_checked

private def box23830_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram121_right.bind (run row23830Orientation.signs 9 0xa243a372b690a39443514251405154b1b051))).map Grid.toRows)
private def box23830_15_gram125_run0 : Option (Grid 12) := box23830_15_gram125_run0Rows.map Grid.ofRows
private theorem box23830_15_gram125_run0_eq : (box23830_15_gram121_right.bind (run row23830Orientation.signs 9 0xa243a372b690a39443514251405154b1b051)) = box23830_15_gram125_run0 := by decide +kernel

private theorem box23830_15_gram125_run : box23830_15_gram121_right.bind (run row23830Orientation.signs 9 0xa243a372b690a39443514251405154b1b051) = box23830_15_gram125_run0 :=
  box23830_15_gram125_run0_eq

private def box23830_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram125_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23830_15_gram125_left : Option (Grid 12) := box23830_15_gram125_leftRows.map Grid.ofRows
private theorem box23830_15_gram125_left_eq : splitChild? row23830Orientation.signs box23830_15_gram125_run0 0 0 0 5 (182839308731581) false = box23830_15_gram125_left := by decide +kernel

private def box23830_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram125_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23830_15_gram125_right : Option (Grid 12) := box23830_15_gram125_rightRows.map Grid.ofRows
private theorem box23830_15_gram125_right_eq : splitChild? row23830Orientation.signs box23830_15_gram125_run0 0 0 0 5 (182839308731581) true = box23830_15_gram125_right := by decide +kernel

private def box23830_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram125_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a07270527532703294b0b6906490321090838053a243904360b2a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_15_gram126_run0 : Option (Grid 12) := box23830_15_gram126_run0Rows.map Grid.ofRows
private theorem box23830_15_gram126_run0_eq : (box23830_15_gram125_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a07270527532703294b0b6906490321090838053a243904360b2a3724351b2514251b0514051325021505310)) = box23830_15_gram126_run0 := by decide +kernel

private def box23830_15_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram126_run0.bind (run row23830Orientation.signs 2 0x40a6a096))).map Grid.toRows)
private def box23830_15_gram126_run32 : Option (Grid 12) := box23830_15_gram126_run32Rows.map Grid.ofRows
private theorem box23830_15_gram126_run32_eq : (box23830_15_gram126_run0.bind (run row23830Orientation.signs 2 0x40a6a096)) = box23830_15_gram126_run32 := by decide +kernel

private theorem box23830_15_gram126_run : box23830_15_gram125_left.bind (run row23830Orientation.signs 34 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a07270527532703294b0b6906490321090838053a243904360b2a3724351b2514251b0514051325021505310) = box23830_15_gram126_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a07270527532703294b0b6906490321090838053a243904360b2a3724351b2514251b0514051325021505310 box23830_15_gram126_run0_eq (box23830_15_gram126_run32_eq)

def box23830_15_gram126 : Tree 12 := .close 34 0x40a6a09660a4a094a964a07264b064a0b690a940a24360b2a07270527532703294b0b6906490321090838053a243904360b2a3724351b2514251b0514051325021505310
private theorem box23830_15_gram126_checked : box23830_15_gram126.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram126_run (by decide +kernel)

private def box23830_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram125_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a043a07264b0a3b064a0b690ba40a940a24360b2a372a07270527532703294b0b69064903210738590838053a243904360b2a372b3514351b251b0514250325021505310))).map Grid.toRows)
private def box23830_15_gram127_run0 : Option (Grid 12) := box23830_15_gram127_run0Rows.map Grid.ofRows
private theorem box23830_15_gram127_run0_eq : (box23830_15_gram125_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a043a07264b0a3b064a0b690ba40a940a24360b2a372a07270527532703294b0b69064903210738590838053a243904360b2a372b3514351b251b0514250325021505310)) = box23830_15_gram127_run0 := by decide +kernel

private def box23830_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram127_run0.bind (run row23830Orientation.signs 6 0x40a6a09660a4a964a043a072))).map Grid.toRows)
private def box23830_15_gram127_run32 : Option (Grid 12) := box23830_15_gram127_run32Rows.map Grid.ofRows
private theorem box23830_15_gram127_run32_eq : (box23830_15_gram127_run0.bind (run row23830Orientation.signs 6 0x40a6a09660a4a964a043a072)) = box23830_15_gram127_run32 := by decide +kernel

private theorem box23830_15_gram127_run : box23830_15_gram125_right.bind (run row23830Orientation.signs 38 0x40a6a09660a4a964a043a07264b0a3b064a0b690ba40a940a24360b2a372a07270527532703294b0b69064903210738590838053a243904360b2a372b3514351b251b0514250325021505310) = box23830_15_gram127_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x40a6a09660a4a964a043a07264b0a3b064a0b690ba40a940a24360b2a372a07270527532703294b0b69064903210738590838053a243904360b2a372b3514351b251b0514250325021505310 box23830_15_gram127_run0_eq (box23830_15_gram127_run32_eq)

def box23830_15_gram127 : Tree 12 := .close 38 0x40a6a09660a4a964a043a07264b0a3b064a0b690ba40a940a24360b2a372a07270527532703294b0b69064903210738590838053a243904360b2a372b3514351b251b0514250325021505310
private theorem box23830_15_gram127_checked : box23830_15_gram127.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram127_run (by decide +kernel)

def box23830_15_gram125 : Tree 12 := .split 9 0xa243a372b690a39443514251405154b1b051 0 5 (182839308731581) box23830_15_gram126 box23830_15_gram127
private theorem box23830_15_gram125_checked : box23830_15_gram125.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram125_run box23830_15_gram125_left_eq box23830_15_gram125_right_eq box23830_15_gram126_checked box23830_15_gram127_checked

def box23830_15_gram121 : Tree 12 := .split 4 0x3210738521505310 1 11 (124478876048537) box23830_15_gram122 box23830_15_gram125
private theorem box23830_15_gram121_checked : box23830_15_gram121.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram121_run box23830_15_gram121_left_eq box23830_15_gram121_right_eq box23830_15_gram122_checked box23830_15_gram125_checked

def box23830_15_gram117 : Tree 12 := .split 1 0x54b1 0 5 (177467398948010) box23830_15_gram118 box23830_15_gram121
private theorem box23830_15_gram117_checked : box23830_15_gram117.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram117_run box23830_15_gram117_left_eq box23830_15_gram117_right_eq box23830_15_gram118_checked box23830_15_gram121_checked

private def box23830_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram116_right.bind (run row23830Orientation.signs 4 0x425161b9a1b454b1))).map Grid.toRows)
private def box23830_15_gram128_run0 : Option (Grid 12) := box23830_15_gram128_run0Rows.map Grid.ofRows
private theorem box23830_15_gram128_run0_eq : (box23830_15_gram116_right.bind (run row23830Orientation.signs 4 0x425161b9a1b454b1)) = box23830_15_gram128_run0 := by decide +kernel

private theorem box23830_15_gram128_run : box23830_15_gram116_right.bind (run row23830Orientation.signs 4 0x425161b9a1b454b1) = box23830_15_gram128_run0 :=
  box23830_15_gram128_run0_eq

private def box23830_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram128_run0 0 0 0 5 (177467398948010) false).map Grid.toRows)
private def box23830_15_gram128_left : Option (Grid 12) := box23830_15_gram128_leftRows.map Grid.ofRows
private theorem box23830_15_gram128_left_eq : splitChild? row23830Orientation.signs box23830_15_gram128_run0 0 0 0 5 (177467398948010) false = box23830_15_gram128_left := by decide +kernel

private def box23830_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram128_run0 0 0 0 5 (177467398948010) true).map Grid.toRows)
private def box23830_15_gram128_right : Option (Grid 12) := box23830_15_gram128_rightRows.map Grid.ofRows
private theorem box23830_15_gram128_right_eq : splitChild? row23830Orientation.signs box23830_15_gram128_run0 0 0 0 5 (177467398948010) true = box23830_15_gram128_right := by decide +kernel

private def box23830_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram128_left.bind (run row23830Orientation.signs 8 0xb531b39898b18130809390b1b0515310))).map Grid.toRows)
private def box23830_15_gram129_run0 : Option (Grid 12) := box23830_15_gram129_run0Rows.map Grid.ofRows
private theorem box23830_15_gram129_run0_eq : (box23830_15_gram128_left.bind (run row23830Orientation.signs 8 0xb531b39898b18130809390b1b0515310)) = box23830_15_gram129_run0 := by decide +kernel

private theorem box23830_15_gram129_run : box23830_15_gram128_left.bind (run row23830Orientation.signs 8 0xb531b39898b18130809390b1b0515310) = box23830_15_gram129_run0 :=
  box23830_15_gram129_run0_eq

def box23830_15_gram129 : Tree 12 := .close 8 0xb531b39898b18130809390b1b0515310
private theorem box23830_15_gram129_checked : box23830_15_gram129.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram128_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram129_run (by decide +kernel)

private def box23830_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram128_right.bind (run row23830Orientation.signs 32 0xb25360b2b690b39898b3b25360b2b690b39898b39283b253825360b2a372b69071203210b39898b3a24360b2a372713221303210b39898b3b253429121303210b39898b3928382537032439191b0b690425021303210b3987385a39498b3b3514351b051405121505310))).map Grid.toRows)
private def box23830_15_gram130_run0 : Option (Grid 12) := box23830_15_gram130_run0Rows.map Grid.ofRows
private theorem box23830_15_gram130_run0_eq : (box23830_15_gram128_right.bind (run row23830Orientation.signs 32 0xb25360b2b690b39898b3b25360b2b690b39898b39283b253825360b2a372b69071203210b39898b3a24360b2a372713221303210b39898b3b253429121303210b39898b3928382537032439191b0b690425021303210b3987385a39498b3b3514351b051405121505310)) = box23830_15_gram130_run0 := by decide +kernel

private def box23830_15_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram130_run0.bind (run row23830Orientation.signs 21 0xb25360b2b690b39898b3b25360b2b690b39898b39283b253825360b2a372b69071203210b39898b3a243))).map Grid.toRows)
private def box23830_15_gram130_run32 : Option (Grid 12) := box23830_15_gram130_run32Rows.map Grid.ofRows
private theorem box23830_15_gram130_run32_eq : (box23830_15_gram130_run0.bind (run row23830Orientation.signs 21 0xb25360b2b690b39898b3b25360b2b690b39898b39283b253825360b2a372b69071203210b39898b3a243)) = box23830_15_gram130_run32 := by decide +kernel

private theorem box23830_15_gram130_run : box23830_15_gram128_right.bind (run row23830Orientation.signs 53 0xb25360b2b690b39898b3b25360b2b690b39898b39283b253825360b2a372b69071203210b39898b3a24360b2a372713221303210b39898b3b253429121303210b39898b3928382537032439191b0b690425021303210b3987385a39498b3b3514351b051405121505310) = box23830_15_gram130_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0xb25360b2b690b39898b3b25360b2b690b39898b39283b253825360b2a372b69071203210b39898b3a24360b2a372713221303210b39898b3b253429121303210b39898b3928382537032439191b0b690425021303210b3987385a39498b3b3514351b051405121505310 box23830_15_gram130_run0_eq (box23830_15_gram130_run32_eq)

private def box23830_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram130_run32 0 0 1 11 (145501654736301) false).map Grid.toRows)
private def box23830_15_gram130_left : Option (Grid 12) := box23830_15_gram130_leftRows.map Grid.ofRows
private theorem box23830_15_gram130_left_eq : splitChild? row23830Orientation.signs box23830_15_gram130_run32 0 0 1 11 (145501654736301) false = box23830_15_gram130_left := by decide +kernel

private def box23830_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram130_run32 0 0 1 11 (145501654736301) true).map Grid.toRows)
private def box23830_15_gram130_right : Option (Grid 12) := box23830_15_gram130_rightRows.map Grid.ofRows
private theorem box23830_15_gram130_right_eq : splitChild? row23830Orientation.signs box23830_15_gram130_run32 0 0 1 11 (145501654736301) true = box23830_15_gram130_right := by decide +kernel

private def box23830_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram130_left.bind (run row23830Orientation.signs 32 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398a194a96498b3b253a24360b2a372a072435142514051954194b064b043b042b091b0b69064908130b39898b38093b253a24360b254b142b190b1b351b051b690))).map Grid.toRows)
private def box23830_15_gram131_run0 : Option (Grid 12) := box23830_15_gram131_run0Rows.map Grid.ofRows
private theorem box23830_15_gram131_run0_eq : (box23830_15_gram130_left.bind (run row23830Orientation.signs 32 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398a194a96498b3b253a24360b2a372a072435142514051954194b064b043b042b091b0b69064908130b39898b38093b253a24360b254b142b190b1b351b051b690)) = box23830_15_gram131_run0 := by decide +kernel

private def box23830_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram131_run0.bind (run row23830Orientation.signs 32 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398))).map Grid.toRows)
private def box23830_15_gram131_run32 : Option (Grid 12) := box23830_15_gram131_run32Rows.map Grid.ofRows
private theorem box23830_15_gram131_run32_eq : (box23830_15_gram131_run0.bind (run row23830Orientation.signs 32 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398)) = box23830_15_gram131_run32 := by decide +kernel

private def box23830_15_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram131_run32.bind (run row23830Orientation.signs 32 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a243))).map Grid.toRows)
private def box23830_15_gram131_run64 : Option (Grid 12) := box23830_15_gram131_run64Rows.map Grid.ofRows
private theorem box23830_15_gram131_run64_eq : (box23830_15_gram131_run32.bind (run row23830Orientation.signs 32 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a243)) = box23830_15_gram131_run64 := by decide +kernel

private def box23830_15_gram131_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram131_run64.bind (run row23830Orientation.signs 19 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072))).map Grid.toRows)
private def box23830_15_gram131_run96 : Option (Grid 12) := box23830_15_gram131_run96Rows.map Grid.ofRows
private theorem box23830_15_gram131_run96_eq : (box23830_15_gram131_run64.bind (run row23830Orientation.signs 19 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072)) = box23830_15_gram131_run96 := by decide +kernel

private theorem box23830_15_gram131_run : box23830_15_gram130_left.bind (run row23830Orientation.signs 115 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398a194a96498b3b253a24360b2a372a072435142514051954194b064b043b042b091b0b69064908130b39898b38093b253a24360b254b142b190b1b351b051b690) = box23830_15_gram131_run96 :=
  run_from_eq row23830Orientation.signs 32 83 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398a194a96498b3b253a24360b2a372a072435142514051954194b064b043b042b091b0b69064908130b39898b38093b253a24360b254b142b190b1b351b051b690 box23830_15_gram131_run0_eq (run_from_eq row23830Orientation.signs 32 51 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398 box23830_15_gram131_run32_eq (run_from_eq row23830Orientation.signs 32 19 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a243 box23830_15_gram131_run64_eq (box23830_15_gram131_run96_eq)))

def box23830_15_gram131 : Tree 12 := .close 115 0xa981a871a961a1906190a960916071a9a9b861a8a18697a5a875a5b4a1b460a4a964a064a072a562a2b1a8918691978164b061b0b6a064a0b6906190ba60a960ba40654085b981b9a296a1b4a0b4a19460b2a07264a0b690ba60a94098b3a853b253a543a24360b26592a372a072a562a091a3b043b042b0b690a960ba40954065409240b398a194a96498b3b253a24360b2a372a072a09194b064b043b042b0b6904250b398a194a96498b3b253a24360b2a372a072435142514051954194b064b043b042b091b0b69064908130b39898b38093b253a24360b254b142b190b1b351b051b690
private theorem box23830_15_gram131_checked : box23830_15_gram131.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box23830_15_gram131_run (by decide +kernel)

private def box23830_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram130_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_15_gram132_run0 : Option (Grid 12) := box23830_15_gram132_run0Rows.map Grid.ofRows
private theorem box23830_15_gram132_run0_eq : (box23830_15_gram130_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_15_gram132_run0 := by decide +kernel

private theorem box23830_15_gram132_run : box23830_15_gram130_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_15_gram132_run0 :=
  box23830_15_gram132_run0_eq

def box23830_15_gram132 : Tree 12 := .close 1 0x98b1
private theorem box23830_15_gram132_checked : box23830_15_gram132.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box23830_15_gram132_run (by decide +kernel)

def box23830_15_gram130 : Tree 12 := .split 53 0xb25360b2b690b39898b3b25360b2b690b39898b39283b253825360b2a372b69071203210b39898b3a24360b2a372713221303210b39898b3b253429121303210b39898b3928382537032439191b0b690425021303210b3987385a39498b3b3514351b051405121505310 1 11 (145501654736301) box23830_15_gram131 box23830_15_gram132
private theorem box23830_15_gram130_checked : box23830_15_gram130.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram130_run box23830_15_gram130_left_eq box23830_15_gram130_right_eq box23830_15_gram131_checked box23830_15_gram132_checked

def box23830_15_gram128 : Tree 12 := .split 4 0x425161b9a1b454b1 0 5 (177467398948010) box23830_15_gram129 box23830_15_gram130
private theorem box23830_15_gram128_checked : box23830_15_gram128.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box23830_15_gram128_run box23830_15_gram128_left_eq box23830_15_gram128_right_eq box23830_15_gram129_checked box23830_15_gram130_checked

def box23830_15_gram116 : Tree 12 := .split 3 0xb690b0518051 1 11 (134990265392419) box23830_15_gram117 box23830_15_gram128
theorem box23830_15_gram116_checked : box23830_15_gram116.checkToFrom row23830Orientation.signs (fun _ => false) box23830_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box23830_15_gram116_run box23830_15_gram116_left_eq box23830_15_gram116_right_eq box23830_15_gram117_checked box23830_15_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
