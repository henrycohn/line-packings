module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram111_left.bind (run row23830Orientation.signs 1 0x8051))).map Grid.toRows)
private def box23830_14_gram112_run0 : Option (Grid 12) := box23830_14_gram112_run0Rows.map Grid.ofRows
private theorem box23830_14_gram112_run0_eq : (box23830_14_gram111_left.bind (run row23830Orientation.signs 1 0x8051)) = box23830_14_gram112_run0 := by decide +kernel

private theorem box23830_14_gram112_run : box23830_14_gram111_left.bind (run row23830Orientation.signs 1 0x8051) = box23830_14_gram112_run0 :=
  box23830_14_gram112_run0_eq

private def box23830_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram112_run0 0 0 1 11 (135168954351016) false).map Grid.toRows)
private def box23830_14_gram112_left : Option (Grid 12) := box23830_14_gram112_leftRows.map Grid.ofRows
private theorem box23830_14_gram112_left_eq : splitChild? row23830Orientation.signs box23830_14_gram112_run0 0 0 1 11 (135168954351016) false = box23830_14_gram112_left := by decide +kernel

private def box23830_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram112_run0 0 0 1 11 (135168954351016) true).map Grid.toRows)
private def box23830_14_gram112_right : Option (Grid 12) := box23830_14_gram112_rightRows.map Grid.ofRows
private theorem box23830_14_gram112_right_eq : splitChild? row23830Orientation.signs box23830_14_gram112_run0 0 0 1 11 (135168954351016) true = box23830_14_gram112_right := by decide +kernel

private def box23830_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram112_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram113_run0 : Option (Grid 12) := box23830_14_gram113_run0Rows.map Grid.ofRows
private theorem box23830_14_gram113_run0_eq : (box23830_14_gram112_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram113_run0 := by decide +kernel

private theorem box23830_14_gram113_run : box23830_14_gram112_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram113_run0 :=
  box23830_14_gram113_run0_eq

private def box23830_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram113_run0 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box23830_14_gram113_left : Option (Grid 12) := box23830_14_gram113_leftRows.map Grid.ofRows
private theorem box23830_14_gram113_left_eq : splitChild? row23830Orientation.signs box23830_14_gram113_run0 0 0 0 5 (177104068401801) false = box23830_14_gram113_left := by decide +kernel

private def box23830_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram113_run0 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box23830_14_gram113_right : Option (Grid 12) := box23830_14_gram113_rightRows.map Grid.ofRows
private theorem box23830_14_gram113_right_eq : splitChild? row23830Orientation.signs box23830_14_gram113_run0 0 0 0 5 (177104068401801) true = box23830_14_gram113_right := by decide +kernel

private def box23830_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram113_left.bind (run row23830Orientation.signs 32 0xa0723210738592838253a243a3727532703242512130321098b3a243a37221303210ba94a394a243a37294b043904250213032107385a394b35143514251b051405121505310))).map Grid.toRows)
private def box23830_14_gram114_run0 : Option (Grid 12) := box23830_14_gram114_run0Rows.map Grid.ofRows
private theorem box23830_14_gram114_run0_eq : (box23830_14_gram113_left.bind (run row23830Orientation.signs 32 0xa0723210738592838253a243a3727532703242512130321098b3a243a37221303210ba94a394a243a37294b043904250213032107385a394b35143514251b051405121505310)) = box23830_14_gram114_run0 := by decide +kernel

private def box23830_14_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram114_run0.bind (run row23830Orientation.signs 3 0xa07232107385))).map Grid.toRows)
private def box23830_14_gram114_run32 : Option (Grid 12) := box23830_14_gram114_run32Rows.map Grid.ofRows
private theorem box23830_14_gram114_run32_eq : (box23830_14_gram114_run0.bind (run row23830Orientation.signs 3 0xa07232107385)) = box23830_14_gram114_run32 := by decide +kernel

private theorem box23830_14_gram114_run : box23830_14_gram113_left.bind (run row23830Orientation.signs 35 0xa0723210738592838253a243a3727532703242512130321098b3a243a37221303210ba94a394a243a37294b043904250213032107385a394b35143514251b051405121505310) = box23830_14_gram114_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0xa0723210738592838253a243a3727532703242512130321098b3a243a37221303210ba94a394a243a37294b043904250213032107385a394b35143514251b051405121505310 box23830_14_gram114_run0_eq (box23830_14_gram114_run32_eq)

private def box23830_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram114_run32 0 0 1 11 (124529895141785) false).map Grid.toRows)
private def box23830_14_gram114_left : Option (Grid 12) := box23830_14_gram114_leftRows.map Grid.ofRows
private theorem box23830_14_gram114_left_eq : splitChild? row23830Orientation.signs box23830_14_gram114_run32 0 0 1 11 (124529895141785) false = box23830_14_gram114_left := by decide +kernel

private def box23830_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram114_run32 0 0 1 11 (124529895141785) true).map Grid.toRows)
private def box23830_14_gram114_right : Option (Grid 12) := box23830_14_gram114_rightRows.map Grid.ofRows
private theorem box23830_14_gram114_right_eq : splitChild? row23830Orientation.signs box23830_14_gram114_run32 0 0 1 11 (124529895141785) true = box23830_14_gram114_right := by decide +kernel

private def box23830_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram114_left.bind (run row23830Orientation.signs 28 0xa09660a4a094a964a07264a0a940a296a243a372a072a940a296a072a940a243a372a07294b064b0a243a372435142514051b69054b1b051))).map Grid.toRows)
private def box23830_14_gram115_run0 : Option (Grid 12) := box23830_14_gram115_run0Rows.map Grid.ofRows
private theorem box23830_14_gram115_run0_eq : (box23830_14_gram114_left.bind (run row23830Orientation.signs 28 0xa09660a4a094a964a07264a0a940a296a243a372a072a940a296a072a940a243a372a07294b064b0a243a372435142514051b69054b1b051)) = box23830_14_gram115_run0 := by decide +kernel

private theorem box23830_14_gram115_run : box23830_14_gram114_left.bind (run row23830Orientation.signs 28 0xa09660a4a094a964a07264a0a940a296a243a372a072a940a296a072a940a243a372a07294b064b0a243a372435142514051b69054b1b051) = box23830_14_gram115_run0 :=
  box23830_14_gram115_run0_eq

def box23830_14_gram115 : Tree 12 := .close 28 0xa09660a4a094a964a07264a0a940a296a243a372a072a940a296a072a940a243a372a07294b064b0a243a372435142514051b69054b1b051
private theorem box23830_14_gram115_checked : box23830_14_gram115.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram115_run (by decide +kernel)

private def box23830_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram114_right.bind (run row23830Orientation.signs 26 0x94a664b0b690a94060b2a07294b0b690a24360b2a372435142514051a3b042b0b6904390ba40a24354b142b190b1b351b251b051))).map Grid.toRows)
private def box23830_14_gram116_run0 : Option (Grid 12) := box23830_14_gram116_run0Rows.map Grid.ofRows
private theorem box23830_14_gram116_run0_eq : (box23830_14_gram114_right.bind (run row23830Orientation.signs 26 0x94a664b0b690a94060b2a07294b0b690a24360b2a372435142514051a3b042b0b6904390ba40a24354b142b190b1b351b251b051)) = box23830_14_gram116_run0 := by decide +kernel

private theorem box23830_14_gram116_run : box23830_14_gram114_right.bind (run row23830Orientation.signs 26 0x94a664b0b690a94060b2a07294b0b690a24360b2a372435142514051a3b042b0b6904390ba40a24354b142b190b1b351b251b051) = box23830_14_gram116_run0 :=
  box23830_14_gram116_run0_eq

def box23830_14_gram116 : Tree 12 := .close 26 0x94a664b0b690a94060b2a07294b0b690a24360b2a372435142514051a3b042b0b6904390ba40a24354b142b190b1b351b251b051
private theorem box23830_14_gram116_checked : box23830_14_gram116.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram116_run (by decide +kernel)

def box23830_14_gram114 : Tree 12 := .split 35 0xa0723210738592838253a243a3727532703242512130321098b3a243a37221303210ba94a394a243a37294b043904250213032107385a394b35143514251b051405121505310 1 11 (124529895141785) box23830_14_gram115 box23830_14_gram116
private theorem box23830_14_gram114_checked : box23830_14_gram114.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram114_run box23830_14_gram114_left_eq box23830_14_gram114_right_eq box23830_14_gram115_checked box23830_14_gram116_checked

private def box23830_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram113_right.bind (run row23830Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23830_14_gram117_run0 : Option (Grid 12) := box23830_14_gram117_run0Rows.map Grid.ofRows
private theorem box23830_14_gram117_run0_eq : (box23830_14_gram113_right.bind (run row23830Orientation.signs 4 0x3210738521505310)) = box23830_14_gram117_run0 := by decide +kernel

private theorem box23830_14_gram117_run : box23830_14_gram113_right.bind (run row23830Orientation.signs 4 0x3210738521505310) = box23830_14_gram117_run0 :=
  box23830_14_gram117_run0_eq

private def box23830_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram117_run0 0 0 1 11 (124529895141785) false).map Grid.toRows)
private def box23830_14_gram117_left : Option (Grid 12) := box23830_14_gram117_leftRows.map Grid.ofRows
private theorem box23830_14_gram117_left_eq : splitChild? row23830Orientation.signs box23830_14_gram117_run0 0 0 1 11 (124529895141785) false = box23830_14_gram117_left := by decide +kernel

private def box23830_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram117_run0 0 0 1 11 (124529895141785) true).map Grid.toRows)
private def box23830_14_gram117_right : Option (Grid 12) := box23830_14_gram117_rightRows.map Grid.ofRows
private theorem box23830_14_gram117_right_eq : splitChild? row23830Orientation.signs box23830_14_gram117_run0 0 0 1 11 (124529895141785) true = box23830_14_gram117_right := by decide +kernel

private def box23830_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram117_left.bind (run row23830Orientation.signs 16 0xa243a372a243a372a243a372a3944250435142514051b69098b354b1b351b051))).map Grid.toRows)
private def box23830_14_gram118_run0 : Option (Grid 12) := box23830_14_gram118_run0Rows.map Grid.ofRows
private theorem box23830_14_gram118_run0_eq : (box23830_14_gram117_left.bind (run row23830Orientation.signs 16 0xa243a372a243a372a243a372a3944250435142514051b69098b354b1b351b051)) = box23830_14_gram118_run0 := by decide +kernel

private theorem box23830_14_gram118_run : box23830_14_gram117_left.bind (run row23830Orientation.signs 16 0xa243a372a243a372a243a372a3944250435142514051b69098b354b1b351b051) = box23830_14_gram118_run0 :=
  box23830_14_gram118_run0_eq

private def box23830_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram118_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23830_14_gram118_left : Option (Grid 12) := box23830_14_gram118_leftRows.map Grid.ofRows
private theorem box23830_14_gram118_left_eq : splitChild? row23830Orientation.signs box23830_14_gram118_run0 0 0 0 5 (182474960625252) false = box23830_14_gram118_left := by decide +kernel

private def box23830_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram118_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23830_14_gram118_right : Option (Grid 12) := box23830_14_gram118_rightRows.map Grid.ofRows
private theorem box23830_14_gram118_right_eq : splitChild? row23830Orientation.signs box23830_14_gram118_run0 0 0 0 5 (182474960625252) true = box23830_14_gram118_right := by decide +kernel

private def box23830_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram118_left.bind (run row23830Orientation.signs 32 0x504242a6a296a243a37264b064a0b690a940738592838253a24360b2a07270527532703294b064b0b6903210738590838053a243904360b2a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram119_run0 : Option (Grid 12) := box23830_14_gram119_run0Rows.map Grid.ofRows
private theorem box23830_14_gram119_run0_eq : (box23830_14_gram118_left.bind (run row23830Orientation.signs 32 0x504242a6a296a243a37264b064a0b690a940738592838253a24360b2a07270527532703294b064b0b6903210738590838053a243904360b2a3724351b2514251b0514051325021505310)) = box23830_14_gram119_run0 := by decide +kernel

private def box23830_14_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram119_run0.bind (run row23830Orientation.signs 5 0x504242a6a296a243a372))).map Grid.toRows)
private def box23830_14_gram119_run32 : Option (Grid 12) := box23830_14_gram119_run32Rows.map Grid.ofRows
private theorem box23830_14_gram119_run32_eq : (box23830_14_gram119_run0.bind (run row23830Orientation.signs 5 0x504242a6a296a243a372)) = box23830_14_gram119_run32 := by decide +kernel

private theorem box23830_14_gram119_run : box23830_14_gram118_left.bind (run row23830Orientation.signs 37 0x504242a6a296a243a37264b064a0b690a940738592838253a24360b2a07270527532703294b064b0b6903210738590838053a243904360b2a3724351b2514251b0514051325021505310) = box23830_14_gram119_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x504242a6a296a243a37264b064a0b690a940738592838253a24360b2a07270527532703294b064b0b6903210738590838053a243904360b2a3724351b2514251b0514051325021505310 box23830_14_gram119_run0_eq (box23830_14_gram119_run32_eq)

def box23830_14_gram119 : Tree 12 := .close 37 0x504242a6a296a243a37264b064a0b690a940738592838253a24360b2a07270527532703294b064b0b6903210738590838053a243904360b2a3724351b2514251b0514051325021505310
private theorem box23830_14_gram119_checked : box23830_14_gram119.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram118_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram119_run (by decide +kernel)

private def box23830_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram118_right.bind (run row23830Orientation.signs 32 0xa942a2b1a960ba40924094a692a642a6a296a1b4a0b460a4a094a964a243a372a07264b064a0b690ba60ba40a9407385928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a243904360b2a37275324351b2514251b051325021505310))).map Grid.toRows)
private def box23830_14_gram120_run0 : Option (Grid 12) := box23830_14_gram120_run0Rows.map Grid.ofRows
private theorem box23830_14_gram120_run0_eq : (box23830_14_gram118_right.bind (run row23830Orientation.signs 32 0xa942a2b1a960ba40924094a692a642a6a296a1b4a0b460a4a094a964a243a372a07264b064a0b690ba60ba40a9407385928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a243904360b2a37275324351b2514251b051325021505310)) = box23830_14_gram120_run0 := by decide +kernel

private def box23830_14_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram120_run0.bind (run row23830Orientation.signs 21 0xa942a2b1a960ba40924094a692a642a6a296a1b4a0b460a4a094a964a243a372a07264b064a0b690ba60))).map Grid.toRows)
private def box23830_14_gram120_run32 : Option (Grid 12) := box23830_14_gram120_run32Rows.map Grid.ofRows
private theorem box23830_14_gram120_run32_eq : (box23830_14_gram120_run0.bind (run row23830Orientation.signs 21 0xa942a2b1a960ba40924094a692a642a6a296a1b4a0b460a4a094a964a243a372a07264b064a0b690ba60)) = box23830_14_gram120_run32 := by decide +kernel

private theorem box23830_14_gram120_run : box23830_14_gram118_right.bind (run row23830Orientation.signs 53 0xa942a2b1a960ba40924094a692a642a6a296a1b4a0b460a4a094a964a243a372a07264b064a0b690ba60ba40a9407385928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a243904360b2a37275324351b2514251b051325021505310) = box23830_14_gram120_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0xa942a2b1a960ba40924094a692a642a6a296a1b4a0b460a4a094a964a243a372a07264b064a0b690ba60ba40a9407385928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a243904360b2a37275324351b2514251b051325021505310 box23830_14_gram120_run0_eq (box23830_14_gram120_run32_eq)

def box23830_14_gram120 : Tree 12 := .close 53 0xa942a2b1a960ba40924094a692a642a6a296a1b4a0b460a4a094a964a243a372a07264b064a0b690ba60ba40a9407385928382534253a24360b2a372a07270527532703294b064b0b6903210738590838053a243904360b2a37275324351b2514251b051325021505310
private theorem box23830_14_gram120_checked : box23830_14_gram120.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram118_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram120_run (by decide +kernel)

def box23830_14_gram118 : Tree 12 := .split 16 0xa243a372a243a372a243a372a3944250435142514051b69098b354b1b351b051 0 5 (182474960625252) box23830_14_gram119 box23830_14_gram120
private theorem box23830_14_gram118_checked : box23830_14_gram118.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram117_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram118_run box23830_14_gram118_left_eq box23830_14_gram118_right_eq box23830_14_gram119_checked box23830_14_gram120_checked

private def box23830_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram117_right.bind (run row23830Orientation.signs 13 0xa243a372a24394b04250a3944253a3724351405198b154b1b051))).map Grid.toRows)
private def box23830_14_gram121_run0 : Option (Grid 12) := box23830_14_gram121_run0Rows.map Grid.ofRows
private theorem box23830_14_gram121_run0_eq : (box23830_14_gram117_right.bind (run row23830Orientation.signs 13 0xa243a372a24394b04250a3944253a3724351405198b154b1b051)) = box23830_14_gram121_run0 := by decide +kernel

private theorem box23830_14_gram121_run : box23830_14_gram117_right.bind (run row23830Orientation.signs 13 0xa243a372a24394b04250a3944253a3724351405198b154b1b051) = box23830_14_gram121_run0 :=
  box23830_14_gram121_run0_eq

private def box23830_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram121_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23830_14_gram121_left : Option (Grid 12) := box23830_14_gram121_leftRows.map Grid.ofRows
private theorem box23830_14_gram121_left_eq : splitChild? row23830Orientation.signs box23830_14_gram121_run0 0 0 0 5 (182474960625252) false = box23830_14_gram121_left := by decide +kernel

private def box23830_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram121_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23830_14_gram121_right : Option (Grid 12) := box23830_14_gram121_rightRows.map Grid.ofRows
private theorem box23830_14_gram121_right_eq : splitChild? row23830Orientation.signs box23830_14_gram121_run0 0 0 0 5 (182474960625252) true = box23830_14_gram121_right := by decide +kernel

private def box23830_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram121_left.bind (run row23830Orientation.signs 32 0x60a4a043a372a0727052753264b0a3b0b690a29692838253a24360b2a372b6904250ba40a94032109083b2538053a072703290b1b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram122_run0 : Option (Grid 12) := box23830_14_gram122_run0Rows.map Grid.ofRows
private theorem box23830_14_gram122_run0_eq : (box23830_14_gram121_left.bind (run row23830Orientation.signs 32 0x60a4a043a372a0727052753264b0a3b0b690a29692838253a24360b2a372b6904250ba40a94032109083b2538053a072703290b1b3514351b251b0514051325021505310)) = box23830_14_gram122_run0 := by decide +kernel

private def box23830_14_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram122_run0.bind (run row23830Orientation.signs 2 0x60a4a043))).map Grid.toRows)
private def box23830_14_gram122_run32 : Option (Grid 12) := box23830_14_gram122_run32Rows.map Grid.ofRows
private theorem box23830_14_gram122_run32_eq : (box23830_14_gram122_run0.bind (run row23830Orientation.signs 2 0x60a4a043)) = box23830_14_gram122_run32 := by decide +kernel

private theorem box23830_14_gram122_run : box23830_14_gram121_left.bind (run row23830Orientation.signs 34 0x60a4a043a372a0727052753264b0a3b0b690a29692838253a24360b2a372b6904250ba40a94032109083b2538053a072703290b1b3514351b251b0514051325021505310) = box23830_14_gram122_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x60a4a043a372a0727052753264b0a3b0b690a29692838253a24360b2a372b6904250ba40a94032109083b2538053a072703290b1b3514351b251b0514051325021505310 box23830_14_gram122_run0_eq (box23830_14_gram122_run32_eq)

def box23830_14_gram122 : Tree 12 := .close 34 0x60a4a043a372a0727052753264b0a3b0b690a29692838253a24360b2a372b6904250ba40a94032109083b2538053a072703290b1b3514351b251b0514051325021505310
private theorem box23830_14_gram122_checked : box23830_14_gram122.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram122_run (by decide +kernel)

private def box23830_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram121_right.bind (run row23830Orientation.signs 32 0x60a4a043a372a0727052753264b0a3b0b690ba40a29692838253a24360b2a372b690a940321073859083b2538053a243a372a07275327032b3514351b2514250325021505310))).map Grid.toRows)
private def box23830_14_gram123_run0 : Option (Grid 12) := box23830_14_gram123_run0Rows.map Grid.ofRows
private theorem box23830_14_gram123_run0_eq : (box23830_14_gram121_right.bind (run row23830Orientation.signs 32 0x60a4a043a372a0727052753264b0a3b0b690ba40a29692838253a24360b2a372b690a940321073859083b2538053a243a372a07275327032b3514351b2514250325021505310)) = box23830_14_gram123_run0 := by decide +kernel

private def box23830_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram123_run0.bind (run row23830Orientation.signs 3 0x60a4a043a372))).map Grid.toRows)
private def box23830_14_gram123_run32 : Option (Grid 12) := box23830_14_gram123_run32Rows.map Grid.ofRows
private theorem box23830_14_gram123_run32_eq : (box23830_14_gram123_run0.bind (run row23830Orientation.signs 3 0x60a4a043a372)) = box23830_14_gram123_run32 := by decide +kernel

private theorem box23830_14_gram123_run : box23830_14_gram121_right.bind (run row23830Orientation.signs 35 0x60a4a043a372a0727052753264b0a3b0b690ba40a29692838253a24360b2a372b690a940321073859083b2538053a243a372a07275327032b3514351b2514250325021505310) = box23830_14_gram123_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x60a4a043a372a0727052753264b0a3b0b690ba40a29692838253a24360b2a372b690a940321073859083b2538053a243a372a07275327032b3514351b2514250325021505310 box23830_14_gram123_run0_eq (box23830_14_gram123_run32_eq)

def box23830_14_gram123 : Tree 12 := .close 35 0x60a4a043a372a0727052753264b0a3b0b690ba40a29692838253a24360b2a372b690a940321073859083b2538053a243a372a07275327032b3514351b2514250325021505310
private theorem box23830_14_gram123_checked : box23830_14_gram123.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram123_run (by decide +kernel)

def box23830_14_gram121 : Tree 12 := .split 13 0xa243a372a24394b04250a3944253a3724351405198b154b1b051 0 5 (182474960625252) box23830_14_gram122 box23830_14_gram123
private theorem box23830_14_gram121_checked : box23830_14_gram121.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram117_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram121_run box23830_14_gram121_left_eq box23830_14_gram121_right_eq box23830_14_gram122_checked box23830_14_gram123_checked

def box23830_14_gram117 : Tree 12 := .split 4 0x3210738521505310 1 11 (124529895141785) box23830_14_gram118 box23830_14_gram121
private theorem box23830_14_gram117_checked : box23830_14_gram117.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram113_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram117_run box23830_14_gram117_left_eq box23830_14_gram117_right_eq box23830_14_gram118_checked box23830_14_gram121_checked

def box23830_14_gram113 : Tree 12 := .split 1 0x54b1 0 5 (177104068401801) box23830_14_gram114 box23830_14_gram117
private theorem box23830_14_gram113_checked : box23830_14_gram113.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram113_run box23830_14_gram113_left_eq box23830_14_gram113_right_eq box23830_14_gram114_checked box23830_14_gram117_checked

private def box23830_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram112_right.bind (run row23830Orientation.signs 11 0xb09194b091b0425140519541b398a1b498b154b1b051))).map Grid.toRows)
private def box23830_14_gram124_run0 : Option (Grid 12) := box23830_14_gram124_run0Rows.map Grid.ofRows
private theorem box23830_14_gram124_run0_eq : (box23830_14_gram112_right.bind (run row23830Orientation.signs 11 0xb09194b091b0425140519541b398a1b498b154b1b051)) = box23830_14_gram124_run0 := by decide +kernel

private theorem box23830_14_gram124_run : box23830_14_gram112_right.bind (run row23830Orientation.signs 11 0xb09194b091b0425140519541b398a1b498b154b1b051) = box23830_14_gram124_run0 :=
  box23830_14_gram124_run0_eq

private def box23830_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram124_run0 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box23830_14_gram124_left : Option (Grid 12) := box23830_14_gram124_leftRows.map Grid.ofRows
private theorem box23830_14_gram124_left_eq : splitChild? row23830Orientation.signs box23830_14_gram124_run0 0 0 0 5 (177104068401801) false = box23830_14_gram124_left := by decide +kernel

private def box23830_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram124_run0 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box23830_14_gram124_right : Option (Grid 12) := box23830_14_gram124_rightRows.map Grid.ofRows
private theorem box23830_14_gram124_right_eq : splitChild? row23830Orientation.signs box23830_14_gram124_run0 0 0 0 5 (177104068401801) true = box23830_14_gram124_right := by decide +kernel

private def box23830_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram124_left.bind (run row23830Orientation.signs 32 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132703298b1b2914291b0914251a04194b091b0b690439095408130213092103210b39891b57385a39498b38093b25390b1b3514351b05140513250215095405310))).map Grid.toRows)
private def box23830_14_gram125_run0 : Option (Grid 12) := box23830_14_gram125_run0Rows.map Grid.ofRows
private theorem box23830_14_gram125_run0_eq : (box23830_14_gram124_left.bind (run row23830Orientation.signs 32 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132703298b1b2914291b0914251a04194b091b0b690439095408130213092103210b39891b57385a39498b38093b25390b1b3514351b05140513250215095405310)) = box23830_14_gram125_run0 := by decide +kernel

private def box23830_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram125_run0.bind (run row23830Orientation.signs 32 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132))).map Grid.toRows)
private def box23830_14_gram125_run32 : Option (Grid 12) := box23830_14_gram125_run32Rows.map Grid.ofRows
private theorem box23830_14_gram125_run32_eq : (box23830_14_gram125_run0.bind (run row23830Orientation.signs 32 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132)) = box23830_14_gram125_run32 := by decide +kernel

private def box23830_14_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram125_run32.bind (run row23830Orientation.signs 32 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072))).map Grid.toRows)
private def box23830_14_gram125_run64 : Option (Grid 12) := box23830_14_gram125_run64Rows.map Grid.ofRows
private theorem box23830_14_gram125_run64_eq : (box23830_14_gram125_run32.bind (run row23830Orientation.signs 32 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072)) = box23830_14_gram125_run64 := by decide +kernel

private def box23830_14_gram125_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram125_run64.bind (run row23830Orientation.signs 12 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853))).map Grid.toRows)
private def box23830_14_gram125_run96 : Option (Grid 12) := box23830_14_gram125_run96Rows.map Grid.ofRows
private theorem box23830_14_gram125_run96_eq : (box23830_14_gram125_run64.bind (run row23830Orientation.signs 12 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853)) = box23830_14_gram125_run96 := by decide +kernel

private theorem box23830_14_gram125_run : box23830_14_gram124_left.bind (run row23830Orientation.signs 108 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132703298b1b2914291b0914251a04194b091b0b690439095408130213092103210b39891b57385a39498b38093b25390b1b3514351b05140513250215095405310) = box23830_14_gram125_run96 :=
  run_from_eq row23830Orientation.signs 32 76 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132703298b1b2914291b0914251a04194b091b0b690439095408130213092103210b39891b57385a39498b38093b25390b1b3514351b05140513250215095405310 box23830_14_gram125_run0_eq (run_from_eq row23830Orientation.signs 32 44 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132 box23830_14_gram125_run32_eq (run_from_eq row23830Orientation.signs 32 12 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072 box23830_14_gram125_run64_eq (box23830_14_gram125_run96_eq)))

def box23830_14_gram125 : Tree 12 := .close 108 0xa971a961619061a871a6a186a875a5b4a1b476a454b3a853a54360b2a562753286917691978164b0a3b091b061b0b6906190ba60ba4074207120321085b981b9b39874a6738576a498b3b253a24365b260b26592a372a072713276914291b091a0919781a96140515431b32164b043b091b061b0b6906490619095409240213074207120321085b981b9b398a194b253a24360b2a3727132703298b1b2914291b0914251a04194b091b0b690439095408130213092103210b39891b57385a39498b38093b25390b1b3514351b05140513250215095405310
private theorem box23830_14_gram125_checked : box23830_14_gram125.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram124_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram125_run (by decide +kernel)

private def box23830_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram124_right.bind (run row23830Orientation.signs 32 0xb39898b3b25360b2a3727032b6903210b39898b3b253a24360b2a37221303210b398a39498b3b253439142b0b69021303210b398738598b3b3514351b05121505310))).map Grid.toRows)
private def box23830_14_gram126_run0 : Option (Grid 12) := box23830_14_gram126_run0Rows.map Grid.ofRows
private theorem box23830_14_gram126_run0_eq : (box23830_14_gram124_right.bind (run row23830Orientation.signs 32 0xb39898b3b25360b2a3727032b6903210b39898b3b253a24360b2a37221303210b398a39498b3b253439142b0b69021303210b398738598b3b3514351b05121505310)) = box23830_14_gram126_run0 := by decide +kernel

private def box23830_14_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram126_run0.bind (run row23830Orientation.signs 1 0xb398))).map Grid.toRows)
private def box23830_14_gram126_run32 : Option (Grid 12) := box23830_14_gram126_run32Rows.map Grid.ofRows
private theorem box23830_14_gram126_run32_eq : (box23830_14_gram126_run0.bind (run row23830Orientation.signs 1 0xb398)) = box23830_14_gram126_run32 := by decide +kernel

private theorem box23830_14_gram126_run : box23830_14_gram124_right.bind (run row23830Orientation.signs 33 0xb39898b3b25360b2a3727032b6903210b39898b3b253a24360b2a37221303210b398a39498b3b253439142b0b69021303210b398738598b3b3514351b05121505310) = box23830_14_gram126_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0xb39898b3b25360b2a3727032b6903210b39898b3b253a24360b2a37221303210b398a39498b3b253439142b0b69021303210b398738598b3b3514351b05121505310 box23830_14_gram126_run0_eq (box23830_14_gram126_run32_eq)

private def box23830_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram126_run32 0 0 1 11 (145808013560246) false).map Grid.toRows)
private def box23830_14_gram126_left : Option (Grid 12) := box23830_14_gram126_leftRows.map Grid.ofRows
private theorem box23830_14_gram126_left_eq : splitChild? row23830Orientation.signs box23830_14_gram126_run32 0 0 1 11 (145808013560246) false = box23830_14_gram126_left := by decide +kernel

private def box23830_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram126_run32 0 0 1 11 (145808013560246) true).map Grid.toRows)
private def box23830_14_gram126_right : Option (Grid 12) := box23830_14_gram126_rightRows.map Grid.ofRows
private theorem box23830_14_gram126_right_eq : splitChild? row23830Orientation.signs box23830_14_gram126_run32 0 0 1 11 (145808013560246) true = box23830_14_gram126_right := by decide +kernel

private def box23830_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram126_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b061b0b690439061904250b398a19498b3b253a24360b2a372a072439143514251405194b042b091b0b690b39898b3b253a24360b254b142b190b1b351b051b690))).map Grid.toRows)
private def box23830_14_gram127_run0 : Option (Grid 12) := box23830_14_gram127_run0Rows.map Grid.ofRows
private theorem box23830_14_gram127_run0_eq : (box23830_14_gram126_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b061b0b690439061904250b398a19498b3b253a24360b2a372a072439143514251405194b042b091b0b690b39898b3b253a24360b254b142b190b1b351b051b690)) = box23830_14_gram127_run0 := by decide +kernel

private def box23830_14_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram127_run0.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b0))).map Grid.toRows)
private def box23830_14_gram127_run32 : Option (Grid 12) := box23830_14_gram127_run32Rows.map Grid.ofRows
private theorem box23830_14_gram127_run32_eq : (box23830_14_gram127_run0.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b0)) = box23830_14_gram127_run32 := by decide +kernel

private def box23830_14_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram127_run32.bind (run row23830Orientation.signs 1 0x40a6))).map Grid.toRows)
private def box23830_14_gram127_run64 : Option (Grid 12) := box23830_14_gram127_run64Rows.map Grid.ofRows
private theorem box23830_14_gram127_run64_eq : (box23830_14_gram127_run32.bind (run row23830Orientation.signs 1 0x40a6)) = box23830_14_gram127_run64 := by decide +kernel

private theorem box23830_14_gram127_run : box23830_14_gram126_left.bind (run row23830Orientation.signs 65 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b061b0b690439061904250b398a19498b3b253a24360b2a372a072439143514251405194b042b091b0b690b39898b3b253a24360b254b142b190b1b351b051b690) = box23830_14_gram127_run64 :=
  run_from_eq row23830Orientation.signs 32 33 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b061b0b690439061904250b398a19498b3b253a24360b2a372a072439143514251405194b042b091b0b690b39898b3b253a24360b254b142b190b1b351b051b690 box23830_14_gram127_run0_eq (run_from_eq row23830Orientation.signs 32 1 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b0 box23830_14_gram127_run32_eq (box23830_14_gram127_run64_eq))

def box23830_14_gram127 : Tree 12 := .close 65 0x40a6a09660a4a964a064a072a2b164b064a0b690ba60ba40a940a1b4a0b4a194a09460b2a07264b0b690ba60a960a940b253a24360b2a372a072a091a96194b042b061b0b690439061904250b398a19498b3b253a24360b2a372a072439143514251405194b042b091b0b690b39898b3b253a24360b254b142b190b1b351b051b690
private theorem box23830_14_gram127_checked : box23830_14_gram127.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram126_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram127_run (by decide +kernel)

private def box23830_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram126_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_14_gram128_run0 : Option (Grid 12) := box23830_14_gram128_run0Rows.map Grid.ofRows
private theorem box23830_14_gram128_run0_eq : (box23830_14_gram126_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_14_gram128_run0 := by decide +kernel

private theorem box23830_14_gram128_run : box23830_14_gram126_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_14_gram128_run0 :=
  box23830_14_gram128_run0_eq

def box23830_14_gram128 : Tree 12 := .close 1 0x98b1
private theorem box23830_14_gram128_checked : box23830_14_gram128.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram128_run (by decide +kernel)

def box23830_14_gram126 : Tree 12 := .split 33 0xb39898b3b25360b2a3727032b6903210b39898b3b253a24360b2a37221303210b398a39498b3b253439142b0b69021303210b398738598b3b3514351b05121505310 1 11 (145808013560246) box23830_14_gram127 box23830_14_gram128
private theorem box23830_14_gram126_checked : box23830_14_gram126.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram126_run box23830_14_gram126_left_eq box23830_14_gram126_right_eq box23830_14_gram127_checked box23830_14_gram128_checked

def box23830_14_gram124 : Tree 12 := .split 11 0xb09194b091b0425140519541b398a1b498b154b1b051 0 5 (177104068401801) box23830_14_gram125 box23830_14_gram126
private theorem box23830_14_gram124_checked : box23830_14_gram124.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram112_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram124_run box23830_14_gram124_left_eq box23830_14_gram124_right_eq box23830_14_gram125_checked box23830_14_gram126_checked

def box23830_14_gram112 : Tree 12 := .split 1 0x8051 1 11 (135168954351016) box23830_14_gram113 box23830_14_gram124
theorem box23830_14_gram112_checked : box23830_14_gram112.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram111_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram112_run box23830_14_gram112_left_eq box23830_14_gram112_right_eq box23830_14_gram113_checked box23830_14_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
