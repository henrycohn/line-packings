module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

/-! # Gram checks for row 30493 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_12_gram107_run : box30493_12_gram106_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram106_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram106_left

private def box30493_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram106_left 0 0 2 3 (92891956654297) false).map Grid.toRows)
private def box30493_12_gram107_left : Option (Grid 12) := box30493_12_gram107_leftRows.map Grid.ofRows
private theorem box30493_12_gram107_left_eq : splitChild? row30493Orientation.signs box30493_12_gram106_left 0 0 2 3 (92891956654297) false = box30493_12_gram107_left := by decide +kernel

private def box30493_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram106_left 0 0 2 3 (92891956654297) true).map Grid.toRows)
private def box30493_12_gram107_right : Option (Grid 12) := box30493_12_gram107_rightRows.map Grid.ofRows
private theorem box30493_12_gram107_right_eq : splitChild? row30493Orientation.signs box30493_12_gram106_left 0 0 2 3 (92891956654297) true = box30493_12_gram107_right := by decide +kernel

private def box30493_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram107_left.bind (run row30493Orientation.signs 3 0x983287208253))).map Grid.toRows)
private def box30493_12_gram108_run0 : Option (Grid 12) := box30493_12_gram108_run0Rows.map Grid.ofRows
private theorem box30493_12_gram108_run0_eq : (box30493_12_gram107_left.bind (run row30493Orientation.signs 3 0x983287208253)) = box30493_12_gram108_run0 := by decide +kernel

private theorem box30493_12_gram108_run : box30493_12_gram107_left.bind (run row30493Orientation.signs 3 0x983287208253) = box30493_12_gram108_run0 :=
  box30493_12_gram108_run0_eq

private def box30493_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram108_run0 0 0 3 5 (-89151482512147) false).map Grid.toRows)
private def box30493_12_gram108_left : Option (Grid 12) := box30493_12_gram108_leftRows.map Grid.ofRows
private theorem box30493_12_gram108_left_eq : splitChild? row30493Orientation.signs box30493_12_gram108_run0 0 0 3 5 (-89151482512147) false = box30493_12_gram108_left := by decide +kernel

private def box30493_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram108_run0 0 0 3 5 (-89151482512147) true).map Grid.toRows)
private def box30493_12_gram108_right : Option (Grid 12) := box30493_12_gram108_rightRows.map Grid.ofRows
private theorem box30493_12_gram108_right_eq : splitChild? row30493Orientation.signs box30493_12_gram108_run0 0 0 3 5 (-89151482512147) true = box30493_12_gram108_right := by decide +kernel

private theorem box30493_12_gram109_run : box30493_12_gram108_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram108_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram108_left

private def box30493_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram108_left 0 0 2 3 (88155971285023) false).map Grid.toRows)
private def box30493_12_gram109_left : Option (Grid 12) := box30493_12_gram109_leftRows.map Grid.ofRows
private theorem box30493_12_gram109_left_eq : splitChild? row30493Orientation.signs box30493_12_gram108_left 0 0 2 3 (88155971285023) false = box30493_12_gram109_left := by decide +kernel

private def box30493_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram108_left 0 0 2 3 (88155971285023) true).map Grid.toRows)
private def box30493_12_gram109_right : Option (Grid 12) := box30493_12_gram109_rightRows.map Grid.ofRows
private theorem box30493_12_gram109_right_eq : splitChild? row30493Orientation.signs box30493_12_gram108_left 0 0 2 3 (88155971285023) true = box30493_12_gram109_right := by decide +kernel

private def box30493_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram109_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175b075a2b3a1b3a08371203120a7b8a3b89286b375b1759853b280b860b5608160715021507120b075978376838073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_12_gram110_run0 : Option (Grid 12) := box30493_12_gram110_run0Rows.map Grid.ofRows
private theorem box30493_12_gram110_run0_eq : (box30493_12_gram109_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175b075a2b3a1b3a08371203120a7b8a3b89286b375b1759853b280b860b5608160715021507120b075978376838073956387538653825363526052753270325032)) = box30493_12_gram110_run0 := by decide +kernel

private def box30493_12_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram110_run0.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175))).map Grid.toRows)
private def box30493_12_gram110_run32 : Option (Grid 12) := box30493_12_gram110_run32Rows.map Grid.ofRows
private theorem box30493_12_gram110_run32_eq : (box30493_12_gram110_run0.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175)) = box30493_12_gram110_run32 := by decide +kernel

private def box30493_12_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram110_run32.bind (run row30493Orientation.signs 15 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8))).map Grid.toRows)
private def box30493_12_gram110_run64 : Option (Grid 12) := box30493_12_gram110_run64Rows.map Grid.ofRows
private theorem box30493_12_gram110_run64_eq : (box30493_12_gram110_run32.bind (run row30493Orientation.signs 15 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8)) = box30493_12_gram110_run64 := by decide +kernel

private theorem box30493_12_gram110_run : box30493_12_gram109_left.bind (run row30493Orientation.signs 79 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175b075a2b3a1b3a08371203120a7b8a3b89286b375b1759853b280b860b5608160715021507120b075978376838073956387538653825363526052753270325032) = box30493_12_gram110_run64 :=
  run_from_eq row30493Orientation.signs 32 47 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175b075a2b3a1b3a08371203120a7b8a3b89286b375b1759853b280b860b5608160715021507120b075978376838073956387538653825363526052753270325032 box30493_12_gram110_run0_eq (run_from_eq row30493Orientation.signs 32 15 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175 box30493_12_gram110_run32_eq (box30493_12_gram110_run64_eq))

def box30493_12_gram110 : Tree 12 := .close 79 0x81bab1a8a185b175a194a982a5b7a286a751a6b0b8a0a680a580a280a0b8a5b7b075a061a751a6b0b8a0a061a6b0b860b560a051a580b075a5b3a1b3a051a580b560a3b8a0b8b375b175b075a5b3a1b3a0414031b860b560b17591756175b075a2b3a1b3a08371203120a7b8a3b89286b375b1759853b280b860b5608160715021507120b075978376838073956387538653825363526052753270325032
private theorem box30493_12_gram110_checked : box30493_12_gram110.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram109_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram110_run (by decide +kernel)

private def box30493_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram109_right.bind (run row30493Orientation.signs 32 0x518081bab1a8b175b8a0b860b560a160b0a8a086a061a6b0a0b8b075a0414031b860b560a185b075a5b3a083817371203120a3b8b37543924231b860b56021503120b075926580739563875386532153635260529532753270325032))).map Grid.toRows)
private def box30493_12_gram111_run0 : Option (Grid 12) := box30493_12_gram111_run0Rows.map Grid.ofRows
private theorem box30493_12_gram111_run0_eq : (box30493_12_gram109_right.bind (run row30493Orientation.signs 32 0x518081bab1a8b175b8a0b860b560a160b0a8a086a061a6b0a0b8b075a0414031b860b560a185b075a5b3a083817371203120a3b8b37543924231b860b56021503120b075926580739563875386532153635260529532753270325032)) = box30493_12_gram111_run0 := by decide +kernel

private def box30493_12_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram111_run0.bind (run row30493Orientation.signs 14 0x518081bab1a8b175b8a0b860b560a160b0a8a086a061a6b0a0b8b075))).map Grid.toRows)
private def box30493_12_gram111_run32 : Option (Grid 12) := box30493_12_gram111_run32Rows.map Grid.ofRows
private theorem box30493_12_gram111_run32_eq : (box30493_12_gram111_run0.bind (run row30493Orientation.signs 14 0x518081bab1a8b175b8a0b860b560a160b0a8a086a061a6b0a0b8b075)) = box30493_12_gram111_run32 := by decide +kernel

private theorem box30493_12_gram111_run : box30493_12_gram109_right.bind (run row30493Orientation.signs 46 0x518081bab1a8b175b8a0b860b560a160b0a8a086a061a6b0a0b8b075a0414031b860b560a185b075a5b3a083817371203120a3b8b37543924231b860b56021503120b075926580739563875386532153635260529532753270325032) = box30493_12_gram111_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x518081bab1a8b175b8a0b860b560a160b0a8a086a061a6b0a0b8b075a0414031b860b560a185b075a5b3a083817371203120a3b8b37543924231b860b56021503120b075926580739563875386532153635260529532753270325032 box30493_12_gram111_run0_eq (box30493_12_gram111_run32_eq)

def box30493_12_gram111 : Tree 12 := .close 46 0x518081bab1a8b175b8a0b860b560a160b0a8a086a061a6b0a0b8b075a0414031b860b560a185b075a5b3a083817371203120a3b8b37543924231b860b56021503120b075926580739563875386532153635260529532753270325032
private theorem box30493_12_gram111_checked : box30493_12_gram111.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram109_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram111_run (by decide +kernel)

def box30493_12_gram109 : Tree 12 := .split 0 0x0 2 3 (88155971285023) box30493_12_gram110 box30493_12_gram111
private theorem box30493_12_gram109_checked : box30493_12_gram109.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram109_run box30493_12_gram109_left_eq box30493_12_gram109_right_eq box30493_12_gram110_checked box30493_12_gram111_checked

private def box30493_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram108_right.bind (run row30493Orientation.signs 19 0x5481312081738492816021507120312042108073875386537453215363526052953275325032))).map Grid.toRows)
private def box30493_12_gram112_run0 : Option (Grid 12) := box30493_12_gram112_run0Rows.map Grid.ofRows
private theorem box30493_12_gram112_run0_eq : (box30493_12_gram108_right.bind (run row30493Orientation.signs 19 0x5481312081738492816021507120312042108073875386537453215363526052953275325032)) = box30493_12_gram112_run0 := by decide +kernel

private theorem box30493_12_gram112_run : box30493_12_gram108_right.bind (run row30493Orientation.signs 19 0x5481312081738492816021507120312042108073875386537453215363526052953275325032) = box30493_12_gram112_run0 :=
  box30493_12_gram112_run0_eq

private def box30493_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram112_run0 0 0 2 3 (88155971285023) false).map Grid.toRows)
private def box30493_12_gram112_left : Option (Grid 12) := box30493_12_gram112_leftRows.map Grid.ofRows
private theorem box30493_12_gram112_left_eq : splitChild? row30493Orientation.signs box30493_12_gram112_run0 0 0 2 3 (88155971285023) false = box30493_12_gram112_left := by decide +kernel

private def box30493_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram112_run0 0 0 2 3 (88155971285023) true).map Grid.toRows)
private def box30493_12_gram112_right : Option (Grid 12) := box30493_12_gram112_rightRows.map Grid.ofRows
private theorem box30493_12_gram112_right_eq : splitChild? row30493Orientation.signs box30493_12_gram112_run0 0 0 2 3 (88155971285023) true = box30493_12_gram112_right := by decide +kernel

private def box30493_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram112_left.bind (run row30493Orientation.signs 32 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b0754392749174314231b860b560745042107493439140317120312092869175b075985354712150712074989783807398639563875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_12_gram113_run0 : Option (Grid 12) := box30493_12_gram113_run0Rows.map Grid.ofRows
private theorem box30493_12_gram113_run0_eq : (box30493_12_gram112_left.bind (run row30493Orientation.signs 32 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b0754392749174314231b860b560745042107493439140317120312092869175b075985354712150712074989783807398639563875386538253215363526052753270325032)) = box30493_12_gram113_run0 := by decide +kernel

private def box30493_12_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram113_run0.bind (run row30493Orientation.signs 32 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b07543927491))).map Grid.toRows)
private def box30493_12_gram113_run32 : Option (Grid 12) := box30493_12_gram113_run32Rows.map Grid.ofRows
private theorem box30493_12_gram113_run32_eq : (box30493_12_gram113_run0.bind (run row30493Orientation.signs 32 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b07543927491)) = box30493_12_gram113_run32 := by decide +kernel

private def box30493_12_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram113_run32.bind (run row30493Orientation.signs 23 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492))).map Grid.toRows)
private def box30493_12_gram113_run64 : Option (Grid 12) := box30493_12_gram113_run64Rows.map Grid.ofRows
private theorem box30493_12_gram113_run64_eq : (box30493_12_gram113_run32.bind (run row30493Orientation.signs 23 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492)) = box30493_12_gram113_run64 := by decide +kernel

private theorem box30493_12_gram113_run : box30493_12_gram112_left.bind (run row30493Orientation.signs 87 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b0754392749174314231b860b560745042107493439140317120312092869175b075985354712150712074989783807398639563875386538253215363526052753270325032) = box30493_12_gram113_run64 :=
  run_from_eq row30493Orientation.signs 32 55 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b0754392749174314231b860b560745042107493439140317120312092869175b075985354712150712074989783807398639563875386538253215363526052753270325032 box30493_12_gram113_run0_eq (run_from_eq row30493Orientation.signs 32 23 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b07543927491 box30493_12_gram113_run32_eq (box30493_12_gram113_run64_eq))

def box30493_12_gram113 : Tree 12 := .close 87 0x3296928663958694958492848693649342936453425384924392438298425471423184bab4a8429774b5b4538492439254714231b860b56084ba429774b5b07543925471b4314231b860b56074b5b375b175b075b1a4a1b34392b43154314231b560a3b8b375b175b0754392749174314231b860b560745042107493439140317120312092869175b075985354712150712074989783807398639563875386538253215363526052753270325032
private theorem box30493_12_gram113_checked : box30493_12_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram112_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram113_run (by decide +kernel)

private def box30493_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram112_right.bind (run row30493Orientation.signs 32 0xb1a881a6b1756175a1947683a982a6b086b0b8a0a280b860b560a160a0b8b0a8a286a061a6b0b8a0a680b075a061a6b0a280b560a061a0b8a18591756175b075a6b3a5b3a083b860b56081607120a3b89286b375b0759853a680b860b56061502150b0759783768380739563a063875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_12_gram114_run0 : Option (Grid 12) := box30493_12_gram114_run0Rows.map Grid.ofRows
private theorem box30493_12_gram114_run0_eq : (box30493_12_gram112_right.bind (run row30493Orientation.signs 32 0xb1a881a6b1756175a1947683a982a6b086b0b8a0a280b860b560a160a0b8b0a8a286a061a6b0b8a0a680b075a061a6b0a280b560a061a0b8a18591756175b075a6b3a5b3a083b860b56081607120a3b89286b375b0759853a680b860b56061502150b0759783768380739563a063875386538253635260529832753270325032)) = box30493_12_gram114_run0 := by decide +kernel

private def box30493_12_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram114_run0.bind (run row30493Orientation.signs 32 0xb1a881a6b1756175a1947683a982a6b086b0b8a0a280b860b560a160a0b8b0a8a286a061a6b0b8a0a680b075a061a6b0a280b560a061a0b8a18591756175b075))).map Grid.toRows)
private def box30493_12_gram114_run32 : Option (Grid 12) := box30493_12_gram114_run32Rows.map Grid.ofRows
private theorem box30493_12_gram114_run32_eq : (box30493_12_gram114_run0.bind (run row30493Orientation.signs 32 0xb1a881a6b1756175a1947683a982a6b086b0b8a0a280b860b560a160a0b8b0a8a286a061a6b0b8a0a680b075a061a6b0a280b560a061a0b8a18591756175b075)) = box30493_12_gram114_run32 := by decide +kernel

private theorem box30493_12_gram114_run : box30493_12_gram112_right.bind (run row30493Orientation.signs 64 0xb1a881a6b1756175a1947683a982a6b086b0b8a0a280b860b560a160a0b8b0a8a286a061a6b0b8a0a680b075a061a6b0a280b560a061a0b8a18591756175b075a6b3a5b3a083b860b56081607120a3b89286b375b0759853a680b860b56061502150b0759783768380739563a063875386538253635260529832753270325032) = box30493_12_gram114_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xb1a881a6b1756175a1947683a982a6b086b0b8a0a280b860b560a160a0b8b0a8a286a061a6b0b8a0a680b075a061a6b0a280b560a061a0b8a18591756175b075a6b3a5b3a083b860b56081607120a3b89286b375b0759853a680b860b56061502150b0759783768380739563a063875386538253635260529832753270325032 box30493_12_gram114_run0_eq (box30493_12_gram114_run32_eq)

def box30493_12_gram114 : Tree 12 := .close 64 0xb1a881a6b1756175a1947683a982a6b086b0b8a0a280b860b560a160a0b8b0a8a286a061a6b0b8a0a680b075a061a6b0a280b560a061a0b8a18591756175b075a6b3a5b3a083b860b56081607120a3b89286b375b0759853a680b860b56061502150b0759783768380739563a063875386538253635260529832753270325032
private theorem box30493_12_gram114_checked : box30493_12_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram112_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram114_run (by decide +kernel)

def box30493_12_gram112 : Tree 12 := .split 19 0x5481312081738492816021507120312042108073875386537453215363526052953275325032 2 3 (88155971285023) box30493_12_gram113 box30493_12_gram114
private theorem box30493_12_gram112_checked : box30493_12_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram112_run box30493_12_gram112_left_eq box30493_12_gram112_right_eq box30493_12_gram113_checked box30493_12_gram114_checked

def box30493_12_gram108 : Tree 12 := .split 3 0x983287208253 3 5 (-89151482512147) box30493_12_gram109 box30493_12_gram112
private theorem box30493_12_gram108_checked : box30493_12_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram107_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram108_run box30493_12_gram108_left_eq box30493_12_gram108_right_eq box30493_12_gram109_checked box30493_12_gram112_checked

private def box30493_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram107_right.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_12_gram115_run0 : Option (Grid 12) := box30493_12_gram115_run0Rows.map Grid.ofRows
private theorem box30493_12_gram115_run0_eq : (box30493_12_gram107_right.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_12_gram115_run0 := by decide +kernel

private theorem box30493_12_gram115_run : box30493_12_gram107_right.bind (run row30493Orientation.signs 2 0x87207032) = box30493_12_gram115_run0 :=
  box30493_12_gram115_run0_eq

private def box30493_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram115_run0 0 0 3 5 (-89151482512147) false).map Grid.toRows)
private def box30493_12_gram115_left : Option (Grid 12) := box30493_12_gram115_leftRows.map Grid.ofRows
private theorem box30493_12_gram115_left_eq : splitChild? row30493Orientation.signs box30493_12_gram115_run0 0 0 3 5 (-89151482512147) false = box30493_12_gram115_left := by decide +kernel

private def box30493_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram115_run0 0 0 3 5 (-89151482512147) true).map Grid.toRows)
private def box30493_12_gram115_right : Option (Grid 12) := box30493_12_gram115_rightRows.map Grid.ofRows
private theorem box30493_12_gram115_right_eq : splitChild? row30493Orientation.signs box30493_12_gram115_run0 0 0 3 5 (-89151482512147) true = box30493_12_gram115_right := by decide +kernel

private theorem box30493_12_gram116_run : box30493_12_gram115_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram115_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram115_left

private def box30493_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram115_left 0 0 2 3 (97627942023571) false).map Grid.toRows)
private def box30493_12_gram116_left : Option (Grid 12) := box30493_12_gram116_leftRows.map Grid.ofRows
private theorem box30493_12_gram116_left_eq : splitChild? row30493Orientation.signs box30493_12_gram115_left 0 0 2 3 (97627942023571) false = box30493_12_gram116_left := by decide +kernel

private def box30493_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram115_left 0 0 2 3 (97627942023571) true).map Grid.toRows)
private def box30493_12_gram116_right : Option (Grid 12) := box30493_12_gram116_rightRows.map Grid.ofRows
private theorem box30493_12_gram116_right_eq : splitChild? row30493Orientation.signs box30493_12_gram115_left 0 0 2 3 (97627942023571) true = box30493_12_gram116_right := by decide +kernel

private def box30493_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram116_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b381734031b860b56071203120a3b8b375b07543924231b860b56021503120b0758073875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_12_gram117_run0 : Option (Grid 12) := box30493_12_gram117_run0Rows.map Grid.ofRows
private theorem box30493_12_gram117_run0_eq : (box30493_12_gram116_left.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b381734031b860b56071203120a3b8b375b07543924231b860b56021503120b0758073875386538253215363526052753270325032)) = box30493_12_gram117_run0 := by decide +kernel

private def box30493_12_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram117_run0.bind (run row30493Orientation.signs 6 0x821081baa1b8b1a8b8a0b860))).map Grid.toRows)
private def box30493_12_gram117_run32 : Option (Grid 12) := box30493_12_gram117_run32Rows.map Grid.ofRows
private theorem box30493_12_gram117_run32_eq : (box30493_12_gram117_run0.bind (run row30493Orientation.signs 6 0x821081baa1b8b1a8b8a0b860)) = box30493_12_gram117_run32 := by decide +kernel

private theorem box30493_12_gram117_run : box30493_12_gram116_left.bind (run row30493Orientation.signs 38 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b381734031b860b56071203120a3b8b375b07543924231b860b56021503120b0758073875386538253215363526052753270325032) = box30493_12_gram117_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b381734031b860b56071203120a3b8b375b07543924231b860b56021503120b0758073875386538253215363526052753270325032 box30493_12_gram117_run0_eq (box30493_12_gram117_run32_eq)

def box30493_12_gram117 : Tree 12 := .close 38 0x821081baa1b8b1a8b8a0b860b160b0a8a041a185b075a5b381734031b860b56071203120a3b8b375b07543924231b860b56021503120b0758073875386538253215363526052753270325032
private theorem box30493_12_gram117_checked : box30493_12_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram116_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram117_run (by decide +kernel)

private def box30493_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram116_right.bind (run row30493Orientation.signs 32 0x821081bab1a4a1b3b160b450a3b8549774b5b375b075b1a4a1b3b853b860b560b1608160b450a3b8549774b5b375b0756153607276324031b860b56086507650b45031205497b075749397838073875321536352605298329532753270325032))).map Grid.toRows)
private def box30493_12_gram118_run0 : Option (Grid 12) := box30493_12_gram118_run0Rows.map Grid.ofRows
private theorem box30493_12_gram118_run0_eq : (box30493_12_gram116_right.bind (run row30493Orientation.signs 32 0x821081bab1a4a1b3b160b450a3b8549774b5b375b075b1a4a1b3b853b860b560b1608160b450a3b8549774b5b375b0756153607276324031b860b56086507650b45031205497b075749397838073875321536352605298329532753270325032)) = box30493_12_gram118_run0 := by decide +kernel

private def box30493_12_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram118_run0.bind (run row30493Orientation.signs 16 0x821081bab1a4a1b3b160b450a3b8549774b5b375b075b1a4a1b3b853b860b560))).map Grid.toRows)
private def box30493_12_gram118_run32 : Option (Grid 12) := box30493_12_gram118_run32Rows.map Grid.ofRows
private theorem box30493_12_gram118_run32_eq : (box30493_12_gram118_run0.bind (run row30493Orientation.signs 16 0x821081bab1a4a1b3b160b450a3b8549774b5b375b075b1a4a1b3b853b860b560)) = box30493_12_gram118_run32 := by decide +kernel

private theorem box30493_12_gram118_run : box30493_12_gram116_right.bind (run row30493Orientation.signs 48 0x821081bab1a4a1b3b160b450a3b8549774b5b375b075b1a4a1b3b853b860b560b1608160b450a3b8549774b5b375b0756153607276324031b860b56086507650b45031205497b075749397838073875321536352605298329532753270325032) = box30493_12_gram118_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x821081bab1a4a1b3b160b450a3b8549774b5b375b075b1a4a1b3b853b860b560b1608160b450a3b8549774b5b375b0756153607276324031b860b56086507650b45031205497b075749397838073875321536352605298329532753270325032 box30493_12_gram118_run0_eq (box30493_12_gram118_run32_eq)

def box30493_12_gram118 : Tree 12 := .close 48 0x821081bab1a4a1b3b160b450a3b8549774b5b375b075b1a4a1b3b853b860b560b1608160b450a3b8549774b5b375b0756153607276324031b860b56086507650b45031205497b075749397838073875321536352605298329532753270325032
private theorem box30493_12_gram118_checked : box30493_12_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram116_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram118_run (by decide +kernel)

def box30493_12_gram116 : Tree 12 := .split 0 0x0 2 3 (97627942023571) box30493_12_gram117 box30493_12_gram118
private theorem box30493_12_gram116_checked : box30493_12_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram116_run box30493_12_gram116_left_eq box30493_12_gram116_right_eq box30493_12_gram117_checked box30493_12_gram118_checked

private def box30493_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram115_right.bind (run row30493Orientation.signs 9 0x817321534031712031208753825321537532))).map Grid.toRows)
private def box30493_12_gram119_run0 : Option (Grid 12) := box30493_12_gram119_run0Rows.map Grid.ofRows
private theorem box30493_12_gram119_run0_eq : (box30493_12_gram115_right.bind (run row30493Orientation.signs 9 0x817321534031712031208753825321537532)) = box30493_12_gram119_run0 := by decide +kernel

private theorem box30493_12_gram119_run : box30493_12_gram115_right.bind (run row30493Orientation.signs 9 0x817321534031712031208753825321537532) = box30493_12_gram119_run0 :=
  box30493_12_gram119_run0_eq

private def box30493_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram119_run0 0 0 2 3 (97627942023571) false).map Grid.toRows)
private def box30493_12_gram119_left : Option (Grid 12) := box30493_12_gram119_leftRows.map Grid.ofRows
private theorem box30493_12_gram119_left_eq : splitChild? row30493Orientation.signs box30493_12_gram119_run0 0 0 2 3 (97627942023571) false = box30493_12_gram119_left := by decide +kernel

private def box30493_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram119_run0 0 0 2 3 (97627942023571) true).map Grid.toRows)
private def box30493_12_gram119_right : Option (Grid 12) := box30493_12_gram119_rightRows.map Grid.ofRows
private theorem box30493_12_gram119_right_eq : splitChild? row30493Orientation.signs box30493_12_gram119_run0 0 0 2 3 (97627942023571) true = box30493_12_gram119_right := by decide +kernel

private def box30493_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram119_left.bind (run row30493Orientation.signs 32 0x518081baa185b175b1a4a5b3a382a280a0414031b860b560b450a3b8a0b8a185b375b075a5b3a2b3a08381734392547142314031b280b860b56071203120a3b874989286b375b075b860b5602150b07597838073986398538753865374538253439263526052953275327032503254814231))).map Grid.toRows)
private def box30493_12_gram120_run0 : Option (Grid 12) := box30493_12_gram120_run0Rows.map Grid.ofRows
private theorem box30493_12_gram120_run0_eq : (box30493_12_gram119_left.bind (run row30493Orientation.signs 32 0x518081baa185b175b1a4a5b3a382a280a0414031b860b560b450a3b8a0b8a185b375b075a5b3a2b3a08381734392547142314031b280b860b56071203120a3b874989286b375b075b860b5602150b07597838073986398538753865374538253439263526052953275327032503254814231)) = box30493_12_gram120_run0 := by decide +kernel

private def box30493_12_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram120_run0.bind (run row30493Orientation.signs 25 0x518081baa185b175b1a4a5b3a382a280a0414031b860b560b450a3b8a0b8a185b375b075a5b3a2b3a0838173439254714231))).map Grid.toRows)
private def box30493_12_gram120_run32 : Option (Grid 12) := box30493_12_gram120_run32Rows.map Grid.ofRows
private theorem box30493_12_gram120_run32_eq : (box30493_12_gram120_run0.bind (run row30493Orientation.signs 25 0x518081baa185b175b1a4a5b3a382a280a0414031b860b560b450a3b8a0b8a185b375b075a5b3a2b3a0838173439254714231)) = box30493_12_gram120_run32 := by decide +kernel

private theorem box30493_12_gram120_run : box30493_12_gram119_left.bind (run row30493Orientation.signs 57 0x518081baa185b175b1a4a5b3a382a280a0414031b860b560b450a3b8a0b8a185b375b075a5b3a2b3a08381734392547142314031b280b860b56071203120a3b874989286b375b075b860b5602150b07597838073986398538753865374538253439263526052953275327032503254814231) = box30493_12_gram120_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0x518081baa185b175b1a4a5b3a382a280a0414031b860b560b450a3b8a0b8a185b375b075a5b3a2b3a08381734392547142314031b280b860b56071203120a3b874989286b375b075b860b5602150b07597838073986398538753865374538253439263526052953275327032503254814231 box30493_12_gram120_run0_eq (box30493_12_gram120_run32_eq)

def box30493_12_gram120 : Tree 12 := .close 57 0x518081baa185b175b1a4a5b3a382a280a0414031b860b560b450a3b8a0b8a185b375b075a5b3a2b3a08381734392547142314031b280b860b56071203120a3b874989286b375b075b860b5602150b07597838073986398538753865374538253439263526052953275327032503254814231
private theorem box30493_12_gram120_checked : box30493_12_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram120_run (by decide +kernel)

private def box30493_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram119_right.bind (run row30493Orientation.signs 32 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b07521537492439242314031b860b560745031205497b075749397838073986387538653825321534392438263526052983295327532703250324231403131204210))).map Grid.toRows)
private def box30493_12_gram121_run0 : Option (Grid 12) := box30493_12_gram121_run0Rows.map Grid.ofRows
private theorem box30493_12_gram121_run0_eq : (box30493_12_gram119_right.bind (run row30493Orientation.signs 32 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b07521537492439242314031b860b560745031205497b075749397838073986387538653825321534392438263526052983295327532703250324231403131204210)) = box30493_12_gram121_run0 := by decide +kernel

private def box30493_12_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram121_run0.bind (run row30493Orientation.signs 32 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b075))).map Grid.toRows)
private def box30493_12_gram121_run32 : Option (Grid 12) := box30493_12_gram121_run32Rows.map Grid.ofRows
private theorem box30493_12_gram121_run32_eq : (box30493_12_gram121_run0.bind (run row30493Orientation.signs 32 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b075)) = box30493_12_gram121_run32 := by decide +kernel

private def box30493_12_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram121_run32.bind (run row30493Orientation.signs 1 0x2180))).map Grid.toRows)
private def box30493_12_gram121_run64 : Option (Grid 12) := box30493_12_gram121_run64Rows.map Grid.ofRows
private theorem box30493_12_gram121_run64_eq : (box30493_12_gram121_run32.bind (run row30493Orientation.signs 1 0x2180)) = box30493_12_gram121_run64 := by decide +kernel

private theorem box30493_12_gram121_run : box30493_12_gram119_right.bind (run row30493Orientation.signs 65 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b07521537492439242314031b860b560745031205497b075749397838073986387538653825321534392438263526052983295327532703250324231403131204210) = box30493_12_gram121_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b07521537492439242314031b860b560745031205497b075749397838073986387538653825321534392438263526052983295327532703250324231403131204210 box30493_12_gram121_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b075 box30493_12_gram121_run32_eq (box30493_12_gram121_run64_eq))

def box30493_12_gram121 : Tree 12 := .close 65 0x218081bab175b1a4a1b38173b860b560b160b45071203120a3b8b375b075b1a4a1b3b8536153215354714031b860b560b160b450745071203120a3b85497b375b07521537492439242314031b860b560745031205497b075749397838073986387538653825321534392438263526052983295327532703250324231403131204210
private theorem box30493_12_gram121_checked : box30493_12_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram121_run (by decide +kernel)

def box30493_12_gram119 : Tree 12 := .split 9 0x817321534031712031208753825321537532 2 3 (97627942023571) box30493_12_gram120 box30493_12_gram121
private theorem box30493_12_gram119_checked : box30493_12_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram115_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram119_run box30493_12_gram119_left_eq box30493_12_gram119_right_eq box30493_12_gram120_checked box30493_12_gram121_checked

def box30493_12_gram115 : Tree 12 := .split 2 0x87207032 3 5 (-89151482512147) box30493_12_gram116 box30493_12_gram119
private theorem box30493_12_gram115_checked : box30493_12_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram107_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram115_run box30493_12_gram115_left_eq box30493_12_gram115_right_eq box30493_12_gram116_checked box30493_12_gram119_checked

def box30493_12_gram107 : Tree 12 := .split 0 0x0 2 3 (92891956654297) box30493_12_gram108 box30493_12_gram115
theorem box30493_12_gram107_checked : box30493_12_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram107_run box30493_12_gram107_left_eq box30493_12_gram107_right_eq box30493_12_gram108_checked box30493_12_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
