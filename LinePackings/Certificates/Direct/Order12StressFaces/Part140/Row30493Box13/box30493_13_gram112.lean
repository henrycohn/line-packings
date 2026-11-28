module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

/-! # Gram checks for row 30493 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram111_left.bind (run row30493Orientation.signs 3 0x983287208253))).map Grid.toRows)
private def box30493_13_gram112_run0 : Option (Grid 12) := box30493_13_gram112_run0Rows.map Grid.ofRows
private theorem box30493_13_gram112_run0_eq : (box30493_13_gram111_left.bind (run row30493Orientation.signs 3 0x983287208253)) = box30493_13_gram112_run0 := by decide +kernel

private theorem box30493_13_gram112_run : box30493_13_gram111_left.bind (run row30493Orientation.signs 3 0x983287208253) = box30493_13_gram112_run0 :=
  box30493_13_gram112_run0_eq

private def box30493_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram112_run0 0 0 3 5 (-89996499323132) false).map Grid.toRows)
private def box30493_13_gram112_left : Option (Grid 12) := box30493_13_gram112_leftRows.map Grid.ofRows
private theorem box30493_13_gram112_left_eq : splitChild? row30493Orientation.signs box30493_13_gram112_run0 0 0 3 5 (-89996499323132) false = box30493_13_gram112_left := by decide +kernel

private def box30493_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram112_run0 0 0 3 5 (-89996499323132) true).map Grid.toRows)
private def box30493_13_gram112_right : Option (Grid 12) := box30493_13_gram112_rightRows.map Grid.ofRows
private theorem box30493_13_gram112_right_eq : splitChild? row30493Orientation.signs box30493_13_gram112_run0 0 0 3 5 (-89996499323132) true = box30493_13_gram112_right := by decide +kernel

private theorem box30493_13_gram113_run : box30493_13_gram112_left.bind (run row30493Orientation.signs 0 0x0) = box30493_13_gram112_left :=
  run_from_zero row30493Orientation.signs 0 box30493_13_gram112_left

private def box30493_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram112_left 0 0 2 3 (88215046107117) false).map Grid.toRows)
private def box30493_13_gram113_left : Option (Grid 12) := box30493_13_gram113_leftRows.map Grid.ofRows
private theorem box30493_13_gram113_left_eq : splitChild? row30493Orientation.signs box30493_13_gram112_left 0 0 2 3 (88215046107117) false = box30493_13_gram113_left := by decide +kernel

private def box30493_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram112_left 0 0 2 3 (88215046107117) true).map Grid.toRows)
private def box30493_13_gram113_right : Option (Grid 12) := box30493_13_gram113_rightRows.map Grid.ofRows
private theorem box30493_13_gram113_right_eq : splitChild? row30493Orientation.signs box30493_13_gram112_left 0 0 2 3 (88215046107117) true = box30493_13_gram113_right := by decide +kernel

private def box30493_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram113_left.bind (run row30493Orientation.signs 26 0xa3b8a5b7b375b175b075a7b3a083b860b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_13_gram114_run0 : Option (Grid 12) := box30493_13_gram114_run0Rows.map Grid.ofRows
private theorem box30493_13_gram114_run0_eq : (box30493_13_gram113_left.bind (run row30493Orientation.signs 26 0xa3b8a5b7b375b175b075a7b3a083b860b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032)) = box30493_13_gram114_run0 := by decide +kernel

private theorem box30493_13_gram114_run : box30493_13_gram113_left.bind (run row30493Orientation.signs 26 0xa3b8a5b7b375b175b075a7b3a083b860b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032) = box30493_13_gram114_run0 :=
  box30493_13_gram114_run0_eq

private def box30493_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram114_run0 0 0 3 5 (-92828963287714) false).map Grid.toRows)
private def box30493_13_gram114_left : Option (Grid 12) := box30493_13_gram114_leftRows.map Grid.ofRows
private theorem box30493_13_gram114_left_eq : splitChild? row30493Orientation.signs box30493_13_gram114_run0 0 0 3 5 (-92828963287714) false = box30493_13_gram114_left := by decide +kernel

private def box30493_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram114_run0 0 0 3 5 (-92828963287714) true).map Grid.toRows)
private def box30493_13_gram114_right : Option (Grid 12) := box30493_13_gram114_rightRows.map Grid.ofRows
private theorem box30493_13_gram114_right_eq : splitChild? row30493Orientation.signs box30493_13_gram114_run0 0 0 3 5 (-92828963287714) true = box30493_13_gram114_right := by decide +kernel

private def box30493_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram114_left.bind (run row30493Orientation.signs 30 0x81baa185b175a194a5b3a982a280b560a3b8a0b8a28692869175b07581739853a051b860a5b3a1b39783807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_13_gram115_run0 : Option (Grid 12) := box30493_13_gram115_run0Rows.map Grid.ofRows
private theorem box30493_13_gram115_run0_eq : (box30493_13_gram114_left.bind (run row30493Orientation.signs 30 0x81baa185b175a194a5b3a982a280b560a3b8a0b8a28692869175b07581739853a051b860a5b3a1b39783807395638753865382536352605275325032)) = box30493_13_gram115_run0 := by decide +kernel

private theorem box30493_13_gram115_run : box30493_13_gram114_left.bind (run row30493Orientation.signs 30 0x81baa185b175a194a5b3a982a280b560a3b8a0b8a28692869175b07581739853a051b860a5b3a1b39783807395638753865382536352605275325032) = box30493_13_gram115_run0 :=
  box30493_13_gram115_run0_eq

def box30493_13_gram115 : Tree 12 := .close 30 0x81baa185b175a194a5b3a982a280b560a3b8a0b8a28692869175b07581739853a051b860a5b3a1b39783807395638753865382536352605275325032
private theorem box30493_13_gram115_checked : box30493_13_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram114_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram115_run (by decide +kernel)

private def box30493_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram114_right.bind (run row30493Orientation.signs 32 0x31baa3b8b375b175a194a982a280b56071203120a0b892869175b075a2b397839853a051b860b56021507120b075a5b3a1b380739563b26387538653825321536352605275325032b560))).map Grid.toRows)
private def box30493_13_gram116_run0 : Option (Grid 12) := box30493_13_gram116_run0Rows.map Grid.ofRows
private theorem box30493_13_gram116_run0_eq : (box30493_13_gram114_right.bind (run row30493Orientation.signs 32 0x31baa3b8b375b175a194a982a280b56071203120a0b892869175b075a2b397839853a051b860b56021507120b075a5b3a1b380739563b26387538653825321536352605275325032b560)) = box30493_13_gram116_run0 := by decide +kernel

private def box30493_13_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram116_run0.bind (run row30493Orientation.signs 5 0x31baa3b8b375b175a194))).map Grid.toRows)
private def box30493_13_gram116_run32 : Option (Grid 12) := box30493_13_gram116_run32Rows.map Grid.ofRows
private theorem box30493_13_gram116_run32_eq : (box30493_13_gram116_run0.bind (run row30493Orientation.signs 5 0x31baa3b8b375b175a194)) = box30493_13_gram116_run32 := by decide +kernel

private theorem box30493_13_gram116_run : box30493_13_gram114_right.bind (run row30493Orientation.signs 37 0x31baa3b8b375b175a194a982a280b56071203120a0b892869175b075a2b397839853a051b860b56021507120b075a5b3a1b380739563b26387538653825321536352605275325032b560) = box30493_13_gram116_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x31baa3b8b375b175a194a982a280b56071203120a0b892869175b075a2b397839853a051b860b56021507120b075a5b3a1b380739563b26387538653825321536352605275325032b560 box30493_13_gram116_run0_eq (box30493_13_gram116_run32_eq)

def box30493_13_gram116 : Tree 12 := .close 37 0x31baa3b8b375b175a194a982a280b56071203120a0b892869175b075a2b397839853a051b860b56021507120b075a5b3a1b380739563b26387538653825321536352605275325032b560
private theorem box30493_13_gram116_checked : box30493_13_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram114_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram116_run (by decide +kernel)

def box30493_13_gram114 : Tree 12 := .split 26 0xa3b8a5b7b375b175b075a7b3a083b860b56071203120a3b8b375b075b860b5602150b07580738753865363526052753270325032 3 5 (-92828963287714) box30493_13_gram115 box30493_13_gram116
private theorem box30493_13_gram114_checked : box30493_13_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram113_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram114_run box30493_13_gram114_left_eq box30493_13_gram114_right_eq box30493_13_gram115_checked box30493_13_gram116_checked

private def box30493_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram113_right.bind (run row30493Orientation.signs 32 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b89286b375b175b075985343924231b860b560215071203120b07580739563875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_13_gram117_run0 : Option (Grid 12) := box30493_13_gram117_run0Rows.map Grid.ofRows
private theorem box30493_13_gram117_run0_eq : (box30493_13_gram113_right.bind (run row30493Orientation.signs 32 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b89286b375b175b075985343924231b860b560215071203120b07580739563875386538253215363526052753270325032)) = box30493_13_gram117_run0 := by decide +kernel

private def box30493_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram117_run0.bind (run row30493Orientation.signs 32 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173))).map Grid.toRows)
private def box30493_13_gram117_run32 : Option (Grid 12) := box30493_13_gram117_run32Rows.map Grid.ofRows
private theorem box30493_13_gram117_run32_eq : (box30493_13_gram117_run0.bind (run row30493Orientation.signs 32 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173)) = box30493_13_gram117_run32 := by decide +kernel

private def box30493_13_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram117_run32.bind (run row30493Orientation.signs 27 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0))).map Grid.toRows)
private def box30493_13_gram117_run64 : Option (Grid 12) := box30493_13_gram117_run64Rows.map Grid.ofRows
private theorem box30493_13_gram117_run64_eq : (box30493_13_gram117_run32.bind (run row30493Orientation.signs 27 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0)) = box30493_13_gram117_run64 := by decide +kernel

private theorem box30493_13_gram117_run : box30493_13_gram113_right.bind (run row30493Orientation.signs 91 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b89286b375b175b075985343924231b860b560215071203120b07580739563875386538253215363526052753270325032) = box30493_13_gram117_run64 :=
  run_from_eq row30493Orientation.signs 32 59 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b89286b375b175b075985343924231b860b560215071203120b07580739563875386538253215363526052753270325032 box30493_13_gram117_run0_eq (run_from_eq row30493Orientation.signs 32 27 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173 box30493_13_gram117_run32_eq (box30493_13_gram117_run64_eq))

def box30493_13_gram117 : Tree 12 := .close 91 0x80bab075a061a6b06180b860b56081baa0b8b0a86185b175b075a061a6b086b0b8a0b860b56081baa0b8b1a8b0a8b175b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a160a0b8a061a6b0b8a0a0b8b075a061a6b0b8a0b560a0b8b075a0414031b860b560b075a1b3a0838173615343924231b560b16071203120a3b89286b375b175b075985343924231b860b560215071203120b07580739563875386538253215363526052753270325032
private theorem box30493_13_gram117_checked : box30493_13_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram113_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram117_run (by decide +kernel)

def box30493_13_gram113 : Tree 12 := .split 0 0x0 2 3 (88215046107117) box30493_13_gram114 box30493_13_gram117
private theorem box30493_13_gram113_checked : box30493_13_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram113_run box30493_13_gram113_left_eq box30493_13_gram113_right_eq box30493_13_gram114_checked box30493_13_gram117_checked

private def box30493_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram112_right.bind (run row30493Orientation.signs 4 0x5497745395327532))).map Grid.toRows)
private def box30493_13_gram118_run0 : Option (Grid 12) := box30493_13_gram118_run0Rows.map Grid.ofRows
private theorem box30493_13_gram118_run0_eq : (box30493_13_gram112_right.bind (run row30493Orientation.signs 4 0x5497745395327532)) = box30493_13_gram118_run0 := by decide +kernel

private theorem box30493_13_gram118_run : box30493_13_gram112_right.bind (run row30493Orientation.signs 4 0x5497745395327532) = box30493_13_gram118_run0 :=
  box30493_13_gram118_run0_eq

private def box30493_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram118_run0 0 0 2 3 (88215046107117) false).map Grid.toRows)
private def box30493_13_gram118_left : Option (Grid 12) := box30493_13_gram118_leftRows.map Grid.ofRows
private theorem box30493_13_gram118_left_eq : splitChild? row30493Orientation.signs box30493_13_gram118_run0 0 0 2 3 (88215046107117) false = box30493_13_gram118_left := by decide +kernel

private def box30493_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram118_run0 0 0 2 3 (88215046107117) true).map Grid.toRows)
private def box30493_13_gram118_right : Option (Grid 12) := box30493_13_gram118_rightRows.map Grid.ofRows
private theorem box30493_13_gram118_right_eq : splitChild? row30493Orientation.signs box30493_13_gram118_run0 0 0 2 3 (88215046107117) true = box30493_13_gram118_right := by decide +kernel

private def box30493_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram118_left.bind (run row30493Orientation.signs 32 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175b07543925431423143915471b860b56042109175b0754031b5607120312074989286b07598532150978380739863956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_13_gram119_run0 : Option (Grid 12) := box30493_13_gram119_run0Rows.map Grid.ofRows
private theorem box30493_13_gram119_run0_eq : (box30493_13_gram118_left.bind (run row30493Orientation.signs 32 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175b07543925431423143915471b860b56042109175b0754031b5607120312074989286b07598532150978380739863956387538653825363526052753270325032)) = box30493_13_gram119_run0 := by decide +kernel

private def box30493_13_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram119_run0.bind (run row30493Orientation.signs 32 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175))).map Grid.toRows)
private def box30493_13_gram119_run32 : Option (Grid 12) := box30493_13_gram119_run32Rows.map Grid.ofRows
private theorem box30493_13_gram119_run32_eq : (box30493_13_gram119_run0.bind (run row30493Orientation.signs 32 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175)) = box30493_13_gram119_run32 := by decide +kernel

private def box30493_13_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram119_run32.bind (run row30493Orientation.signs 7 0x84ba429774b57495b47543925471))).map Grid.toRows)
private def box30493_13_gram119_run64 : Option (Grid 12) := box30493_13_gram119_run64Rows.map Grid.ofRows
private theorem box30493_13_gram119_run64_eq : (box30493_13_gram119_run32.bind (run row30493Orientation.signs 7 0x84ba429774b57495b47543925471)) = box30493_13_gram119_run64 := by decide +kernel

private theorem box30493_13_gram119_run : box30493_13_gram118_left.bind (run row30493Orientation.signs 71 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175b07543925431423143915471b860b56042109175b0754031b5607120312074989286b07598532150978380739863956387538653825363526052753270325032) = box30493_13_gram119_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175b07543925431423143915471b860b56042109175b0754031b5607120312074989286b07598532150978380739863956387538653825363526052753270325032 box30493_13_gram119_run0_eq (run_from_eq row30493Orientation.signs 32 7 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175 box30493_13_gram119_run32_eq (box30493_13_gram119_run64_eq))

private def box30493_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram119_run64 0 0 3 5 (-87164035358550) false).map Grid.toRows)
private def box30493_13_gram119_left : Option (Grid 12) := box30493_13_gram119_leftRows.map Grid.ofRows
private theorem box30493_13_gram119_left_eq : splitChild? row30493Orientation.signs box30493_13_gram119_run64 0 0 3 5 (-87164035358550) false = box30493_13_gram119_left := by decide +kernel

private def box30493_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram119_run64 0 0 3 5 (-87164035358550) true).map Grid.toRows)
private def box30493_13_gram119_right : Option (Grid 12) := box30493_13_gram119_rightRows.map Grid.ofRows
private theorem box30493_13_gram119_right_eq : splitChild? row30493Orientation.signs box30493_13_gram119_run64 0 0 3 5 (-87164035358550) true = box30493_13_gram119_right := by decide +kernel

private def box30493_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram119_left.bind (run row30493Orientation.signs 32 0x819491848154549381739853914384924392438298428432547142312150312084ba42984297928674b54395b47597839563985387538653825321538492635295327532503254714231))).map Grid.toRows)
private def box30493_13_gram120_run0 : Option (Grid 12) := box30493_13_gram120_run0Rows.map Grid.ofRows
private theorem box30493_13_gram120_run0_eq : (box30493_13_gram119_left.bind (run row30493Orientation.signs 32 0x819491848154549381739853914384924392438298428432547142312150312084ba42984297928674b54395b47597839563985387538653825321538492635295327532503254714231)) = box30493_13_gram120_run0 := by decide +kernel

private def box30493_13_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram120_run0.bind (run row30493Orientation.signs 5 0x81949184815454938173))).map Grid.toRows)
private def box30493_13_gram120_run32 : Option (Grid 12) := box30493_13_gram120_run32Rows.map Grid.ofRows
private theorem box30493_13_gram120_run32_eq : (box30493_13_gram120_run0.bind (run row30493Orientation.signs 5 0x81949184815454938173)) = box30493_13_gram120_run32 := by decide +kernel

private theorem box30493_13_gram120_run : box30493_13_gram119_left.bind (run row30493Orientation.signs 37 0x819491848154549381739853914384924392438298428432547142312150312084ba42984297928674b54395b47597839563985387538653825321538492635295327532503254714231) = box30493_13_gram120_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x819491848154549381739853914384924392438298428432547142312150312084ba42984297928674b54395b47597839563985387538653825321538492635295327532503254714231 box30493_13_gram120_run0_eq (box30493_13_gram120_run32_eq)

def box30493_13_gram120 : Tree 12 := .close 37 0x819491848154549381739853914384924392438298428432547142312150312084ba42984297928674b54395b47597839563985387538653825321538492635295327532503254714231
private theorem box30493_13_gram120_checked : box30493_13_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram120_run (by decide +kernel)

private def box30493_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram119_right.bind (run row30493Orientation.signs 24 0x8294985342312150312084bab487928674b5749543959783956398538753865382532153849263527532503254714231))).map Grid.toRows)
private def box30493_13_gram121_run0 : Option (Grid 12) := box30493_13_gram121_run0Rows.map Grid.ofRows
private theorem box30493_13_gram121_run0_eq : (box30493_13_gram119_right.bind (run row30493Orientation.signs 24 0x8294985342312150312084bab487928674b5749543959783956398538753865382532153849263527532503254714231)) = box30493_13_gram121_run0 := by decide +kernel

private theorem box30493_13_gram121_run : box30493_13_gram119_right.bind (run row30493Orientation.signs 24 0x8294985342312150312084bab487928674b5749543959783956398538753865382532153849263527532503254714231) = box30493_13_gram121_run0 :=
  box30493_13_gram121_run0_eq

def box30493_13_gram121 : Tree 12 := .close 24 0x8294985342312150312084bab487928674b5749543959783956398538753865382532153849263527532503254714231
private theorem box30493_13_gram121_checked : box30493_13_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram119_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram121_run (by decide +kernel)

def box30493_13_gram119 : Tree 12 := .split 71 0x84ba429774b57495b4754392547174b5749554714231b860b56074b5b0754392547174b55471b56074b5547174b5b43154314231b075b1a4a1b343927491b43174314231b5607450a3b8b375b175b07543925431423143915471b860b56042109175b0754031b5607120312074989286b07598532150978380739863956387538653825363526052753270325032 3 5 (-87164035358550) box30493_13_gram120 box30493_13_gram121
private theorem box30493_13_gram119_checked : box30493_13_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram118_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram119_run box30493_13_gram119_left_eq box30493_13_gram119_right_eq box30493_13_gram120_checked box30493_13_gram121_checked

private def box30493_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram118_right.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031a680b860b56071203120a3b874989286b375b0759853b860b560b1602150b07597837683a0838073956387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_13_gram122_run0 : Option (Grid 12) := box30493_13_gram122_run0Rows.map Grid.ofRows
private theorem box30493_13_gram122_run0_eq : (box30493_13_gram118_right.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031a680b860b56071203120a3b874989286b375b0759853b860b560b1602150b07597837683a0838073956387538653825321536352605298329532753270325032)) = box30493_13_gram122_run0 := by decide +kernel

private def box30493_13_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram122_run0.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031))).map Grid.toRows)
private def box30493_13_gram122_run32 : Option (Grid 12) := box30493_13_gram122_run32Rows.map Grid.ofRows
private theorem box30493_13_gram122_run32_eq : (box30493_13_gram122_run0.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031)) = box30493_13_gram122_run32 := by decide +kernel

private def box30493_13_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram122_run32.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580))).map Grid.toRows)
private def box30493_13_gram122_run64 : Option (Grid 12) := box30493_13_gram122_run64Rows.map Grid.ofRows
private theorem box30493_13_gram122_run64_eq : (box30493_13_gram122_run32.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580)) = box30493_13_gram122_run64 := by decide +kernel

private def box30493_13_gram122_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram122_run64.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061))).map Grid.toRows)
private def box30493_13_gram122_run96 : Option (Grid 12) := box30493_13_gram122_run96Rows.map Grid.ofRows
private theorem box30493_13_gram122_run96_eq : (box30493_13_gram122_run64.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061)) = box30493_13_gram122_run96 := by decide +kernel

private def box30493_13_gram122_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram122_run96.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8))).map Grid.toRows)
private def box30493_13_gram122_run128 : Option (Grid 12) := box30493_13_gram122_run128Rows.map Grid.ofRows
private theorem box30493_13_gram122_run128_eq : (box30493_13_gram122_run96.bind (run row30493Orientation.signs 32 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8)) = box30493_13_gram122_run128 := by decide +kernel

private def box30493_13_gram122_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram122_run128.bind (run row30493Orientation.signs 7 0x81baa0b8b0a8a5b792b6a28674b5))).map Grid.toRows)
private def box30493_13_gram122_run160 : Option (Grid 12) := box30493_13_gram122_run160Rows.map Grid.ofRows
private theorem box30493_13_gram122_run160_eq : (box30493_13_gram122_run128.bind (run row30493Orientation.signs 7 0x81baa0b8b0a8a5b792b6a28674b5)) = box30493_13_gram122_run160 := by decide +kernel

private theorem box30493_13_gram122_run : box30493_13_gram118_right.bind (run row30493Orientation.signs 167 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031a680b860b56071203120a3b874989286b375b0759853b860b560b1602150b07597837683a0838073956387538653825321536352605298329532753270325032) = box30493_13_gram122_run160 :=
  run_from_eq row30493Orientation.signs 32 135 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031a680b860b56071203120a3b874989286b375b0759853b860b560b1602150b07597837683a0838073956387538653825321536352605298329532753270325032 box30493_13_gram122_run0_eq (run_from_eq row30493Orientation.signs 32 103 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031 box30493_13_gram122_run32_eq (run_from_eq row30493Orientation.signs 32 71 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580 box30493_13_gram122_run64_eq (run_from_eq row30493Orientation.signs 32 39 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061 box30493_13_gram122_run96_eq (run_from_eq row30493Orientation.signs 32 7 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8 box30493_13_gram122_run128_eq (box30493_13_gram122_run160_eq)))))

private def box30493_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram122_run160 0 0 3 5 (-87164035358550) false).map Grid.toRows)
private def box30493_13_gram122_left : Option (Grid 12) := box30493_13_gram122_leftRows.map Grid.ofRows
private theorem box30493_13_gram122_left_eq : splitChild? row30493Orientation.signs box30493_13_gram122_run160 0 0 3 5 (-87164035358550) false = box30493_13_gram122_left := by decide +kernel

private def box30493_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram122_run160 0 0 3 5 (-87164035358550) true).map Grid.toRows)
private def box30493_13_gram122_right : Option (Grid 12) := box30493_13_gram122_rightRows.map Grid.ofRows
private theorem box30493_13_gram122_right_eq : splitChild? row30493Orientation.signs box30493_13_gram122_run160 0 0 3 5 (-87164035358550) true = box30493_13_gram122_right := by decide +kernel

private def box30493_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram122_left.bind (run row30493Orientation.signs 32 0xa982a94298424281a2802180816084ba81ba4297a28692866185b475b1756175a194768380739853875386538253a9826352605275325032a051a6b086b0b8a0a280b860b560))).map Grid.toRows)
private def box30493_13_gram123_run0 : Option (Grid 12) := box30493_13_gram123_run0Rows.map Grid.ofRows
private theorem box30493_13_gram123_run0_eq : (box30493_13_gram122_left.bind (run row30493Orientation.signs 32 0xa982a94298424281a2802180816084ba81ba4297a28692866185b475b1756175a194768380739853875386538253a9826352605275325032a051a6b086b0b8a0a280b860b560)) = box30493_13_gram123_run0 := by decide +kernel

private def box30493_13_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram123_run0.bind (run row30493Orientation.signs 3 0xa982a9429842))).map Grid.toRows)
private def box30493_13_gram123_run32 : Option (Grid 12) := box30493_13_gram123_run32Rows.map Grid.ofRows
private theorem box30493_13_gram123_run32_eq : (box30493_13_gram123_run0.bind (run row30493Orientation.signs 3 0xa982a9429842)) = box30493_13_gram123_run32 := by decide +kernel

private theorem box30493_13_gram123_run : box30493_13_gram122_left.bind (run row30493Orientation.signs 35 0xa982a94298424281a2802180816084ba81ba4297a28692866185b475b1756175a194768380739853875386538253a9826352605275325032a051a6b086b0b8a0a280b860b560) = box30493_13_gram123_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xa982a94298424281a2802180816084ba81ba4297a28692866185b475b1756175a194768380739853875386538253a9826352605275325032a051a6b086b0b8a0a280b860b560 box30493_13_gram123_run0_eq (box30493_13_gram123_run32_eq)

def box30493_13_gram123 : Tree 12 := .close 35 0xa982a94298424281a2802180816084ba81ba4297a28692866185b475b1756175a194768380739853875386538253a9826352605275325032a051a6b086b0b8a0a280b860b560
private theorem box30493_13_gram123_checked : box30493_13_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram122_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram123_run (by decide +kernel)

private def box30493_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram122_right.bind (run row30493Orientation.signs 32 0x985398a2a9424231a28021802150312081ba429792b6a286b276439543853185b975b175a1949783768380739563875386537653825381532153a9826352753250325471a051a6b0a280b860b560))).map Grid.toRows)
private def box30493_13_gram124_run0 : Option (Grid 12) := box30493_13_gram124_run0Rows.map Grid.ofRows
private theorem box30493_13_gram124_run0_eq : (box30493_13_gram122_right.bind (run row30493Orientation.signs 32 0x985398a2a9424231a28021802150312081ba429792b6a286b276439543853185b975b175a1949783768380739563875386537653825381532153a9826352753250325471a051a6b0a280b860b560)) = box30493_13_gram124_run0 := by decide +kernel

private def box30493_13_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram124_run0.bind (run row30493Orientation.signs 7 0x985398a2a9424231a28021802150))).map Grid.toRows)
private def box30493_13_gram124_run32 : Option (Grid 12) := box30493_13_gram124_run32Rows.map Grid.ofRows
private theorem box30493_13_gram124_run32_eq : (box30493_13_gram124_run0.bind (run row30493Orientation.signs 7 0x985398a2a9424231a28021802150)) = box30493_13_gram124_run32 := by decide +kernel

private theorem box30493_13_gram124_run : box30493_13_gram122_right.bind (run row30493Orientation.signs 39 0x985398a2a9424231a28021802150312081ba429792b6a286b276439543853185b975b175a1949783768380739563875386537653825381532153a9826352753250325471a051a6b0a280b860b560) = box30493_13_gram124_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x985398a2a9424231a28021802150312081ba429792b6a286b276439543853185b975b175a1949783768380739563875386537653825381532153a9826352753250325471a051a6b0a280b860b560 box30493_13_gram124_run0_eq (box30493_13_gram124_run32_eq)

def box30493_13_gram124 : Tree 12 := .close 39 0x985398a2a9424231a28021802150312081ba429792b6a286b276439543853185b975b175a1949783768380739563875386537653825381532153a9826352753250325471a051a6b0a280b860b560
private theorem box30493_13_gram124_checked : box30493_13_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram122_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram124_run (by decide +kernel)

def box30493_13_gram122 : Tree 12 := .split 167 0x81baa0b8b0a8a5b792b6a28674b5b975b175b07574915471a751a051a6b086b0b8a0b280b860b560a7b8a0b8b0a8a5b774b5b07591a4a982a751a051b8a0a580a280b860b560a160a7b8a0b8b0a8a5b792b6b253a061a751a6b0b8a0a580a160a7b8a0b8a5b7a2865471a061a751a6b0b8a0a580b280a280b860a160a7b8a0b8a5b774b5b975b375b0755471a061a751a6b0b8a0a580b560a1607450a7b8a0b840b874b5b075a5b3a382a061a6b0b8a0a280b560b4505471a061a6b084ba74baa3b8a0b8b075a061a751a6b0a580b860b560b4507450b375b075a5b3a1b35471a061a0414031b5607450a3b8a0b8b375b17591756175b075a6b3a2b3a1b3a08381737453b2534392547142314031a680b860b56071203120a3b874989286b375b0759853b860b560b1602150b07597837683a0838073956387538653825321536352605298329532753270325032 3 5 (-87164035358550) box30493_13_gram123 box30493_13_gram124
private theorem box30493_13_gram122_checked : box30493_13_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram118_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram122_run box30493_13_gram122_left_eq box30493_13_gram122_right_eq box30493_13_gram123_checked box30493_13_gram124_checked

def box30493_13_gram118 : Tree 12 := .split 4 0x5497745395327532 2 3 (88215046107117) box30493_13_gram119 box30493_13_gram122
private theorem box30493_13_gram118_checked : box30493_13_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram112_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram118_run box30493_13_gram118_left_eq box30493_13_gram118_right_eq box30493_13_gram119_checked box30493_13_gram122_checked

def box30493_13_gram112 : Tree 12 := .split 3 0x983287208253 3 5 (-89996499323132) box30493_13_gram113 box30493_13_gram118
theorem box30493_13_gram112_checked : box30493_13_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram112_run box30493_13_gram112_left_eq box30493_13_gram112_right_eq box30493_13_gram113_checked box30493_13_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
