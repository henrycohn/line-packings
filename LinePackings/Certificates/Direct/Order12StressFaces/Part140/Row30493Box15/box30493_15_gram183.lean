module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15.Bounds

/-! # Gram checks for row 30493 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram182_left.bind (run row30493Orientation.signs 1 0x5497))).map Grid.toRows)
private def box30493_15_gram183_run0 : Option (Grid 12) := box30493_15_gram183_run0Rows.map Grid.ofRows
private theorem box30493_15_gram183_run0_eq : (box30493_15_gram182_left.bind (run row30493Orientation.signs 1 0x5497)) = box30493_15_gram183_run0 := by decide +kernel

private theorem box30493_15_gram183_run : box30493_15_gram182_left.bind (run row30493Orientation.signs 1 0x5497) = box30493_15_gram183_run0 :=
  box30493_15_gram183_run0_eq

private def box30493_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram183_run0 0 0 2 3 (97319167211378) false).map Grid.toRows)
private def box30493_15_gram183_left : Option (Grid 12) := box30493_15_gram183_leftRows.map Grid.ofRows
private theorem box30493_15_gram183_left_eq : splitChild? row30493Orientation.signs box30493_15_gram183_run0 0 0 2 3 (97319167211378) false = box30493_15_gram183_left := by decide +kernel

private def box30493_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram183_run0 0 0 2 3 (97319167211378) true).map Grid.toRows)
private def box30493_15_gram183_right : Option (Grid 12) := box30493_15_gram183_rightRows.map Grid.ofRows
private theorem box30493_15_gram183_right_eq : splitChild? row30493Orientation.signs box30493_15_gram183_run0 0 0 2 3 (97319167211378) true = box30493_15_gram183_right := by decide +kernel

private def box30493_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram183_left.bind (run row30493Orientation.signs 32 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a0837453439254714231403171203120a3b89286b375b075985374534392b860b560b16021507498b07597838073986395638753865382534253215363526052753270325032))).map Grid.toRows)
private def box30493_15_gram184_run0 : Option (Grid 12) := box30493_15_gram184_run0Rows.map Grid.ofRows
private theorem box30493_15_gram184_run0_eq : (box30493_15_gram183_left.bind (run row30493Orientation.signs 32 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a0837453439254714231403171203120a3b89286b375b075985374534392b860b560b16021507498b07597838073986395638753865382534253215363526052753270325032)) = box30493_15_gram184_run0 := by decide +kernel

private def box30493_15_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram184_run0.bind (run row30493Orientation.signs 32 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a08374534392))).map Grid.toRows)
private def box30493_15_gram184_run32 : Option (Grid 12) := box30493_15_gram184_run32Rows.map Grid.ofRows
private theorem box30493_15_gram184_run32_eq : (box30493_15_gram184_run0.bind (run row30493Orientation.signs 32 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a08374534392)) = box30493_15_gram184_run32 := by decide +kernel

private def box30493_15_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram184_run32.bind (run row30493Orientation.signs 4 0xb0754075a1b3b860))).map Grid.toRows)
private def box30493_15_gram184_run64 : Option (Grid 12) := box30493_15_gram184_run64Rows.map Grid.ofRows
private theorem box30493_15_gram184_run64_eq : (box30493_15_gram184_run32.bind (run row30493Orientation.signs 4 0xb0754075a1b3b860)) = box30493_15_gram184_run64 := by decide +kernel

private theorem box30493_15_gram184_run : box30493_15_gram183_left.bind (run row30493Orientation.signs 68 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a0837453439254714231403171203120a3b89286b375b075985374534392b860b560b16021507498b07597838073986395638753865382534253215363526052753270325032) = box30493_15_gram184_run64 :=
  run_from_eq row30493Orientation.signs 32 36 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a0837453439254714231403171203120a3b89286b375b075985374534392b860b560b16021507498b07597838073986395638753865382534253215363526052753270325032 box30493_15_gram184_run0_eq (run_from_eq row30493Orientation.signs 32 4 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a08374534392 box30493_15_gram184_run32_eq (box30493_15_gram184_run64_eq))

private def box30493_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram184_run64 0 0 3 5 (-83261172394555) false).map Grid.toRows)
private def box30493_15_gram184_left : Option (Grid 12) := box30493_15_gram184_leftRows.map Grid.ofRows
private theorem box30493_15_gram184_left_eq : splitChild? row30493Orientation.signs box30493_15_gram184_run64 0 0 3 5 (-83261172394555) false = box30493_15_gram184_left := by decide +kernel

private def box30493_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram184_run64 0 0 3 5 (-83261172394555) true).map Grid.toRows)
private def box30493_15_gram184_right : Option (Grid 12) := box30493_15_gram184_rightRows.map Grid.ofRows
private theorem box30493_15_gram184_right_eq : splitChild? row30493Orientation.signs box30493_15_gram184_run64 0 0 3 5 (-83261172394555) true = box30493_15_gram184_right := by decide +kernel

private def box30493_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram184_left.bind (run row30493Orientation.signs 32 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860b560a16071203120a0b86185b07581736153a061a6b0b860b560215071203120a0b86185b07581738073875386537153615321536352605275325032a041b560))).map Grid.toRows)
private def box30493_15_gram185_run0 : Option (Grid 12) := box30493_15_gram185_run0Rows.map Grid.ofRows
private theorem box30493_15_gram185_run0_eq : (box30493_15_gram184_left.bind (run row30493Orientation.signs 32 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860b560a16071203120a0b86185b07581736153a061a6b0b860b560215071203120a0b86185b07581738073875386537153615321536352605275325032a041b560)) = box30493_15_gram185_run0 := by decide +kernel

private def box30493_15_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram185_run0.bind (run row30493Orientation.signs 32 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860))).map Grid.toRows)
private def box30493_15_gram185_run32 : Option (Grid 12) := box30493_15_gram185_run32Rows.map Grid.ofRows
private theorem box30493_15_gram185_run32_eq : (box30493_15_gram185_run0.bind (run row30493Orientation.signs 32 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860)) = box30493_15_gram185_run32 := by decide +kernel

private def box30493_15_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram185_run32.bind (run row30493Orientation.signs 14 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a8))).map Grid.toRows)
private def box30493_15_gram185_run64 : Option (Grid 12) := box30493_15_gram185_run64Rows.map Grid.ofRows
private theorem box30493_15_gram185_run64_eq : (box30493_15_gram185_run32.bind (run row30493Orientation.signs 14 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a8)) = box30493_15_gram185_run64 := by decide +kernel

private theorem box30493_15_gram185_run : box30493_15_gram184_left.bind (run row30493Orientation.signs 78 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860b560a16071203120a0b86185b07581736153a061a6b0b860b560215071203120a0b86185b07581738073875386537153615321536352605275325032a041b560) = box30493_15_gram185_run64 :=
  run_from_eq row30493Orientation.signs 32 46 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860b560a16071203120a0b86185b07581736153a061a6b0b860b560215071203120a0b86185b07581738073875386537153615321536352605275325032a041b560 box30493_15_gram185_run0_eq (run_from_eq row30493Orientation.signs 32 14 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860 box30493_15_gram185_run32_eq (box30493_15_gram185_run64_eq))

def box30493_15_gram185 : Tree 12 := .close 78 0xb0a880a6b07560525081a061a6b0a6806180b860b56081baa0b8b0a86185b175b07581737153a061a6b086b0b8a0b860b56081baa0b8b0a861853185b175b075a061a6b0b8a0b860b56081baa0b8b175b07581736153a061a6b0b860b560a16071203120a0b86185b07581736153a061a6b0b860b560215071203120a0b86185b07581738073875386537153615321536352605275325032a041b560
private theorem box30493_15_gram185_checked : box30493_15_gram185.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram184_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram185_run (by decide +kernel)

private def box30493_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram184_right.bind (run row30493Orientation.signs 32 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860b560a1607120a0b86185b97591756175b0759853a061a6b0b860b56021507120a0b897837683817380739563875386538253615321536352605275325032a041))).map Grid.toRows)
private def box30493_15_gram186_run0 : Option (Grid 12) := box30493_15_gram186_run0Rows.map Grid.ofRows
private theorem box30493_15_gram186_run0_eq : (box30493_15_gram184_right.bind (run row30493Orientation.signs 32 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860b560a1607120a0b86185b97591756175b0759853a061a6b0b860b56021507120a0b897837683817380739563875386538253615321536352605275325032a041)) = box30493_15_gram186_run0 := by decide +kernel

private def box30493_15_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram186_run0.bind (run row30493Orientation.signs 32 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860))).map Grid.toRows)
private def box30493_15_gram186_run32 : Option (Grid 12) := box30493_15_gram186_run32Rows.map Grid.ofRows
private theorem box30493_15_gram186_run32_eq : (box30493_15_gram186_run0.bind (run row30493Orientation.signs 32 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860)) = box30493_15_gram186_run32 := by decide +kernel

private def box30493_15_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram186_run32.bind (run row30493Orientation.signs 6 0x81bab175a1948173a982a280))).map Grid.toRows)
private def box30493_15_gram186_run64 : Option (Grid 12) := box30493_15_gram186_run64Rows.map Grid.ofRows
private theorem box30493_15_gram186_run64_eq : (box30493_15_gram186_run32.bind (run row30493Orientation.signs 6 0x81bab175a1948173a982a280)) = box30493_15_gram186_run64 := by decide +kernel

private theorem box30493_15_gram186_run : box30493_15_gram184_right.bind (run row30493Orientation.signs 70 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860b560a1607120a0b86185b97591756175b0759853a061a6b0b860b56021507120a0b897837683817380739563875386538253615321536352605275325032a041) = box30493_15_gram186_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860b560a1607120a0b86185b97591756175b0759853a061a6b0b860b56021507120a0b897837683817380739563875386538253615321536352605275325032a041 box30493_15_gram186_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860 box30493_15_gram186_run32_eq (box30493_15_gram186_run64_eq))

def box30493_15_gram186 : Tree 12 := .close 70 0x81bab175a1948173a982a280b860b5603120b0a892b6a286a061a6b0b280a280b860a0b8b0a86185b075a061a6b0b8a0b860b56081baa0b8b0a8a061a6b0b8a0b1756175b075a061a6b0b860b560a1607120a0b86185b97591756175b0759853a061a6b0b860b56021507120a0b897837683817380739563875386538253615321536352605275325032a041
private theorem box30493_15_gram186_checked : box30493_15_gram186.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram186_run (by decide +kernel)

def box30493_15_gram184 : Tree 12 := .split 68 0xb0754075a1b3b860b560a3b8b375b175b075b1a4b860b560b475547174b5b075a1b35471b56074b5b075547174b5b560b0755471745074b5b47554714031b5607450a0837453439254714231403171203120a3b89286b375b075985374534392b860b560b16021507498b07597838073986395638753865382534253215363526052753270325032 3 5 (-83261172394555) box30493_15_gram185 box30493_15_gram186
private theorem box30493_15_gram184_checked : box30493_15_gram184.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram184_run box30493_15_gram184_left_eq box30493_15_gram184_right_eq box30493_15_gram185_checked box30493_15_gram186_checked

private def box30493_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram183_right.bind (run row30493Orientation.signs 32 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153a0414031b860b5603120b075a1b3a08321534392b560b1603120a3b8b375b175b075b860b56021507120b0758073875386534253215363526052753270325032))).map Grid.toRows)
private def box30493_15_gram187_run0 : Option (Grid 12) := box30493_15_gram187_run0Rows.map Grid.ofRows
private theorem box30493_15_gram187_run0_eq : (box30493_15_gram183_right.bind (run row30493Orientation.signs 32 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153a0414031b860b5603120b075a1b3a08321534392b560b1603120a3b8b375b175b075b860b56021507120b0758073875386534253215363526052753270325032)) = box30493_15_gram187_run0 := by decide +kernel

private def box30493_15_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram187_run0.bind (run row30493Orientation.signs 32 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153))).map Grid.toRows)
private def box30493_15_gram187_run32 : Option (Grid 12) := box30493_15_gram187_run32Rows.map Grid.ofRows
private theorem box30493_15_gram187_run32_eq : (box30493_15_gram187_run0.bind (run row30493Orientation.signs 32 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153)) = box30493_15_gram187_run32 := by decide +kernel

private def box30493_15_gram187_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram187_run32.bind (run row30493Orientation.signs 32 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8))).map Grid.toRows)
private def box30493_15_gram187_run64 : Option (Grid 12) := box30493_15_gram187_run64Rows.map Grid.ofRows
private theorem box30493_15_gram187_run64_eq : (box30493_15_gram187_run32.bind (run row30493Orientation.signs 32 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8)) = box30493_15_gram187_run64 := by decide +kernel

private def box30493_15_gram187_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram187_run64.bind (run row30493Orientation.signs 5 0xa0b8b0a86185b075a061))).map Grid.toRows)
private def box30493_15_gram187_run96 : Option (Grid 12) := box30493_15_gram187_run96Rows.map Grid.ofRows
private theorem box30493_15_gram187_run96_eq : (box30493_15_gram187_run64.bind (run row30493Orientation.signs 5 0xa0b8b0a86185b075a061)) = box30493_15_gram187_run96 := by decide +kernel

private theorem box30493_15_gram187_run : box30493_15_gram183_right.bind (run row30493Orientation.signs 101 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153a0414031b860b5603120b075a1b3a08321534392b560b1603120a3b8b375b175b075b860b56021507120b0758073875386534253215363526052753270325032) = box30493_15_gram187_run96 :=
  run_from_eq row30493Orientation.signs 32 69 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153a0414031b860b5603120b075a1b3a08321534392b560b1603120a3b8b375b175b075b860b56021507120b0758073875386534253215363526052753270325032 box30493_15_gram187_run0_eq (run_from_eq row30493Orientation.signs 32 37 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153 box30493_15_gram187_run32_eq (run_from_eq row30493Orientation.signs 32 5 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8 box30493_15_gram187_run64_eq (box30493_15_gram187_run96_eq)))

private def box30493_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram187_run96 0 0 3 5 (-83261172394555) false).map Grid.toRows)
private def box30493_15_gram187_left : Option (Grid 12) := box30493_15_gram187_leftRows.map Grid.ofRows
private theorem box30493_15_gram187_left_eq : splitChild? row30493Orientation.signs box30493_15_gram187_run96 0 0 3 5 (-83261172394555) false = box30493_15_gram187_left := by decide +kernel

private def box30493_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram187_run96 0 0 3 5 (-83261172394555) true).map Grid.toRows)
private def box30493_15_gram187_right : Option (Grid 12) := box30493_15_gram187_rightRows.map Grid.ofRows
private theorem box30493_15_gram187_right_eq : splitChild? row30493Orientation.signs box30493_15_gram187_run96 0 0 3 5 (-83261172394555) true = box30493_15_gram187_right := by decide +kernel

private def box30493_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram187_left.bind (run row30493Orientation.signs 20 0x836586b0b8a0b860b0a86385b0758073875386536352605275325032a061a6b086b0b8a0b860b560))).map Grid.toRows)
private def box30493_15_gram188_run0 : Option (Grid 12) := box30493_15_gram188_run0Rows.map Grid.ofRows
private theorem box30493_15_gram188_run0_eq : (box30493_15_gram187_left.bind (run row30493Orientation.signs 20 0x836586b0b8a0b860b0a86385b0758073875386536352605275325032a061a6b086b0b8a0b860b560)) = box30493_15_gram188_run0 := by decide +kernel

private theorem box30493_15_gram188_run : box30493_15_gram187_left.bind (run row30493Orientation.signs 20 0x836586b0b8a0b860b0a86385b0758073875386536352605275325032a061a6b086b0b8a0b860b560) = box30493_15_gram188_run0 :=
  box30493_15_gram188_run0_eq

def box30493_15_gram188 : Tree 12 := .close 20 0x836586b0b8a0b860b0a86385b0758073875386536352605275325032a061a6b086b0b8a0b860b560
private theorem box30493_15_gram188_checked : box30493_15_gram188.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram187_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram188_run (by decide +kernel)

private def box30493_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram187_right.bind (run row30493Orientation.signs 22 0xb0a8a061a6b0b860b0a8a0866185b07580738753865381536352605275325032a061a6b086b0b8a0b860b560))).map Grid.toRows)
private def box30493_15_gram189_run0 : Option (Grid 12) := box30493_15_gram189_run0Rows.map Grid.ofRows
private theorem box30493_15_gram189_run0_eq : (box30493_15_gram187_right.bind (run row30493Orientation.signs 22 0xb0a8a061a6b0b860b0a8a0866185b07580738753865381536352605275325032a061a6b086b0b8a0b860b560)) = box30493_15_gram189_run0 := by decide +kernel

private theorem box30493_15_gram189_run : box30493_15_gram187_right.bind (run row30493Orientation.signs 22 0xb0a8a061a6b0b860b0a8a0866185b07580738753865381536352605275325032a061a6b086b0b8a0b860b560) = box30493_15_gram189_run0 :=
  box30493_15_gram189_run0_eq

def box30493_15_gram189 : Tree 12 := .close 22 0xb0a8a061a6b0b860b0a8a0866185b07580738753865381536352605275325032a061a6b086b0b8a0b860b560
private theorem box30493_15_gram189_checked : box30493_15_gram189.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram187_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram189_run (by decide +kernel)

def box30493_15_gram187 : Tree 12 := .split 101 0xa0b8b0a86185b075a061a6b086b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b07581736153a061a6b0b8a0b860b56071203120a0b8b0a82153a061a6b0b8a0a0b8b0756153a061a6b0b8a0b5603120a0b8b07561532153a061a6b0b8a0b860b5603120a0b8a061a6b0b8a0b07561532153a061a6b0b5603120a0b8b07561532153a0414031b860b5603120b075a1b3a08321534392b560b1603120a3b8b375b175b075b860b56021507120b0758073875386534253215363526052753270325032 3 5 (-83261172394555) box30493_15_gram188 box30493_15_gram189
private theorem box30493_15_gram187_checked : box30493_15_gram187.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram187_run box30493_15_gram187_left_eq box30493_15_gram187_right_eq box30493_15_gram188_checked box30493_15_gram189_checked

def box30493_15_gram183 : Tree 12 := .split 1 0x5497 2 3 (97319167211378) box30493_15_gram184 box30493_15_gram187
theorem box30493_15_gram183_checked : box30493_15_gram183.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram182_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram183_run box30493_15_gram183_left_eq box30493_15_gram183_right_eq box30493_15_gram184_checked box30493_15_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
