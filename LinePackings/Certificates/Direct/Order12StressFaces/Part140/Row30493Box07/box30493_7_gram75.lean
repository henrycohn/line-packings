module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

/-! # Gram checks for row 30493 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram74_left.bind (run row30493Orientation.signs 6 0x421040313120715321536352))).map Grid.toRows)
private def box30493_7_gram75_run0 : Option (Grid 12) := box30493_7_gram75_run0Rows.map Grid.ofRows
private theorem box30493_7_gram75_run0_eq : (box30493_7_gram74_left.bind (run row30493Orientation.signs 6 0x421040313120715321536352)) = box30493_7_gram75_run0 := by decide +kernel

private theorem box30493_7_gram75_run : box30493_7_gram74_left.bind (run row30493Orientation.signs 6 0x421040313120715321536352) = box30493_7_gram75_run0 :=
  box30493_7_gram75_run0_eq

private def box30493_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram75_run0 0 0 2 3 (102345187875803) false).map Grid.toRows)
private def box30493_7_gram75_left : Option (Grid 12) := box30493_7_gram75_leftRows.map Grid.ofRows
private theorem box30493_7_gram75_left_eq : splitChild? row30493Orientation.signs box30493_7_gram75_run0 0 0 2 3 (102345187875803) false = box30493_7_gram75_left := by decide +kernel

private def box30493_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram75_run0 0 0 2 3 (102345187875803) true).map Grid.toRows)
private def box30493_7_gram75_right : Option (Grid 12) := box30493_7_gram75_rightRows.map Grid.ofRows
private theorem box30493_7_gram75_right_eq : splitChild? row30493Orientation.signs box30493_7_gram75_run0 0 0 2 3 (102345187875803) true = box30493_7_gram75_right := by decide +kernel

private def box30493_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram75_left.bind (run row30493Orientation.signs 4 0x7650872070325032))).map Grid.toRows)
private def box30493_7_gram76_run0 : Option (Grid 12) := box30493_7_gram76_run0Rows.map Grid.ofRows
private theorem box30493_7_gram76_run0_eq : (box30493_7_gram75_left.bind (run row30493Orientation.signs 4 0x7650872070325032)) = box30493_7_gram76_run0 := by decide +kernel

private theorem box30493_7_gram76_run : box30493_7_gram75_left.bind (run row30493Orientation.signs 4 0x7650872070325032) = box30493_7_gram76_run0 :=
  box30493_7_gram76_run0_eq

private def box30493_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram76_run0 0 0 3 5 (-102345187875804) false).map Grid.toRows)
private def box30493_7_gram76_left : Option (Grid 12) := box30493_7_gram76_leftRows.map Grid.ofRows
private theorem box30493_7_gram76_left_eq : splitChild? row30493Orientation.signs box30493_7_gram76_run0 0 0 3 5 (-102345187875804) false = box30493_7_gram76_left := by decide +kernel

private def box30493_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram76_run0 0 0 3 5 (-102345187875804) true).map Grid.toRows)
private def box30493_7_gram76_right : Option (Grid 12) := box30493_7_gram76_rightRows.map Grid.ofRows
private theorem box30493_7_gram76_right_eq : splitChild? row30493Orientation.signs box30493_7_gram76_run0 0 0 3 5 (-102345187875804) true = box30493_7_gram76_right := by decide +kernel

private def box30493_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram76_left.bind (run row30493Orientation.signs 32 0x60baa0b6a086b075a061a6b0a680b560b061a0414085b1a4a18484bab4755431b860b560b1608160865074505496b0757492439250614231403174306410431080738753439260727562615276324231403131202153635295325032))).map Grid.toRows)
private def box30493_7_gram77_run0 : Option (Grid 12) := box30493_7_gram77_run0Rows.map Grid.ofRows
private theorem box30493_7_gram77_run0_eq : (box30493_7_gram76_left.bind (run row30493Orientation.signs 32 0x60baa0b6a086b075a061a6b0a680b560b061a0414085b1a4a18484bab4755431b860b560b1608160865074505496b0757492439250614231403174306410431080738753439260727562615276324231403131202153635295325032)) = box30493_7_gram77_run0 := by decide +kernel

private def box30493_7_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram77_run0.bind (run row30493Orientation.signs 14 0x60baa0b6a086b075a061a6b0a680b560b061a0414085b1a4a18484ba))).map Grid.toRows)
private def box30493_7_gram77_run32 : Option (Grid 12) := box30493_7_gram77_run32Rows.map Grid.ofRows
private theorem box30493_7_gram77_run32_eq : (box30493_7_gram77_run0.bind (run row30493Orientation.signs 14 0x60baa0b6a086b075a061a6b0a680b560b061a0414085b1a4a18484ba)) = box30493_7_gram77_run32 := by decide +kernel

private theorem box30493_7_gram77_run : box30493_7_gram76_left.bind (run row30493Orientation.signs 46 0x60baa0b6a086b075a061a6b0a680b560b061a0414085b1a4a18484bab4755431b860b560b1608160865074505496b0757492439250614231403174306410431080738753439260727562615276324231403131202153635295325032) = box30493_7_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x60baa0b6a086b075a061a6b0a680b560b061a0414085b1a4a18484bab4755431b860b560b1608160865074505496b0757492439250614231403174306410431080738753439260727562615276324231403131202153635295325032 box30493_7_gram77_run0_eq (box30493_7_gram77_run32_eq)

def box30493_7_gram77 : Tree 12 := .close 46 0x60baa0b6a086b075a061a6b0a680b560b061a0414085b1a4a18484bab4755431b860b560b1608160865074505496b0757492439250614231403174306410431080738753439260727562615276324231403131202153635295325032
private theorem box30493_7_gram77_checked : box30493_7_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram77_run (by decide +kernel)

private def box30493_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram76_right.bind (run row30493Orientation.signs 1 0xb153))).map Grid.toRows)
private def box30493_7_gram78_run0 : Option (Grid 12) := box30493_7_gram78_run0Rows.map Grid.ofRows
private theorem box30493_7_gram78_run0_eq : (box30493_7_gram76_right.bind (run row30493Orientation.signs 1 0xb153)) = box30493_7_gram78_run0 := by decide +kernel

private theorem box30493_7_gram78_run : box30493_7_gram76_right.bind (run row30493Orientation.signs 1 0xb153) = box30493_7_gram78_run0 :=
  box30493_7_gram78_run0_eq

private def box30493_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram78_run0 0 0 2 3 (96545288847015) false).map Grid.toRows)
private def box30493_7_gram78_left : Option (Grid 12) := box30493_7_gram78_leftRows.map Grid.ofRows
private theorem box30493_7_gram78_left_eq : splitChild? row30493Orientation.signs box30493_7_gram78_run0 0 0 2 3 (96545288847015) false = box30493_7_gram78_left := by decide +kernel

private def box30493_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram78_run0 0 0 2 3 (96545288847015) true).map Grid.toRows)
private def box30493_7_gram78_right : Option (Grid 12) := box30493_7_gram78_rightRows.map Grid.ofRows
private theorem box30493_7_gram78_right_eq : splitChild? row30493Orientation.signs box30493_7_gram78_run0 0 0 2 3 (96545288847015) true = box30493_7_gram78_right := by decide +kernel

private def box30493_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram78_left.bind (run row30493Orientation.signs 32 0x84bab075b1a4a1b3b48084baa3b8b375b1a4a1b3b480b860b560b16084bab48084bab075a184a680b480b860b56084baa3b8b450b075a0835481b56084bab450b0755481b860b56084bab450b375b0755481b860b560b075817384929832b560816086507120b07580738753825360527532703250324231))).map Grid.toRows)
private def box30493_7_gram79_run0 : Option (Grid 12) := box30493_7_gram79_run0Rows.map Grid.ofRows
private theorem box30493_7_gram79_run0_eq : (box30493_7_gram78_left.bind (run row30493Orientation.signs 32 0x84bab075b1a4a1b3b48084baa3b8b375b1a4a1b3b480b860b560b16084bab48084bab075a184a680b480b860b56084baa3b8b450b075a0835481b56084bab450b0755481b860b56084bab450b375b0755481b860b560b075817384929832b560816086507120b07580738753825360527532703250324231)) = box30493_7_gram79_run0 := by decide +kernel

private def box30493_7_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram79_run0.bind (run row30493Orientation.signs 28 0x84bab075b1a4a1b3b48084baa3b8b375b1a4a1b3b480b860b560b16084bab48084bab075a184a680b480b860b56084baa3b8b450b075a083))).map Grid.toRows)
private def box30493_7_gram79_run32 : Option (Grid 12) := box30493_7_gram79_run32Rows.map Grid.ofRows
private theorem box30493_7_gram79_run32_eq : (box30493_7_gram79_run0.bind (run row30493Orientation.signs 28 0x84bab075b1a4a1b3b48084baa3b8b375b1a4a1b3b480b860b560b16084bab48084bab075a184a680b480b860b56084baa3b8b450b075a083)) = box30493_7_gram79_run32 := by decide +kernel

private theorem box30493_7_gram79_run : box30493_7_gram78_left.bind (run row30493Orientation.signs 60 0x84bab075b1a4a1b3b48084baa3b8b375b1a4a1b3b480b860b560b16084bab48084bab075a184a680b480b860b56084baa3b8b450b075a0835481b56084bab450b0755481b860b56084bab450b375b0755481b860b560b075817384929832b560816086507120b07580738753825360527532703250324231) = box30493_7_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x84bab075b1a4a1b3b48084baa3b8b375b1a4a1b3b480b860b560b16084bab48084bab075a184a680b480b860b56084baa3b8b450b075a0835481b56084bab450b0755481b860b56084bab450b375b0755481b860b560b075817384929832b560816086507120b07580738753825360527532703250324231 box30493_7_gram79_run0_eq (box30493_7_gram79_run32_eq)

private def box30493_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram79_run32 0 0 3 5 (-96545288847017) false).map Grid.toRows)
private def box30493_7_gram79_left : Option (Grid 12) := box30493_7_gram79_leftRows.map Grid.ofRows
private theorem box30493_7_gram79_left_eq : splitChild? row30493Orientation.signs box30493_7_gram79_run32 0 0 3 5 (-96545288847017) false = box30493_7_gram79_left := by decide +kernel

private def box30493_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram79_run32 0 0 3 5 (-96545288847017) true).map Grid.toRows)
private def box30493_7_gram79_right : Option (Grid 12) := box30493_7_gram79_rightRows.map Grid.ofRows
private theorem box30493_7_gram79_right_eq : splitChild? row30493Orientation.signs box30493_7_gram79_run32 0 0 3 5 (-96545288847017) true = box30493_7_gram79_right := by decide +kernel

private def box30493_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram79_left.bind (run row30493Orientation.signs 32 0xb0a5a5b3a581a361b061a061a6b0a16081baa3b8a1b8a0b8a186a086b075b1a4a1b38173a063a6b0b8a0b860b560b1608160865071203120b410a3b8b375b075b1a4a1b3a0838073b8538753615321536352605275325032a041b480))).map Grid.toRows)
private def box30493_7_gram80_run0 : Option (Grid 12) := box30493_7_gram80_run0Rows.map Grid.ofRows
private theorem box30493_7_gram80_run0_eq : (box30493_7_gram79_left.bind (run row30493Orientation.signs 32 0xb0a5a5b3a581a361b061a061a6b0a16081baa3b8a1b8a0b8a186a086b075b1a4a1b38173a063a6b0b8a0b860b560b1608160865071203120b410a3b8b375b075b1a4a1b3a0838073b8538753615321536352605275325032a041b480)) = box30493_7_gram80_run0 := by decide +kernel

private def box30493_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram80_run0.bind (run row30493Orientation.signs 14 0xb0a5a5b3a581a361b061a061a6b0a16081baa3b8a1b8a0b8a186a086))).map Grid.toRows)
private def box30493_7_gram80_run32 : Option (Grid 12) := box30493_7_gram80_run32Rows.map Grid.ofRows
private theorem box30493_7_gram80_run32_eq : (box30493_7_gram80_run0.bind (run row30493Orientation.signs 14 0xb0a5a5b3a581a361b061a061a6b0a16081baa3b8a1b8a0b8a186a086)) = box30493_7_gram80_run32 := by decide +kernel

private theorem box30493_7_gram80_run : box30493_7_gram79_left.bind (run row30493Orientation.signs 46 0xb0a5a5b3a581a361b061a061a6b0a16081baa3b8a1b8a0b8a186a086b075b1a4a1b38173a063a6b0b8a0b860b560b1608160865071203120b410a3b8b375b075b1a4a1b3a0838073b8538753615321536352605275325032a041b480) = box30493_7_gram80_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xb0a5a5b3a581a361b061a061a6b0a16081baa3b8a1b8a0b8a186a086b075b1a4a1b38173a063a6b0b8a0b860b560b1608160865071203120b410a3b8b375b075b1a4a1b3a0838073b8538753615321536352605275325032a041b480 box30493_7_gram80_run0_eq (box30493_7_gram80_run32_eq)

def box30493_7_gram80 : Tree 12 := .close 46 0xb0a5a5b3a581a361b061a061a6b0a16081baa3b8a1b8a0b8a186a086b075b1a4a1b38173a063a6b0b8a0b860b560b1608160865071203120b410a3b8b375b075b1a4a1b3a0838073b8538753615321536352605275325032a041b480
private theorem box30493_7_gram80_checked : box30493_7_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram80_run (by decide +kernel)

private def box30493_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram79_right.bind (run row30493Orientation.signs 32 0xa065a583a361a6b03120a3b8a0b8b0a8b075a063a061a0414031a6b0b860b56021503120a3b8b375b075a1b3a0838073b8538753865321536352605275325032a041b160))).map Grid.toRows)
private def box30493_7_gram81_run0 : Option (Grid 12) := box30493_7_gram81_run0Rows.map Grid.ofRows
private theorem box30493_7_gram81_run0_eq : (box30493_7_gram79_right.bind (run row30493Orientation.signs 32 0xa065a583a361a6b03120a3b8a0b8b0a8b075a063a061a0414031a6b0b860b56021503120a3b8b375b075a1b3a0838073b8538753865321536352605275325032a041b160)) = box30493_7_gram81_run0 := by decide +kernel

private def box30493_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram81_run0.bind (run row30493Orientation.signs 2 0xa065a583))).map Grid.toRows)
private def box30493_7_gram81_run32 : Option (Grid 12) := box30493_7_gram81_run32Rows.map Grid.ofRows
private theorem box30493_7_gram81_run32_eq : (box30493_7_gram81_run0.bind (run row30493Orientation.signs 2 0xa065a583)) = box30493_7_gram81_run32 := by decide +kernel

private theorem box30493_7_gram81_run : box30493_7_gram79_right.bind (run row30493Orientation.signs 34 0xa065a583a361a6b03120a3b8a0b8b0a8b075a063a061a0414031a6b0b860b56021503120a3b8b375b075a1b3a0838073b8538753865321536352605275325032a041b160) = box30493_7_gram81_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0xa065a583a361a6b03120a3b8a0b8b0a8b075a063a061a0414031a6b0b860b56021503120a3b8b375b075a1b3a0838073b8538753865321536352605275325032a041b160 box30493_7_gram81_run0_eq (box30493_7_gram81_run32_eq)

def box30493_7_gram81 : Tree 12 := .close 34 0xa065a583a361a6b03120a3b8a0b8b0a8b075a063a061a0414031a6b0b860b56021503120a3b8b375b075a1b3a0838073b8538753865321536352605275325032a041b160
private theorem box30493_7_gram81_checked : box30493_7_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram81_run (by decide +kernel)

def box30493_7_gram79 : Tree 12 := .split 60 0x84bab075b1a4a1b3b48084baa3b8b375b1a4a1b3b480b860b560b16084bab48084bab075a184a680b480b860b56084baa3b8b450b075a0835481b56084bab450b0755481b860b56084bab450b375b0755481b860b560b075817384929832b560816086507120b07580738753825360527532703250324231 3 5 (-96545288847017) box30493_7_gram80 box30493_7_gram81
private theorem box30493_7_gram79_checked : box30493_7_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram79_run box30493_7_gram79_left_eq box30493_7_gram79_right_eq box30493_7_gram80_checked box30493_7_gram81_checked

private def box30493_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram78_right.bind (run row30493Orientation.signs 32 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b85496b375b075b860b560816086506410b07543926072756276325061423140317120312081738073875361532153439275626352763295327032503242313120))).map Grid.toRows)
private def box30493_7_gram82_run0 : Option (Grid 12) := box30493_7_gram82_run0Rows.map Grid.ofRows
private theorem box30493_7_gram82_run0_eq : (box30493_7_gram78_right.bind (run row30493Orientation.signs 32 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b85496b375b075b860b560816086506410b07543926072756276325061423140317120312081738073875361532153439275626352763295327032503242313120)) = box30493_7_gram82_run0 := by decide +kernel

private def box30493_7_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram82_run0.bind (run row30493Orientation.signs 32 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b8))).map Grid.toRows)
private def box30493_7_gram82_run32 : Option (Grid 12) := box30493_7_gram82_run32Rows.map Grid.ofRows
private theorem box30493_7_gram82_run32_eq : (box30493_7_gram82_run0.bind (run row30493Orientation.signs 32 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b8)) = box30493_7_gram82_run32 := by decide +kernel

private def box30493_7_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram82_run32.bind (run row30493Orientation.signs 12 0xb0a6a086b075a061a6b061b0a680b5605073a06360727562))).map Grid.toRows)
private def box30493_7_gram82_run64 : Option (Grid 12) := box30493_7_gram82_run64Rows.map Grid.ofRows
private theorem box30493_7_gram82_run64_eq : (box30493_7_gram82_run32.bind (run row30493Orientation.signs 12 0xb0a6a086b075a061a6b061b0a680b5605073a06360727562)) = box30493_7_gram82_run64 := by decide +kernel

private theorem box30493_7_gram82_run : box30493_7_gram78_right.bind (run row30493Orientation.signs 76 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b85496b375b075b860b560816086506410b07543926072756276325061423140317120312081738073875361532153439275626352763295327032503242313120) = box30493_7_gram82_run64 :=
  run_from_eq row30493Orientation.signs 32 44 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b85496b375b075b860b560816086506410b07543926072756276325061423140317120312081738073875361532153439275626352763295327032503242313120 box30493_7_gram82_run0_eq (run_from_eq row30493Orientation.signs 32 12 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b8 box30493_7_gram82_run32_eq (box30493_7_gram82_run64_eq))

def box30493_7_gram82 : Tree 12 := .close 76 0xb0a6a086b075a061a6b061b0a680b5605073a0636072756276b1b061a0414031a6b0a680b075b1a4a1b3a0834392a0414231b560b410a3b8b1a4a1b34031b480b860b16084baa3b8a185b375b075a5b3b860b560b450a3b85496b375b075b860b560816086506410b07543926072756276325061423140317120312081738073875361532153439275626352763295327032503242313120
private theorem box30493_7_gram82_checked : box30493_7_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram82_run (by decide +kernel)

def box30493_7_gram78 : Tree 12 := .split 1 0xb153 2 3 (96545288847015) box30493_7_gram79 box30493_7_gram82
private theorem box30493_7_gram78_checked : box30493_7_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram78_run box30493_7_gram78_left_eq box30493_7_gram78_right_eq box30493_7_gram79_checked box30493_7_gram82_checked

def box30493_7_gram76 : Tree 12 := .split 4 0x7650872070325032 3 5 (-102345187875804) box30493_7_gram77 box30493_7_gram78
private theorem box30493_7_gram76_checked : box30493_7_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram76_run box30493_7_gram76_left_eq box30493_7_gram76_right_eq box30493_7_gram77_checked box30493_7_gram78_checked

private def box30493_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram75_right.bind (run row30493Orientation.signs 32 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b07597838073985387537492439260728762756250617631423140317120312064108653615321534392607263529832763295327032503276314231403121303120))).map Grid.toRows)
private def box30493_7_gram83_run0 : Option (Grid 12) := box30493_7_gram83_run0Rows.map Grid.ofRows
private theorem box30493_7_gram83_run0_eq : (box30493_7_gram75_right.bind (run row30493Orientation.signs 32 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b07597838073985387537492439260728762756250617631423140317120312064108653615321534392607263529832763295327032503276314231403121303120)) = box30493_7_gram83_run0 := by decide +kernel

private def box30493_7_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram83_run0.bind (run row30493Orientation.signs 32 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b075))).map Grid.toRows)
private def box30493_7_gram83_run32 : Option (Grid 12) := box30493_7_gram83_run32Rows.map Grid.ofRows
private theorem box30493_7_gram83_run32_eq : (box30493_7_gram83_run0.bind (run row30493Orientation.signs 32 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b075)) = box30493_7_gram83_run32 := by decide +kernel

private def box30493_7_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram83_run32.bind (run row30493Orientation.signs 15 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084))).map Grid.toRows)
private def box30493_7_gram83_run64 : Option (Grid 12) := box30493_7_gram83_run64Rows.map Grid.ofRows
private theorem box30493_7_gram83_run64_eq : (box30493_7_gram83_run32.bind (run row30493Orientation.signs 15 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084)) = box30493_7_gram83_run64 := by decide +kernel

private theorem box30493_7_gram83_run : box30493_7_gram75_right.bind (run row30493Orientation.signs 79 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b07597838073985387537492439260728762756250617631423140317120312064108653615321534392607263529832763295327032503276314231403121303120) = box30493_7_gram83_run64 :=
  run_from_eq row30493Orientation.signs 32 47 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b07597838073985387537492439260728762756250617631423140317120312064108653615321534392607263529832763295327032503276314231403121303120 box30493_7_gram83_run0_eq (run_from_eq row30493Orientation.signs 32 15 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b075 box30493_7_gram83_run32_eq (box30493_7_gram83_run64_eq))

def box30493_7_gram83 : Tree 12 := .close 79 0xa0b6a086b0755072756276b1b061a061a6b061b0a680b560b1a4a184a084b061a041403184bab475b1a4a1845471b860b16081608650b450745084ba549774b5b475807374924392547142314031b860865074507430872043105496b07597838073985387537492439260728762756250617631423140317120312064108653615321534392607263529832763295327032503276314231403121303120
private theorem box30493_7_gram83_checked : box30493_7_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram83_run (by decide +kernel)

def box30493_7_gram75 : Tree 12 := .split 6 0x421040313120715321536352 2 3 (102345187875803) box30493_7_gram76 box30493_7_gram83
theorem box30493_7_gram75_checked : box30493_7_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram75_run box30493_7_gram75_left_eq box30493_7_gram75_right_eq box30493_7_gram76_checked box30493_7_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
