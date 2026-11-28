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
private def box30493_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram131_right.bind (run row30493Orientation.signs 11 0x87627562763276508653215363529832953270325032))).map Grid.toRows)
private def box30493_15_gram155_run0 : Option (Grid 12) := box30493_15_gram155_run0Rows.map Grid.ofRows
private theorem box30493_15_gram155_run0_eq : (box30493_15_gram131_right.bind (run row30493Orientation.signs 11 0x87627562763276508653215363529832953270325032)) = box30493_15_gram155_run0 := by decide +kernel

private theorem box30493_15_gram155_run : box30493_15_gram131_right.bind (run row30493Orientation.signs 11 0x87627562763276508653215363529832953270325032) = box30493_15_gram155_run0 :=
  box30493_15_gram155_run0_eq

private def box30493_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram155_run0 0 0 3 5 (-91690351411547) false).map Grid.toRows)
private def box30493_15_gram155_left : Option (Grid 12) := box30493_15_gram155_leftRows.map Grid.ofRows
private theorem box30493_15_gram155_left_eq : splitChild? row30493Orientation.signs box30493_15_gram155_run0 0 0 3 5 (-91690351411547) false = box30493_15_gram155_left := by decide +kernel

private def box30493_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram155_run0 0 0 3 5 (-91690351411547) true).map Grid.toRows)
private def box30493_15_gram155_right : Option (Grid 12) := box30493_15_gram155_rightRows.map Grid.ofRows
private theorem box30493_15_gram155_right_eq : splitChild? row30493Orientation.signs box30493_15_gram155_run0 0 0 3 5 (-91690351411547) true = box30493_15_gram155_right := by decide +kernel

private def box30493_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram155_left.bind (run row30493Orientation.signs 3 0xb15321536352))).map Grid.toRows)
private def box30493_15_gram156_run0 : Option (Grid 12) := box30493_15_gram156_run0Rows.map Grid.ofRows
private theorem box30493_15_gram156_run0_eq : (box30493_15_gram155_left.bind (run row30493Orientation.signs 3 0xb15321536352)) = box30493_15_gram156_run0 := by decide +kernel

private theorem box30493_15_gram156_run : box30493_15_gram155_left.bind (run row30493Orientation.signs 3 0xb15321536352) = box30493_15_gram156_run0 :=
  box30493_15_gram156_run0_eq

private def box30493_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram156_run0 0 0 2 3 (97319167211378) false).map Grid.toRows)
private def box30493_15_gram156_left : Option (Grid 12) := box30493_15_gram156_leftRows.map Grid.ofRows
private theorem box30493_15_gram156_left_eq : splitChild? row30493Orientation.signs box30493_15_gram156_run0 0 0 2 3 (97319167211378) false = box30493_15_gram156_left := by decide +kernel

private def box30493_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram156_run0 0 0 2 3 (97319167211378) true).map Grid.toRows)
private def box30493_15_gram156_right : Option (Grid 12) := box30493_15_gram156_rightRows.map Grid.ofRows
private theorem box30493_15_gram156_right_eq : splitChild? row30493Orientation.signs box30493_15_gram156_run0 0 0 2 3 (97319167211378) true = box30493_15_gram156_right := by decide +kernel

private def box30493_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram156_left.bind (run row30493Orientation.signs 32 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8a085b075a5b3a1b3a083b1534031b860b560b160a3b8a5b7b375b075439260727632b860b5608650b07580738753865342536153635260527532703250323120))).map Grid.toRows)
private def box30493_15_gram157_run0 : Option (Grid 12) := box30493_15_gram157_run0Rows.map Grid.ofRows
private theorem box30493_15_gram157_run0_eq : (box30493_15_gram156_left.bind (run row30493Orientation.signs 32 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8a085b075a5b3a1b3a083b1534031b860b560b160a3b8a5b7b375b075439260727632b860b5608650b07580738753865342536153635260527532703250323120)) = box30493_15_gram157_run0 := by decide +kernel

private def box30493_15_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram157_run0.bind (run row30493Orientation.signs 32 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8))).map Grid.toRows)
private def box30493_15_gram157_run32 : Option (Grid 12) := box30493_15_gram157_run32Rows.map Grid.ofRows
private theorem box30493_15_gram157_run32_eq : (box30493_15_gram157_run0.bind (run row30493Orientation.signs 32 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8)) = box30493_15_gram157_run32 := by decide +kernel

private def box30493_15_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram157_run32.bind (run row30493Orientation.signs 21 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b0))).map Grid.toRows)
private def box30493_15_gram157_run64 : Option (Grid 12) := box30493_15_gram157_run64Rows.map Grid.ofRows
private theorem box30493_15_gram157_run64_eq : (box30493_15_gram157_run32.bind (run row30493Orientation.signs 21 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b0)) = box30493_15_gram157_run64 := by decide +kernel

private theorem box30493_15_gram157_run : box30493_15_gram156_left.bind (run row30493Orientation.signs 85 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8a085b075a5b3a1b3a083b1534031b860b560b160a3b8a5b7b375b075439260727632b860b5608650b07580738753865342536153635260527532703250323120) = box30493_15_gram157_run64 :=
  run_from_eq row30493Orientation.signs 32 53 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8a085b075a5b3a1b3a083b1534031b860b560b160a3b8a5b7b375b075439260727632b860b5608650b07580738753865342536153635260527532703250323120 box30493_15_gram157_run0_eq (run_from_eq row30493Orientation.signs 32 21 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8 box30493_15_gram157_run32_eq (box30493_15_gram157_run64_eq))

private def box30493_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram157_run64 0 0 3 5 (-94500077750545) false).map Grid.toRows)
private def box30493_15_gram157_left : Option (Grid 12) := box30493_15_gram157_leftRows.map Grid.ofRows
private theorem box30493_15_gram157_left_eq : splitChild? row30493Orientation.signs box30493_15_gram157_run64 0 0 3 5 (-94500077750545) false = box30493_15_gram157_left := by decide +kernel

private def box30493_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram157_run64 0 0 3 5 (-94500077750545) true).map Grid.toRows)
private def box30493_15_gram157_right : Option (Grid 12) := box30493_15_gram157_rightRows.map Grid.ofRows
private theorem box30493_15_gram157_right_eq : splitChild? row30493Orientation.signs box30493_15_gram157_run64 0 0 3 5 (-94500077750545) true = box30493_15_gram157_right := by decide +kernel

private def box30493_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram157_left.bind (run row30493Orientation.signs 16 0x865386b0b8a0b0a86385b07580738753635260525032a061a6b086b0b8a0b860))).map Grid.toRows)
private def box30493_15_gram158_run0 : Option (Grid 12) := box30493_15_gram158_run0Rows.map Grid.ofRows
private theorem box30493_15_gram158_run0_eq : (box30493_15_gram157_left.bind (run row30493Orientation.signs 16 0x865386b0b8a0b0a86385b07580738753635260525032a061a6b086b0b8a0b860)) = box30493_15_gram158_run0 := by decide +kernel

private theorem box30493_15_gram158_run : box30493_15_gram157_left.bind (run row30493Orientation.signs 16 0x865386b0b8a0b0a86385b07580738753635260525032a061a6b086b0b8a0b860) = box30493_15_gram158_run0 :=
  box30493_15_gram158_run0_eq

def box30493_15_gram158 : Tree 12 := .close 16 0x865386b0b8a0b0a86385b07580738753635260525032a061a6b086b0b8a0b860
private theorem box30493_15_gram158_checked : box30493_15_gram158.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram157_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram158_run (by decide +kernel)

private def box30493_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram157_right.bind (run row30493Orientation.signs 15 0x638586b0b8a0b0a8b075807387536352605275325032a061a6b0b860b560))).map Grid.toRows)
private def box30493_15_gram159_run0 : Option (Grid 12) := box30493_15_gram159_run0Rows.map Grid.ofRows
private theorem box30493_15_gram159_run0_eq : (box30493_15_gram157_right.bind (run row30493Orientation.signs 15 0x638586b0b8a0b0a8b075807387536352605275325032a061a6b0b860b560)) = box30493_15_gram159_run0 := by decide +kernel

private theorem box30493_15_gram159_run : box30493_15_gram157_right.bind (run row30493Orientation.signs 15 0x638586b0b8a0b0a8b075807387536352605275325032a061a6b0b860b560) = box30493_15_gram159_run0 :=
  box30493_15_gram159_run0_eq

def box30493_15_gram159 : Tree 12 := .close 15 0x638586b0b8a0b0a8b075807387536352605275325032a061a6b0b860b560
private theorem box30493_15_gram159_checked : box30493_15_gram159.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram157_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram159_run (by decide +kernel)

def box30493_15_gram157 : Tree 12 := .split 85 0xa0b8b0a8b075a061a6b0b8a0b860b560a0b8b0a8b075a061a6b0b8a0b860b560b0a8a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b0a086a061a6b0a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8a061a6b0b8a0b075a041b560a0b8a085b075a5b3a1b3a083b1534031b860b560b160a3b8a5b7b375b075439260727632b860b5608650b07580738753865342536153635260527532703250323120 3 5 (-94500077750545) box30493_15_gram158 box30493_15_gram159
private theorem box30493_15_gram157_checked : box30493_15_gram157.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram157_run box30493_15_gram157_left_eq box30493_15_gram157_right_eq box30493_15_gram158_checked box30493_15_gram159_checked

private def box30493_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram156_right.bind (run row30493Orientation.signs 32 0x821081bab860b160a160b0a8a086b075a061a6b0b560a0b8a086b075a6b3a041b860b560a3b8b075a1b382534031a680b860b560b1608650a3b8b375b075a08382738073875381536153607275627632a341b860b560816086503120b0758073875386532153439260726352763275327032503242313120))).map Grid.toRows)
private def box30493_15_gram160_run0 : Option (Grid 12) := box30493_15_gram160_run0Rows.map Grid.ofRows
private theorem box30493_15_gram160_run0_eq : (box30493_15_gram156_right.bind (run row30493Orientation.signs 32 0x821081bab860b160a160b0a8a086b075a061a6b0b560a0b8a086b075a6b3a041b860b560a3b8b075a1b382534031a680b860b560b1608650a3b8b375b075a08382738073875381536153607275627632a341b860b560816086503120b0758073875386532153439260726352763275327032503242313120)) = box30493_15_gram160_run0 := by decide +kernel

private def box30493_15_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram160_run0.bind (run row30493Orientation.signs 28 0x821081bab860b160a160b0a8a086b075a061a6b0b560a0b8a086b075a6b3a041b860b560a3b8b075a1b382534031a680b860b560b1608650))).map Grid.toRows)
private def box30493_15_gram160_run32 : Option (Grid 12) := box30493_15_gram160_run32Rows.map Grid.ofRows
private theorem box30493_15_gram160_run32_eq : (box30493_15_gram160_run0.bind (run row30493Orientation.signs 28 0x821081bab860b160a160b0a8a086b075a061a6b0b560a0b8a086b075a6b3a041b860b560a3b8b075a1b382534031a680b860b560b1608650)) = box30493_15_gram160_run32 := by decide +kernel

private theorem box30493_15_gram160_run : box30493_15_gram156_right.bind (run row30493Orientation.signs 60 0x821081bab860b160a160b0a8a086b075a061a6b0b560a0b8a086b075a6b3a041b860b560a3b8b075a1b382534031a680b860b560b1608650a3b8b375b075a08382738073875381536153607275627632a341b860b560816086503120b0758073875386532153439260726352763275327032503242313120) = box30493_15_gram160_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x821081bab860b160a160b0a8a086b075a061a6b0b560a0b8a086b075a6b3a041b860b560a3b8b075a1b382534031a680b860b560b1608650a3b8b375b075a08382738073875381536153607275627632a341b860b560816086503120b0758073875386532153439260726352763275327032503242313120 box30493_15_gram160_run0_eq (box30493_15_gram160_run32_eq)

def box30493_15_gram160 : Tree 12 := .close 60 0x821081bab860b160a160b0a8a086b075a061a6b0b560a0b8a086b075a6b3a041b860b560a3b8b075a1b382534031a680b860b560b1608650a3b8b375b075a08382738073875381536153607275627632a341b860b560816086503120b0758073875386532153439260726352763275327032503242313120
private theorem box30493_15_gram160_checked : box30493_15_gram160.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram156_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram160_run (by decide +kernel)

def box30493_15_gram156 : Tree 12 := .split 3 0xb15321536352 2 3 (97319167211378) box30493_15_gram157 box30493_15_gram160
private theorem box30493_15_gram156_checked : box30493_15_gram156.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram155_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram156_run box30493_15_gram156_left_eq box30493_15_gram156_right_eq box30493_15_gram157_checked box30493_15_gram160_checked

private def box30493_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram155_right.bind (run row30493Orientation.signs 8 0x43924253439243808073875342537532))).map Grid.toRows)
private def box30493_15_gram161_run0 : Option (Grid 12) := box30493_15_gram161_run0Rows.map Grid.ofRows
private theorem box30493_15_gram161_run0_eq : (box30493_15_gram155_right.bind (run row30493Orientation.signs 8 0x43924253439243808073875342537532)) = box30493_15_gram161_run0 := by decide +kernel

private theorem box30493_15_gram161_run : box30493_15_gram155_right.bind (run row30493Orientation.signs 8 0x43924253439243808073875342537532) = box30493_15_gram161_run0 :=
  box30493_15_gram161_run0_eq

private def box30493_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram161_run0 0 0 2 3 (97319167211378) false).map Grid.toRows)
private def box30493_15_gram161_left : Option (Grid 12) := box30493_15_gram161_leftRows.map Grid.ofRows
private theorem box30493_15_gram161_left_eq : splitChild? row30493Orientation.signs box30493_15_gram161_run0 0 0 2 3 (97319167211378) false = box30493_15_gram161_left := by decide +kernel

private def box30493_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram161_run0 0 0 2 3 (97319167211378) true).map Grid.toRows)
private def box30493_15_gram161_right : Option (Grid 12) := box30493_15_gram161_rightRows.map Grid.ofRows
private theorem box30493_15_gram161_right_eq : splitChild? row30493Orientation.signs box30493_15_gram161_run0 0 0 2 3 (97319167211378) true = box30493_15_gram161_right := by decide +kernel

private def box30493_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram161_left.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860b560b4503120a3b85497b375b175b0754031b860b56074502150712031205497b075749397838073986387538653215343926352605275327032503240313120))).map Grid.toRows)
private def box30493_15_gram162_run0 : Option (Grid 12) := box30493_15_gram162_run0Rows.map Grid.ofRows
private theorem box30493_15_gram162_run0_eq : (box30493_15_gram161_left.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860b560b4503120a3b85497b375b175b0754031b860b56074502150712031205497b075749397838073986387538653215343926352605275327032503240313120)) = box30493_15_gram162_run0 := by decide +kernel

private def box30493_15_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram162_run0.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860))).map Grid.toRows)
private def box30493_15_gram162_run32 : Option (Grid 12) := box30493_15_gram162_run32Rows.map Grid.ofRows
private theorem box30493_15_gram162_run32_eq : (box30493_15_gram162_run0.bind (run row30493Orientation.signs 32 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860)) = box30493_15_gram162_run32 := by decide +kernel

private def box30493_15_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram162_run32.bind (run row30493Orientation.signs 23 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8))).map Grid.toRows)
private def box30493_15_gram162_run64 : Option (Grid 12) := box30493_15_gram162_run64Rows.map Grid.ofRows
private theorem box30493_15_gram162_run64_eq : (box30493_15_gram162_run32.bind (run row30493Orientation.signs 23 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8)) = box30493_15_gram162_run64 := by decide +kernel

private theorem box30493_15_gram162_run : box30493_15_gram161_left.bind (run row30493Orientation.signs 87 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860b560b4503120a3b85497b375b175b0754031b860b56074502150712031205497b075749397838073986387538653215343926352605275327032503240313120) = box30493_15_gram162_run64 :=
  run_from_eq row30493Orientation.signs 32 55 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860b560b4503120a3b85497b375b175b0754031b860b56074502150712031205497b075749397838073986387538653215343926352605275327032503240313120 box30493_15_gram162_run0_eq (run_from_eq row30493Orientation.signs 32 23 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860 box30493_15_gram162_run32_eq (box30493_15_gram162_run64_eq))

private def box30493_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram162_run64 0 0 3 5 (-88880625072550) false).map Grid.toRows)
private def box30493_15_gram162_left : Option (Grid 12) := box30493_15_gram162_leftRows.map Grid.ofRows
private theorem box30493_15_gram162_left_eq : splitChild? row30493Orientation.signs box30493_15_gram162_run64 0 0 3 5 (-88880625072550) false = box30493_15_gram162_left := by decide +kernel

private def box30493_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram162_run64 0 0 3 5 (-88880625072550) true).map Grid.toRows)
private def box30493_15_gram162_right : Option (Grid 12) := box30493_15_gram162_rightRows.map Grid.ofRows
private theorem box30493_15_gram162_right_eq : splitChild? row30493Orientation.signs box30493_15_gram162_run64 0 0 3 5 (-88880625072550) true = box30493_15_gram162_right := by decide +kernel

private def box30493_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram162_left.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153a061a6b0b860b56071203120a3b8a0b8b0756153a061a6b0b8a0a280b860b56021503120a086b0758073875386538253615321536352605275325032a061a6b0))).map Grid.toRows)
private def box30493_15_gram163_run0 : Option (Grid 12) := box30493_15_gram163_run0Rows.map Grid.ofRows
private theorem box30493_15_gram163_run0_eq : (box30493_15_gram162_left.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153a061a6b0b860b56071203120a3b8a0b8b0756153a061a6b0b8a0a280b860b56021503120a086b0758073875386538253615321536352605275325032a061a6b0)) = box30493_15_gram163_run0 := by decide +kernel

private def box30493_15_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram163_run0.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153))).map Grid.toRows)
private def box30493_15_gram163_run32 : Option (Grid 12) := box30493_15_gram163_run32Rows.map Grid.ofRows
private theorem box30493_15_gram163_run32_eq : (box30493_15_gram163_run0.bind (run row30493Orientation.signs 32 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153)) = box30493_15_gram163_run32 := by decide +kernel

private def box30493_15_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram163_run32.bind (run row30493Orientation.signs 4 0xb0a5b075a5b3b5a3))).map Grid.toRows)
private def box30493_15_gram163_run64 : Option (Grid 12) := box30493_15_gram163_run64Rows.map Grid.ofRows
private theorem box30493_15_gram163_run64_eq : (box30493_15_gram163_run32.bind (run row30493Orientation.signs 4 0xb0a5b075a5b3b5a3)) = box30493_15_gram163_run64 := by decide +kernel

private theorem box30493_15_gram163_run : box30493_15_gram162_left.bind (run row30493Orientation.signs 68 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153a061a6b0b860b56071203120a3b8a0b8b0756153a061a6b0b8a0a280b860b56021503120a086b0758073875386538253615321536352605275325032a061a6b0) = box30493_15_gram163_run64 :=
  run_from_eq row30493Orientation.signs 32 36 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153a061a6b0b860b56071203120a3b8a0b8b0756153a061a6b0b8a0a280b860b56021503120a086b0758073875386538253615321536352605275325032a061a6b0 box30493_15_gram163_run0_eq (run_from_eq row30493Orientation.signs 32 4 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153 box30493_15_gram163_run32_eq (box30493_15_gram163_run64_eq))

def box30493_15_gram163 : Tree 12 := .close 68 0xb0a5b075a5b3b5a3a583a382a2815081a361a061a6b06180b56081bab0a8a286a0866185b375b175b075a061a6b086b0b8a0b860b56081bab0a8a086a185b175b075a5b381736153a061a6b0b860b56071203120a3b8a0b8b0756153a061a6b0b8a0a280b860b56021503120a086b0758073875386538253615321536352605275325032a061a6b0
private theorem box30493_15_gram163_checked : box30493_15_gram163.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram162_left = true :=
  Tree.checkToFrom_close_eq box30493_15_gram163_run (by decide +kernel)

private def box30493_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram162_right.bind (run row30493Orientation.signs 32 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185b175b075a5b381736153a382a061a6b0a280b860b560215071203120a3b8a286a086b375b0758073875386538253615321536352605275325032a061a6b0b8a0))).map Grid.toRows)
private def box30493_15_gram164_run0 : Option (Grid 12) := box30493_15_gram164_run0Rows.map Grid.ofRows
private theorem box30493_15_gram164_run0_eq : (box30493_15_gram162_right.bind (run row30493Orientation.signs 32 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185b175b075a5b381736153a382a061a6b0a280b860b560215071203120a3b8a286a086b375b0758073875386538253615321536352605275325032a061a6b0b8a0)) = box30493_15_gram164_run0 := by decide +kernel

private def box30493_15_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram164_run0.bind (run row30493Orientation.signs 32 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185))).map Grid.toRows)
private def box30493_15_gram164_run32 : Option (Grid 12) := box30493_15_gram164_run32Rows.map Grid.ofRows
private theorem box30493_15_gram164_run32_eq : (box30493_15_gram164_run0.bind (run row30493Orientation.signs 32 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185)) = box30493_15_gram164_run32 := by decide +kernel

private def box30493_15_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram164_run32.bind (run row30493Orientation.signs 6 0x80a660525081a061a6b0a680))).map Grid.toRows)
private def box30493_15_gram164_run64 : Option (Grid 12) := box30493_15_gram164_run64Rows.map Grid.ofRows
private theorem box30493_15_gram164_run64_eq : (box30493_15_gram164_run32.bind (run row30493Orientation.signs 6 0x80a660525081a061a6b0a680)) = box30493_15_gram164_run64 := by decide +kernel

private theorem box30493_15_gram164_run : box30493_15_gram162_right.bind (run row30493Orientation.signs 70 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185b175b075a5b381736153a382a061a6b0a280b860b560215071203120a3b8a286a086b375b0758073875386538253615321536352605275325032a061a6b0b8a0) = box30493_15_gram164_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185b175b075a5b381736153a382a061a6b0a280b860b560215071203120a3b8a286a086b375b0758073875386538253615321536352605275325032a061a6b0b8a0 box30493_15_gram164_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185 box30493_15_gram164_run32_eq (box30493_15_gram164_run64_eq))

def box30493_15_gram164 : Tree 12 := .close 70 0x80a660525081a061a6b0a680618081baa0b8b0a86185b175b0758173a061a6b0b8a0b860b56081baa0b8b0a861853185b175b07581736153a061a6b0b8a0b860b5607120312081baa0b8a185b175b075a5b381736153a382a061a6b0a280b860b560215071203120a3b8a286a086b375b0758073875386538253615321536352605275325032a061a6b0b8a0
private theorem box30493_15_gram164_checked : box30493_15_gram164.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram162_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram164_run (by decide +kernel)

def box30493_15_gram162 : Tree 12 := .split 87 0xa0b8a061a6b0b8a0a0b8a061a6b0b8a0b560a0b8b075a061a6b0b8a0b560a0b8b075a061a6b0b8a0b860b560a0b8b075a061a6b0b8a0b860b560b075a061a6b0b560a0b8b075a061a6b0a0414031b860b560a0b8b075a1b3b860b560b160a3b8b375b075b1a4a1b3a0836153b860b560b4503120a3b85497b375b175b0754031b860b56074502150712031205497b075749397838073986387538653215343926352605275327032503240313120 3 5 (-88880625072550) box30493_15_gram163 box30493_15_gram164
private theorem box30493_15_gram162_checked : box30493_15_gram162.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box30493_15_gram162_run box30493_15_gram162_left_eq box30493_15_gram162_right_eq box30493_15_gram163_checked box30493_15_gram164_checked

private def box30493_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram161_right.bind (run row30493Orientation.signs 32 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153a680b860b560b160a3b8b375b075a083b853615360727632a341b860b560816086503120b375b075807387538653215343926352605275327032503242313120))).map Grid.toRows)
private def box30493_15_gram165_run0 : Option (Grid 12) := box30493_15_gram165_run0Rows.map Grid.ofRows
private theorem box30493_15_gram165_run0_eq : (box30493_15_gram161_right.bind (run row30493Orientation.signs 32 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153a680b860b560b160a3b8b375b075a083b853615360727632a341b860b560816086503120b375b075807387538653215343926352605275327032503242313120)) = box30493_15_gram165_run0 := by decide +kernel

private def box30493_15_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram165_run0.bind (run row30493Orientation.signs 32 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153))).map Grid.toRows)
private def box30493_15_gram165_run32 : Option (Grid 12) := box30493_15_gram165_run32Rows.map Grid.ofRows
private theorem box30493_15_gram165_run32_eq : (box30493_15_gram165_run0.bind (run row30493Orientation.signs 32 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153)) = box30493_15_gram165_run32 := by decide +kernel

private def box30493_15_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram165_run32.bind (run row30493Orientation.signs 32 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b0))).map Grid.toRows)
private def box30493_15_gram165_run64 : Option (Grid 12) := box30493_15_gram165_run64Rows.map Grid.ofRows
private theorem box30493_15_gram165_run64_eq : (box30493_15_gram165_run32.bind (run row30493Orientation.signs 32 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b0)) = box30493_15_gram165_run64 := by decide +kernel

private def box30493_15_gram165_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram165_run64.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_15_gram165_run96 : Option (Grid 12) := box30493_15_gram165_run96Rows.map Grid.ofRows
private theorem box30493_15_gram165_run96_eq : (box30493_15_gram165_run64.bind (run row30493Orientation.signs 1 0x8210)) = box30493_15_gram165_run96 := by decide +kernel

private theorem box30493_15_gram165_run : box30493_15_gram161_right.bind (run row30493Orientation.signs 97 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153a680b860b560b160a3b8b375b075a083b853615360727632a341b860b560816086503120b375b075807387538653215343926352605275327032503242313120) = box30493_15_gram165_run96 :=
  run_from_eq row30493Orientation.signs 32 65 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153a680b860b560b160a3b8b375b075a083b853615360727632a341b860b560816086503120b375b075807387538653215343926352605275327032503242313120 box30493_15_gram165_run0_eq (run_from_eq row30493Orientation.signs 32 33 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153 box30493_15_gram165_run32_eq (run_from_eq row30493Orientation.signs 32 1 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b0 box30493_15_gram165_run64_eq (box30493_15_gram165_run96_eq)))

def box30493_15_gram165 : Tree 12 := .close 97 0x821021a881a6a2862186618582658653a6b086b0b8a0a280816081baa0b8b1a8b0a86385b0758265a061a6b086b0b8a0b860b560a160b0a8a286a086b075a061a6b086b0b8a0b860b560b0a8a086a061a6b086b0b8a0a0b8a061a6b0b8a0a086a061a6b0b860a0b8b075a0b3a063b853a0414031b860b560a3b8b075a6b3a1b3b153a680b860b560b160a3b8b375b075a083b853615360727632a341b860b560816086503120b375b075807387538653215343926352605275327032503242313120
private theorem box30493_15_gram165_checked : box30493_15_gram165.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram161_right = true :=
  Tree.checkToFrom_close_eq box30493_15_gram165_run (by decide +kernel)

def box30493_15_gram161 : Tree 12 := .split 8 0x43924253439243808073875342537532 2 3 (97319167211378) box30493_15_gram162 box30493_15_gram165
private theorem box30493_15_gram161_checked : box30493_15_gram161.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram155_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram161_run box30493_15_gram161_left_eq box30493_15_gram161_right_eq box30493_15_gram162_checked box30493_15_gram165_checked

def box30493_15_gram155 : Tree 12 := .split 11 0x87627562763276508653215363529832953270325032 3 5 (-91690351411547) box30493_15_gram156 box30493_15_gram161
theorem box30493_15_gram155_checked : box30493_15_gram155.checkToFrom row30493Orientation.signs (fun _ => false) box30493_15_gram131_right = true :=
  Tree.checkToFrom_split_eq box30493_15_gram155_run box30493_15_gram155_left_eq box30493_15_gram155_right_eq box30493_15_gram156_checked box30493_15_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
