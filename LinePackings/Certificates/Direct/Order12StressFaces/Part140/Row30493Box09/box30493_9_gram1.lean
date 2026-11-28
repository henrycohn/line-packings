module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram0_left.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_9_gram1_run0 : Option (Grid 12) := box30493_9_gram1_run0Rows.map Grid.ofRows
private theorem box30493_9_gram1_run0_eq : (box30493_9_gram0_left.bind (run row30493Orientation.signs 1 0x7153)) = box30493_9_gram1_run0 := by decide +kernel

private theorem box30493_9_gram1_run : box30493_9_gram0_left.bind (run row30493Orientation.signs 1 0x7153) = box30493_9_gram1_run0 :=
  box30493_9_gram1_run0_eq

private def box30493_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram1_run0 0 0 2 3 (66057543431949) false).map Grid.toRows)
private def box30493_9_gram1_left : Option (Grid 12) := box30493_9_gram1_leftRows.map Grid.ofRows
private theorem box30493_9_gram1_left_eq : splitChild? row30493Orientation.signs box30493_9_gram1_run0 0 0 2 3 (66057543431949) false = box30493_9_gram1_left := by decide +kernel

private def box30493_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram1_run0 0 0 2 3 (66057543431949) true).map Grid.toRows)
private def box30493_9_gram1_right : Option (Grid 12) := box30493_9_gram1_rightRows.map Grid.ofRows
private theorem box30493_9_gram1_right_eq : splitChild? row30493Orientation.signs box30493_9_gram1_run0 0 0 2 3 (66057543431949) true = box30493_9_gram1_right := by decide +kernel

private def box30493_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram1_left.bind (run row30493Orientation.signs 2 0x73207032))).map Grid.toRows)
private def box30493_9_gram2_run0 : Option (Grid 12) := box30493_9_gram2_run0Rows.map Grid.ofRows
private theorem box30493_9_gram2_run0_eq : (box30493_9_gram1_left.bind (run row30493Orientation.signs 2 0x73207032)) = box30493_9_gram2_run0 := by decide +kernel

private theorem box30493_9_gram2_run : box30493_9_gram1_left.bind (run row30493Orientation.signs 2 0x73207032) = box30493_9_gram2_run0 :=
  box30493_9_gram2_run0_eq

def box30493_9_gram2 : Tree 12 := .close 2 0x73207032
private theorem box30493_9_gram2_checked : box30493_9_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram2_run (by decide +kernel)

private def box30493_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram1_right.bind (run row30493Orientation.signs 9 0x312032655371635171203120705321539532))).map Grid.toRows)
private def box30493_9_gram3_run0 : Option (Grid 12) := box30493_9_gram3_run0Rows.map Grid.ofRows
private theorem box30493_9_gram3_run0_eq : (box30493_9_gram1_right.bind (run row30493Orientation.signs 9 0x312032655371635171203120705321539532)) = box30493_9_gram3_run0 := by decide +kernel

private theorem box30493_9_gram3_run : box30493_9_gram1_right.bind (run row30493Orientation.signs 9 0x312032655371635171203120705321539532) = box30493_9_gram3_run0 :=
  box30493_9_gram3_run0_eq

private def box30493_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram3_run0 0 0 3 5 (-135992383753724) false).map Grid.toRows)
private def box30493_9_gram3_left : Option (Grid 12) := box30493_9_gram3_leftRows.map Grid.ofRows
private theorem box30493_9_gram3_left_eq : splitChild? row30493Orientation.signs box30493_9_gram3_run0 0 0 3 5 (-135992383753724) false = box30493_9_gram3_left := by decide +kernel

private def box30493_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram3_run0 0 0 3 5 (-135992383753724) true).map Grid.toRows)
private def box30493_9_gram3_right : Option (Grid 12) := box30493_9_gram3_rightRows.map Grid.ofRows
private theorem box30493_9_gram3_right_eq : splitChild? row30493Orientation.signs box30493_9_gram3_run0 0 0 3 5 (-135992383753724) true = box30493_9_gram3_right := by decide +kernel

private def box30493_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram3_left.bind (run row30493Orientation.signs 2 0x51323251))).map Grid.toRows)
private def box30493_9_gram4_run0 : Option (Grid 12) := box30493_9_gram4_run0Rows.map Grid.ofRows
private theorem box30493_9_gram4_run0_eq : (box30493_9_gram3_left.bind (run row30493Orientation.signs 2 0x51323251)) = box30493_9_gram4_run0 := by decide +kernel

private theorem box30493_9_gram4_run : box30493_9_gram3_left.bind (run row30493Orientation.signs 2 0x51323251) = box30493_9_gram4_run0 :=
  box30493_9_gram4_run0_eq

def box30493_9_gram4 : Tree 12 := .close 2 0x51323251
private theorem box30493_9_gram4_checked : box30493_9_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram4_run (by decide +kernel)

private theorem box30493_9_gram5_run : box30493_9_gram3_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram3_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram3_right

private def box30493_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram3_right 0 0 2 3 (82975635727739) false).map Grid.toRows)
private def box30493_9_gram5_left : Option (Grid 12) := box30493_9_gram5_leftRows.map Grid.ofRows
private theorem box30493_9_gram5_left_eq : splitChild? row30493Orientation.signs box30493_9_gram3_right 0 0 2 3 (82975635727739) false = box30493_9_gram5_left := by decide +kernel

private def box30493_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram3_right 0 0 2 3 (82975635727739) true).map Grid.toRows)
private def box30493_9_gram5_right : Option (Grid 12) := box30493_9_gram5_rightRows.map Grid.ofRows
private theorem box30493_9_gram5_right_eq : splitChild? row30493Orientation.signs box30493_9_gram3_right 0 0 2 3 (82975635727739) true = box30493_9_gram5_right := by decide +kernel

private def box30493_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram5_left.bind (run row30493Orientation.signs 8 0xb360872071204210b075703250324031))).map Grid.toRows)
private def box30493_9_gram6_run0 : Option (Grid 12) := box30493_9_gram6_run0Rows.map Grid.ofRows
private theorem box30493_9_gram6_run0_eq : (box30493_9_gram5_left.bind (run row30493Orientation.signs 8 0xb360872071204210b075703250324031)) = box30493_9_gram6_run0 := by decide +kernel

private theorem box30493_9_gram6_run : box30493_9_gram5_left.bind (run row30493Orientation.signs 8 0xb360872071204210b075703250324031) = box30493_9_gram6_run0 :=
  box30493_9_gram6_run0_eq

private def box30493_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram6_run0 0 0 3 5 (-125696104144301) false).map Grid.toRows)
private def box30493_9_gram6_left : Option (Grid 12) := box30493_9_gram6_leftRows.map Grid.ofRows
private theorem box30493_9_gram6_left_eq : splitChild? row30493Orientation.signs box30493_9_gram6_run0 0 0 3 5 (-125696104144301) false = box30493_9_gram6_left := by decide +kernel

private def box30493_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram6_run0 0 0 3 5 (-125696104144301) true).map Grid.toRows)
private def box30493_9_gram6_right : Option (Grid 12) := box30493_9_gram6_rightRows.map Grid.ofRows
private theorem box30493_9_gram6_right_eq : splitChild? row30493Orientation.signs box30493_9_gram6_run0 0 0 3 5 (-125696104144301) true = box30493_9_gram6_right := by decide +kernel

private def box30493_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram6_left.bind (run row30493Orientation.signs 32 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b0753265316580738753865343926352615260527032503254715061635175317431423140317421b560b0753265316571536153215363523152605295325432503263517531))).map Grid.toRows)
private def box30493_9_gram7_run0 : Option (Grid 12) := box30493_9_gram7_run0Rows.map Grid.ofRows
private theorem box30493_9_gram7_run0_eq : (box30493_9_gram6_left.bind (run row30493Orientation.signs 32 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b0753265316580738753865343926352615260527032503254715061635175317431423140317421b560b0753265316571536153215363523152605295325432503263517531)) = box30493_9_gram7_run0 := by decide +kernel

private def box30493_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram7_run0.bind (run row30493Orientation.signs 32 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b07532653165))).map Grid.toRows)
private def box30493_9_gram7_run32 : Option (Grid 12) := box30493_9_gram7_run32Rows.map Grid.ofRows
private theorem box30493_9_gram7_run32_eq : (box30493_9_gram7_run0.bind (run row30493Orientation.signs 32 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b07532653165)) = box30493_9_gram7_run32 := by decide +kernel

private def box30493_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram7_run32.bind (run row30493Orientation.signs 6 0x846084bab4a864986485b475))).map Grid.toRows)
private def box30493_9_gram7_run64 : Option (Grid 12) := box30493_9_gram7_run64Rows.map Grid.ofRows
private theorem box30493_9_gram7_run64_eq : (box30493_9_gram7_run32.bind (run row30493Orientation.signs 6 0x846084bab4a864986485b475)) = box30493_9_gram7_run64 := by decide +kernel

private theorem box30493_9_gram7_run : box30493_9_gram6_left.bind (run row30493Orientation.signs 70 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b0753265316580738753865343926352615260527032503254715061635175317431423140317421b560b0753265316571536153215363523152605295325432503263517531) = box30493_9_gram7_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b0753265316580738753865343926352615260527032503254715061635175317431423140317421b560b0753265316571536153215363523152605295325432503263517531 box30493_9_gram7_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b07532653165 box30493_9_gram7_run32_eq (box30493_9_gram7_run64_eq))

def box30493_9_gram7 : Tree 12 := .close 70 0x846084bab4a864986485b4758694985364805480b860b5608650845084bab475b075807395638753635260527032503254715061753174314031b860b5607450743071204310b0753265316580738753865343926352615260527032503254715061635175317431423140317421b560b0753265316571536153215363523152605295325432503263517531
private theorem box30493_9_gram7_checked : box30493_9_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram7_run (by decide +kernel)

private theorem box30493_9_gram8_run : box30493_9_gram6_right.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram6_right :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram6_right

private def box30493_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram6_right 0 0 2 3 (74516589579844) false).map Grid.toRows)
private def box30493_9_gram8_left : Option (Grid 12) := box30493_9_gram8_leftRows.map Grid.ofRows
private theorem box30493_9_gram8_left_eq : splitChild? row30493Orientation.signs box30493_9_gram6_right 0 0 2 3 (74516589579844) false = box30493_9_gram8_left := by decide +kernel

private def box30493_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram6_right 0 0 2 3 (74516589579844) true).map Grid.toRows)
private def box30493_9_gram8_right : Option (Grid 12) := box30493_9_gram8_rightRows.map Grid.ofRows
private theorem box30493_9_gram8_right_eq : splitChild? row30493Orientation.signs box30493_9_gram6_right 0 0 2 3 (74516589579844) true = box30493_9_gram8_right := by decide +kernel

private def box30493_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram8_left.bind (run row30493Orientation.signs 13 0xb5606410403176507120b0754392605270325032753142313120))).map Grid.toRows)
private def box30493_9_gram9_run0 : Option (Grid 12) := box30493_9_gram9_run0Rows.map Grid.ofRows
private theorem box30493_9_gram9_run0_eq : (box30493_9_gram8_left.bind (run row30493Orientation.signs 13 0xb5606410403176507120b0754392605270325032753142313120)) = box30493_9_gram9_run0 := by decide +kernel

private theorem box30493_9_gram9_run : box30493_9_gram8_left.bind (run row30493Orientation.signs 13 0xb5606410403176507120b0754392605270325032753142313120) = box30493_9_gram9_run0 :=
  box30493_9_gram9_run0_eq

private def box30493_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram9_run0 0 0 3 5 (-120547964339590) false).map Grid.toRows)
private def box30493_9_gram9_left : Option (Grid 12) := box30493_9_gram9_leftRows.map Grid.ofRows
private theorem box30493_9_gram9_left_eq : splitChild? row30493Orientation.signs box30493_9_gram9_run0 0 0 3 5 (-120547964339590) false = box30493_9_gram9_left := by decide +kernel

private def box30493_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram9_run0 0 0 3 5 (-120547964339590) true).map Grid.toRows)
private def box30493_9_gram9_right : Option (Grid 12) := box30493_9_gram9_rightRows.map Grid.ofRows
private theorem box30493_9_gram9_right_eq : splitChild? row30493Orientation.signs box30493_9_gram9_run0 0 0 3 5 (-120547964339590) true = box30493_9_gram9_right := by decide +kernel

private def box30493_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram9_left.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b160a0b8a085b075a5b3a083a581a0414031a3b8b375a1b34392605250614231b860b560b1608160a3b8b375b175b07560726152b860b560865076503120b0757683817380738753865371532153635260527532503263517531))).map Grid.toRows)
private def box30493_9_gram10_run0 : Option (Grid 12) := box30493_9_gram10_run0Rows.map Grid.ofRows
private theorem box30493_9_gram10_run0_eq : (box30493_9_gram9_left.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b160a0b8a085b075a5b3a083a581a0414031a3b8b375a1b34392605250614231b860b560b1608160a3b8b375b175b07560726152b860b560865076503120b0757683817380738753865371532153635260527532503263517531)) = box30493_9_gram10_run0 := by decide +kernel

private def box30493_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram10_run0.bind (run row30493Orientation.signs 20 0x81ba81a6a186a6b086b0b8a0a680b160a0b8a085b075a5b3a083a581a0414031a3b8b375a1b34392))).map Grid.toRows)
private def box30493_9_gram10_run32 : Option (Grid 12) := box30493_9_gram10_run32Rows.map Grid.ofRows
private theorem box30493_9_gram10_run32_eq : (box30493_9_gram10_run0.bind (run row30493Orientation.signs 20 0x81ba81a6a186a6b086b0b8a0a680b160a0b8a085b075a5b3a083a581a0414031a3b8b375a1b34392)) = box30493_9_gram10_run32 := by decide +kernel

private theorem box30493_9_gram10_run : box30493_9_gram9_left.bind (run row30493Orientation.signs 52 0x81ba81a6a186a6b086b0b8a0a680b160a0b8a085b075a5b3a083a581a0414031a3b8b375a1b34392605250614231b860b560b1608160a3b8b375b175b07560726152b860b560865076503120b0757683817380738753865371532153635260527532503263517531) = box30493_9_gram10_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x81ba81a6a186a6b086b0b8a0a680b160a0b8a085b075a5b3a083a581a0414031a3b8b375a1b34392605250614231b860b560b1608160a3b8b375b175b07560726152b860b560865076503120b0757683817380738753865371532153635260527532503263517531 box30493_9_gram10_run0_eq (box30493_9_gram10_run32_eq)

def box30493_9_gram10 : Tree 12 := .close 52 0x81ba81a6a186a6b086b0b8a0a680b160a0b8a085b075a5b3a083a581a0414031a3b8b375a1b34392605250614231b860b560b1608160a3b8b375b175b07560726152b860b560865076503120b0757683817380738753865371532153635260527532503263517531
private theorem box30493_9_gram10_checked : box30493_9_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram10_run (by decide +kernel)

private def box30493_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram9_right.bind (run row30493Orientation.signs 32 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5b375b275b175b0759853745343929832547142314031b860b5608160865074863175b0755493a083817380739563a26387538653745382536352605275325032))).map Grid.toRows)
private def box30493_9_gram11_run0 : Option (Grid 12) := box30493_9_gram11_run0Rows.map Grid.ofRows
private theorem box30493_9_gram11_run0_eq : (box30493_9_gram9_right.bind (run row30493Orientation.signs 32 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5b375b275b175b0759853745343929832547142314031b860b5608160865074863175b0755493a083817380739563a26387538653745382536352605275325032)) = box30493_9_gram11_run0 := by decide +kernel

private def box30493_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram11_run0.bind (run row30493Orientation.signs 32 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5))).map Grid.toRows)
private def box30493_9_gram11_run32 : Option (Grid 12) := box30493_9_gram11_run32Rows.map Grid.ofRows
private theorem box30493_9_gram11_run32_eq : (box30493_9_gram11_run0.bind (run row30493Orientation.signs 32 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5)) = box30493_9_gram11_run32 := by decide +kernel

private def box30493_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram11_run32.bind (run row30493Orientation.signs 32 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084ba))).map Grid.toRows)
private def box30493_9_gram11_run64 : Option (Grid 12) := box30493_9_gram11_run64Rows.map Grid.ofRows
private theorem box30493_9_gram11_run64_eq : (box30493_9_gram11_run32.bind (run row30493Orientation.signs 32 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084ba)) = box30493_9_gram11_run64 := by decide +kernel

private def box30493_9_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram11_run64.bind (run row30493Orientation.signs 19 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160))).map Grid.toRows)
private def box30493_9_gram11_run96 : Option (Grid 12) := box30493_9_gram11_run96Rows.map Grid.ofRows
private theorem box30493_9_gram11_run96_eq : (box30493_9_gram11_run64.bind (run row30493Orientation.signs 19 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160)) = box30493_9_gram11_run96 := by decide +kernel

private theorem box30493_9_gram11_run : box30493_9_gram9_right.bind (run row30493Orientation.signs 115 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5b375b275b175b0759853745343929832547142314031b860b5608160865074863175b0755493a083817380739563a26387538653745382536352605275325032) = box30493_9_gram11_run96 :=
  run_from_eq row30493Orientation.signs 32 83 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5b375b275b175b0759853745343929832547142314031b860b5608160865074863175b0755493a083817380739563a26387538653745382536352605275325032 box30493_9_gram11_run0_eq (run_from_eq row30493Orientation.signs 32 51 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5 box30493_9_gram11_run32_eq (run_from_eq row30493Orientation.signs 32 19 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084ba box30493_9_gram11_run64_eq (box30493_9_gram11_run96_eq)))

def box30493_9_gram11 : Tree 12 := .close 115 0x3196638591a461a4a96464934392a982438298429832a6b086b0b8a0a680a2804280b860a160641084bab0a84298a2869286a0864085b475b07574534382a061a6b086b0b8a0a68054804280b860b560745084baa0864085b475a0414231a6b05480745084baa0b874b54085b075a1b3a0837453a38243825481a041b860b560b160b450421084bab375b075a2b3a1b3a28354714031a680b860b560b160b450b230a3b874b5b375b275b175b0759853745343929832547142314031b860b5608160865074863175b0755493a083817380739563a26387538653745382536352605275325032
private theorem box30493_9_gram11_checked : box30493_9_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram11_run (by decide +kernel)

def box30493_9_gram9 : Tree 12 := .split 13 0xb5606410403176507120b0754392605270325032753142313120 3 5 (-120547964339590) box30493_9_gram10 box30493_9_gram11
private theorem box30493_9_gram9_checked : box30493_9_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram9_run box30493_9_gram9_left_eq box30493_9_gram9_right_eq box30493_9_gram10_checked box30493_9_gram11_checked

private def box30493_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram8_right.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b075817380738753439275626152605276325471506163517431423140317421b5607650712031204210b075549361532153439263526052703250327531423140313120))).map Grid.toRows)
private def box30493_9_gram12_run0 : Option (Grid 12) := box30493_9_gram12_run0Rows.map Grid.ofRows
private theorem box30493_9_gram12_run0_eq : (box30493_9_gram8_right.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b075817380738753439275626152605276325471506163517431423140317421b5607650712031204210b075549361532153439263526052703250327531423140313120)) = box30493_9_gram12_run0 := by decide +kernel

private def box30493_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram12_run0.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b0758173))).map Grid.toRows)
private def box30493_9_gram12_run32 : Option (Grid 12) := box30493_9_gram12_run32Rows.map Grid.ofRows
private theorem box30493_9_gram12_run32_eq : (box30493_9_gram12_run0.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b0758173)) = box30493_9_gram12_run32 := by decide +kernel

private def box30493_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram12_run32.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860))).map Grid.toRows)
private def box30493_9_gram12_run64 : Option (Grid 12) := box30493_9_gram12_run64Rows.map Grid.ofRows
private theorem box30493_9_gram12_run64_eq : (box30493_9_gram12_run32.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860)) = box30493_9_gram12_run64 := by decide +kernel

private def box30493_9_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram12_run64.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a0864385))).map Grid.toRows)
private def box30493_9_gram12_run96 : Option (Grid 12) := box30493_9_gram12_run96Rows.map Grid.ofRows
private theorem box30493_9_gram12_run96_eq : (box30493_9_gram12_run64.bind (run row30493Orientation.signs 32 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a0864385)) = box30493_9_gram12_run96 := by decide +kernel

private def box30493_9_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram12_run96.bind (run row30493Orientation.signs 7 0x2180821081bab1a881a682548173))).map Grid.toRows)
private def box30493_9_gram12_run128 : Option (Grid 12) := box30493_9_gram12_run128Rows.map Grid.ofRows
private theorem box30493_9_gram12_run128_eq : (box30493_9_gram12_run96.bind (run row30493Orientation.signs 7 0x2180821081bab1a881a682548173)) = box30493_9_gram12_run128 := by decide +kernel

private theorem box30493_9_gram12_run : box30493_9_gram8_right.bind (run row30493Orientation.signs 135 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b075817380738753439275626152605276325471506163517431423140317421b5607650712031204210b075549361532153439263526052703250327531423140313120) = box30493_9_gram12_run128 :=
  run_from_eq row30493Orientation.signs 32 103 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b075817380738753439275626152605276325471506163517431423140317421b5607650712031204210b075549361532153439263526052703250327531423140313120 box30493_9_gram12_run0_eq (run_from_eq row30493Orientation.signs 32 71 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b0758173 box30493_9_gram12_run32_eq (run_from_eq row30493Orientation.signs 32 39 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860 box30493_9_gram12_run64_eq (run_from_eq row30493Orientation.signs 32 7 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a0864385 box30493_9_gram12_run96_eq (box30493_9_gram12_run128_eq))))

def box30493_9_gram12 : Tree 12 := .close 135 0x2180821081bab1a881a682548173807342538732a6b086b0b8a0a6805480b860b160a160421084bab0a8a08643854085b475b075825474534253a061a6b05480b860b560421084bab0a8a08643854085b4757453a041a6b0b8a05480b860745084baa08643854085b475b075a1847453a041a6b0a6805480b560745084ba43854085b475b075a184a0415480b860b560745084ba74b54085b475b075a18474315480b860b5608650745084bab475b0754392605254715061743142314031b860b5608650745074304310b075817380738753439275626152605276325471506163517431423140317421b5607650712031204210b075549361532153439263526052703250327531423140313120
private theorem box30493_9_gram12_checked : box30493_9_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram12_run (by decide +kernel)

def box30493_9_gram8 : Tree 12 := .split 0 0x0 2 3 (74516589579844) box30493_9_gram9 box30493_9_gram12
private theorem box30493_9_gram8_checked : box30493_9_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram8_run box30493_9_gram8_left_eq box30493_9_gram8_right_eq box30493_9_gram9_checked box30493_9_gram12_checked

def box30493_9_gram6 : Tree 12 := .split 8 0xb360872071204210b075703250324031 3 5 (-125696104144301) box30493_9_gram7 box30493_9_gram8
private theorem box30493_9_gram6_checked : box30493_9_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram6_run box30493_9_gram6_left_eq box30493_9_gram6_right_eq box30493_9_gram7_checked box30493_9_gram8_checked

private def box30493_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram5_right.bind (run row30493Orientation.signs 32 0xa4b5b4a5b475a5845480b5608450745084bab475b075807387537562703254717631743140315321b860b5608650745031205497b0753265807387534392876275626352615260527632713270326351325142314031742153215021312076104210326586532153635295327032635140313120))).map Grid.toRows)
private def box30493_9_gram13_run0 : Option (Grid 12) := box30493_9_gram13_run0Rows.map Grid.ofRows
private theorem box30493_9_gram13_run0_eq : (box30493_9_gram5_right.bind (run row30493Orientation.signs 32 0xa4b5b4a5b475a5845480b5608450745084bab475b075807387537562703254717631743140315321b860b5608650745031205497b0753265807387534392876275626352615260527632713270326351325142314031742153215021312076104210326586532153635295327032635140313120)) = box30493_9_gram13_run0 := by decide +kernel

private def box30493_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram13_run0.bind (run row30493Orientation.signs 26 0xa4b5b4a5b475a5845480b5608450745084bab475b075807387537562703254717631743140315321b860b5608650745031205497))).map Grid.toRows)
private def box30493_9_gram13_run32 : Option (Grid 12) := box30493_9_gram13_run32Rows.map Grid.ofRows
private theorem box30493_9_gram13_run32_eq : (box30493_9_gram13_run0.bind (run row30493Orientation.signs 26 0xa4b5b4a5b475a5845480b5608450745084bab475b075807387537562703254717631743140315321b860b5608650745031205497)) = box30493_9_gram13_run32 := by decide +kernel

private theorem box30493_9_gram13_run : box30493_9_gram5_right.bind (run row30493Orientation.signs 58 0xa4b5b4a5b475a5845480b5608450745084bab475b075807387537562703254717631743140315321b860b5608650745031205497b0753265807387534392876275626352615260527632713270326351325142314031742153215021312076104210326586532153635295327032635140313120) = box30493_9_gram13_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0xa4b5b4a5b475a5845480b5608450745084bab475b075807387537562703254717631743140315321b860b5608650745031205497b0753265807387534392876275626352615260527632713270326351325142314031742153215021312076104210326586532153635295327032635140313120 box30493_9_gram13_run0_eq (box30493_9_gram13_run32_eq)

def box30493_9_gram13 : Tree 12 := .close 58 0xa4b5b4a5b475a5845480b5608450745084bab475b075807387537562703254717631743140315321b860b5608650745031205497b0753265807387534392876275626352615260527632713270326351325142314031742153215021312076104210326586532153635295327032635140313120
private theorem box30493_9_gram13_checked : box30493_9_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram13_run (by decide +kernel)

def box30493_9_gram5 : Tree 12 := .split 0 0x0 2 3 (82975635727739) box30493_9_gram6 box30493_9_gram13
private theorem box30493_9_gram5_checked : box30493_9_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram5_run box30493_9_gram5_left_eq box30493_9_gram5_right_eq box30493_9_gram6_checked box30493_9_gram13_checked

def box30493_9_gram3 : Tree 12 := .split 9 0x312032655371635171203120705321539532 3 5 (-135992383753724) box30493_9_gram4 box30493_9_gram5
private theorem box30493_9_gram3_checked : box30493_9_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram3_run box30493_9_gram3_left_eq box30493_9_gram3_right_eq box30493_9_gram4_checked box30493_9_gram5_checked

def box30493_9_gram1 : Tree 12 := .split 1 0x7153 2 3 (66057543431949) box30493_9_gram2 box30493_9_gram3
theorem box30493_9_gram1_checked : box30493_9_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram1_run box30493_9_gram1_left_eq box30493_9_gram1_right_eq box30493_9_gram2_checked box30493_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
