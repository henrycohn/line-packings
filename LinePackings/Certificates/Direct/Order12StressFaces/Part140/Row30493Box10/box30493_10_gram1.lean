module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram0_left.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_10_gram1_run0 : Option (Grid 12) := box30493_10_gram1_run0Rows.map Grid.ofRows
private theorem box30493_10_gram1_run0_eq : (box30493_10_gram0_left.bind (run row30493Orientation.signs 1 0x7153)) = box30493_10_gram1_run0 := by decide +kernel

private theorem box30493_10_gram1_run : box30493_10_gram0_left.bind (run row30493Orientation.signs 1 0x7153) = box30493_10_gram1_run0 :=
  box30493_10_gram1_run0_eq

private def box30493_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram1_run0 0 0 2 3 (64464218223688) false).map Grid.toRows)
private def box30493_10_gram1_left : Option (Grid 12) := box30493_10_gram1_leftRows.map Grid.ofRows
private theorem box30493_10_gram1_left_eq : splitChild? row30493Orientation.signs box30493_10_gram1_run0 0 0 2 3 (64464218223688) false = box30493_10_gram1_left := by decide +kernel

private def box30493_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram1_run0 0 0 2 3 (64464218223688) true).map Grid.toRows)
private def box30493_10_gram1_right : Option (Grid 12) := box30493_10_gram1_rightRows.map Grid.ofRows
private theorem box30493_10_gram1_right_eq : splitChild? row30493Orientation.signs box30493_10_gram1_run0 0 0 2 3 (64464218223688) true = box30493_10_gram1_right := by decide +kernel

private def box30493_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram1_left.bind (run row30493Orientation.signs 2 0x73207032))).map Grid.toRows)
private def box30493_10_gram2_run0 : Option (Grid 12) := box30493_10_gram2_run0Rows.map Grid.ofRows
private theorem box30493_10_gram2_run0_eq : (box30493_10_gram1_left.bind (run row30493Orientation.signs 2 0x73207032)) = box30493_10_gram2_run0 := by decide +kernel

private theorem box30493_10_gram2_run : box30493_10_gram1_left.bind (run row30493Orientation.signs 2 0x73207032) = box30493_10_gram2_run0 :=
  box30493_10_gram2_run0_eq

def box30493_10_gram2 : Tree 12 := .close 2 0x73207032
private theorem box30493_10_gram2_checked : box30493_10_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram2_run (by decide +kernel)

private def box30493_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram1_right.bind (run row30493Orientation.signs 4 0x5061615221539532))).map Grid.toRows)
private def box30493_10_gram3_run0 : Option (Grid 12) := box30493_10_gram3_run0Rows.map Grid.ofRows
private theorem box30493_10_gram3_run0_eq : (box30493_10_gram1_right.bind (run row30493Orientation.signs 4 0x5061615221539532)) = box30493_10_gram3_run0 := by decide +kernel

private theorem box30493_10_gram3_run : box30493_10_gram1_right.bind (run row30493Orientation.signs 4 0x5061615221539532) = box30493_10_gram3_run0 :=
  box30493_10_gram3_run0_eq

private def box30493_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram3_run0 0 0 2 3 (83694897625183) false).map Grid.toRows)
private def box30493_10_gram3_left : Option (Grid 12) := box30493_10_gram3_leftRows.map Grid.ofRows
private theorem box30493_10_gram3_left_eq : splitChild? row30493Orientation.signs box30493_10_gram3_run0 0 0 2 3 (83694897625183) false = box30493_10_gram3_left := by decide +kernel

private def box30493_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram3_run0 0 0 2 3 (83694897625183) true).map Grid.toRows)
private def box30493_10_gram3_right : Option (Grid 12) := box30493_10_gram3_rightRows.map Grid.ofRows
private theorem box30493_10_gram3_right_eq : splitChild? row30493Orientation.signs box30493_10_gram3_run0 0 0 2 3 (83694897625183) true = box30493_10_gram3_right := by decide +kernel

private def box30493_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram3_left.bind (run row30493Orientation.signs 8 0x7531b3607120b0756052703250323120))).map Grid.toRows)
private def box30493_10_gram4_run0 : Option (Grid 12) := box30493_10_gram4_run0Rows.map Grid.ofRows
private theorem box30493_10_gram4_run0_eq : (box30493_10_gram3_left.bind (run row30493Orientation.signs 8 0x7531b3607120b0756052703250323120)) = box30493_10_gram4_run0 := by decide +kernel

private theorem box30493_10_gram4_run : box30493_10_gram3_left.bind (run row30493Orientation.signs 8 0x7531b3607120b0756052703250323120) = box30493_10_gram4_run0 :=
  box30493_10_gram4_run0_eq

private def box30493_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram4_run0 0 0 3 5 (-131201033443491) false).map Grid.toRows)
private def box30493_10_gram4_left : Option (Grid 12) := box30493_10_gram4_leftRows.map Grid.ofRows
private theorem box30493_10_gram4_left_eq : splitChild? row30493Orientation.signs box30493_10_gram4_run0 0 0 3 5 (-131201033443491) false = box30493_10_gram4_left := by decide +kernel

private def box30493_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram4_run0 0 0 3 5 (-131201033443491) true).map Grid.toRows)
private def box30493_10_gram4_right : Option (Grid 12) := box30493_10_gram4_rightRows.map Grid.ofRows
private theorem box30493_10_gram4_right_eq : splitChild? row30493Orientation.signs box30493_10_gram4_run0 0 0 3 5 (-131201033443491) true = box30493_10_gram4_right := by decide +kernel

private def box30493_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram4_left.bind (run row30493Orientation.signs 2 0x65326351))).map Grid.toRows)
private def box30493_10_gram5_run0 : Option (Grid 12) := box30493_10_gram5_run0Rows.map Grid.ofRows
private theorem box30493_10_gram5_run0_eq : (box30493_10_gram4_left.bind (run row30493Orientation.signs 2 0x65326351)) = box30493_10_gram5_run0 := by decide +kernel

private theorem box30493_10_gram5_run : box30493_10_gram4_left.bind (run row30493Orientation.signs 2 0x65326351) = box30493_10_gram5_run0 :=
  box30493_10_gram5_run0_eq

def box30493_10_gram5 : Tree 12 := .close 2 0x65326351
private theorem box30493_10_gram5_checked : box30493_10_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram5_run (by decide +kernel)

private def box30493_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram4_right.bind (run row30493Orientation.signs 6 0x875387518160865381536352))).map Grid.toRows)
private def box30493_10_gram6_run0 : Option (Grid 12) := box30493_10_gram6_run0Rows.map Grid.ofRows
private theorem box30493_10_gram6_run0_eq : (box30493_10_gram4_right.bind (run row30493Orientation.signs 6 0x875387518160865381536352)) = box30493_10_gram6_run0 := by decide +kernel

private theorem box30493_10_gram6_run : box30493_10_gram4_right.bind (run row30493Orientation.signs 6 0x875387518160865381536352) = box30493_10_gram6_run0 :=
  box30493_10_gram6_run0_eq

private def box30493_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram6_run0 0 0 2 3 (74079557924435) false).map Grid.toRows)
private def box30493_10_gram6_left : Option (Grid 12) := box30493_10_gram6_leftRows.map Grid.ofRows
private theorem box30493_10_gram6_left_eq : splitChild? row30493Orientation.signs box30493_10_gram6_run0 0 0 2 3 (74079557924435) false = box30493_10_gram6_left := by decide +kernel

private def box30493_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram6_run0 0 0 2 3 (74079557924435) true).map Grid.toRows)
private def box30493_10_gram6_right : Option (Grid 12) := box30493_10_gram6_rightRows.map Grid.ofRows
private theorem box30493_10_gram6_right_eq : splitChild? row30493Orientation.signs box30493_10_gram6_run0 0 0 2 3 (74079557924435) true = box30493_10_gram6_right := by decide +kernel

private def box30493_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram6_left.bind (run row30493Orientation.signs 9 0xb07543927531712070325032423140313120))).map Grid.toRows)
private def box30493_10_gram7_run0 : Option (Grid 12) := box30493_10_gram7_run0Rows.map Grid.ofRows
private theorem box30493_10_gram7_run0_eq : (box30493_10_gram6_left.bind (run row30493Orientation.signs 9 0xb07543927531712070325032423140313120)) = box30493_10_gram7_run0 := by decide +kernel

private theorem box30493_10_gram7_run : box30493_10_gram6_left.bind (run row30493Orientation.signs 9 0xb07543927531712070325032423140313120) = box30493_10_gram7_run0 :=
  box30493_10_gram7_run0_eq

private def box30493_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram7_run0 0 0 3 5 (-123664865966502) false).map Grid.toRows)
private def box30493_10_gram7_left : Option (Grid 12) := box30493_10_gram7_leftRows.map Grid.ofRows
private theorem box30493_10_gram7_left_eq : splitChild? row30493Orientation.signs box30493_10_gram7_run0 0 0 3 5 (-123664865966502) false = box30493_10_gram7_left := by decide +kernel

private def box30493_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram7_run0 0 0 3 5 (-123664865966502) true).map Grid.toRows)
private def box30493_10_gram7_right : Option (Grid 12) := box30493_10_gram7_rightRows.map Grid.ofRows
private theorem box30493_10_gram7_right_eq : splitChild? row30493Orientation.signs box30493_10_gram7_run0 0 0 3 5 (-123664865966502) true = box30493_10_gram7_right := by decide +kernel

private def box30493_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram7_left.bind (run row30493Orientation.signs 32 0x853181baa184b860b1608650845084ba81bab475b075a1b38173607254715061753174314031b860b560b1608650765074507430a3b8b375b1753175b07576838073875343926072615276325471506163517531743142314031b860b56086507650743043103175b0758073875371536153215363523152605250327531b560))).map Grid.toRows)
private def box30493_10_gram8_run0 : Option (Grid 12) := box30493_10_gram8_run0Rows.map Grid.ofRows
private theorem box30493_10_gram8_run0_eq : (box30493_10_gram7_left.bind (run row30493Orientation.signs 32 0x853181baa184b860b1608650845084ba81bab475b075a1b38173607254715061753174314031b860b560b1608650765074507430a3b8b375b1753175b07576838073875343926072615276325471506163517531743142314031b860b56086507650743043103175b0758073875371536153215363523152605250327531b560)) = box30493_10_gram8_run0 := by decide +kernel

private def box30493_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram8_run0.bind (run row30493Orientation.signs 32 0x853181baa184b860b1608650845084ba81bab475b075a1b38173607254715061753174314031b860b560b1608650765074507430a3b8b375b1753175b0757683))).map Grid.toRows)
private def box30493_10_gram8_run32 : Option (Grid 12) := box30493_10_gram8_run32Rows.map Grid.ofRows
private theorem box30493_10_gram8_run32_eq : (box30493_10_gram8_run0.bind (run row30493Orientation.signs 32 0x853181baa184b860b1608650845084ba81bab475b075a1b38173607254715061753174314031b860b560b1608650765074507430a3b8b375b1753175b0757683)) = box30493_10_gram8_run32 := by decide +kernel

private theorem box30493_10_gram8_run : box30493_10_gram7_left.bind (run row30493Orientation.signs 64 0x853181baa184b860b1608650845084ba81bab475b075a1b38173607254715061753174314031b860b560b1608650765074507430a3b8b375b1753175b07576838073875343926072615276325471506163517531743142314031b860b56086507650743043103175b0758073875371536153215363523152605250327531b560) = box30493_10_gram8_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0x853181baa184b860b1608650845084ba81bab475b075a1b38173607254715061753174314031b860b560b1608650765074507430a3b8b375b1753175b07576838073875343926072615276325471506163517531743142314031b860b56086507650743043103175b0758073875371536153215363523152605250327531b560 box30493_10_gram8_run0_eq (box30493_10_gram8_run32_eq)

def box30493_10_gram8 : Tree 12 := .close 64 0x853181baa184b860b1608650845084ba81bab475b075a1b38173607254715061753174314031b860b560b1608650765074507430a3b8b375b1753175b07576838073875343926072615276325471506163517531743142314031b860b56086507650743043103175b0758073875371536153215363523152605250327531b560
private theorem box30493_10_gram8_checked : box30493_10_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram8_run (by decide +kernel)

private def box30493_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram7_right.bind (run row30493Orientation.signs 29 0x84bab160b450a3b8b375547174314031b860b56074b5b175b07581734392547174314231b56086503175b075549380738753605275325032b560))).map Grid.toRows)
private def box30493_10_gram9_run0 : Option (Grid 12) := box30493_10_gram9_run0Rows.map Grid.ofRows
private theorem box30493_10_gram9_run0_eq : (box30493_10_gram7_right.bind (run row30493Orientation.signs 29 0x84bab160b450a3b8b375547174314031b860b56074b5b175b07581734392547174314231b56086503175b075549380738753605275325032b560)) = box30493_10_gram9_run0 := by decide +kernel

private theorem box30493_10_gram9_run : box30493_10_gram7_right.bind (run row30493Orientation.signs 29 0x84bab160b450a3b8b375547174314031b860b56074b5b175b07581734392547174314231b56086503175b075549380738753605275325032b560) = box30493_10_gram9_run0 :=
  box30493_10_gram9_run0_eq

private def box30493_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram9_run0 0 0 2 3 (69271888074061) false).map Grid.toRows)
private def box30493_10_gram9_left : Option (Grid 12) := box30493_10_gram9_leftRows.map Grid.ofRows
private theorem box30493_10_gram9_left_eq : splitChild? row30493Orientation.signs box30493_10_gram9_run0 0 0 2 3 (69271888074061) false = box30493_10_gram9_left := by decide +kernel

private def box30493_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram9_run0 0 0 2 3 (69271888074061) true).map Grid.toRows)
private def box30493_10_gram9_right : Option (Grid 12) := box30493_10_gram9_rightRows.map Grid.ofRows
private theorem box30493_10_gram9_right_eq : splitChild? row30493Orientation.signs box30493_10_gram9_run0 0 0 2 3 (69271888074061) true = box30493_10_gram9_right := by decide +kernel

private def box30493_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram9_left.bind (run row30493Orientation.signs 2 0x73207032))).map Grid.toRows)
private def box30493_10_gram10_run0 : Option (Grid 12) := box30493_10_gram10_run0Rows.map Grid.ofRows
private theorem box30493_10_gram10_run0_eq : (box30493_10_gram9_left.bind (run row30493Orientation.signs 2 0x73207032)) = box30493_10_gram10_run0 := by decide +kernel

private theorem box30493_10_gram10_run : box30493_10_gram9_left.bind (run row30493Orientation.signs 2 0x73207032) = box30493_10_gram10_run0 :=
  box30493_10_gram10_run0_eq

def box30493_10_gram10 : Tree 12 := .close 2 0x73207032
private theorem box30493_10_gram10_checked : box30493_10_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram10_run (by decide +kernel)

private def box30493_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram9_right.bind (run row30493Orientation.signs 32 0x821081ba81a6a6b086b0b8a0a680b160a160a086a061a6b0a0b8a086a063a041a6b0a680a3b84085b075a1b3a0835471a0417431b860b560b16086503120a3b874b54085b375b175b075a1b38173807387538253215343926352605275327032503254813120))).map Grid.toRows)
private def box30493_10_gram11_run0 : Option (Grid 12) := box30493_10_gram11_run0Rows.map Grid.ofRows
private theorem box30493_10_gram11_run0_eq : (box30493_10_gram9_right.bind (run row30493Orientation.signs 32 0x821081ba81a6a6b086b0b8a0a680b160a160a086a061a6b0a0b8a086a063a041a6b0a680a3b84085b075a1b3a0835471a0417431b860b560b16086503120a3b874b54085b375b175b075a1b38173807387538253215343926352605275327032503254813120)) = box30493_10_gram11_run0 := by decide +kernel

private def box30493_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram11_run0.bind (run row30493Orientation.signs 19 0x821081ba81a6a6b086b0b8a0a680b160a160a086a061a6b0a0b8a086a063a041a6b0a680a3b8))).map Grid.toRows)
private def box30493_10_gram11_run32 : Option (Grid 12) := box30493_10_gram11_run32Rows.map Grid.ofRows
private theorem box30493_10_gram11_run32_eq : (box30493_10_gram11_run0.bind (run row30493Orientation.signs 19 0x821081ba81a6a6b086b0b8a0a680b160a160a086a061a6b0a0b8a086a063a041a6b0a680a3b8)) = box30493_10_gram11_run32 := by decide +kernel

private theorem box30493_10_gram11_run : box30493_10_gram9_right.bind (run row30493Orientation.signs 51 0x821081ba81a6a6b086b0b8a0a680b160a160a086a061a6b0a0b8a086a063a041a6b0a680a3b84085b075a1b3a0835471a0417431b860b560b16086503120a3b874b54085b375b175b075a1b38173807387538253215343926352605275327032503254813120) = box30493_10_gram11_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x821081ba81a6a6b086b0b8a0a680b160a160a086a061a6b0a0b8a086a063a041a6b0a680a3b84085b075a1b3a0835471a0417431b860b560b16086503120a3b874b54085b375b175b075a1b38173807387538253215343926352605275327032503254813120 box30493_10_gram11_run0_eq (box30493_10_gram11_run32_eq)

def box30493_10_gram11 : Tree 12 := .close 51 0x821081ba81a6a6b086b0b8a0a680b160a160a086a061a6b0a0b8a086a063a041a6b0a680a3b84085b075a1b3a0835471a0417431b860b560b16086503120a3b874b54085b375b175b075a1b38173807387538253215343926352605275327032503254813120
private theorem box30493_10_gram11_checked : box30493_10_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram11_run (by decide +kernel)

def box30493_10_gram9 : Tree 12 := .split 29 0x84bab160b450a3b8b375547174314031b860b56074b5b175b07581734392547174314231b56086503175b075549380738753605275325032b560 2 3 (69271888074061) box30493_10_gram10 box30493_10_gram11
private theorem box30493_10_gram9_checked : box30493_10_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram9_run box30493_10_gram9_left_eq box30493_10_gram9_right_eq box30493_10_gram10_checked box30493_10_gram11_checked

def box30493_10_gram7 : Tree 12 := .split 9 0xb07543927531712070325032423140313120 3 5 (-123664865966502) box30493_10_gram8 box30493_10_gram9
private theorem box30493_10_gram7_checked : box30493_10_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram7_run box30493_10_gram7_left_eq box30493_10_gram7_right_eq box30493_10_gram8_checked box30493_10_gram9_checked

private def box30493_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram6_right.bind (run row30493Orientation.signs 32 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231b560765074304310b07543927562615260527632506163514231b560765071203120b07554938073615321534392635260528732703250327531423140313120))).map Grid.toRows)
private def box30493_10_gram12_run0 : Option (Grid 12) := box30493_10_gram12_run0Rows.map Grid.ofRows
private theorem box30493_10_gram12_run0_eq : (box30493_10_gram6_right.bind (run row30493Orientation.signs 32 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231b560765074304310b07543927562615260527632506163514231b560765071203120b07554938073615321534392635260528732703250327531423140313120)) = box30493_10_gram12_run0 := by decide +kernel

private def box30493_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram12_run0.bind (run row30493Orientation.signs 32 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231))).map Grid.toRows)
private def box30493_10_gram12_run32 : Option (Grid 12) := box30493_10_gram12_run32Rows.map Grid.ofRows
private theorem box30493_10_gram12_run32_eq : (box30493_10_gram12_run0.bind (run row30493Orientation.signs 32 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231)) = box30493_10_gram12_run32 := by decide +kernel

private def box30493_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram12_run32.bind (run row30493Orientation.signs 22 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba))).map Grid.toRows)
private def box30493_10_gram12_run64 : Option (Grid 12) := box30493_10_gram12_run64Rows.map Grid.ofRows
private theorem box30493_10_gram12_run64_eq : (box30493_10_gram12_run32.bind (run row30493Orientation.signs 22 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba)) = box30493_10_gram12_run64 := by decide +kernel

private theorem box30493_10_gram12_run : box30493_10_gram6_right.bind (run row30493Orientation.signs 86 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231b560765074304310b07543927562615260527632506163514231b560765071203120b07554938073615321534392635260528732703250327531423140313120) = box30493_10_gram12_run64 :=
  run_from_eq row30493Orientation.signs 32 54 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231b560765074304310b07543927562615260527632506163514231b560765071203120b07554938073615321534392635260528732703250327531423140313120 box30493_10_gram12_run0_eq (run_from_eq row30493Orientation.signs 32 22 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231 box30493_10_gram12_run32_eq (box30493_10_gram12_run64_eq))

private def box30493_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram12_run64 0 0 3 5 (-123664865966502) false).map Grid.toRows)
private def box30493_10_gram12_left : Option (Grid 12) := box30493_10_gram12_leftRows.map Grid.ofRows
private theorem box30493_10_gram12_left_eq : splitChild? row30493Orientation.signs box30493_10_gram12_run64 0 0 3 5 (-123664865966502) false = box30493_10_gram12_left := by decide +kernel

private def box30493_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram12_run64 0 0 3 5 (-123664865966502) true).map Grid.toRows)
private def box30493_10_gram12_right : Option (Grid 12) := box30493_10_gram12_rightRows.map Grid.ofRows
private theorem box30493_10_gram12_right_eq : splitChild? row30493Orientation.signs box30493_10_gram12_run64 0 0 3 5 (-123664865966502) true = box30493_10_gram12_right := by decide +kernel

private def box30493_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram12_left.bind (run row30493Orientation.signs 2 0x65326351))).map Grid.toRows)
private def box30493_10_gram13_run0 : Option (Grid 12) := box30493_10_gram13_run0Rows.map Grid.ofRows
private theorem box30493_10_gram13_run0_eq : (box30493_10_gram12_left.bind (run row30493Orientation.signs 2 0x65326351)) = box30493_10_gram13_run0 := by decide +kernel

private theorem box30493_10_gram13_run : box30493_10_gram12_left.bind (run row30493Orientation.signs 2 0x65326351) = box30493_10_gram13_run0 :=
  box30493_10_gram13_run0_eq

def box30493_10_gram13 : Tree 12 := .close 2 0x65326351
private theorem box30493_10_gram13_checked : box30493_10_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram13_run (by decide +kernel)

private def box30493_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram12_right.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085b475b075a18474315480b860b5608650745084ba43854085b475b07581738073875375627632a04174315480b860745084ba438540858073875386536352b450))).map Grid.toRows)
private def box30493_10_gram14_run0 : Option (Grid 12) := box30493_10_gram14_run0Rows.map Grid.ofRows
private theorem box30493_10_gram14_run0_eq : (box30493_10_gram12_right.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085b475b075a18474315480b860b5608650745084ba43854085b475b07581738073875375627632a04174315480b860745084ba438540858073875386536352b450)) = box30493_10_gram14_run0 := by decide +kernel

private def box30493_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram14_run0.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085))).map Grid.toRows)
private def box30493_10_gram14_run32 : Option (Grid 12) := box30493_10_gram14_run32Rows.map Grid.ofRows
private theorem box30493_10_gram14_run32_eq : (box30493_10_gram14_run0.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085)) = box30493_10_gram14_run32 := by decide +kernel

private def box30493_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram14_run32.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860))).map Grid.toRows)
private def box30493_10_gram14_run64 : Option (Grid 12) := box30493_10_gram14_run64Rows.map Grid.ofRows
private theorem box30493_10_gram14_run64_eq : (box30493_10_gram14_run32.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860)) = box30493_10_gram14_run64 := by decide +kernel

private def box30493_10_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram14_run64.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b0759574))).map Grid.toRows)
private def box30493_10_gram14_run96 : Option (Grid 12) := box30493_10_gram14_run96Rows.map Grid.ofRows
private theorem box30493_10_gram14_run96_eq : (box30493_10_gram14_run64.bind (run row30493Orientation.signs 32 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b0759574)) = box30493_10_gram14_run96 := by decide +kernel

private def box30493_10_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram14_run96.bind (run row30493Orientation.signs 21 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b8608160))).map Grid.toRows)
private def box30493_10_gram14_run128 : Option (Grid 12) := box30493_10_gram14_run128Rows.map Grid.ofRows
private theorem box30493_10_gram14_run128_eq : (box30493_10_gram14_run96.bind (run row30493Orientation.signs 21 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b8608160)) = box30493_10_gram14_run128 := by decide +kernel

private theorem box30493_10_gram14_run : box30493_10_gram12_right.bind (run row30493Orientation.signs 149 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085b475b075a18474315480b860b5608650745084ba43854085b475b07581738073875375627632a04174315480b860745084ba438540858073875386536352b450) = box30493_10_gram14_run128 :=
  run_from_eq row30493Orientation.signs 32 117 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085b475b075a18474315480b860b5608650745084ba43854085b475b07581738073875375627632a04174315480b860745084ba438540858073875386536352b450 box30493_10_gram14_run0_eq (run_from_eq row30493Orientation.signs 32 85 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085 box30493_10_gram14_run32_eq (run_from_eq row30493Orientation.signs 32 53 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860 box30493_10_gram14_run64_eq (run_from_eq row30493Orientation.signs 32 21 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b0759574 box30493_10_gram14_run96_eq (box30493_10_gram14_run128_eq))))

def box30493_10_gram14 : Tree 12 := .close 149 0x9086869490849864649390838073986343926482608263816081806187318631823186b0b8a0b86081608610421084ba81bab0a881a6928643854085b475b075825498534253a061a6b086b0b8a05480b860b560b160a160421084bab0a8a08643854085b475b07595747453a061a6b086b0b8a05480b860b56084bab0a8a0864385b475b0757453a041a6b05480b860b560a16084bab0a8a0864385b475b0757453a041a6b05480b860b560745084baa0b8b0a84385b475b075a1847453a041b8a05480b860b560745084ba43854085b475b075a1847453a041a6805480b860b560745084ba43854085b475b075a18474315480b860b5608650745084ba43854085b475b07581738073875375627632a04174315480b860745084ba438540858073875386536352b450
private theorem box30493_10_gram14_checked : box30493_10_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram14_run (by decide +kernel)

def box30493_10_gram12 : Tree 12 := .split 86 0x84ba4085b45084ba4085b860b560b45084ba4085b075b560b45084ba4085b07554717431b860b560b45084ba4085b0754392547174314231b860b560b45084bab0754392b45042314031b860b560b07543927562547174314231b56086507650b07543927562605250614231b560765074304310b07543927562615260527632506163514231b560765071203120b07554938073615321534392635260528732703250327531423140313120 3 5 (-123664865966502) box30493_10_gram13 box30493_10_gram14
private theorem box30493_10_gram12_checked : box30493_10_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram12_run box30493_10_gram12_left_eq box30493_10_gram12_right_eq box30493_10_gram13_checked box30493_10_gram14_checked

def box30493_10_gram6 : Tree 12 := .split 6 0x875387518160865381536352 2 3 (74079557924435) box30493_10_gram7 box30493_10_gram12
private theorem box30493_10_gram6_checked : box30493_10_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram6_run box30493_10_gram6_left_eq box30493_10_gram6_right_eq box30493_10_gram7_checked box30493_10_gram12_checked

def box30493_10_gram4 : Tree 12 := .split 8 0x7531b3607120b0756052703250323120 3 5 (-131201033443491) box30493_10_gram5 box30493_10_gram6
private theorem box30493_10_gram4_checked : box30493_10_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram4_run box30493_10_gram4_left_eq box30493_10_gram4_right_eq box30493_10_gram5_checked box30493_10_gram6_checked

private def box30493_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram3_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_10_gram15_run0 : Option (Grid 12) := box30493_10_gram15_run0Rows.map Grid.ofRows
private theorem box30493_10_gram15_run0_eq : (box30493_10_gram3_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_10_gram15_run0 := by decide +kernel

private theorem box30493_10_gram15_run : box30493_10_gram3_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_10_gram15_run0 :=
  box30493_10_gram15_run0_eq

def box30493_10_gram15 : Tree 12 := .close 1 0x2153
private theorem box30493_10_gram15_checked : box30493_10_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram15_run (by decide +kernel)

def box30493_10_gram3 : Tree 12 := .split 4 0x5061615221539532 2 3 (83694897625183) box30493_10_gram4 box30493_10_gram15
private theorem box30493_10_gram3_checked : box30493_10_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram3_run box30493_10_gram3_left_eq box30493_10_gram3_right_eq box30493_10_gram4_checked box30493_10_gram15_checked

def box30493_10_gram1 : Tree 12 := .split 1 0x7153 2 3 (64464218223688) box30493_10_gram2 box30493_10_gram3
theorem box30493_10_gram1_checked : box30493_10_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram1_run box30493_10_gram1_left_eq box30493_10_gram1_right_eq box30493_10_gram2_checked box30493_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
