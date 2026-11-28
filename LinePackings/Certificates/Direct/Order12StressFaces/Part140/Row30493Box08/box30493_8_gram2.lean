module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram1_left.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_8_gram2_run0 : Option (Grid 12) := box30493_8_gram2_run0Rows.map Grid.ofRows
private theorem box30493_8_gram2_run0_eq : (box30493_8_gram1_left.bind (run row30493Orientation.signs 1 0x7153)) = box30493_8_gram2_run0 := by decide +kernel

private theorem box30493_8_gram2_run : box30493_8_gram1_left.bind (run row30493Orientation.signs 1 0x7153) = box30493_8_gram2_run0 :=
  box30493_8_gram2_run0_eq

private def box30493_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram2_run0 0 0 2 3 (67544919818682) false).map Grid.toRows)
private def box30493_8_gram2_left : Option (Grid 12) := box30493_8_gram2_leftRows.map Grid.ofRows
private theorem box30493_8_gram2_left_eq : splitChild? row30493Orientation.signs box30493_8_gram2_run0 0 0 2 3 (67544919818682) false = box30493_8_gram2_left := by decide +kernel

private def box30493_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram2_run0 0 0 2 3 (67544919818682) true).map Grid.toRows)
private def box30493_8_gram2_right : Option (Grid 12) := box30493_8_gram2_rightRows.map Grid.ofRows
private theorem box30493_8_gram2_right_eq : splitChild? row30493Orientation.signs box30493_8_gram2_run0 0 0 2 3 (67544919818682) true = box30493_8_gram2_right := by decide +kernel

private def box30493_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram2_left.bind (run row30493Orientation.signs 5 0x70323270703232707032))).map Grid.toRows)
private def box30493_8_gram3_run0 : Option (Grid 12) := box30493_8_gram3_run0Rows.map Grid.ofRows
private theorem box30493_8_gram3_run0_eq : (box30493_8_gram2_left.bind (run row30493Orientation.signs 5 0x70323270703232707032)) = box30493_8_gram3_run0 := by decide +kernel

private theorem box30493_8_gram3_run : box30493_8_gram2_left.bind (run row30493Orientation.signs 5 0x70323270703232707032) = box30493_8_gram3_run0 :=
  box30493_8_gram3_run0_eq

def box30493_8_gram3 : Tree 12 := .close 5 0x70323270703232707032
private theorem box30493_8_gram3_checked : box30493_8_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram3_run (by decide +kernel)

private def box30493_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram2_right.bind (run row30493Orientation.signs 3 0x506161522153))).map Grid.toRows)
private def box30493_8_gram4_run0 : Option (Grid 12) := box30493_8_gram4_run0Rows.map Grid.ofRows
private theorem box30493_8_gram4_run0_eq : (box30493_8_gram2_right.bind (run row30493Orientation.signs 3 0x506161522153)) = box30493_8_gram4_run0 := by decide +kernel

private theorem box30493_8_gram4_run : box30493_8_gram2_right.bind (run row30493Orientation.signs 3 0x506161522153) = box30493_8_gram4_run0 :=
  box30493_8_gram4_run0_eq

private def box30493_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram4_run0 0 0 3 5 (-137411544097127) false).map Grid.toRows)
private def box30493_8_gram4_left : Option (Grid 12) := box30493_8_gram4_leftRows.map Grid.ofRows
private theorem box30493_8_gram4_left_eq : splitChild? row30493Orientation.signs box30493_8_gram4_run0 0 0 3 5 (-137411544097127) false = box30493_8_gram4_left := by decide +kernel

private def box30493_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram4_run0 0 0 3 5 (-137411544097127) true).map Grid.toRows)
private def box30493_8_gram4_right : Option (Grid 12) := box30493_8_gram4_rightRows.map Grid.ofRows
private theorem box30493_8_gram4_right_eq : splitChild? row30493Orientation.signs box30493_8_gram4_run0 0 0 3 5 (-137411544097127) true = box30493_8_gram4_right := by decide +kernel

private def box30493_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram4_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_8_gram5_run0 : Option (Grid 12) := box30493_8_gram5_run0Rows.map Grid.ofRows
private theorem box30493_8_gram5_run0_eq : (box30493_8_gram4_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_8_gram5_run0 := by decide +kernel

private theorem box30493_8_gram5_run : box30493_8_gram4_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_8_gram5_run0 :=
  box30493_8_gram5_run0_eq

def box30493_8_gram5 : Tree 12 := .close 1 0x5032
private theorem box30493_8_gram5_checked : box30493_8_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram5_run (by decide +kernel)

private def box30493_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram4_right.bind (run row30493Orientation.signs 3 0x326563513120))).map Grid.toRows)
private def box30493_8_gram6_run0 : Option (Grid 12) := box30493_8_gram6_run0Rows.map Grid.ofRows
private theorem box30493_8_gram6_run0_eq : (box30493_8_gram4_right.bind (run row30493Orientation.signs 3 0x326563513120)) = box30493_8_gram6_run0 := by decide +kernel

private theorem box30493_8_gram6_run : box30493_8_gram4_right.bind (run row30493Orientation.signs 3 0x326563513120) = box30493_8_gram6_run0 :=
  box30493_8_gram6_run0_eq

private def box30493_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram6_run0 0 0 2 3 (85155469106124) false).map Grid.toRows)
private def box30493_8_gram6_left : Option (Grid 12) := box30493_8_gram6_leftRows.map Grid.ofRows
private theorem box30493_8_gram6_left_eq : splitChild? row30493Orientation.signs box30493_8_gram6_run0 0 0 2 3 (85155469106124) false = box30493_8_gram6_left := by decide +kernel

private def box30493_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram6_run0 0 0 2 3 (85155469106124) true).map Grid.toRows)
private def box30493_8_gram6_right : Option (Grid 12) := box30493_8_gram6_rightRows.map Grid.ofRows
private theorem box30493_8_gram6_right_eq : splitChild? row30493Orientation.signs box30493_8_gram6_run0 0 0 2 3 (85155469106124) true = box30493_8_gram6_right := by decide +kernel

private def box30493_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram6_left.bind (run row30493Orientation.signs 8 0xb360872071204210b075703250324031))).map Grid.toRows)
private def box30493_8_gram7_run0 : Option (Grid 12) := box30493_8_gram7_run0Rows.map Grid.ofRows
private theorem box30493_8_gram7_run0_eq : (box30493_8_gram6_left.bind (run row30493Orientation.signs 8 0xb360872071204210b075703250324031)) = box30493_8_gram7_run0 := by decide +kernel

private theorem box30493_8_gram7_run : box30493_8_gram6_left.bind (run row30493Orientation.signs 8 0xb360872071204210b075703250324031) = box30493_8_gram7_run0 :=
  box30493_8_gram7_run0_eq

private def box30493_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram7_run0 0 0 3 5 (-126041732223314) false).map Grid.toRows)
private def box30493_8_gram7_left : Option (Grid 12) := box30493_8_gram7_leftRows.map Grid.ofRows
private theorem box30493_8_gram7_left_eq : splitChild? row30493Orientation.signs box30493_8_gram7_run0 0 0 3 5 (-126041732223314) false = box30493_8_gram7_left := by decide +kernel

private def box30493_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram7_run0 0 0 3 5 (-126041732223314) true).map Grid.toRows)
private def box30493_8_gram7_right : Option (Grid 12) := box30493_8_gram7_rightRows.map Grid.ofRows
private theorem box30493_8_gram7_right_eq : splitChild? row30493Orientation.signs box30493_8_gram7_run0 0 0 3 5 (-126041732223314) true = box30493_8_gram7_right := by decide +kernel

private def box30493_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram7_left.bind (run row30493Orientation.signs 32 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b075326591653165807391638753865343926352615260527032503254716351753174314231403174215021b560b07532653165549371532153635260529532503263517531))).map Grid.toRows)
private def box30493_8_gram8_run0 : Option (Grid 12) := box30493_8_gram8_run0Rows.map Grid.ofRows
private theorem box30493_8_gram8_run0_eq : (box30493_8_gram7_left.bind (run row30493Orientation.signs 32 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b075326591653165807391638753865343926352615260527032503254716351753174314231403174215021b560b07532653165549371532153635260529532503263517531)) = box30493_8_gram8_run0 := by decide +kernel

private def box30493_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram8_run0.bind (run row30493Orientation.signs 32 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b07532659165))).map Grid.toRows)
private def box30493_8_gram8_run32 : Option (Grid 12) := box30493_8_gram8_run32Rows.map Grid.ofRows
private theorem box30493_8_gram8_run32_eq : (box30493_8_gram8_run0.bind (run row30493Orientation.signs 32 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b07532659165)) = box30493_8_gram8_run32 := by decide +kernel

private def box30493_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram8_run32.bind (run row30493Orientation.signs 6 0x908480549063985363526052))).map Grid.toRows)
private def box30493_8_gram8_run64 : Option (Grid 12) := box30493_8_gram8_run64Rows.map Grid.ofRows
private theorem box30493_8_gram8_run64_eq : (box30493_8_gram8_run32.bind (run row30493Orientation.signs 6 0x908480549063985363526052)) = box30493_8_gram8_run64 := by decide +kernel

private theorem box30493_8_gram8_run : box30493_8_gram7_left.bind (run row30493Orientation.signs 70 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b075326591653165807391638753865343926352615260527032503254716351753174314231403174215021b560b07532653165549371532153635260529532503263517531) = box30493_8_gram8_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b075326591653165807391638753865343926352615260527032503254716351753174314231403174215021b560b07532653165549371532153635260529532503263517531 box30493_8_gram8_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b07532659165 box30493_8_gram8_run32_eq (box30493_8_gram8_run64_eq))

def box30493_8_gram8 : Tree 12 := .close 70 0x9084805490639853635260529842405142315480845084ba90b6b975b475b0759265807395638753503243915471506163519731753174314031b860b5607450743071204310b075326591653165807391638753865343926352615260527032503254716351753174314231403174215021b560b07532653165549371532153635260529532503263517531
private theorem box30493_8_gram8_checked : box30493_8_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram8_run (by decide +kernel)

private theorem box30493_8_gram9_run : box30493_8_gram7_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram7_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram7_right

private def box30493_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram7_right 0 0 2 3 (76350194462403) false).map Grid.toRows)
private def box30493_8_gram9_left : Option (Grid 12) := box30493_8_gram9_leftRows.map Grid.ofRows
private theorem box30493_8_gram9_left_eq : splitChild? row30493Orientation.signs box30493_8_gram7_right 0 0 2 3 (76350194462403) false = box30493_8_gram9_left := by decide +kernel

private def box30493_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram7_right 0 0 2 3 (76350194462403) true).map Grid.toRows)
private def box30493_8_gram9_right : Option (Grid 12) := box30493_8_gram9_rightRows.map Grid.ofRows
private theorem box30493_8_gram9_right_eq : splitChild? row30493Orientation.signs box30493_8_gram7_right 0 0 2 3 (76350194462403) true = box30493_8_gram9_right := by decide +kernel

private def box30493_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram9_left.bind (run row30493Orientation.signs 9 0x439275317120421098327032423140313120))).map Grid.toRows)
private def box30493_8_gram10_run0 : Option (Grid 12) := box30493_8_gram10_run0Rows.map Grid.ofRows
private theorem box30493_8_gram10_run0_eq : (box30493_8_gram9_left.bind (run row30493Orientation.signs 9 0x439275317120421098327032423140313120)) = box30493_8_gram10_run0 := by decide +kernel

private theorem box30493_8_gram10_run : box30493_8_gram9_left.bind (run row30493Orientation.signs 9 0x439275317120421098327032423140313120) = box30493_8_gram10_run0 :=
  box30493_8_gram10_run0_eq

private def box30493_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram10_run0 0 0 3 5 (-120356826286407) false).map Grid.toRows)
private def box30493_8_gram10_left : Option (Grid 12) := box30493_8_gram10_leftRows.map Grid.ofRows
private theorem box30493_8_gram10_left_eq : splitChild? row30493Orientation.signs box30493_8_gram10_run0 0 0 3 5 (-120356826286407) false = box30493_8_gram10_left := by decide +kernel

private def box30493_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram10_run0 0 0 3 5 (-120356826286407) true).map Grid.toRows)
private def box30493_8_gram10_right : Option (Grid 12) := box30493_8_gram10_rightRows.map Grid.ofRows
private theorem box30493_8_gram10_right_eq : splitChild? row30493Orientation.signs box30493_8_gram10_run0 0 0 3 5 (-120356826286407) true = box30493_8_gram10_right := by decide +kernel

private def box30493_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram10_left.bind (run row30493Orientation.signs 32 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8b375b075439275626152605276325471506163517431423140317421b860b560865076503120b075549380739563875382537153615321536352605250327531))).map Grid.toRows)
private def box30493_8_gram11_run0 : Option (Grid 12) := box30493_8_gram11_run0Rows.map Grid.ofRows
private theorem box30493_8_gram11_run0_eq : (box30493_8_gram10_left.bind (run row30493Orientation.signs 32 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8b375b075439275626152605276325471506163517431423140317421b860b560865076503120b075549380739563875382537153615321536352605250327531)) = box30493_8_gram11_run0 := by decide +kernel

private def box30493_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram11_run0.bind (run row30493Orientation.signs 32 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8))).map Grid.toRows)
private def box30493_8_gram11_run32 : Option (Grid 12) := box30493_8_gram11_run32Rows.map Grid.ofRows
private theorem box30493_8_gram11_run32_eq : (box30493_8_gram11_run0.bind (run row30493Orientation.signs 32 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8)) = box30493_8_gram11_run32 := by decide +kernel

private def box30493_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram11_run32.bind (run row30493Orientation.signs 20 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a0414031))).map Grid.toRows)
private def box30493_8_gram11_run64 : Option (Grid 12) := box30493_8_gram11_run64Rows.map Grid.ofRows
private theorem box30493_8_gram11_run64_eq : (box30493_8_gram11_run32.bind (run row30493Orientation.signs 20 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a0414031)) = box30493_8_gram11_run64 := by decide +kernel

private theorem box30493_8_gram11_run : box30493_8_gram10_left.bind (run row30493Orientation.signs 84 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8b375b075439275626152605276325471506163517431423140317421b860b560865076503120b075549380739563875382537153615321536352605250327531) = box30493_8_gram11_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8b375b075439275626152605276325471506163517431423140317421b860b560865076503120b075549380739563875382537153615321536352605250327531 box30493_8_gram11_run0_eq (run_from_eq row30493Orientation.signs 32 20 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8 box30493_8_gram11_run32_eq (box30493_8_gram11_run64_eq))

def box30493_8_gram11 : Tree 12 := .close 84 0x853181bab1a4a184b8a0b860b1608160b450845084bab0a84085b475b075745343827562a04140315480b860b560865076507450421084ba74b5b075a1b37683a08380738753b15343927562605254715061743142314031b860b560b1607650b45074304310a3b8b375b075439275626152605276325471506163517431423140317421b860b560865076503120b075549380739563875382537153615321536352605250327531
private theorem box30493_8_gram11_checked : box30493_8_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram11_run (by decide +kernel)

private def box30493_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram10_right.bind (run row30493Orientation.signs 32 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3a083745343925471b560b450a3b874869286b375b07598535481b860b56081608650765064108496b07581738073956387538653745382536352605275325032))).map Grid.toRows)
private def box30493_8_gram12_run0 : Option (Grid 12) := box30493_8_gram12_run0Rows.map Grid.ofRows
private theorem box30493_8_gram12_run0_eq : (box30493_8_gram10_right.bind (run row30493Orientation.signs 32 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3a083745343925471b560b450a3b874869286b375b07598535481b860b56081608650765064108496b07581738073956387538653745382536352605275325032)) = box30493_8_gram12_run0 := by decide +kernel

private def box30493_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram12_run0.bind (run row30493Orientation.signs 32 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3))).map Grid.toRows)
private def box30493_8_gram12_run32 : Option (Grid 12) := box30493_8_gram12_run32Rows.map Grid.ofRows
private theorem box30493_8_gram12_run32_eq : (box30493_8_gram12_run0.bind (run row30493Orientation.signs 32 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3)) = box30493_8_gram12_run32 := by decide +kernel

private def box30493_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram12_run32.bind (run row30493Orientation.signs 20 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a0))).map Grid.toRows)
private def box30493_8_gram12_run64 : Option (Grid 12) := box30493_8_gram12_run64Rows.map Grid.ofRows
private theorem box30493_8_gram12_run64_eq : (box30493_8_gram12_run32.bind (run row30493Orientation.signs 20 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a0)) = box30493_8_gram12_run64 := by decide +kernel

private theorem box30493_8_gram12_run : box30493_8_gram10_right.bind (run row30493Orientation.signs 84 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3a083745343925471b560b450a3b874869286b375b07598535481b860b56081608650765064108496b07581738073956387538653745382536352605275325032) = box30493_8_gram12_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3a083745343925471b560b450a3b874869286b375b07598535481b860b56081608650765064108496b07581738073956387538653745382536352605275325032 box30493_8_gram12_run0_eq (run_from_eq row30493Orientation.signs 32 20 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3 box30493_8_gram12_run32_eq (box30493_8_gram12_run64_eq))

def box30493_8_gram12 : Tree 12 := .close 84 0x821081baa1b881a68265a6b086b0b8a0a680b860b160a160b0a8a061a6b0a0b8a086a041a6b0b8a04085b075a083a3825481a04184ba4085a2b3a1b35481b160b450b23084ba5481b45084baa3b8b375a25354714031a680b860b560b45074b5b275b175b075a5b3a083745343925471b560b450a3b874869286b375b07598535481b860b56081608650765064108496b07581738073956387538653745382536352605275325032
private theorem box30493_8_gram12_checked : box30493_8_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram12_run (by decide +kernel)

def box30493_8_gram10 : Tree 12 := .split 9 0x439275317120421098327032423140313120 3 5 (-120356826286407) box30493_8_gram11 box30493_8_gram12
private theorem box30493_8_gram10_checked : box30493_8_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram10_run box30493_8_gram10_left_eq box30493_8_gram10_right_eq box30493_8_gram11_checked box30493_8_gram12_checked

private def box30493_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram9_right.bind (run row30493Orientation.signs 32 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b075807387534392607275626152763254715061635175317431423140317421b5607650712031204210b0755493615321534392635260529532703250327531423140313120))).map Grid.toRows)
private def box30493_8_gram13_run0 : Option (Grid 12) := box30493_8_gram13_run0Rows.map Grid.ofRows
private theorem box30493_8_gram13_run0_eq : (box30493_8_gram9_right.bind (run row30493Orientation.signs 32 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b075807387534392607275626152763254715061635175317431423140317421b5607650712031204210b0755493615321534392635260529532703250327531423140313120)) = box30493_8_gram13_run0 := by decide +kernel

private def box30493_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram13_run0.bind (run row30493Orientation.signs 32 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b07580738753))).map Grid.toRows)
private def box30493_8_gram13_run32 : Option (Grid 12) := box30493_8_gram13_run32Rows.map Grid.ofRows
private theorem box30493_8_gram13_run32_eq : (box30493_8_gram13_run0.bind (run row30493Orientation.signs 32 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b07580738753)) = box30493_8_gram13_run32 := by decide +kernel

private def box30493_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram13_run32.bind (run row30493Orientation.signs 27 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184))).map Grid.toRows)
private def box30493_8_gram13_run64 : Option (Grid 12) := box30493_8_gram13_run64Rows.map Grid.ofRows
private theorem box30493_8_gram13_run64_eq : (box30493_8_gram13_run32.bind (run row30493Orientation.signs 27 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184)) = box30493_8_gram13_run64 := by decide +kernel

private theorem box30493_8_gram13_run : box30493_8_gram9_right.bind (run row30493Orientation.signs 91 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b075807387534392607275626152763254715061635175317431423140317421b5607650712031204210b0755493615321534392635260529532703250327531423140313120) = box30493_8_gram13_run64 :=
  run_from_eq row30493Orientation.signs 32 59 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b075807387534392607275626152763254715061635175317431423140317421b5607650712031204210b0755493615321534392635260529532703250327531423140313120 box30493_8_gram13_run0_eq (run_from_eq row30493Orientation.signs 32 27 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b07580738753 box30493_8_gram13_run32_eq (box30493_8_gram13_run64_eq))

def box30493_8_gram13 : Tree 12 := .close 91 0x81ba81a6a18681738732a6b086b0b8a0a680b860b160a0b8b0a882544253a041b8a05480b860421084bab0a843854085b475b075a184a0415480b860b560745084ba74b54085b475b075a1845480b8608650745084ba74b5b4755471506174314031b860b56081608650745074304310b075807387534392607275626152763254715061635175317431423140317421b5607650712031204210b0755493615321534392635260529532703250327531423140313120
private theorem box30493_8_gram13_checked : box30493_8_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram13_run (by decide +kernel)

def box30493_8_gram9 : Tree 12 := .split 0 0x0 2 3 (76350194462403) box30493_8_gram10 box30493_8_gram13
private theorem box30493_8_gram9_checked : box30493_8_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram9_run box30493_8_gram9_left_eq box30493_8_gram9_right_eq box30493_8_gram10_checked box30493_8_gram13_checked

def box30493_8_gram7 : Tree 12 := .split 8 0xb360872071204210b075703250324031 3 5 (-126041732223314) box30493_8_gram8 box30493_8_gram9
private theorem box30493_8_gram7_checked : box30493_8_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram7_run box30493_8_gram7_left_eq box30493_8_gram7_right_eq box30493_8_gram8_checked box30493_8_gram9_checked

private def box30493_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram6_right.bind (run row30493Orientation.signs 32 0x845084bab4a85497b475807384638753439275626352703254716351325197317631423140315321b860865084507450312064105497b0758073875374924392756263526152605276327132703232519731423140317421532150218750765071203120421032659165615321536352953270325032635140313120))).map Grid.toRows)
private def box30493_8_gram14_run0 : Option (Grid 12) := box30493_8_gram14_run0Rows.map Grid.ofRows
private theorem box30493_8_gram14_run0_eq : (box30493_8_gram6_right.bind (run row30493Orientation.signs 32 0x845084bab4a85497b475807384638753439275626352703254716351325197317631423140315321b860865084507450312064105497b0758073875374924392756263526152605276327132703232519731423140317421532150218750765071203120421032659165615321536352953270325032635140313120)) = box30493_8_gram14_run0 := by decide +kernel

private def box30493_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram14_run0.bind (run row30493Orientation.signs 30 0x845084bab4a85497b475807384638753439275626352703254716351325197317631423140315321b860865084507450312064105497b07580738753))).map Grid.toRows)
private def box30493_8_gram14_run32 : Option (Grid 12) := box30493_8_gram14_run32Rows.map Grid.ofRows
private theorem box30493_8_gram14_run32_eq : (box30493_8_gram14_run0.bind (run row30493Orientation.signs 30 0x845084bab4a85497b475807384638753439275626352703254716351325197317631423140315321b860865084507450312064105497b07580738753)) = box30493_8_gram14_run32 := by decide +kernel

private theorem box30493_8_gram14_run : box30493_8_gram6_right.bind (run row30493Orientation.signs 62 0x845084bab4a85497b475807384638753439275626352703254716351325197317631423140315321b860865084507450312064105497b0758073875374924392756263526152605276327132703232519731423140317421532150218750765071203120421032659165615321536352953270325032635140313120) = box30493_8_gram14_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0x845084bab4a85497b475807384638753439275626352703254716351325197317631423140315321b860865084507450312064105497b0758073875374924392756263526152605276327132703232519731423140317421532150218750765071203120421032659165615321536352953270325032635140313120 box30493_8_gram14_run0_eq (box30493_8_gram14_run32_eq)

def box30493_8_gram14 : Tree 12 := .close 62 0x845084bab4a85497b475807384638753439275626352703254716351325197317631423140315321b860865084507450312064105497b0758073875374924392756263526152605276327132703232519731423140317421532150218750765071203120421032659165615321536352953270325032635140313120
private theorem box30493_8_gram14_checked : box30493_8_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram14_run (by decide +kernel)

def box30493_8_gram6 : Tree 12 := .split 3 0x326563513120 2 3 (85155469106124) box30493_8_gram7 box30493_8_gram14
private theorem box30493_8_gram6_checked : box30493_8_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram6_run box30493_8_gram6_left_eq box30493_8_gram6_right_eq box30493_8_gram7_checked box30493_8_gram14_checked

def box30493_8_gram4 : Tree 12 := .split 3 0x506161522153 3 5 (-137411544097127) box30493_8_gram5 box30493_8_gram6
private theorem box30493_8_gram4_checked : box30493_8_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram4_run box30493_8_gram4_left_eq box30493_8_gram4_right_eq box30493_8_gram5_checked box30493_8_gram6_checked

def box30493_8_gram2 : Tree 12 := .split 1 0x7153 2 3 (67544919818682) box30493_8_gram3 box30493_8_gram4
theorem box30493_8_gram2_checked : box30493_8_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram2_run box30493_8_gram2_left_eq box30493_8_gram2_right_eq box30493_8_gram3_checked box30493_8_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
