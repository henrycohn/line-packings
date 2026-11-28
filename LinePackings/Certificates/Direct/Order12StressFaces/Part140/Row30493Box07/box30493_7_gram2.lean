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
private def box30493_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram1_left.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_7_gram2_run0 : Option (Grid 12) := box30493_7_gram2_run0Rows.map Grid.ofRows
private theorem box30493_7_gram2_run0_eq : (box30493_7_gram1_left.bind (run row30493Orientation.signs 1 0x7153)) = box30493_7_gram2_run0 := by decide +kernel

private theorem box30493_7_gram2_run : box30493_7_gram1_left.bind (run row30493Orientation.signs 1 0x7153) = box30493_7_gram2_run0 :=
  box30493_7_gram2_run0_eq

private def box30493_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram2_run0 0 0 2 3 (67545793703079) false).map Grid.toRows)
private def box30493_7_gram2_left : Option (Grid 12) := box30493_7_gram2_leftRows.map Grid.ofRows
private theorem box30493_7_gram2_left_eq : splitChild? row30493Orientation.signs box30493_7_gram2_run0 0 0 2 3 (67545793703079) false = box30493_7_gram2_left := by decide +kernel

private def box30493_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram2_run0 0 0 2 3 (67545793703079) true).map Grid.toRows)
private def box30493_7_gram2_right : Option (Grid 12) := box30493_7_gram2_rightRows.map Grid.ofRows
private theorem box30493_7_gram2_right_eq : splitChild? row30493Orientation.signs box30493_7_gram2_run0 0 0 2 3 (67545793703079) true = box30493_7_gram2_right := by decide +kernel

private def box30493_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram2_left.bind (run row30493Orientation.signs 32 0xb0758073756260528732763270325032506163513270b5607650615021503120b0757562605276327032503250613270765061502150703250323270b5606052703250323270b360b07570325032327070323270879298327032))).map Grid.toRows)
private def box30493_7_gram3_run0 : Option (Grid 12) := box30493_7_gram3_run0Rows.map Grid.ofRows
private theorem box30493_7_gram3_run0_eq : (box30493_7_gram2_left.bind (run row30493Orientation.signs 32 0xb0758073756260528732763270325032506163513270b5607650615021503120b0757562605276327032503250613270765061502150703250323270b5606052703250323270b360b07570325032327070323270879298327032)) = box30493_7_gram3_run0 := by decide +kernel

private def box30493_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram3_run0.bind (run row30493Orientation.signs 13 0xb0758073756260528732763270325032506163513270b5607650))).map Grid.toRows)
private def box30493_7_gram3_run32 : Option (Grid 12) := box30493_7_gram3_run32Rows.map Grid.ofRows
private theorem box30493_7_gram3_run32_eq : (box30493_7_gram3_run0.bind (run row30493Orientation.signs 13 0xb0758073756260528732763270325032506163513270b5607650)) = box30493_7_gram3_run32 := by decide +kernel

private theorem box30493_7_gram3_run : box30493_7_gram2_left.bind (run row30493Orientation.signs 45 0xb0758073756260528732763270325032506163513270b5607650615021503120b0757562605276327032503250613270765061502150703250323270b5606052703250323270b360b07570325032327070323270879298327032) = box30493_7_gram3_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xb0758073756260528732763270325032506163513270b5607650615021503120b0757562605276327032503250613270765061502150703250323270b5606052703250323270b360b07570325032327070323270879298327032 box30493_7_gram3_run0_eq (box30493_7_gram3_run32_eq)

private def box30493_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram3_run32 0 0 3 5 (-129109587756809) false).map Grid.toRows)
private def box30493_7_gram3_left : Option (Grid 12) := box30493_7_gram3_leftRows.map Grid.ofRows
private theorem box30493_7_gram3_left_eq : splitChild? row30493Orientation.signs box30493_7_gram3_run32 0 0 3 5 (-129109587756809) false = box30493_7_gram3_left := by decide +kernel

private def box30493_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram3_run32 0 0 3 5 (-129109587756809) true).map Grid.toRows)
private def box30493_7_gram3_right : Option (Grid 12) := box30493_7_gram3_rightRows.map Grid.ofRows
private theorem box30493_7_gram3_right_eq : splitChild? row30493Orientation.signs box30493_7_gram3_run32 0 0 3 5 (-129109587756809) true = box30493_7_gram3_right := by decide +kernel

private def box30493_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram3_left.bind (run row30493Orientation.signs 32 0x853181baa1b8b175a1b381738753315253718751b860b5608650712031207510a3b8b375b175b075817380738753715321533152605270325032537175313270b860b560865071203120))).map Grid.toRows)
private def box30493_7_gram4_run0 : Option (Grid 12) := box30493_7_gram4_run0Rows.map Grid.ofRows
private theorem box30493_7_gram4_run0_eq : (box30493_7_gram3_left.bind (run row30493Orientation.signs 32 0x853181baa1b8b175a1b381738753315253718751b860b5608650712031207510a3b8b375b175b075817380738753715321533152605270325032537175313270b860b560865071203120)) = box30493_7_gram4_run0 := by decide +kernel

private def box30493_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram4_run0.bind (run row30493Orientation.signs 5 0x853181baa1b8b175a1b3))).map Grid.toRows)
private def box30493_7_gram4_run32 : Option (Grid 12) := box30493_7_gram4_run32Rows.map Grid.ofRows
private theorem box30493_7_gram4_run32_eq : (box30493_7_gram4_run0.bind (run row30493Orientation.signs 5 0x853181baa1b8b175a1b3)) = box30493_7_gram4_run32 := by decide +kernel

private theorem box30493_7_gram4_run : box30493_7_gram3_left.bind (run row30493Orientation.signs 37 0x853181baa1b8b175a1b381738753315253718751b860b5608650712031207510a3b8b375b175b075817380738753715321533152605270325032537175313270b860b560865071203120) = box30493_7_gram4_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x853181baa1b8b175a1b381738753315253718751b860b5608650712031207510a3b8b375b175b075817380738753715321533152605270325032537175313270b860b560865071203120 box30493_7_gram4_run0_eq (box30493_7_gram4_run32_eq)

def box30493_7_gram4 : Tree 12 := .close 37 0x853181baa1b8b175a1b381738753315253718751b860b5608650712031207510a3b8b375b175b075817380738753715321533152605270325032537175313270b860b560865071203120
private theorem box30493_7_gram4_checked : box30493_7_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram4_run (by decide +kernel)

private def box30493_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram3_right.bind (run row30493Orientation.signs 32 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275b075a1b3825360527532703250323270b860b560b1608650765021503120a3b8b375b175b07580738753605287327532703250323270b860b560865021507120))).map Grid.toRows)
private def box30493_7_gram5_run0 : Option (Grid 12) := box30493_7_gram5_run0Rows.map Grid.ofRows
private theorem box30493_7_gram5_run0_eq : (box30493_7_gram3_right.bind (run row30493Orientation.signs 32 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275b075a1b3825360527532703250323270b860b560b1608650765021503120a3b8b375b175b07580738753605287327532703250323270b860b560865021507120)) = box30493_7_gram5_run0 := by decide +kernel

private def box30493_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram5_run0.bind (run row30493Orientation.signs 32 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275))).map Grid.toRows)
private def box30493_7_gram5_run32 : Option (Grid 12) := box30493_7_gram5_run32Rows.map Grid.ofRows
private theorem box30493_7_gram5_run32_eq : (box30493_7_gram5_run0.bind (run row30493Orientation.signs 32 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275)) = box30493_7_gram5_run32 := by decide +kernel

private def box30493_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram5_run32.bind (run row30493Orientation.signs 32 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061))).map Grid.toRows)
private def box30493_7_gram5_run64 : Option (Grid 12) := box30493_7_gram5_run64Rows.map Grid.ofRows
private theorem box30493_7_gram5_run64_eq : (box30493_7_gram5_run32.bind (run row30493Orientation.signs 32 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061)) = box30493_7_gram5_run64 := by decide +kernel

private def box30493_7_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram5_run64.bind (run row30493Orientation.signs 5 0x821081ba80bab075a1b3))).map Grid.toRows)
private def box30493_7_gram5_run96 : Option (Grid 12) := box30493_7_gram5_run96Rows.map Grid.ofRows
private theorem box30493_7_gram5_run96_eq : (box30493_7_gram5_run64.bind (run row30493Orientation.signs 5 0x821081ba80bab075a1b3)) = box30493_7_gram5_run96 := by decide +kernel

private theorem box30493_7_gram5_run : box30493_7_gram3_right.bind (run row30493Orientation.signs 101 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275b075a1b3825360527532703250323270b860b560b1608650765021503120a3b8b375b175b07580738753605287327532703250323270b860b560865021507120) = box30493_7_gram5_run96 :=
  run_from_eq row30493Orientation.signs 32 69 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275b075a1b3825360527532703250323270b860b560b1608650765021503120a3b8b375b175b07580738753605287327532703250323270b860b560865021507120 box30493_7_gram5_run0_eq (run_from_eq row30493Orientation.signs 32 37 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275 box30493_7_gram5_run32_eq (run_from_eq row30493Orientation.signs 32 5 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061 box30493_7_gram5_run64_eq (box30493_7_gram5_run96_eq)))

def box30493_7_gram5 : Tree 12 := .close 101 0x821081ba80bab075a1b3b1a38173a3825032a061a251a6b0a5b0b8a0a5803270b860b560b16086503120a0b8b375b075a2b3a1b3a0b3a08380738253a38260528732753270325032a061a6b03270b860b56086502150b230a6b5b3756175b075a5b3a2b3a283a0838073825360528732753270325032a04140313270b560b23071203120a3b8b375b275b075a1b3825360527532703250323270b860b560b1608650765021503120a3b8b375b175b07580738753605287327532703250323270b860b560865021507120
private theorem box30493_7_gram5_checked : box30493_7_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram5_run (by decide +kernel)

def box30493_7_gram3 : Tree 12 := .split 45 0xb0758073756260528732763270325032506163513270b5607650615021503120b0757562605276327032503250613270765061502150703250323270b5606052703250323270b360b07570325032327070323270879298327032 3 5 (-129109587756809) box30493_7_gram4 box30493_7_gram5
private theorem box30493_7_gram3_checked : box30493_7_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram3_run box30493_7_gram3_left_eq box30493_7_gram3_right_eq box30493_7_gram4_checked box30493_7_gram5_checked

private def box30493_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram2_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_7_gram6_run0 : Option (Grid 12) := box30493_7_gram6_run0Rows.map Grid.ofRows
private theorem box30493_7_gram6_run0_eq : (box30493_7_gram2_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_7_gram6_run0 := by decide +kernel

private theorem box30493_7_gram6_run : box30493_7_gram2_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_7_gram6_run0 :=
  box30493_7_gram6_run0_eq

private def box30493_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram6_run0 0 0 3 5 (-139010193325546) false).map Grid.toRows)
private def box30493_7_gram6_left : Option (Grid 12) := box30493_7_gram6_leftRows.map Grid.ofRows
private theorem box30493_7_gram6_left_eq : splitChild? row30493Orientation.signs box30493_7_gram6_run0 0 0 3 5 (-139010193325546) false = box30493_7_gram6_left := by decide +kernel

private def box30493_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram6_run0 0 0 3 5 (-139010193325546) true).map Grid.toRows)
private def box30493_7_gram6_right : Option (Grid 12) := box30493_7_gram6_rightRows.map Grid.ofRows
private theorem box30493_7_gram6_right_eq : splitChild? row30493Orientation.signs box30493_7_gram6_run0 0 0 3 5 (-139010193325546) true = box30493_7_gram6_right := by decide +kernel

private def box30493_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram6_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_7_gram7_run0 : Option (Grid 12) := box30493_7_gram7_run0Rows.map Grid.ofRows
private theorem box30493_7_gram7_run0_eq : (box30493_7_gram6_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_7_gram7_run0 := by decide +kernel

private theorem box30493_7_gram7_run : box30493_7_gram6_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_7_gram7_run0 :=
  box30493_7_gram7_run0_eq

def box30493_7_gram7 : Tree 12 := .close 1 0x5032
private theorem box30493_7_gram7_checked : box30493_7_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram7_run (by decide +kernel)

private theorem box30493_7_gram8_run : box30493_7_gram6_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram6_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram6_right

private def box30493_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram6_right 0 0 2 3 (86705768204539) false).map Grid.toRows)
private def box30493_7_gram8_left : Option (Grid 12) := box30493_7_gram8_leftRows.map Grid.ofRows
private theorem box30493_7_gram8_left_eq : splitChild? row30493Orientation.signs box30493_7_gram6_right 0 0 2 3 (86705768204539) false = box30493_7_gram8_left := by decide +kernel

private def box30493_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram6_right 0 0 2 3 (86705768204539) true).map Grid.toRows)
private def box30493_7_gram8_right : Option (Grid 12) := box30493_7_gram8_rightRows.map Grid.ofRows
private theorem box30493_7_gram8_right_eq : splitChild? row30493Orientation.signs box30493_7_gram6_right 0 0 2 3 (86705768204539) true = box30493_7_gram8_right := by decide +kernel

private def box30493_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram8_left.bind (run row30493Orientation.signs 9 0xb360b0757650712042107032503240313120))).map Grid.toRows)
private def box30493_7_gram9_run0 : Option (Grid 12) := box30493_7_gram9_run0Rows.map Grid.ofRows
private theorem box30493_7_gram9_run0_eq : (box30493_7_gram8_left.bind (run row30493Orientation.signs 9 0xb360b0757650712042107032503240313120)) = box30493_7_gram9_run0 := by decide +kernel

private theorem box30493_7_gram9_run : box30493_7_gram8_left.bind (run row30493Orientation.signs 9 0xb360b0757650712042107032503240313120) = box30493_7_gram9_run0 :=
  box30493_7_gram9_run0_eq

private def box30493_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram9_run0 0 0 3 5 (-126477589629462) false).map Grid.toRows)
private def box30493_7_gram9_left : Option (Grid 12) := box30493_7_gram9_leftRows.map Grid.ofRows
private theorem box30493_7_gram9_left_eq : splitChild? row30493Orientation.signs box30493_7_gram9_run0 0 0 3 5 (-126477589629462) false = box30493_7_gram9_left := by decide +kernel

private def box30493_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram9_run0 0 0 3 5 (-126477589629462) true).map Grid.toRows)
private def box30493_7_gram9_right : Option (Grid 12) := box30493_7_gram9_rightRows.map Grid.ofRows
private theorem box30493_7_gram9_right_eq : splitChild? row30493Orientation.signs box30493_7_gram9_run0 0 0 3 5 (-126477589629462) true = box30493_7_gram9_right := by decide +kernel

private def box30493_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram9_left.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b560765074507430712031204310b07532657683807387538653439263526152605270325032547187516351753174314231403174215021816031203265865371532153635254326351))).map Grid.toRows)
private def box30493_7_gram10_run0 : Option (Grid 12) := box30493_7_gram10_run0Rows.map Grid.ofRows
private theorem box30493_7_gram10_run0_eq : (box30493_7_gram9_left.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b560765074507430712031204310b07532657683807387538653439263526152605270325032547187516351753174314231403174215021816031203265865371532153635254326351)) = box30493_7_gram10_run0 := by decide +kernel

private def box30493_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram10_run0.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b5607650745074307120))).map Grid.toRows)
private def box30493_7_gram10_run32 : Option (Grid 12) := box30493_7_gram10_run32Rows.map Grid.ofRows
private theorem box30493_7_gram10_run32_eq : (box30493_7_gram10_run0.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b5607650745074307120)) = box30493_7_gram10_run32 := by decide +kernel

private def box30493_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram10_run32.bind (run row30493Orientation.signs 5 0x864084bab4a864988496))).map Grid.toRows)
private def box30493_7_gram10_run64 : Option (Grid 12) := box30493_7_gram10_run64Rows.map Grid.ofRows
private theorem box30493_7_gram10_run64_eq : (box30493_7_gram10_run32.bind (run row30493Orientation.signs 5 0x864084bab4a864988496)) = box30493_7_gram10_run64 := by decide +kernel

private theorem box30493_7_gram10_run : box30493_7_gram9_left.bind (run row30493Orientation.signs 69 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b560765074507430712031204310b07532657683807387538653439263526152605270325032547187516351753174314231403174215021816031203265865371532153635254326351) = box30493_7_gram10_run64 :=
  run_from_eq row30493Orientation.signs 32 37 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b560765074507430712031204310b07532657683807387538653439263526152605270325032547187516351753174314231403174215021816031203265865371532153635254326351 box30493_7_gram10_run0_eq (run_from_eq row30493Orientation.signs 32 5 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b5607650745074307120 box30493_7_gram10_run32_eq (box30493_7_gram10_run64_eq))

def box30493_7_gram10 : Tree 12 := .close 69 0x864084bab4a86498849664854085b4758694985364805480b860b560865084ba74b5b475b075807395638753756263526052703250325471506163517431b860b560765074507430712031204310b07532657683807387538653439263526152605270325032547187516351753174314231403174215021816031203265865371532153635254326351
private theorem box30493_7_gram10_checked : box30493_7_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram10_run (by decide +kernel)

private def box30493_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram9_right.bind (run row30493Orientation.signs 2 0x86536352))).map Grid.toRows)
private def box30493_7_gram11_run0 : Option (Grid 12) := box30493_7_gram11_run0Rows.map Grid.ofRows
private theorem box30493_7_gram11_run0_eq : (box30493_7_gram9_right.bind (run row30493Orientation.signs 2 0x86536352)) = box30493_7_gram11_run0 := by decide +kernel

private theorem box30493_7_gram11_run : box30493_7_gram9_right.bind (run row30493Orientation.signs 2 0x86536352) = box30493_7_gram11_run0 :=
  box30493_7_gram11_run0_eq

private def box30493_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram11_run0 0 0 2 3 (77125780953809) false).map Grid.toRows)
private def box30493_7_gram11_left : Option (Grid 12) := box30493_7_gram11_leftRows.map Grid.ofRows
private theorem box30493_7_gram11_left_eq : splitChild? row30493Orientation.signs box30493_7_gram11_run0 0 0 2 3 (77125780953809) false = box30493_7_gram11_left := by decide +kernel

private def box30493_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram11_run0 0 0 2 3 (77125780953809) true).map Grid.toRows)
private def box30493_7_gram11_right : Option (Grid 12) := box30493_7_gram11_rightRows.map Grid.ofRows
private theorem box30493_7_gram11_right_eq : splitChild? row30493Orientation.signs box30493_7_gram11_run0 0 0 2 3 (77125780953809) true = box30493_7_gram11_right := by decide +kernel

private def box30493_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram11_left.bind (run row30493Orientation.signs 5 0x75318720712070323120))).map Grid.toRows)
private def box30493_7_gram12_run0 : Option (Grid 12) := box30493_7_gram12_run0Rows.map Grid.ofRows
private theorem box30493_7_gram12_run0_eq : (box30493_7_gram11_left.bind (run row30493Orientation.signs 5 0x75318720712070323120)) = box30493_7_gram12_run0 := by decide +kernel

private theorem box30493_7_gram12_run : box30493_7_gram11_left.bind (run row30493Orientation.signs 5 0x75318720712070323120) = box30493_7_gram12_run0 :=
  box30493_7_gram12_run0_eq

private def box30493_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram12_run0 0 0 3 5 (-120211287781420) false).map Grid.toRows)
private def box30493_7_gram12_left : Option (Grid 12) := box30493_7_gram12_leftRows.map Grid.ofRows
private theorem box30493_7_gram12_left_eq : splitChild? row30493Orientation.signs box30493_7_gram12_run0 0 0 3 5 (-120211287781420) false = box30493_7_gram12_left := by decide +kernel

private def box30493_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram12_run0 0 0 3 5 (-120211287781420) true).map Grid.toRows)
private def box30493_7_gram12_right : Option (Grid 12) := box30493_7_gram12_rightRows.map Grid.ofRows
private theorem box30493_7_gram12_right_eq : splitChild? row30493Orientation.signs box30493_7_gram12_run0 0 0 3 5 (-120211287781420) true = box30493_7_gram12_right := by decide +kernel

private def box30493_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram12_left.bind (run row30493Orientation.signs 32 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650b45074304310b075807387538153439275626152605276325471506163517431423140317421b56076503120b075549371536153215363526052953250327531))).map Grid.toRows)
private def box30493_7_gram13_run0 : Option (Grid 12) := box30493_7_gram13_run0Rows.map Grid.ofRows
private theorem box30493_7_gram13_run0_eq : (box30493_7_gram12_left.bind (run row30493Orientation.signs 32 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650b45074304310b075807387538153439275626152605276325471506163517431423140317421b56076503120b075549371536153215363526052953250327531)) = box30493_7_gram13_run0 := by decide +kernel

private def box30493_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram13_run0.bind (run row30493Orientation.signs 32 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650))).map Grid.toRows)
private def box30493_7_gram13_run32 : Option (Grid 12) := box30493_7_gram13_run32Rows.map Grid.ofRows
private theorem box30493_7_gram13_run32_eq : (box30493_7_gram13_run0.bind (run row30493Orientation.signs 32 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650)) = box30493_7_gram13_run32 := by decide +kernel

private def box30493_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram13_run32.bind (run row30493Orientation.signs 24 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560))).map Grid.toRows)
private def box30493_7_gram13_run64 : Option (Grid 12) := box30493_7_gram13_run64Rows.map Grid.ofRows
private theorem box30493_7_gram13_run64_eq : (box30493_7_gram13_run32.bind (run row30493Orientation.signs 24 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560)) = box30493_7_gram13_run64 := by decide +kernel

private theorem box30493_7_gram13_run : box30493_7_gram12_left.bind (run row30493Orientation.signs 88 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650b45074304310b075807387538153439275626152605276325471506163517431423140317421b56076503120b075549371536153215363526052953250327531) = box30493_7_gram13_run64 :=
  run_from_eq row30493Orientation.signs 32 56 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650b45074304310b075807387538153439275626152605276325471506163517431423140317421b56076503120b075549371536153215363526052953250327531 box30493_7_gram13_run0_eq (run_from_eq row30493Orientation.signs 32 24 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650 box30493_7_gram13_run32_eq (box30493_7_gram13_run64_eq))

def box30493_7_gram13 : Tree 12 := .close 88 0x821081ba80baa186b075b1a4a061a6b086b0b8a0a680b860b560b160a0b8b0a8a085b475b075a584a0415480b860b560745084ba74b54085b475b075a1845480b56081608650745084ba74b54085b07580738753b8608650b45084ba756260525471506174314031b860b56086507650b45074304310b075807387538153439275626152605276325471506163517431423140317421b56076503120b075549371536153215363526052953250327531
private theorem box30493_7_gram13_checked : box30493_7_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram13_run (by decide +kernel)

private def box30493_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram12_right.bind (run row30493Orientation.signs 25 0xb560b075a5b3a1b3b560b160a3b8b375b075b860b560b075b560b075b5608650b175b0758073875386536352605275325032))).map Grid.toRows)
private def box30493_7_gram14_run0 : Option (Grid 12) := box30493_7_gram14_run0Rows.map Grid.ofRows
private theorem box30493_7_gram14_run0_eq : (box30493_7_gram12_right.bind (run row30493Orientation.signs 25 0xb560b075a5b3a1b3b560b160a3b8b375b075b860b560b075b560b075b5608650b175b0758073875386536352605275325032)) = box30493_7_gram14_run0 := by decide +kernel

private theorem box30493_7_gram14_run : box30493_7_gram12_right.bind (run row30493Orientation.signs 25 0xb560b075a5b3a1b3b560b160a3b8b375b075b860b560b075b560b075b5608650b175b0758073875386536352605275325032) = box30493_7_gram14_run0 :=
  box30493_7_gram14_run0_eq

private def box30493_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram14_run0 0 0 2 3 (72335787328444) false).map Grid.toRows)
private def box30493_7_gram14_left : Option (Grid 12) := box30493_7_gram14_leftRows.map Grid.ofRows
private theorem box30493_7_gram14_left_eq : splitChild? row30493Orientation.signs box30493_7_gram14_run0 0 0 2 3 (72335787328444) false = box30493_7_gram14_left := by decide +kernel

private def box30493_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram14_run0 0 0 2 3 (72335787328444) true).map Grid.toRows)
private def box30493_7_gram14_right : Option (Grid 12) := box30493_7_gram14_rightRows.map Grid.ofRows
private theorem box30493_7_gram14_right_eq : splitChild? row30493Orientation.signs box30493_7_gram14_run0 0 0 2 3 (72335787328444) true = box30493_7_gram14_right := by decide +kernel

private def box30493_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram14_left.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a3829132a23181baa3b89286a185b375a5b3a2b381739853b253a382b860b560b1608160865061502150b230b375b075a2b3807395638653b253a253825363526052753270325032b230))).map Grid.toRows)
private def box30493_7_gram15_run0 : Option (Grid 12) := box30493_7_gram15_run0Rows.map Grid.ofRows
private theorem box30493_7_gram15_run0_eq : (box30493_7_gram14_left.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a3829132a23181baa3b89286a185b375a5b3a2b381739853b253a382b860b560b1608160865061502150b230b375b075a2b3807395638653b253a253825363526052753270325032b230)) = box30493_7_gram15_run0 := by decide +kernel

private def box30493_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram15_run0.bind (run row30493Orientation.signs 9 0xa185a194a5b3a982a3829132a23181baa3b8))).map Grid.toRows)
private def box30493_7_gram15_run32 : Option (Grid 12) := box30493_7_gram15_run32Rows.map Grid.ofRows
private theorem box30493_7_gram15_run32_eq : (box30493_7_gram15_run0.bind (run row30493Orientation.signs 9 0xa185a194a5b3a982a3829132a23181baa3b8)) = box30493_7_gram15_run32 := by decide +kernel

private theorem box30493_7_gram15_run : box30493_7_gram14_left.bind (run row30493Orientation.signs 41 0xa185a194a5b3a982a3829132a23181baa3b89286a185b375a5b3a2b381739853b253a382b860b560b1608160865061502150b230b375b075a2b3807395638653b253a253825363526052753270325032b230) = box30493_7_gram15_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0xa185a194a5b3a982a3829132a23181baa3b89286a185b375a5b3a2b381739853b253a382b860b560b1608160865061502150b230b375b075a2b3807395638653b253a253825363526052753270325032b230 box30493_7_gram15_run0_eq (box30493_7_gram15_run32_eq)

def box30493_7_gram15 : Tree 12 := .close 41 0xa185a194a5b3a982a3829132a23181baa3b89286a185b375a5b3a2b381739853b253a382b860b560b1608160865061502150b230b375b075a2b3807395638653b253a253825363526052753270325032b230
private theorem box30493_7_gram15_checked : box30493_7_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram15_run (by decide +kernel)

private def box30493_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram14_right.bind (run row30493Orientation.signs 32 0xa385a365a581a361a6b0a5b0a16081baa1b8a0b8b1a8b0a8b0758173a061a6b0b8a0a680b860b560b16081608650615071203120b075a08380738753215363526052753270325032a04140313120))).map Grid.toRows)
private def box30493_7_gram16_run0 : Option (Grid 12) := box30493_7_gram16_run0Rows.map Grid.ofRows
private theorem box30493_7_gram16_run0_eq : (box30493_7_gram14_right.bind (run row30493Orientation.signs 32 0xa385a365a581a361a6b0a5b0a16081baa1b8a0b8b1a8b0a8b0758173a061a6b0b8a0a680b860b560b16081608650615071203120b075a08380738753215363526052753270325032a04140313120)) = box30493_7_gram16_run0 := by decide +kernel

private def box30493_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram16_run0.bind (run row30493Orientation.signs 7 0xa385a365a581a361a6b0a5b0a160))).map Grid.toRows)
private def box30493_7_gram16_run32 : Option (Grid 12) := box30493_7_gram16_run32Rows.map Grid.ofRows
private theorem box30493_7_gram16_run32_eq : (box30493_7_gram16_run0.bind (run row30493Orientation.signs 7 0xa385a365a581a361a6b0a5b0a160)) = box30493_7_gram16_run32 := by decide +kernel

private theorem box30493_7_gram16_run : box30493_7_gram14_right.bind (run row30493Orientation.signs 39 0xa385a365a581a361a6b0a5b0a16081baa1b8a0b8b1a8b0a8b0758173a061a6b0b8a0a680b860b560b16081608650615071203120b075a08380738753215363526052753270325032a04140313120) = box30493_7_gram16_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0xa385a365a581a361a6b0a5b0a16081baa1b8a0b8b1a8b0a8b0758173a061a6b0b8a0a680b860b560b16081608650615071203120b075a08380738753215363526052753270325032a04140313120 box30493_7_gram16_run0_eq (box30493_7_gram16_run32_eq)

def box30493_7_gram16 : Tree 12 := .close 39 0xa385a365a581a361a6b0a5b0a16081baa1b8a0b8b1a8b0a8b0758173a061a6b0b8a0a680b860b560b16081608650615071203120b075a08380738753215363526052753270325032a04140313120
private theorem box30493_7_gram16_checked : box30493_7_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram16_run (by decide +kernel)

def box30493_7_gram14 : Tree 12 := .split 25 0xb560b075a5b3a1b3b560b160a3b8b375b075b860b560b075b560b075b5608650b175b0758073875386536352605275325032 2 3 (72335787328444) box30493_7_gram15 box30493_7_gram16
private theorem box30493_7_gram14_checked : box30493_7_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram14_run box30493_7_gram14_left_eq box30493_7_gram14_right_eq box30493_7_gram15_checked box30493_7_gram16_checked

def box30493_7_gram12 : Tree 12 := .split 5 0x75318720712070323120 3 5 (-120211287781420) box30493_7_gram13 box30493_7_gram14
private theorem box30493_7_gram12_checked : box30493_7_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram12_run box30493_7_gram12_left_eq box30493_7_gram12_right_eq box30493_7_gram13_checked box30493_7_gram14_checked

private def box30493_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram11_right.bind (run row30493Orientation.signs 32 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061743142314031b56074304310b0758073875343926072756261527632506163514231712031205493615321534392876263527632953270325032423140313120))).map Grid.toRows)
private def box30493_7_gram17_run0 : Option (Grid 12) := box30493_7_gram17_run0Rows.map Grid.ofRows
private theorem box30493_7_gram17_run0_eq : (box30493_7_gram11_right.bind (run row30493Orientation.signs 32 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061743142314031b56074304310b0758073875343926072756261527632506163514231712031205493615321534392876263527632953270325032423140313120)) = box30493_7_gram17_run0 := by decide +kernel

private def box30493_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram17_run0.bind (run row30493Orientation.signs 32 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061))).map Grid.toRows)
private def box30493_7_gram17_run32 : Option (Grid 12) := box30493_7_gram17_run32Rows.map Grid.ofRows
private theorem box30493_7_gram17_run32_eq : (box30493_7_gram17_run0.bind (run row30493Orientation.signs 32 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061)) = box30493_7_gram17_run32 := by decide +kernel

private def box30493_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram17_run32.bind (run row30493Orientation.signs 6 0x821081ba80bab1a4a061a6b0))).map Grid.toRows)
private def box30493_7_gram17_run64 : Option (Grid 12) := box30493_7_gram17_run64Rows.map Grid.ofRows
private theorem box30493_7_gram17_run64_eq : (box30493_7_gram17_run32.bind (run row30493Orientation.signs 6 0x821081ba80bab1a4a061a6b0)) = box30493_7_gram17_run64 := by decide +kernel

private theorem box30493_7_gram17_run : box30493_7_gram11_right.bind (run row30493Orientation.signs 70 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061743142314031b56074304310b0758073875343926072756261527632506163514231712031205493615321534392876263527632953270325032423140313120) = box30493_7_gram17_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061743142314031b56074304310b0758073875343926072756261527632506163514231712031205493615321534392876263527632953270325032423140313120 box30493_7_gram17_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061 box30493_7_gram17_run32_eq (box30493_7_gram17_run64_eq))

def box30493_7_gram17 : Tree 12 := .close 70 0x821081ba80bab1a4a061a6b0b860b160a160a0b8b0a8a041a6b0b8a0a680a184a041b86084ba4085b475b075a1845480745084ba4031b860b56081608650b4507430b0754392605254715061743142314031b56074304310b0758073875343926072756261527632506163514231712031205493615321534392876263527632953270325032423140313120
private theorem box30493_7_gram17_checked : box30493_7_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram17_run (by decide +kernel)

def box30493_7_gram11 : Tree 12 := .split 2 0x86536352 2 3 (77125780953809) box30493_7_gram12 box30493_7_gram17
private theorem box30493_7_gram11_checked : box30493_7_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram11_run box30493_7_gram11_left_eq box30493_7_gram11_right_eq box30493_7_gram12_checked box30493_7_gram17_checked

def box30493_7_gram9 : Tree 12 := .split 9 0xb360b0757650712042107032503240313120 3 5 (-126477589629462) box30493_7_gram10 box30493_7_gram11
private theorem box30493_7_gram9_checked : box30493_7_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram9_run box30493_7_gram9_left_eq box30493_7_gram9_right_eq box30493_7_gram10_checked box30493_7_gram11_checked

private def box30493_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram8_right.bind (run row30493Orientation.signs 32 0xb5a4a5845480b450845084ba5497b475b860b560865074505497b07580738753756260527632703263513251743140317421532150218750765071203120421032652153439263529532703250326351423140313120))).map Grid.toRows)
private def box30493_7_gram18_run0 : Option (Grid 12) := box30493_7_gram18_run0Rows.map Grid.ofRows
private theorem box30493_7_gram18_run0_eq : (box30493_7_gram8_right.bind (run row30493Orientation.signs 32 0xb5a4a5845480b450845084ba5497b475b860b560865074505497b07580738753756260527632703263513251743140317421532150218750765071203120421032652153439263529532703250326351423140313120)) = box30493_7_gram18_run0 := by decide +kernel

private def box30493_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram18_run0.bind (run row30493Orientation.signs 11 0xb5a4a5845480b450845084ba5497b475b860b5608650))).map Grid.toRows)
private def box30493_7_gram18_run32 : Option (Grid 12) := box30493_7_gram18_run32Rows.map Grid.ofRows
private theorem box30493_7_gram18_run32_eq : (box30493_7_gram18_run0.bind (run row30493Orientation.signs 11 0xb5a4a5845480b450845084ba5497b475b860b5608650)) = box30493_7_gram18_run32 := by decide +kernel

private theorem box30493_7_gram18_run : box30493_7_gram8_right.bind (run row30493Orientation.signs 43 0xb5a4a5845480b450845084ba5497b475b860b560865074505497b07580738753756260527632703263513251743140317421532150218750765071203120421032652153439263529532703250326351423140313120) = box30493_7_gram18_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xb5a4a5845480b450845084ba5497b475b860b560865074505497b07580738753756260527632703263513251743140317421532150218750765071203120421032652153439263529532703250326351423140313120 box30493_7_gram18_run0_eq (box30493_7_gram18_run32_eq)

def box30493_7_gram18 : Tree 12 := .close 43 0xb5a4a5845480b450845084ba5497b475b860b560865074505497b07580738753756260527632703263513251743140317421532150218750765071203120421032652153439263529532703250326351423140313120
private theorem box30493_7_gram18_checked : box30493_7_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram18_run (by decide +kernel)

def box30493_7_gram8 : Tree 12 := .split 0 0x0 2 3 (86705768204539) box30493_7_gram9 box30493_7_gram18
private theorem box30493_7_gram8_checked : box30493_7_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram8_run box30493_7_gram8_left_eq box30493_7_gram8_right_eq box30493_7_gram9_checked box30493_7_gram18_checked

def box30493_7_gram6 : Tree 12 := .split 1 0x2153 3 5 (-139010193325546) box30493_7_gram7 box30493_7_gram8
private theorem box30493_7_gram6_checked : box30493_7_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram6_run box30493_7_gram6_left_eq box30493_7_gram6_right_eq box30493_7_gram7_checked box30493_7_gram8_checked

def box30493_7_gram2 : Tree 12 := .split 1 0x7153 2 3 (67545793703079) box30493_7_gram3 box30493_7_gram6
theorem box30493_7_gram2_checked : box30493_7_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram2_run box30493_7_gram2_left_eq box30493_7_gram2_right_eq box30493_7_gram3_checked box30493_7_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
