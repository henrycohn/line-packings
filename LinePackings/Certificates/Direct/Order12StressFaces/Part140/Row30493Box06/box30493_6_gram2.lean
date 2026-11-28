module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram1_left.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_6_gram2_run0 : Option (Grid 12) := box30493_6_gram2_run0Rows.map Grid.ofRows
private theorem box30493_6_gram2_run0_eq : (box30493_6_gram1_left.bind (run row30493Orientation.signs 1 0x7153)) = box30493_6_gram2_run0 := by decide +kernel

private theorem box30493_6_gram2_run : box30493_6_gram1_left.bind (run row30493Orientation.signs 1 0x7153) = box30493_6_gram2_run0 :=
  box30493_6_gram2_run0_eq

private def box30493_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram2_run0 0 0 2 3 (66641564686244) false).map Grid.toRows)
private def box30493_6_gram2_left : Option (Grid 12) := box30493_6_gram2_leftRows.map Grid.ofRows
private theorem box30493_6_gram2_left_eq : splitChild? row30493Orientation.signs box30493_6_gram2_run0 0 0 2 3 (66641564686244) false = box30493_6_gram2_left := by decide +kernel

private def box30493_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram2_run0 0 0 2 3 (66641564686244) true).map Grid.toRows)
private def box30493_6_gram2_right : Option (Grid 12) := box30493_6_gram2_rightRows.map Grid.ofRows
private theorem box30493_6_gram2_right_eq : splitChild? row30493Orientation.signs box30493_6_gram2_run0 0 0 2 3 (66641564686244) true = box30493_6_gram2_right := by decide +kernel

private def box30493_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram2_left.bind (run row30493Orientation.signs 32 0xb0757562605276327032503263513270b560703250323270765021503120b07575626052703250323270b5607650b0757562605276327032503263513270703232707650215031207032503232707032327021537032327087207032))).map Grid.toRows)
private def box30493_6_gram3_run0 : Option (Grid 12) := box30493_6_gram3_run0Rows.map Grid.ofRows
private theorem box30493_6_gram3_run0_eq : (box30493_6_gram2_left.bind (run row30493Orientation.signs 32 0xb0757562605276327032503263513270b560703250323270765021503120b07575626052703250323270b5607650b0757562605276327032503263513270703232707650215031207032503232707032327021537032327087207032)) = box30493_6_gram3_run0 := by decide +kernel

private def box30493_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram3_run0.bind (run row30493Orientation.signs 14 0xb0757562605276327032503263513270b56070325032327076502150))).map Grid.toRows)
private def box30493_6_gram3_run32 : Option (Grid 12) := box30493_6_gram3_run32Rows.map Grid.ofRows
private theorem box30493_6_gram3_run32_eq : (box30493_6_gram3_run0.bind (run row30493Orientation.signs 14 0xb0757562605276327032503263513270b56070325032327076502150)) = box30493_6_gram3_run32 := by decide +kernel

private theorem box30493_6_gram3_run : box30493_6_gram2_left.bind (run row30493Orientation.signs 46 0xb0757562605276327032503263513270b560703250323270765021503120b07575626052703250323270b5607650b0757562605276327032503263513270703232707650215031207032503232707032327021537032327087207032) = box30493_6_gram3_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xb0757562605276327032503263513270b560703250323270765021503120b07575626052703250323270b5607650b0757562605276327032503263513270703232707650215031207032503232707032327021537032327087207032 box30493_6_gram3_run0_eq (box30493_6_gram3_run32_eq)

private def box30493_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram3_run32 0 0 3 5 (-129655437870825) false).map Grid.toRows)
private def box30493_6_gram3_left : Option (Grid 12) := box30493_6_gram3_leftRows.map Grid.ofRows
private theorem box30493_6_gram3_left_eq : splitChild? row30493Orientation.signs box30493_6_gram3_run32 0 0 3 5 (-129655437870825) false = box30493_6_gram3_left := by decide +kernel

private def box30493_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram3_run32 0 0 3 5 (-129655437870825) true).map Grid.toRows)
private def box30493_6_gram3_right : Option (Grid 12) := box30493_6_gram3_rightRows.map Grid.ofRows
private theorem box30493_6_gram3_right_eq : splitChild? row30493Orientation.signs box30493_6_gram3_run32 0 0 3 5 (-129655437870825) true = box30493_6_gram3_right := by decide +kernel

private def box30493_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram3_left.bind (run row30493Orientation.signs 32 0x8543849243924382825142514231548084ba8173807398639263875343926352315254715371875163517531b43174314231b860b360b1608650712031204310b175b07531655493817380739563926387537153215363526052873250325371635175313270b56071203120))).map Grid.toRows)
private def box30493_6_gram4_run0 : Option (Grid 12) := box30493_6_gram4_run0Rows.map Grid.ofRows
private theorem box30493_6_gram4_run0_eq : (box30493_6_gram3_left.bind (run row30493Orientation.signs 32 0x8543849243924382825142514231548084ba8173807398639263875343926352315254715371875163517531b43174314231b860b360b1608650712031204310b175b07531655493817380739563926387537153215363526052873250325371635175313270b56071203120)) = box30493_6_gram4_run0 := by decide +kernel

private def box30493_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram4_run0.bind (run row30493Orientation.signs 22 0x8543849243924382825142514231548084ba8173807398639263875343926352315254715371875163517531))).map Grid.toRows)
private def box30493_6_gram4_run32 : Option (Grid 12) := box30493_6_gram4_run32Rows.map Grid.ofRows
private theorem box30493_6_gram4_run32_eq : (box30493_6_gram4_run0.bind (run row30493Orientation.signs 22 0x8543849243924382825142514231548084ba8173807398639263875343926352315254715371875163517531)) = box30493_6_gram4_run32 := by decide +kernel

private theorem box30493_6_gram4_run : box30493_6_gram3_left.bind (run row30493Orientation.signs 54 0x8543849243924382825142514231548084ba8173807398639263875343926352315254715371875163517531b43174314231b860b360b1608650712031204310b175b07531655493817380739563926387537153215363526052873250325371635175313270b56071203120) = box30493_6_gram4_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0x8543849243924382825142514231548084ba8173807398639263875343926352315254715371875163517531b43174314231b860b360b1608650712031204310b175b07531655493817380739563926387537153215363526052873250325371635175313270b56071203120 box30493_6_gram4_run0_eq (box30493_6_gram4_run32_eq)

def box30493_6_gram4 : Tree 12 := .close 54 0x8543849243924382825142514231548084ba8173807398639263875343926352315254715371875163517531b43174314231b860b360b1608650712031204310b175b07531655493817380739563926387537153215363526052873250325371635175313270b56071203120
private theorem box30493_6_gram4_checked : box30493_6_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram4_run (by decide +kernel)

private def box30493_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram3_right.bind (run row30493Orientation.signs 32 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b1608650765021503120a3b8b375b175b07580736352605287327532703250323270b860b560865021507120b075807387538253605287327532703250323270b560b3602150))).map Grid.toRows)
private def box30493_6_gram5_run0 : Option (Grid 12) := box30493_6_gram5_run0Rows.map Grid.ofRows
private theorem box30493_6_gram5_run0_eq : (box30493_6_gram3_right.bind (run row30493Orientation.signs 32 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b1608650765021503120a3b8b375b175b07580736352605287327532703250323270b860b560865021507120b075807387538253605287327532703250323270b560b3602150)) = box30493_6_gram5_run0 := by decide +kernel

private def box30493_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram5_run0.bind (run row30493Orientation.signs 32 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b16086507650))).map Grid.toRows)
private def box30493_6_gram5_run32 : Option (Grid 12) := box30493_6_gram5_run32Rows.map Grid.ofRows
private theorem box30493_6_gram5_run32_eq : (box30493_6_gram5_run0.bind (run row30493Orientation.signs 32 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b16086507650)) = box30493_6_gram5_run32 := by decide +kernel

private def box30493_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram5_run32.bind (run row30493Orientation.signs 27 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3))).map Grid.toRows)
private def box30493_6_gram5_run64 : Option (Grid 12) := box30493_6_gram5_run64Rows.map Grid.ofRows
private theorem box30493_6_gram5_run64_eq : (box30493_6_gram5_run32.bind (run row30493Orientation.signs 27 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3)) = box30493_6_gram5_run64 := by decide +kernel

private theorem box30493_6_gram5_run : box30493_6_gram3_right.bind (run row30493Orientation.signs 91 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b1608650765021503120a3b8b375b175b07580736352605287327532703250323270b860b560865021507120b075807387538253605287327532703250323270b560b3602150) = box30493_6_gram5_run64 :=
  run_from_eq row30493Orientation.signs 32 59 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b1608650765021503120a3b8b375b175b07580736352605287327532703250323270b860b560865021507120b075807387538253605287327532703250323270b560b3602150 box30493_6_gram5_run0_eq (run_from_eq row30493Orientation.signs 32 27 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b16086507650 box30493_6_gram5_run32_eq (box30493_6_gram5_run64_eq))

def box30493_6_gram5 : Tree 12 := .close 91 0x821081ba80baa1b3a382a061a251a6b0b8a0a580a0b8a086a08381738073a3828732a061a6b03270b1608650a6b56175b075a5b3a2b3a0838073a253825360528732753270325032a04140313270b560b2303120a3b8b276b375b075a5b3a1b3825376327532703250323270b860b560b1608650765021503120a3b8b375b175b07580736352605287327532703250323270b860b560865021507120b075807387538253605287327532703250323270b560b3602150
private theorem box30493_6_gram5_checked : box30493_6_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram5_run (by decide +kernel)

def box30493_6_gram3 : Tree 12 := .split 46 0xb0757562605276327032503263513270b560703250323270765021503120b07575626052703250323270b5607650b0757562605276327032503263513270703232707650215031207032503232707032327021537032327087207032 3 5 (-129655437870825) box30493_6_gram4 box30493_6_gram5
private theorem box30493_6_gram3_checked : box30493_6_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram3_run box30493_6_gram3_left_eq box30493_6_gram3_right_eq box30493_6_gram4_checked box30493_6_gram5_checked

private def box30493_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram2_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_6_gram6_run0 : Option (Grid 12) := box30493_6_gram6_run0Rows.map Grid.ofRows
private theorem box30493_6_gram6_run0_eq : (box30493_6_gram2_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_6_gram6_run0 := by decide +kernel

private theorem box30493_6_gram6_run : box30493_6_gram2_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_6_gram6_run0 :=
  box30493_6_gram6_run0_eq

private def box30493_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram6_run0 0 0 3 5 (-140609222383310) false).map Grid.toRows)
private def box30493_6_gram6_left : Option (Grid 12) := box30493_6_gram6_leftRows.map Grid.ofRows
private theorem box30493_6_gram6_left_eq : splitChild? row30493Orientation.signs box30493_6_gram6_run0 0 0 3 5 (-140609222383310) false = box30493_6_gram6_left := by decide +kernel

private def box30493_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram6_run0 0 0 3 5 (-140609222383310) true).map Grid.toRows)
private def box30493_6_gram6_right : Option (Grid 12) := box30493_6_gram6_rightRows.map Grid.ofRows
private theorem box30493_6_gram6_right_eq : splitChild? row30493Orientation.signs box30493_6_gram6_run0 0 0 3 5 (-140609222383310) true = box30493_6_gram6_right := by decide +kernel

private def box30493_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram6_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_6_gram7_run0 : Option (Grid 12) := box30493_6_gram7_run0Rows.map Grid.ofRows
private theorem box30493_6_gram7_run0_eq : (box30493_6_gram6_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_6_gram7_run0 := by decide +kernel

private theorem box30493_6_gram7_run : box30493_6_gram6_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_6_gram7_run0 :=
  box30493_6_gram7_run0_eq

def box30493_6_gram7 : Tree 12 := .close 1 0x5032
private theorem box30493_6_gram7_checked : box30493_6_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram7_run (by decide +kernel)

private theorem box30493_6_gram8_run : box30493_6_gram6_right.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram6_right :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram6_right

private def box30493_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram6_right 0 0 2 3 (87831538514222) false).map Grid.toRows)
private def box30493_6_gram8_left : Option (Grid 12) := box30493_6_gram8_leftRows.map Grid.ofRows
private theorem box30493_6_gram8_left_eq : splitChild? row30493Orientation.signs box30493_6_gram6_right 0 0 2 3 (87831538514222) false = box30493_6_gram8_left := by decide +kernel

private def box30493_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram6_right 0 0 2 3 (87831538514222) true).map Grid.toRows)
private def box30493_6_gram8_right : Option (Grid 12) := box30493_6_gram8_rightRows.map Grid.ofRows
private theorem box30493_6_gram8_right_eq : splitChild? row30493Orientation.signs box30493_6_gram6_right 0 0 2 3 (87831538514222) true = box30493_6_gram8_right := by decide +kernel

private def box30493_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram8_left.bind (run row30493Orientation.signs 6 0x872071204210703240313120))).map Grid.toRows)
private def box30493_6_gram9_run0 : Option (Grid 12) := box30493_6_gram9_run0Rows.map Grid.ofRows
private theorem box30493_6_gram9_run0_eq : (box30493_6_gram8_left.bind (run row30493Orientation.signs 6 0x872071204210703240313120)) = box30493_6_gram9_run0 := by decide +kernel

private theorem box30493_6_gram9_run : box30493_6_gram8_left.bind (run row30493Orientation.signs 6 0x872071204210703240313120) = box30493_6_gram9_run0 :=
  box30493_6_gram9_run0_eq

private def box30493_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram9_run0 0 0 3 5 (-126914121834911) false).map Grid.toRows)
private def box30493_6_gram9_left : Option (Grid 12) := box30493_6_gram9_leftRows.map Grid.ofRows
private theorem box30493_6_gram9_left_eq : splitChild? row30493Orientation.signs box30493_6_gram9_run0 0 0 3 5 (-126914121834911) false = box30493_6_gram9_left := by decide +kernel

private def box30493_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram9_run0 0 0 3 5 (-126914121834911) true).map Grid.toRows)
private def box30493_6_gram9_right : Option (Grid 12) := box30493_6_gram9_rightRows.map Grid.ofRows
private theorem box30493_6_gram9_right_eq : splitChild? row30493Orientation.signs box30493_6_gram9_run0 0 0 3 5 (-126914121834911) true = box30493_6_gram9_right := by decide +kernel

private def box30493_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram9_left.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120b0753265768380738653439263526152605287327032503254715061635175317431423140317421326531658753715361532153549263523152953263517531))).map Grid.toRows)
private def box30493_6_gram10_run0 : Option (Grid 12) := box30493_6_gram10_run0Rows.map Grid.ofRows
private theorem box30493_6_gram10_run0_eq : (box30493_6_gram9_left.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120b0753265768380738653439263526152605287327032503254715061635175317431423140317421326531658753715361532153549263523152953263517531)) = box30493_6_gram10_run0 := by decide +kernel

private def box30493_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram10_run0.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120))).map Grid.toRows)
private def box30493_6_gram10_run32 : Option (Grid 12) := box30493_6_gram10_run32Rows.map Grid.ofRows
private theorem box30493_6_gram10_run32_eq : (box30493_6_gram10_run0.bind (run row30493Orientation.signs 32 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120)) = box30493_6_gram10_run32 := by decide +kernel

private def box30493_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram10_run32.bind (run row30493Orientation.signs 31 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032))).map Grid.toRows)
private def box30493_6_gram10_run64 : Option (Grid 12) := box30493_6_gram10_run64Rows.map Grid.ofRows
private theorem box30493_6_gram10_run64_eq : (box30493_6_gram10_run32.bind (run row30493Orientation.signs 31 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032)) = box30493_6_gram10_run64 := by decide +kernel

private theorem box30493_6_gram10_run : box30493_6_gram9_left.bind (run row30493Orientation.signs 95 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120b0753265768380738653439263526152605287327032503254715061635175317431423140317421326531658753715361532153549263523152953263517531) = box30493_6_gram10_run64 :=
  run_from_eq row30493Orientation.signs 32 63 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120b0753265768380738653439263526152605287327032503254715061635175317431423140317421326531658753715361532153549263523152953263517531 box30493_6_gram10_run0_eq (run_from_eq row30493Orientation.signs 32 31 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120 box30493_6_gram10_run32_eq (box30493_6_gram10_run64_eq))

def box30493_6_gram10 : Tree 12 := .close 95 0x864084bab4a86498849664854085b47586949853984264805480b860b560865084506410421084ba4085b475b07592658073956387537562635260527032503263515480b860b560865076507450312084ba74b5b07532657683807387537562635260527032503254715061635174314031b860b5607650b45071203120b0753265768380738653439263526152605287327032503254715061635175317431423140317421326531658753715361532153549263523152953263517531
private theorem box30493_6_gram10_checked : box30493_6_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram10_run (by decide +kernel)

private def box30493_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram9_right.bind (run row30493Orientation.signs 1 0x8753))).map Grid.toRows)
private def box30493_6_gram11_run0 : Option (Grid 12) := box30493_6_gram11_run0Rows.map Grid.ofRows
private theorem box30493_6_gram11_run0_eq : (box30493_6_gram9_right.bind (run row30493Orientation.signs 1 0x8753)) = box30493_6_gram11_run0 := by decide +kernel

private theorem box30493_6_gram11_run : box30493_6_gram9_right.bind (run row30493Orientation.signs 1 0x8753) = box30493_6_gram11_run0 :=
  box30493_6_gram11_run0_eq

private def box30493_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram11_run0 0 0 2 3 (77236551600233) false).map Grid.toRows)
private def box30493_6_gram11_left : Option (Grid 12) := box30493_6_gram11_leftRows.map Grid.ofRows
private theorem box30493_6_gram11_left_eq : splitChild? row30493Orientation.signs box30493_6_gram11_run0 0 0 2 3 (77236551600233) false = box30493_6_gram11_left := by decide +kernel

private def box30493_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram11_run0 0 0 2 3 (77236551600233) true).map Grid.toRows)
private def box30493_6_gram11_right : Option (Grid 12) := box30493_6_gram11_rightRows.map Grid.ofRows
private theorem box30493_6_gram11_right_eq : splitChild? row30493Orientation.signs box30493_6_gram11_run0 0 0 2 3 (77236551600233) true = box30493_6_gram11_right := by decide +kernel

private def box30493_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram11_left.bind (run row30493Orientation.signs 5 0xb3607120b07570325032))).map Grid.toRows)
private def box30493_6_gram12_run0 : Option (Grid 12) := box30493_6_gram12_run0Rows.map Grid.ofRows
private theorem box30493_6_gram12_run0_eq : (box30493_6_gram11_left.bind (run row30493Orientation.signs 5 0xb3607120b07570325032)) = box30493_6_gram12_run0 := by decide +kernel

private theorem box30493_6_gram12_run : box30493_6_gram11_left.bind (run row30493Orientation.signs 5 0xb3607120b07570325032) = box30493_6_gram12_run0 :=
  box30493_6_gram12_run0_eq

private def box30493_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram12_run0 0 0 3 5 (-120066571560711) false).map Grid.toRows)
private def box30493_6_gram12_left : Option (Grid 12) := box30493_6_gram12_leftRows.map Grid.ofRows
private theorem box30493_6_gram12_left_eq : splitChild? row30493Orientation.signs box30493_6_gram12_run0 0 0 3 5 (-120066571560711) false = box30493_6_gram12_left := by decide +kernel

private def box30493_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram12_run0 0 0 3 5 (-120066571560711) true).map Grid.toRows)
private def box30493_6_gram12_right : Option (Grid 12) := box30493_6_gram12_rightRows.map Grid.ofRows
private theorem box30493_6_gram12_right_eq : splitChild? row30493Orientation.signs box30493_6_gram12_run0 0 0 3 5 (-120066571560711) true = box30493_6_gram12_right := by decide +kernel

private def box30493_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram12_left.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b0758073875343926052547150617431423140317421b5604210b0755493815343927562615260527632506163514231403176503120715361532153635295325032))).map Grid.toRows)
private def box30493_6_gram13_run0 : Option (Grid 12) := box30493_6_gram13_run0Rows.map Grid.ofRows
private theorem box30493_6_gram13_run0_eq : (box30493_6_gram12_left.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b0758073875343926052547150617431423140317421b5604210b0755493815343927562615260527632506163514231403176503120715361532153635295325032)) = box30493_6_gram13_run0 := by decide +kernel

private def box30493_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram13_run0.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b075))).map Grid.toRows)
private def box30493_6_gram13_run32 : Option (Grid 12) := box30493_6_gram13_run32Rows.map Grid.ofRows
private theorem box30493_6_gram13_run32_eq : (box30493_6_gram13_run0.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b075)) = box30493_6_gram13_run32 := by decide +kernel

private def box30493_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram13_run32.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085))).map Grid.toRows)
private def box30493_6_gram13_run64 : Option (Grid 12) := box30493_6_gram13_run64Rows.map Grid.ofRows
private theorem box30493_6_gram13_run64_eq : (box30493_6_gram13_run32.bind (run row30493Orientation.signs 32 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085)) = box30493_6_gram13_run64 := by decide +kernel

private def box30493_6_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram13_run64.bind (run row30493Orientation.signs 2 0x81ba81a6))).map Grid.toRows)
private def box30493_6_gram13_run96 : Option (Grid 12) := box30493_6_gram13_run96Rows.map Grid.ofRows
private theorem box30493_6_gram13_run96_eq : (box30493_6_gram13_run64.bind (run row30493Orientation.signs 2 0x81ba81a6)) = box30493_6_gram13_run96 := by decide +kernel

private theorem box30493_6_gram13_run : box30493_6_gram12_left.bind (run row30493Orientation.signs 98 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b0758073875343926052547150617431423140317421b5604210b0755493815343927562615260527632506163514231403176503120715361532153635295325032) = box30493_6_gram13_run96 :=
  run_from_eq row30493Orientation.signs 32 66 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b0758073875343926052547150617431423140317421b5604210b0755493815343927562615260527632506163514231403176503120715361532153635295325032 box30493_6_gram13_run0_eq (run_from_eq row30493Orientation.signs 32 34 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b075 box30493_6_gram13_run32_eq (run_from_eq row30493Orientation.signs 32 2 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085 box30493_6_gram13_run64_eq (box30493_6_gram13_run96_eq)))

def box30493_6_gram13 : Tree 12 := .close 98 0x81ba81a6a186a6b086b0b8a0a680b860b160a0b8b0a8a041b8a0b860b0a8b075a184a04184ba4085b475a1847453438242315480b860b5607450421084ba74b543854085b075b560b45084ba4085b0755481b45084ba40855481b860b56081608650b45084bab0758073875375625471743140317421b860b56086507650b4504210b0758073875343926052547150617431423140317421b5604210b0755493815343927562615260527632506163514231403176503120715361532153635295325032
private theorem box30493_6_gram13_checked : box30493_6_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram13_run (by decide +kernel)

private def box30493_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram12_right.bind (run row30493Orientation.signs 21 0xa3b8b375b075b860b560b0757532b560b07580737562873276327650875386538253b153635260525032))).map Grid.toRows)
private def box30493_6_gram14_run0 : Option (Grid 12) := box30493_6_gram14_run0Rows.map Grid.ofRows
private theorem box30493_6_gram14_run0_eq : (box30493_6_gram12_right.bind (run row30493Orientation.signs 21 0xa3b8b375b075b860b560b0757532b560b07580737562873276327650875386538253b153635260525032)) = box30493_6_gram14_run0 := by decide +kernel

private theorem box30493_6_gram14_run : box30493_6_gram12_right.bind (run row30493Orientation.signs 21 0xa3b8b375b075b860b560b0757532b560b07580737562873276327650875386538253b153635260525032) = box30493_6_gram14_run0 :=
  box30493_6_gram14_run0_eq

private def box30493_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram14_run0 0 0 2 3 (71939058143238) false).map Grid.toRows)
private def box30493_6_gram14_left : Option (Grid 12) := box30493_6_gram14_leftRows.map Grid.ofRows
private theorem box30493_6_gram14_left_eq : splitChild? row30493Orientation.signs box30493_6_gram14_run0 0 0 2 3 (71939058143238) false = box30493_6_gram14_left := by decide +kernel

private def box30493_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram14_run0 0 0 2 3 (71939058143238) true).map Grid.toRows)
private def box30493_6_gram14_right : Option (Grid 12) := box30493_6_gram14_rightRows.map Grid.ofRows
private theorem box30493_6_gram14_right_eq : splitChild? row30493Orientation.signs box30493_6_gram14_run0 0 0 2 3 (71939058143238) true = box30493_6_gram14_right := by decide +kernel

private def box30493_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram14_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a231a3b89286a185a5b3a2b3b253a2539832b860b560b160b2303120a3b8b375b075b860b5608160865061502150b07591638653825363526052753270325032))).map Grid.toRows)
private def box30493_6_gram15_run0 : Option (Grid 12) := box30493_6_gram15_run0Rows.map Grid.ofRows
private theorem box30493_6_gram15_run0_eq : (box30493_6_gram14_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a231a3b89286a185a5b3a2b3b253a2539832b860b560b160b2303120a3b8b375b075b860b5608160865061502150b07591638653825363526052753270325032)) = box30493_6_gram15_run0 := by decide +kernel

private def box30493_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram15_run0.bind (run row30493Orientation.signs 6 0xa194a1b3b1a3a982a3829832))).map Grid.toRows)
private def box30493_6_gram15_run32 : Option (Grid 12) := box30493_6_gram15_run32Rows.map Grid.ofRows
private theorem box30493_6_gram15_run32_eq : (box30493_6_gram15_run0.bind (run row30493Orientation.signs 6 0xa194a1b3b1a3a982a3829832)) = box30493_6_gram15_run32 := by decide +kernel

private theorem box30493_6_gram15_run : box30493_6_gram14_left.bind (run row30493Orientation.signs 38 0xa194a1b3b1a3a982a3829832a231a3b89286a185a5b3a2b3b253a2539832b860b560b160b2303120a3b8b375b075b860b5608160865061502150b07591638653825363526052753270325032) = box30493_6_gram15_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0xa194a1b3b1a3a982a3829832a231a3b89286a185a5b3a2b3b253a2539832b860b560b160b2303120a3b8b375b075b860b5608160865061502150b07591638653825363526052753270325032 box30493_6_gram15_run0_eq (box30493_6_gram15_run32_eq)

def box30493_6_gram15 : Tree 12 := .close 38 0xa194a1b3b1a3a982a3829832a231a3b89286a185a5b3a2b3b253a2539832b860b560b160b2303120a3b8b375b075b860b5608160865061502150b07591638653825363526052753270325032
private theorem box30493_6_gram15_checked : box30493_6_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram15_run (by decide +kernel)

private def box30493_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram14_right.bind (run row30493Orientation.signs 32 0x81baa1b3b1a3b8a0b860b160a3b8b375b075a1b3a0838173a0414031b860b56086503120a3b8b375b175b075a1b3807387538653215363526052753270325032b1603120))).map Grid.toRows)
private def box30493_6_gram16_run0 : Option (Grid 12) := box30493_6_gram16_run0Rows.map Grid.ofRows
private theorem box30493_6_gram16_run0_eq : (box30493_6_gram14_right.bind (run row30493Orientation.signs 32 0x81baa1b3b1a3b8a0b860b160a3b8b375b075a1b3a0838173a0414031b860b56086503120a3b8b375b175b075a1b3807387538653215363526052753270325032b1603120)) = box30493_6_gram16_run0 := by decide +kernel

private def box30493_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram16_run0.bind (run row30493Orientation.signs 2 0x81baa1b3))).map Grid.toRows)
private def box30493_6_gram16_run32 : Option (Grid 12) := box30493_6_gram16_run32Rows.map Grid.ofRows
private theorem box30493_6_gram16_run32_eq : (box30493_6_gram16_run0.bind (run row30493Orientation.signs 2 0x81baa1b3)) = box30493_6_gram16_run32 := by decide +kernel

private theorem box30493_6_gram16_run : box30493_6_gram14_right.bind (run row30493Orientation.signs 34 0x81baa1b3b1a3b8a0b860b160a3b8b375b075a1b3a0838173a0414031b860b56086503120a3b8b375b175b075a1b3807387538653215363526052753270325032b1603120) = box30493_6_gram16_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81baa1b3b1a3b8a0b860b160a3b8b375b075a1b3a0838173a0414031b860b56086503120a3b8b375b175b075a1b3807387538653215363526052753270325032b1603120 box30493_6_gram16_run0_eq (box30493_6_gram16_run32_eq)

def box30493_6_gram16 : Tree 12 := .close 34 0x81baa1b3b1a3b8a0b860b160a3b8b375b075a1b3a0838173a0414031b860b56086503120a3b8b375b175b075a1b3807387538653215363526052753270325032b1603120
private theorem box30493_6_gram16_checked : box30493_6_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram16_run (by decide +kernel)

def box30493_6_gram14 : Tree 12 := .split 21 0xa3b8b375b075b860b560b0757532b560b07580737562873276327650875386538253b153635260525032 2 3 (71939058143238) box30493_6_gram15 box30493_6_gram16
private theorem box30493_6_gram14_checked : box30493_6_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram14_run box30493_6_gram14_left_eq box30493_6_gram14_right_eq box30493_6_gram15_checked box30493_6_gram16_checked

def box30493_6_gram12 : Tree 12 := .split 5 0xb3607120b07570325032 3 5 (-120066571560711) box30493_6_gram13 box30493_6_gram14
private theorem box30493_6_gram12_checked : box30493_6_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram12_run box30493_6_gram12_left_eq box30493_6_gram12_right_eq box30493_6_gram13_checked box30493_6_gram14_checked

private def box30493_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram11_right.bind (run row30493Orientation.signs 32 0x74314031b860b560b07543927562547174314231b5608650765074306410b075439260525061423140315493439275626152763263514231765071203120431080732153635287329532703250323120))).map Grid.toRows)
private def box30493_6_gram17_run0 : Option (Grid 12) := box30493_6_gram17_run0Rows.map Grid.ofRows
private theorem box30493_6_gram17_run0_eq : (box30493_6_gram11_right.bind (run row30493Orientation.signs 32 0x74314031b860b560b07543927562547174314231b5608650765074306410b075439260525061423140315493439275626152763263514231765071203120431080732153635287329532703250323120)) = box30493_6_gram17_run0 := by decide +kernel

private def box30493_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram17_run0.bind (run row30493Orientation.signs 8 0x74314031b860b560b075439275625471))).map Grid.toRows)
private def box30493_6_gram17_run32 : Option (Grid 12) := box30493_6_gram17_run32Rows.map Grid.ofRows
private theorem box30493_6_gram17_run32_eq : (box30493_6_gram17_run0.bind (run row30493Orientation.signs 8 0x74314031b860b560b075439275625471)) = box30493_6_gram17_run32 := by decide +kernel

private theorem box30493_6_gram17_run : box30493_6_gram11_right.bind (run row30493Orientation.signs 40 0x74314031b860b560b07543927562547174314231b5608650765074306410b075439260525061423140315493439275626152763263514231765071203120431080732153635287329532703250323120) = box30493_6_gram17_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x74314031b860b560b07543927562547174314231b5608650765074306410b075439260525061423140315493439275626152763263514231765071203120431080732153635287329532703250323120 box30493_6_gram17_run0_eq (box30493_6_gram17_run32_eq)

private def box30493_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram17_run32 0 0 3 5 (-120066571560711) false).map Grid.toRows)
private def box30493_6_gram17_left : Option (Grid 12) := box30493_6_gram17_leftRows.map Grid.ofRows
private theorem box30493_6_gram17_left_eq : splitChild? row30493Orientation.signs box30493_6_gram17_run32 0 0 3 5 (-120066571560711) false = box30493_6_gram17_left := by decide +kernel

private def box30493_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram17_run32 0 0 3 5 (-120066571560711) true).map Grid.toRows)
private def box30493_6_gram17_right : Option (Grid 12) := box30493_6_gram17_rightRows.map Grid.ofRows
private theorem box30493_6_gram17_right_eq : splitChild? row30493Orientation.signs box30493_6_gram17_run32 0 0 3 5 (-120066571560711) true = box30493_6_gram17_right := by decide +kernel

private def box30493_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram17_left.bind (run row30493Orientation.signs 32 0x9084906398534051548084ba90b6b975b475b0759563607275626351973174315480b860b560745074303120431084ba5496b075916531657683807387538653715361532153635260529532503263517531b450))).map Grid.toRows)
private def box30493_6_gram18_run0 : Option (Grid 12) := box30493_6_gram18_run0Rows.map Grid.ofRows
private theorem box30493_6_gram18_run0_eq : (box30493_6_gram17_left.bind (run row30493Orientation.signs 32 0x9084906398534051548084ba90b6b975b475b0759563607275626351973174315480b860b560745074303120431084ba5496b075916531657683807387538653715361532153635260529532503263517531b450)) = box30493_6_gram18_run0 := by decide +kernel

private def box30493_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram18_run0.bind (run row30493Orientation.signs 10 0x9084906398534051548084ba90b6b975b475b075))).map Grid.toRows)
private def box30493_6_gram18_run32 : Option (Grid 12) := box30493_6_gram18_run32Rows.map Grid.ofRows
private theorem box30493_6_gram18_run32_eq : (box30493_6_gram18_run0.bind (run row30493Orientation.signs 10 0x9084906398534051548084ba90b6b975b475b075)) = box30493_6_gram18_run32 := by decide +kernel

private theorem box30493_6_gram18_run : box30493_6_gram17_left.bind (run row30493Orientation.signs 42 0x9084906398534051548084ba90b6b975b475b0759563607275626351973174315480b860b560745074303120431084ba5496b075916531657683807387538653715361532153635260529532503263517531b450) = box30493_6_gram18_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x9084906398534051548084ba90b6b975b475b0759563607275626351973174315480b860b560745074303120431084ba5496b075916531657683807387538653715361532153635260529532503263517531b450 box30493_6_gram18_run0_eq (box30493_6_gram18_run32_eq)

def box30493_6_gram18 : Tree 12 := .close 42 0x9084906398534051548084ba90b6b975b475b0759563607275626351973174315480b860b560745074303120431084ba5496b075916531657683807387538653715361532153635260529532503263517531b450
private theorem box30493_6_gram18_checked : box30493_6_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram18_run (by decide +kernel)

private def box30493_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram17_right.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0a680b860b560b0a8a0b6a086b061a041a6b0a680b1a4a184a041b160b45084ba4085b475b075a1845480b860b560745084ba74b54085b0755481b860b560b45084bab0755481b860b5608160b45084bab0756072756276325481b8608160865084ba8073875381536352b450))).map Grid.toRows)
private def box30493_6_gram19_run0 : Option (Grid 12) := box30493_6_gram19_run0Rows.map Grid.ofRows
private theorem box30493_6_gram19_run0_eq : (box30493_6_gram17_right.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0a680b860b560b0a8a0b6a086b061a041a6b0a680b1a4a184a041b160b45084ba4085b475b075a1845480b860b560745084ba74b54085b0755481b860b560b45084bab0755481b860b5608160b45084bab0756072756276325481b8608160865084ba8073875381536352b450)) = box30493_6_gram19_run0 := by decide +kernel

private def box30493_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram19_run0.bind (run row30493Orientation.signs 27 0xb0a880a6b075a061a6b0a680b860b560b0a8a0b6a086b061a041a6b0a680b1a4a184a041b160b45084ba4085b475b075a1845480b860))).map Grid.toRows)
private def box30493_6_gram19_run32 : Option (Grid 12) := box30493_6_gram19_run32Rows.map Grid.ofRows
private theorem box30493_6_gram19_run32_eq : (box30493_6_gram19_run0.bind (run row30493Orientation.signs 27 0xb0a880a6b075a061a6b0a680b860b560b0a8a0b6a086b061a041a6b0a680b1a4a184a041b160b45084ba4085b475b075a1845480b860)) = box30493_6_gram19_run32 := by decide +kernel

private theorem box30493_6_gram19_run : box30493_6_gram17_right.bind (run row30493Orientation.signs 59 0xb0a880a6b075a061a6b0a680b860b560b0a8a0b6a086b061a041a6b0a680b1a4a184a041b160b45084ba4085b475b075a1845480b860b560745084ba74b54085b0755481b860b560b45084bab0755481b860b5608160b45084bab0756072756276325481b8608160865084ba8073875381536352b450) = box30493_6_gram19_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0xb0a880a6b075a061a6b0a680b860b560b0a8a0b6a086b061a041a6b0a680b1a4a184a041b160b45084ba4085b475b075a1845480b860b560745084ba74b54085b0755481b860b560b45084bab0755481b860b5608160b45084bab0756072756276325481b8608160865084ba8073875381536352b450 box30493_6_gram19_run0_eq (box30493_6_gram19_run32_eq)

def box30493_6_gram19 : Tree 12 := .close 59 0xb0a880a6b075a061a6b0a680b860b560b0a8a0b6a086b061a041a6b0a680b1a4a184a041b160b45084ba4085b475b075a1845480b860b560745084ba74b54085b0755481b860b560b45084bab0755481b860b5608160b45084bab0756072756276325481b8608160865084ba8073875381536352b450
private theorem box30493_6_gram19_checked : box30493_6_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram19_run (by decide +kernel)

def box30493_6_gram17 : Tree 12 := .split 40 0x74314031b860b560b07543927562547174314231b5608650765074306410b075439260525061423140315493439275626152763263514231765071203120431080732153635287329532703250323120 3 5 (-120066571560711) box30493_6_gram18 box30493_6_gram19
private theorem box30493_6_gram17_checked : box30493_6_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram17_run box30493_6_gram17_left_eq box30493_6_gram17_right_eq box30493_6_gram18_checked box30493_6_gram19_checked

def box30493_6_gram11 : Tree 12 := .split 1 0x8753 2 3 (77236551600233) box30493_6_gram12 box30493_6_gram17
private theorem box30493_6_gram11_checked : box30493_6_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram11_run box30493_6_gram11_left_eq box30493_6_gram11_right_eq box30493_6_gram12_checked box30493_6_gram17_checked

def box30493_6_gram9 : Tree 12 := .split 6 0x872071204210703240313120 3 5 (-126914121834911) box30493_6_gram10 box30493_6_gram11
private theorem box30493_6_gram9_checked : box30493_6_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram9_run box30493_6_gram9_left_eq box30493_6_gram9_right_eq box30493_6_gram10_checked box30493_6_gram11_checked

private def box30493_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram8_right.bind (run row30493Orientation.signs 32 0xb065b5a4a5845480b450845084ba5497b475b075807387627562703250325471506132519731763174314031b860b56086507450712031205497b0759165807387534392876275626352615260527632703263513251423140317421532150218650765071203120421032652153953270325032635140313120))).map Grid.toRows)
private def box30493_6_gram20_run0 : Option (Grid 12) := box30493_6_gram20_run0Rows.map Grid.ofRows
private theorem box30493_6_gram20_run0_eq : (box30493_6_gram8_right.bind (run row30493Orientation.signs 32 0xb065b5a4a5845480b450845084ba5497b475b075807387627562703250325471506132519731763174314031b860b56086507450712031205497b0759165807387534392876275626352615260527632703263513251423140317421532150218650765071203120421032652153953270325032635140313120)) = box30493_6_gram20_run0 := by decide +kernel

private def box30493_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram20_run0.bind (run row30493Orientation.signs 29 0xb065b5a4a5845480b450845084ba5497b475b075807387627562703250325471506132519731763174314031b860b56086507450712031205497))).map Grid.toRows)
private def box30493_6_gram20_run32 : Option (Grid 12) := box30493_6_gram20_run32Rows.map Grid.ofRows
private theorem box30493_6_gram20_run32_eq : (box30493_6_gram20_run0.bind (run row30493Orientation.signs 29 0xb065b5a4a5845480b450845084ba5497b475b075807387627562703250325471506132519731763174314031b860b56086507450712031205497)) = box30493_6_gram20_run32 := by decide +kernel

private theorem box30493_6_gram20_run : box30493_6_gram8_right.bind (run row30493Orientation.signs 61 0xb065b5a4a5845480b450845084ba5497b475b075807387627562703250325471506132519731763174314031b860b56086507450712031205497b0759165807387534392876275626352615260527632703263513251423140317421532150218650765071203120421032652153953270325032635140313120) = box30493_6_gram20_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0xb065b5a4a5845480b450845084ba5497b475b075807387627562703250325471506132519731763174314031b860b56086507450712031205497b0759165807387534392876275626352615260527632703263513251423140317421532150218650765071203120421032652153953270325032635140313120 box30493_6_gram20_run0_eq (box30493_6_gram20_run32_eq)

def box30493_6_gram20 : Tree 12 := .close 61 0xb065b5a4a5845480b450845084ba5497b475b075807387627562703250325471506132519731763174314031b860b56086507450712031205497b0759165807387534392876275626352615260527632703263513251423140317421532150218650765071203120421032652153953270325032635140313120
private theorem box30493_6_gram20_checked : box30493_6_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram20_run (by decide +kernel)

def box30493_6_gram8 : Tree 12 := .split 0 0x0 2 3 (87831538514222) box30493_6_gram9 box30493_6_gram20
private theorem box30493_6_gram8_checked : box30493_6_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram8_run box30493_6_gram8_left_eq box30493_6_gram8_right_eq box30493_6_gram9_checked box30493_6_gram20_checked

def box30493_6_gram6 : Tree 12 := .split 1 0x2153 3 5 (-140609222383310) box30493_6_gram7 box30493_6_gram8
private theorem box30493_6_gram6_checked : box30493_6_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram6_run box30493_6_gram6_left_eq box30493_6_gram6_right_eq box30493_6_gram7_checked box30493_6_gram8_checked

def box30493_6_gram2 : Tree 12 := .split 1 0x7153 2 3 (66641564686244) box30493_6_gram3 box30493_6_gram6
theorem box30493_6_gram2_checked : box30493_6_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram2_run box30493_6_gram2_left_eq box30493_6_gram2_right_eq box30493_6_gram3_checked box30493_6_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
