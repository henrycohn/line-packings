module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_2_gram2_run : box30493_2_gram1_left.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram1_left :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram1_left

private def box30493_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram1_left 0 0 2 3 (63039195157742) false).map Grid.toRows)
private def box30493_2_gram2_left : Option (Grid 12) := box30493_2_gram2_leftRows.map Grid.ofRows
private theorem box30493_2_gram2_left_eq : splitChild? row30493Orientation.signs box30493_2_gram1_left 0 0 2 3 (63039195157742) false = box30493_2_gram2_left := by decide +kernel

private def box30493_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram1_left 0 0 2 3 (63039195157742) true).map Grid.toRows)
private def box30493_2_gram2_right : Option (Grid 12) := box30493_2_gram2_rightRows.map Grid.ofRows
private theorem box30493_2_gram2_right_eq : splitChild? row30493Orientation.signs box30493_2_gram1_left 0 0 2 3 (63039195157742) true = box30493_2_gram2_right := by decide +kernel

private def box30493_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram2_left.bind (run row30493Orientation.signs 21 0x756276327650638270325032327086502150807360528732703250323270703232707032327087207032))).map Grid.toRows)
private def box30493_2_gram3_run0 : Option (Grid 12) := box30493_2_gram3_run0Rows.map Grid.ofRows
private theorem box30493_2_gram3_run0_eq : (box30493_2_gram2_left.bind (run row30493Orientation.signs 21 0x756276327650638270325032327086502150807360528732703250323270703232707032327087207032)) = box30493_2_gram3_run0 := by decide +kernel

private theorem box30493_2_gram3_run : box30493_2_gram2_left.bind (run row30493Orientation.signs 21 0x756276327650638270325032327086502150807360528732703250323270703232707032327087207032) = box30493_2_gram3_run0 :=
  box30493_2_gram3_run0_eq

private def box30493_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram3_run0 0 0 3 5 (-131516861631182) false).map Grid.toRows)
private def box30493_2_gram3_left : Option (Grid 12) := box30493_2_gram3_leftRows.map Grid.ofRows
private theorem box30493_2_gram3_left_eq : splitChild? row30493Orientation.signs box30493_2_gram3_run0 0 0 3 5 (-131516861631182) false = box30493_2_gram3_left := by decide +kernel

private def box30493_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram3_run0 0 0 3 5 (-131516861631182) true).map Grid.toRows)
private def box30493_2_gram3_right : Option (Grid 12) := box30493_2_gram3_rightRows.map Grid.ofRows
private theorem box30493_2_gram3_right_eq : splitChild? row30493Orientation.signs box30493_2_gram3_run0 0 0 3 5 (-131516861631182) true = box30493_2_gram3_right := by decide +kernel

private def box30493_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram3_left.bind (run row30493Orientation.signs 32 0x803181ba31baa3b8b375a1b38173b860b560b360b1608650a3b8b375b1753175b0758073875360727562763250325371506163513270b860b560b36086507650615071203120b07521536052703250327531327071203120))).map Grid.toRows)
private def box30493_2_gram4_run0 : Option (Grid 12) := box30493_2_gram4_run0Rows.map Grid.ofRows
private theorem box30493_2_gram4_run0_eq : (box30493_2_gram3_left.bind (run row30493Orientation.signs 32 0x803181ba31baa3b8b375a1b38173b860b560b360b1608650a3b8b375b1753175b0758073875360727562763250325371506163513270b860b560b36086507650615071203120b07521536052703250327531327071203120)) = box30493_2_gram4_run0 := by decide +kernel

private def box30493_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram4_run0.bind (run row30493Orientation.signs 12 0x803181ba31baa3b8b375a1b38173b860b560b360b1608650))).map Grid.toRows)
private def box30493_2_gram4_run32 : Option (Grid 12) := box30493_2_gram4_run32Rows.map Grid.ofRows
private theorem box30493_2_gram4_run32_eq : (box30493_2_gram4_run0.bind (run row30493Orientation.signs 12 0x803181ba31baa3b8b375a1b38173b860b560b360b1608650)) = box30493_2_gram4_run32 := by decide +kernel

private theorem box30493_2_gram4_run : box30493_2_gram3_left.bind (run row30493Orientation.signs 44 0x803181ba31baa3b8b375a1b38173b860b560b360b1608650a3b8b375b1753175b0758073875360727562763250325371506163513270b860b560b36086507650615071203120b07521536052703250327531327071203120) = box30493_2_gram4_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x803181ba31baa3b8b375a1b38173b860b560b360b1608650a3b8b375b1753175b0758073875360727562763250325371506163513270b860b560b36086507650615071203120b07521536052703250327531327071203120 box30493_2_gram4_run0_eq (box30493_2_gram4_run32_eq)

def box30493_2_gram4 : Tree 12 := .close 44 0x803181ba31baa3b8b375a1b38173b860b560b360b1608650a3b8b375b1753175b0758073875360727562763250325371506163513270b860b560b36086507650615071203120b07521536052703250327531327071203120
private theorem box30493_2_gram4_checked : box30493_2_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram4_run (by decide +kernel)

private def box30493_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram3_right.bind (run row30493Orientation.signs 21 0xb0753270b860b56086507120b07575327032503232708073605287327032503232708253b36270323270))).map Grid.toRows)
private def box30493_2_gram5_run0 : Option (Grid 12) := box30493_2_gram5_run0Rows.map Grid.ofRows
private theorem box30493_2_gram5_run0_eq : (box30493_2_gram3_right.bind (run row30493Orientation.signs 21 0xb0753270b860b56086507120b07575327032503232708073605287327032503232708253b36270323270)) = box30493_2_gram5_run0 := by decide +kernel

private theorem box30493_2_gram5_run : box30493_2_gram3_right.bind (run row30493Orientation.signs 21 0xb0753270b860b56086507120b07575327032503232708073605287327032503232708253b36270323270) = box30493_2_gram5_run0 :=
  box30493_2_gram5_run0_eq

private def box30493_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram5_run0 0 0 3 5 (-120920861011391) false).map Grid.toRows)
private def box30493_2_gram5_left : Option (Grid 12) := box30493_2_gram5_leftRows.map Grid.ofRows
private theorem box30493_2_gram5_left_eq : splitChild? row30493Orientation.signs box30493_2_gram5_run0 0 0 3 5 (-120920861011391) false = box30493_2_gram5_left := by decide +kernel

private def box30493_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram5_run0 0 0 3 5 (-120920861011391) true).map Grid.toRows)
private def box30493_2_gram5_right : Option (Grid 12) := box30493_2_gram5_rightRows.map Grid.ofRows
private theorem box30493_2_gram5_right_eq : splitChild? row30493Orientation.signs box30493_2_gram5_run0 0 0 3 5 (-120920861011391) true = box30493_2_gram5_right := by decide +kernel

private def box30493_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram5_left.bind (run row30493Orientation.signs 32 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739563875386538253215363526052983275325032b560))).map Grid.toRows)
private def box30493_2_gram6_run0 : Option (Grid 12) := box30493_2_gram6_run0Rows.map Grid.ofRows
private theorem box30493_2_gram6_run0_eq : (box30493_2_gram5_left.bind (run row30493Orientation.signs 32 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739563875386538253215363526052983275325032b560)) = box30493_2_gram6_run0 := by decide +kernel

private def box30493_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram6_run0.bind (run row30493Orientation.signs 14 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b8))).map Grid.toRows)
private def box30493_2_gram6_run32 : Option (Grid 12) := box30493_2_gram6_run32Rows.map Grid.ofRows
private theorem box30493_2_gram6_run32_eq : (box30493_2_gram6_run0.bind (run row30493Orientation.signs 14 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b8)) = box30493_2_gram6_run32 := by decide +kernel

private theorem box30493_2_gram6_run : box30493_2_gram5_left.bind (run row30493Orientation.signs 46 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739563875386538253215363526052983275325032b560) = box30493_2_gram6_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739563875386538253215363526052983275325032b560 box30493_2_gram6_run0_eq (box30493_2_gram6_run32_eq)

def box30493_2_gram6 : Tree 12 := .close 46 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739563875386538253215363526052983275325032b560
private theorem box30493_2_gram6_checked : box30493_2_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram6_run (by decide +kernel)

private def box30493_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram5_right.bind (run row30493Orientation.signs 21 0xa194a9829832a185a5b3a2b3a283b263b5608160a3b8b896b975b3759175956386538253635298327532))).map Grid.toRows)
private def box30493_2_gram7_run0 : Option (Grid 12) := box30493_2_gram7_run0Rows.map Grid.ofRows
private theorem box30493_2_gram7_run0_eq : (box30493_2_gram5_right.bind (run row30493Orientation.signs 21 0xa194a9829832a185a5b3a2b3a283b263b5608160a3b8b896b975b3759175956386538253635298327532)) = box30493_2_gram7_run0 := by decide +kernel

private theorem box30493_2_gram7_run : box30493_2_gram5_right.bind (run row30493Orientation.signs 21 0xa194a9829832a185a5b3a2b3a283b263b5608160a3b8b896b975b3759175956386538253635298327532) = box30493_2_gram7_run0 :=
  box30493_2_gram7_run0_eq

def box30493_2_gram7 : Tree 12 := .close 21 0xa194a9829832a185a5b3a2b3a283b263b5608160a3b8b896b975b3759175956386538253635298327532
private theorem box30493_2_gram7_checked : box30493_2_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram7_run (by decide +kernel)

def box30493_2_gram5 : Tree 12 := .split 21 0xb0753270b860b56086507120b07575327032503232708073605287327032503232708253b36270323270 3 5 (-120920861011391) box30493_2_gram6 box30493_2_gram7
private theorem box30493_2_gram5_checked : box30493_2_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram5_run box30493_2_gram5_left_eq box30493_2_gram5_right_eq box30493_2_gram6_checked box30493_2_gram7_checked

def box30493_2_gram3 : Tree 12 := .split 21 0x756276327650638270325032327086502150807360528732703250323270703232707032327087207032 3 5 (-131516861631182) box30493_2_gram4 box30493_2_gram5
private theorem box30493_2_gram3_checked : box30493_2_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram3_run box30493_2_gram3_left_eq box30493_2_gram3_right_eq box30493_2_gram4_checked box30493_2_gram5_checked

private def box30493_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram2_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_2_gram8_run0 : Option (Grid 12) := box30493_2_gram8_run0Rows.map Grid.ofRows
private theorem box30493_2_gram8_run0_eq : (box30493_2_gram2_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_2_gram8_run0 := by decide +kernel

private theorem box30493_2_gram8_run : box30493_2_gram2_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_2_gram8_run0 :=
  box30493_2_gram8_run0_eq

private def box30493_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram8_run0 0 0 3 5 (-142732808506281) false).map Grid.toRows)
private def box30493_2_gram8_left : Option (Grid 12) := box30493_2_gram8_leftRows.map Grid.ofRows
private theorem box30493_2_gram8_left_eq : splitChild? row30493Orientation.signs box30493_2_gram8_run0 0 0 3 5 (-142732808506281) false = box30493_2_gram8_left := by decide +kernel

private def box30493_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram8_run0 0 0 3 5 (-142732808506281) true).map Grid.toRows)
private def box30493_2_gram8_right : Option (Grid 12) := box30493_2_gram8_rightRows.map Grid.ofRows
private theorem box30493_2_gram8_right_eq : splitChild? row30493Orientation.signs box30493_2_gram8_run0 0 0 3 5 (-142732808506281) true = box30493_2_gram8_right := by decide +kernel

private def box30493_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram8_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_2_gram9_run0 : Option (Grid 12) := box30493_2_gram9_run0Rows.map Grid.ofRows
private theorem box30493_2_gram9_run0_eq : (box30493_2_gram8_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_2_gram9_run0 := by decide +kernel

private theorem box30493_2_gram9_run : box30493_2_gram8_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_2_gram9_run0 :=
  box30493_2_gram9_run0_eq

def box30493_2_gram9 : Tree 12 := .close 1 0x5032
private theorem box30493_2_gram9_checked : box30493_2_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram9_run (by decide +kernel)

private theorem box30493_2_gram10_run : box30493_2_gram8_right.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram8_right :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram8_right

private def box30493_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram8_right 0 0 2 3 (86682027774670) false).map Grid.toRows)
private def box30493_2_gram10_left : Option (Grid 12) := box30493_2_gram10_leftRows.map Grid.ofRows
private theorem box30493_2_gram10_left_eq : splitChild? row30493Orientation.signs box30493_2_gram8_right 0 0 2 3 (86682027774670) false = box30493_2_gram10_left := by decide +kernel

private def box30493_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram8_right 0 0 2 3 (86682027774670) true).map Grid.toRows)
private def box30493_2_gram10_right : Option (Grid 12) := box30493_2_gram10_rightRows.map Grid.ofRows
private theorem box30493_2_gram10_right_eq : splitChild? row30493Orientation.signs box30493_2_gram8_right 0 0 2 3 (86682027774670) true = box30493_2_gram10_right := by decide +kernel

private def box30493_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram10_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_2_gram11_run0 : Option (Grid 12) := box30493_2_gram11_run0Rows.map Grid.ofRows
private theorem box30493_2_gram11_run0_eq : (box30493_2_gram10_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_2_gram11_run0 := by decide +kernel

private theorem box30493_2_gram11_run : box30493_2_gram10_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_2_gram11_run0 :=
  box30493_2_gram11_run0_eq

private def box30493_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram11_run0 0 0 3 5 (-126528834448940) false).map Grid.toRows)
private def box30493_2_gram11_left : Option (Grid 12) := box30493_2_gram11_leftRows.map Grid.ofRows
private theorem box30493_2_gram11_left_eq : splitChild? row30493Orientation.signs box30493_2_gram11_run0 0 0 3 5 (-126528834448940) false = box30493_2_gram11_left := by decide +kernel

private def box30493_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram11_run0 0 0 3 5 (-126528834448940) true).map Grid.toRows)
private def box30493_2_gram11_right : Option (Grid 12) := box30493_2_gram11_rightRows.map Grid.ofRows
private theorem box30493_2_gram11_right_eq : splitChild? row30493Orientation.signs box30493_2_gram11_run0 0 0 3 5 (-126528834448940) true = box30493_2_gram11_right := by decide +kernel

private def box30493_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram11_left.bind (run row30493Orientation.signs 13 0x5496506164106152403176503120875371532153605295325032))).map Grid.toRows)
private def box30493_2_gram12_run0 : Option (Grid 12) := box30493_2_gram12_run0Rows.map Grid.ofRows
private theorem box30493_2_gram12_run0_eq : (box30493_2_gram11_left.bind (run row30493Orientation.signs 13 0x5496506164106152403176503120875371532153605295325032)) = box30493_2_gram12_run0 := by decide +kernel

private theorem box30493_2_gram12_run : box30493_2_gram11_left.bind (run row30493Orientation.signs 13 0x5496506164106152403176503120875371532153605295325032) = box30493_2_gram12_run0 :=
  box30493_2_gram12_run0_eq

private def box30493_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram12_run0 0 0 2 3 (74860611466206) false).map Grid.toRows)
private def box30493_2_gram12_left : Option (Grid 12) := box30493_2_gram12_leftRows.map Grid.ofRows
private theorem box30493_2_gram12_left_eq : splitChild? row30493Orientation.signs box30493_2_gram12_run0 0 0 2 3 (74860611466206) false = box30493_2_gram12_left := by decide +kernel

private def box30493_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram12_run0 0 0 2 3 (74860611466206) true).map Grid.toRows)
private def box30493_2_gram12_right : Option (Grid 12) := box30493_2_gram12_rightRows.map Grid.ofRows
private theorem box30493_2_gram12_right_eq : splitChild? row30493Orientation.signs box30493_2_gram12_run0 0 0 2 3 (74860611466206) true = box30493_2_gram12_right := by decide +kernel

private def box30493_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram12_left.bind (run row30493Orientation.signs 32 0x54834392421084ba43854085b4755480745084ba74b540855481b48084bab075b860b560b450b07581737562547174317421b56081608650765071204210b075807343927562605287327632703250326351423140313120))).map Grid.toRows)
private def box30493_2_gram13_run0 : Option (Grid 12) := box30493_2_gram13_run0Rows.map Grid.ofRows
private theorem box30493_2_gram13_run0_eq : (box30493_2_gram12_left.bind (run row30493Orientation.signs 32 0x54834392421084ba43854085b4755480745084ba74b540855481b48084bab075b860b560b450b07581737562547174317421b56081608650765071204210b075807343927562605287327632703250326351423140313120)) = box30493_2_gram13_run0 := by decide +kernel

private def box30493_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram13_run0.bind (run row30493Orientation.signs 12 0x54834392421084ba43854085b4755480745084ba74b54085))).map Grid.toRows)
private def box30493_2_gram13_run32 : Option (Grid 12) := box30493_2_gram13_run32Rows.map Grid.ofRows
private theorem box30493_2_gram13_run32_eq : (box30493_2_gram13_run0.bind (run row30493Orientation.signs 12 0x54834392421084ba43854085b4755480745084ba74b54085)) = box30493_2_gram13_run32 := by decide +kernel

private theorem box30493_2_gram13_run : box30493_2_gram12_left.bind (run row30493Orientation.signs 44 0x54834392421084ba43854085b4755480745084ba74b540855481b48084bab075b860b560b450b07581737562547174317421b56081608650765071204210b075807343927562605287327632703250326351423140313120) = box30493_2_gram13_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x54834392421084ba43854085b4755480745084ba74b540855481b48084bab075b860b560b450b07581737562547174317421b56081608650765071204210b075807343927562605287327632703250326351423140313120 box30493_2_gram13_run0_eq (box30493_2_gram13_run32_eq)

def box30493_2_gram13 : Tree 12 := .close 44 0x54834392421084ba43854085b4755480745084ba74b540855481b48084bab075b860b560b450b07581737562547174317421b56081608650765071204210b075807343927562605287327632703250326351423140313120
private theorem box30493_2_gram13_checked : box30493_2_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram13_run (by decide +kernel)

private def box30493_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram12_right.bind (run row30493Orientation.signs 32 0x548084bab475807387537492756276327432703243915471325174314231742153215021b860b56086507120312043104210b07591653165807391636153215375626352605287327632953270325032635140313120))).map Grid.toRows)
private def box30493_2_gram14_run0 : Option (Grid 12) := box30493_2_gram14_run0Rows.map Grid.ofRows
private theorem box30493_2_gram14_run0_eq : (box30493_2_gram12_right.bind (run row30493Orientation.signs 32 0x548084bab475807387537492756276327432703243915471325174314231742153215021b860b56086507120312043104210b07591653165807391636153215375626352605287327632953270325032635140313120)) = box30493_2_gram14_run0 := by decide +kernel

private def box30493_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram14_run0.bind (run row30493Orientation.signs 11 0x548084bab47580738753749275627632743270324391))).map Grid.toRows)
private def box30493_2_gram14_run32 : Option (Grid 12) := box30493_2_gram14_run32Rows.map Grid.ofRows
private theorem box30493_2_gram14_run32_eq : (box30493_2_gram14_run0.bind (run row30493Orientation.signs 11 0x548084bab47580738753749275627632743270324391)) = box30493_2_gram14_run32 := by decide +kernel

private theorem box30493_2_gram14_run : box30493_2_gram12_right.bind (run row30493Orientation.signs 43 0x548084bab475807387537492756276327432703243915471325174314231742153215021b860b56086507120312043104210b07591653165807391636153215375626352605287327632953270325032635140313120) = box30493_2_gram14_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x548084bab475807387537492756276327432703243915471325174314231742153215021b860b56086507120312043104210b07591653165807391636153215375626352605287327632953270325032635140313120 box30493_2_gram14_run0_eq (box30493_2_gram14_run32_eq)

def box30493_2_gram14 : Tree 12 := .close 43 0x548084bab475807387537492756276327432703243915471325174314231742153215021b860b56086507120312043104210b07591653165807391636153215375626352605287327632953270325032635140313120
private theorem box30493_2_gram14_checked : box30493_2_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram14_run (by decide +kernel)

def box30493_2_gram12 : Tree 12 := .split 13 0x5496506164106152403176503120875371532153605295325032 2 3 (74860611466206) box30493_2_gram13 box30493_2_gram14
private theorem box30493_2_gram12_checked : box30493_2_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram12_run box30493_2_gram12_left_eq box30493_2_gram12_right_eq box30493_2_gram13_checked box30493_2_gram14_checked

private theorem box30493_2_gram15_run : box30493_2_gram11_right.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram11_right :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram11_right

private def box30493_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram11_right 0 0 2 3 (74860611466206) false).map Grid.toRows)
private def box30493_2_gram15_left : Option (Grid 12) := box30493_2_gram15_leftRows.map Grid.ofRows
private theorem box30493_2_gram15_left_eq : splitChild? row30493Orientation.signs box30493_2_gram11_right 0 0 2 3 (74860611466206) false = box30493_2_gram15_left := by decide +kernel

private def box30493_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram11_right 0 0 2 3 (74860611466206) true).map Grid.toRows)
private def box30493_2_gram15_right : Option (Grid 12) := box30493_2_gram15_rightRows.map Grid.ofRows
private theorem box30493_2_gram15_right_eq : splitChild? row30493Orientation.signs box30493_2_gram11_right 0 0 2 3 (74860611466206) true = box30493_2_gram15_right := by decide +kernel

private def box30493_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram15_left.bind (run row30493Orientation.signs 5 0xb360b075873270325032))).map Grid.toRows)
private def box30493_2_gram16_run0 : Option (Grid 12) := box30493_2_gram16_run0Rows.map Grid.ofRows
private theorem box30493_2_gram16_run0_eq : (box30493_2_gram15_left.bind (run row30493Orientation.signs 5 0xb360b075873270325032)) = box30493_2_gram16_run0 := by decide +kernel

private theorem box30493_2_gram16_run : box30493_2_gram15_left.bind (run row30493Orientation.signs 5 0xb360b075873270325032) = box30493_2_gram16_run0 :=
  box30493_2_gram16_run0_eq

private def box30493_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram16_run0 0 0 3 5 (-118426847420270) false).map Grid.toRows)
private def box30493_2_gram16_left : Option (Grid 12) := box30493_2_gram16_leftRows.map Grid.ofRows
private theorem box30493_2_gram16_left_eq : splitChild? row30493Orientation.signs box30493_2_gram16_run0 0 0 3 5 (-118426847420270) false = box30493_2_gram16_left := by decide +kernel

private def box30493_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram16_run0 0 0 3 5 (-118426847420270) true).map Grid.toRows)
private def box30493_2_gram16_right : Option (Grid 12) := box30493_2_gram16_rightRows.map Grid.ofRows
private theorem box30493_2_gram16_right_eq : splitChild? row30493Orientation.signs box30493_2_gram16_run0 0 0 3 5 (-118426847420270) true = box30493_2_gram16_right := by decide +kernel

private def box30493_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram16_left.bind (run row30493Orientation.signs 29 0xb560a3b8b075a1b3b860b560b160a3b8b375b075b860b560b075b1537532b560b375b07575627632865076503120807387532153635260525032))).map Grid.toRows)
private def box30493_2_gram17_run0 : Option (Grid 12) := box30493_2_gram17_run0Rows.map Grid.ofRows
private theorem box30493_2_gram17_run0_eq : (box30493_2_gram16_left.bind (run row30493Orientation.signs 29 0xb560a3b8b075a1b3b860b560b160a3b8b375b075b860b560b075b1537532b560b375b07575627632865076503120807387532153635260525032)) = box30493_2_gram17_run0 := by decide +kernel

private theorem box30493_2_gram17_run : box30493_2_gram16_left.bind (run row30493Orientation.signs 29 0xb560a3b8b075a1b3b860b560b160a3b8b375b075b860b560b075b1537532b560b375b07575627632865076503120807387532153635260525032) = box30493_2_gram17_run0 :=
  box30493_2_gram17_run0_eq

private def box30493_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram17_run0 0 0 2 3 (68949903311974) false).map Grid.toRows)
private def box30493_2_gram17_left : Option (Grid 12) := box30493_2_gram17_leftRows.map Grid.ofRows
private theorem box30493_2_gram17_left_eq : splitChild? row30493Orientation.signs box30493_2_gram17_run0 0 0 2 3 (68949903311974) false = box30493_2_gram17_left := by decide +kernel

private def box30493_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram17_run0 0 0 2 3 (68949903311974) true).map Grid.toRows)
private def box30493_2_gram17_right : Option (Grid 12) := box30493_2_gram17_rightRows.map Grid.ofRows
private theorem box30493_2_gram17_right_eq : splitChild? row30493Orientation.signs box30493_2_gram17_run0 0 0 2 3 (68949903311974) true = box30493_2_gram17_right := by decide +kernel

private def box30493_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram17_left.bind (run row30493Orientation.signs 32 0x92844283849243929832428084bab4969286b975b95398539732b860b5608650641042109286b375b07580739863956387538653825363526052753270325032423140313120))).map Grid.toRows)
private def box30493_2_gram18_run0 : Option (Grid 12) := box30493_2_gram18_run0Rows.map Grid.ofRows
private theorem box30493_2_gram18_run0_eq : (box30493_2_gram17_left.bind (run row30493Orientation.signs 32 0x92844283849243929832428084bab4969286b975b95398539732b860b5608650641042109286b375b07580739863956387538653825363526052753270325032423140313120)) = box30493_2_gram18_run0 := by decide +kernel

private def box30493_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram18_run0.bind (run row30493Orientation.signs 3 0x928442838492))).map Grid.toRows)
private def box30493_2_gram18_run32 : Option (Grid 12) := box30493_2_gram18_run32Rows.map Grid.ofRows
private theorem box30493_2_gram18_run32_eq : (box30493_2_gram18_run0.bind (run row30493Orientation.signs 3 0x928442838492)) = box30493_2_gram18_run32 := by decide +kernel

private theorem box30493_2_gram18_run : box30493_2_gram17_left.bind (run row30493Orientation.signs 35 0x92844283849243929832428084bab4969286b975b95398539732b860b5608650641042109286b375b07580739863956387538653825363526052753270325032423140313120) = box30493_2_gram18_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x92844283849243929832428084bab4969286b975b95398539732b860b5608650641042109286b375b07580739863956387538653825363526052753270325032423140313120 box30493_2_gram18_run0_eq (box30493_2_gram18_run32_eq)

def box30493_2_gram18 : Tree 12 := .close 35 0x92844283849243929832428084bab4969286b975b95398539732b860b5608650641042109286b375b07580739863956387538653825363526052753270325032423140313120
private theorem box30493_2_gram18_checked : box30493_2_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram18_run (by decide +kernel)

private def box30493_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram17_right.bind (run row30493Orientation.signs 20 0xb0a8b075a061a6b0a680b860b56086506150b075a083807387536052753270325032a04140313120))).map Grid.toRows)
private def box30493_2_gram19_run0 : Option (Grid 12) := box30493_2_gram19_run0Rows.map Grid.ofRows
private theorem box30493_2_gram19_run0_eq : (box30493_2_gram17_right.bind (run row30493Orientation.signs 20 0xb0a8b075a061a6b0a680b860b56086506150b075a083807387536052753270325032a04140313120)) = box30493_2_gram19_run0 := by decide +kernel

private theorem box30493_2_gram19_run : box30493_2_gram17_right.bind (run row30493Orientation.signs 20 0xb0a8b075a061a6b0a680b860b56086506150b075a083807387536052753270325032a04140313120) = box30493_2_gram19_run0 :=
  box30493_2_gram19_run0_eq

def box30493_2_gram19 : Tree 12 := .close 20 0xb0a8b075a061a6b0a680b860b56086506150b075a083807387536052753270325032a04140313120
private theorem box30493_2_gram19_checked : box30493_2_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram19_run (by decide +kernel)

def box30493_2_gram17 : Tree 12 := .split 29 0xb560a3b8b075a1b3b860b560b160a3b8b375b075b860b560b075b1537532b560b375b07575627632865076503120807387532153635260525032 2 3 (68949903311974) box30493_2_gram18 box30493_2_gram19
private theorem box30493_2_gram17_checked : box30493_2_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram17_run box30493_2_gram17_left_eq box30493_2_gram17_right_eq box30493_2_gram18_checked box30493_2_gram19_checked

private def box30493_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram16_right.bind (run row30493Orientation.signs 13 0x92869853b860b075807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_2_gram20_run0 : Option (Grid 12) := box30493_2_gram20_run0Rows.map Grid.ofRows
private theorem box30493_2_gram20_run0_eq : (box30493_2_gram16_right.bind (run row30493Orientation.signs 13 0x92869853b860b075807395638753865382536352605275325032)) = box30493_2_gram20_run0 := by decide +kernel

private theorem box30493_2_gram20_run : box30493_2_gram16_right.bind (run row30493Orientation.signs 13 0x92869853b860b075807395638753865382536352605275325032) = box30493_2_gram20_run0 :=
  box30493_2_gram20_run0_eq

private def box30493_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram20_run0 0 0 2 3 (68949903311974) false).map Grid.toRows)
private def box30493_2_gram20_left : Option (Grid 12) := box30493_2_gram20_leftRows.map Grid.ofRows
private theorem box30493_2_gram20_left_eq : splitChild? row30493Orientation.signs box30493_2_gram20_run0 0 0 2 3 (68949903311974) false = box30493_2_gram20_left := by decide +kernel

private def box30493_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram20_run0 0 0 2 3 (68949903311974) true).map Grid.toRows)
private def box30493_2_gram20_right : Option (Grid 12) := box30493_2_gram20_rightRows.map Grid.ofRows
private theorem box30493_2_gram20_right_eq : splitChild? row30493Orientation.signs box30493_2_gram20_run0 0 0 2 3 (68949903311974) true = box30493_2_gram20_right := by decide +kernel

private def box30493_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram20_left.bind (run row30493Orientation.signs 32 0x81baa185b175a194a5b38173a953a581b5607120312081baa3b8a185b3759175b075a5b3b860b560b160816021507120a3b8b896b975b375b075807395639853875386536352605297329532753270325032))).map Grid.toRows)
private def box30493_2_gram21_run0 : Option (Grid 12) := box30493_2_gram21_run0Rows.map Grid.ofRows
private theorem box30493_2_gram21_run0_eq : (box30493_2_gram20_left.bind (run row30493Orientation.signs 32 0x81baa185b175a194a5b38173a953a581b5607120312081baa3b8a185b3759175b075a5b3b860b560b160816021507120a3b8b896b975b375b075807395639853875386536352605297329532753270325032)) = box30493_2_gram21_run0 := by decide +kernel

private def box30493_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram21_run0.bind (run row30493Orientation.signs 9 0x81baa185b175a194a5b38173a953a581b560))).map Grid.toRows)
private def box30493_2_gram21_run32 : Option (Grid 12) := box30493_2_gram21_run32Rows.map Grid.ofRows
private theorem box30493_2_gram21_run32_eq : (box30493_2_gram21_run0.bind (run row30493Orientation.signs 9 0x81baa185b175a194a5b38173a953a581b560)) = box30493_2_gram21_run32 := by decide +kernel

private theorem box30493_2_gram21_run : box30493_2_gram20_left.bind (run row30493Orientation.signs 41 0x81baa185b175a194a5b38173a953a581b5607120312081baa3b8a185b3759175b075a5b3b860b560b160816021507120a3b8b896b975b375b075807395639853875386536352605297329532753270325032) = box30493_2_gram21_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81baa185b175a194a5b38173a953a581b5607120312081baa3b8a185b3759175b075a5b3b860b560b160816021507120a3b8b896b975b375b075807395639853875386536352605297329532753270325032 box30493_2_gram21_run0_eq (box30493_2_gram21_run32_eq)

def box30493_2_gram21 : Tree 12 := .close 41 0x81baa185b175a194a5b38173a953a581b5607120312081baa3b8a185b3759175b075a5b3b860b560b160816021507120a3b8b896b975b375b075807395639853875386536352605297329532753270325032
private theorem box30493_2_gram21_checked : box30493_2_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram21_run (by decide +kernel)

private def box30493_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram20_right.bind (run row30493Orientation.signs 30 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b075a5b3b860b560b1608160a3b8b375b07580738653215363526052753270325032))).map Grid.toRows)
private def box30493_2_gram22_run0 : Option (Grid 12) := box30493_2_gram22_run0Rows.map Grid.ofRows
private theorem box30493_2_gram22_run0_eq : (box30493_2_gram20_right.bind (run row30493Orientation.signs 30 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b075a5b3b860b560b1608160a3b8b375b07580738653215363526052753270325032)) = box30493_2_gram22_run0 := by decide +kernel

private theorem box30493_2_gram22_run : box30493_2_gram20_right.bind (run row30493Orientation.signs 30 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b075a5b3b860b560b1608160a3b8b375b07580738653215363526052753270325032) = box30493_2_gram22_run0 :=
  box30493_2_gram22_run0_eq

def box30493_2_gram22 : Tree 12 := .close 30 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b075a5b3b860b560b1608160a3b8b375b07580738653215363526052753270325032
private theorem box30493_2_gram22_checked : box30493_2_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram22_run (by decide +kernel)

def box30493_2_gram20 : Tree 12 := .split 13 0x92869853b860b075807395638753865382536352605275325032 2 3 (68949903311974) box30493_2_gram21 box30493_2_gram22
private theorem box30493_2_gram20_checked : box30493_2_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram20_run box30493_2_gram20_left_eq box30493_2_gram20_right_eq box30493_2_gram21_checked box30493_2_gram22_checked

def box30493_2_gram16 : Tree 12 := .split 5 0xb360b075873270325032 3 5 (-118426847420270) box30493_2_gram17 box30493_2_gram20
private theorem box30493_2_gram16_checked : box30493_2_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram16_run box30493_2_gram16_left_eq box30493_2_gram16_right_eq box30493_2_gram17_checked box30493_2_gram20_checked

private def box30493_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram15_right.bind (run row30493Orientation.signs 9 0xb360765071203120b0752153953270325032))).map Grid.toRows)
private def box30493_2_gram23_run0 : Option (Grid 12) := box30493_2_gram23_run0Rows.map Grid.ofRows
private theorem box30493_2_gram23_run0_eq : (box30493_2_gram15_right.bind (run row30493Orientation.signs 9 0xb360765071203120b0752153953270325032)) = box30493_2_gram23_run0 := by decide +kernel

private theorem box30493_2_gram23_run : box30493_2_gram15_right.bind (run row30493Orientation.signs 9 0xb360765071203120b0752153953270325032) = box30493_2_gram23_run0 :=
  box30493_2_gram23_run0_eq

private def box30493_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram23_run0 0 0 3 5 (-118426847420270) false).map Grid.toRows)
private def box30493_2_gram23_left : Option (Grid 12) := box30493_2_gram23_leftRows.map Grid.ofRows
private theorem box30493_2_gram23_left_eq : splitChild? row30493Orientation.signs box30493_2_gram23_run0 0 0 3 5 (-118426847420270) false = box30493_2_gram23_left := by decide +kernel

private def box30493_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram23_run0 0 0 3 5 (-118426847420270) true).map Grid.toRows)
private def box30493_2_gram23_right : Option (Grid 12) := box30493_2_gram23_rightRows.map Grid.ofRows
private theorem box30493_2_gram23_right_eq : splitChild? row30493Orientation.signs box30493_2_gram23_run0 0 0 3 5 (-118426847420270) true = box30493_2_gram23_right := by decide +kernel

private def box30493_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram23_left.bind (run row30493Orientation.signs 32 0xb386b3856385b375756276b186b0b8a0b560b1a4a083b061a041b410a3b8b375b075b1a4a1b3b153b860b560b1608650b450a3b8b375b07554715061743140317421b860b56086504210b07543926072756261527632506163514231403131205493807387537153615321536352953250327531))).map Grid.toRows)
private def box30493_2_gram24_run0 : Option (Grid 12) := box30493_2_gram24_run0Rows.map Grid.ofRows
private theorem box30493_2_gram24_run0_eq : (box30493_2_gram23_left.bind (run row30493Orientation.signs 32 0xb386b3856385b375756276b186b0b8a0b560b1a4a083b061a041b410a3b8b375b075b1a4a1b3b153b860b560b1608650b450a3b8b375b07554715061743140317421b860b56086504210b07543926072756261527632506163514231403131205493807387537153615321536352953250327531)) = box30493_2_gram24_run0 := by decide +kernel

private def box30493_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram24_run0.bind (run row30493Orientation.signs 26 0xb386b3856385b375756276b186b0b8a0b560b1a4a083b061a041b410a3b8b375b075b1a4a1b3b153b860b560b1608650b450a3b8))).map Grid.toRows)
private def box30493_2_gram24_run32 : Option (Grid 12) := box30493_2_gram24_run32Rows.map Grid.ofRows
private theorem box30493_2_gram24_run32_eq : (box30493_2_gram24_run0.bind (run row30493Orientation.signs 26 0xb386b3856385b375756276b186b0b8a0b560b1a4a083b061a041b410a3b8b375b075b1a4a1b3b153b860b560b1608650b450a3b8)) = box30493_2_gram24_run32 := by decide +kernel

private theorem box30493_2_gram24_run : box30493_2_gram23_left.bind (run row30493Orientation.signs 58 0xb386b3856385b375756276b186b0b8a0b560b1a4a083b061a041b410a3b8b375b075b1a4a1b3b153b860b560b1608650b450a3b8b375b07554715061743140317421b860b56086504210b07543926072756261527632506163514231403131205493807387537153615321536352953250327531) = box30493_2_gram24_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0xb386b3856385b375756276b186b0b8a0b560b1a4a083b061a041b410a3b8b375b075b1a4a1b3b153b860b560b1608650b450a3b8b375b07554715061743140317421b860b56086504210b07543926072756261527632506163514231403131205493807387537153615321536352953250327531 box30493_2_gram24_run0_eq (box30493_2_gram24_run32_eq)

def box30493_2_gram24 : Tree 12 := .close 58 0xb386b3856385b375756276b186b0b8a0b560b1a4a083b061a041b410a3b8b375b075b1a4a1b3b153b860b560b1608650b450a3b8b375b07554715061743140317421b860b56086504210b07543926072756261527632506163514231403131205493807387537153615321536352953250327531
private theorem box30493_2_gram24_checked : box30493_2_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram24_run (by decide +kernel)

private def box30493_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram23_right.bind (run row30493Orientation.signs 2 0x87536352))).map Grid.toRows)
private def box30493_2_gram25_run0 : Option (Grid 12) := box30493_2_gram25_run0Rows.map Grid.ofRows
private theorem box30493_2_gram25_run0_eq : (box30493_2_gram23_right.bind (run row30493Orientation.signs 2 0x87536352)) = box30493_2_gram25_run0 := by decide +kernel

private theorem box30493_2_gram25_run : box30493_2_gram23_right.bind (run row30493Orientation.signs 2 0x87536352) = box30493_2_gram25_run0 :=
  box30493_2_gram25_run0_eq

private def box30493_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram25_run0 0 0 2 3 (80771319620438) false).map Grid.toRows)
private def box30493_2_gram25_left : Option (Grid 12) := box30493_2_gram25_leftRows.map Grid.ofRows
private theorem box30493_2_gram25_left_eq : splitChild? row30493Orientation.signs box30493_2_gram25_run0 0 0 2 3 (80771319620438) false = box30493_2_gram25_left := by decide +kernel

private def box30493_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram25_run0 0 0 2 3 (80771319620438) true).map Grid.toRows)
private def box30493_2_gram25_right : Option (Grid 12) := box30493_2_gram25_rightRows.map Grid.ofRows
private theorem box30493_2_gram25_right_eq : splitChild? row30493Orientation.signs box30493_2_gram25_run0 0 0 2 3 (80771319620438) true = box30493_2_gram25_right := by decide +kernel

private def box30493_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram25_left.bind (run row30493Orientation.signs 30 0x54838492439243825481428084bab49692868173b9539853b860b560865064104210b375b07580739563825363526052753270325032423140313120))).map Grid.toRows)
private def box30493_2_gram26_run0 : Option (Grid 12) := box30493_2_gram26_run0Rows.map Grid.ofRows
private theorem box30493_2_gram26_run0_eq : (box30493_2_gram25_left.bind (run row30493Orientation.signs 30 0x54838492439243825481428084bab49692868173b9539853b860b560865064104210b375b07580739563825363526052753270325032423140313120)) = box30493_2_gram26_run0 := by decide +kernel

private theorem box30493_2_gram26_run : box30493_2_gram25_left.bind (run row30493Orientation.signs 30 0x54838492439243825481428084bab49692868173b9539853b860b560865064104210b375b07580739563825363526052753270325032423140313120) = box30493_2_gram26_run0 :=
  box30493_2_gram26_run0_eq

def box30493_2_gram26 : Tree 12 := .close 30 0x54838492439243825481428084bab49692868173b9539853b860b560865064104210b375b07580739563825363526052753270325032423140313120
private theorem box30493_2_gram26_checked : box30493_2_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram26_run (by decide +kernel)

private def box30493_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram25_right.bind (run row30493Orientation.signs 32 0xb065b5a4a58454818451b41084ba81baa185b075b1a4a5b3a1b3b153b860b560b1608160b450a3b85496b375b0758173875361536072763275324031b860b560865031206410b07580732153756263526052763295327032503240313120))).map Grid.toRows)
private def box30493_2_gram27_run0 : Option (Grid 12) := box30493_2_gram27_run0Rows.map Grid.ofRows
private theorem box30493_2_gram27_run0_eq : (box30493_2_gram25_right.bind (run row30493Orientation.signs 32 0xb065b5a4a58454818451b41084ba81baa185b075b1a4a5b3a1b3b153b860b560b1608160b450a3b85496b375b0758173875361536072763275324031b860b560865031206410b07580732153756263526052763295327032503240313120)) = box30493_2_gram27_run0 := by decide +kernel

private def box30493_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram27_run0.bind (run row30493Orientation.signs 15 0xb065b5a4a58454818451b41084ba81baa185b075b1a4a5b3a1b3b153b860))).map Grid.toRows)
private def box30493_2_gram27_run32 : Option (Grid 12) := box30493_2_gram27_run32Rows.map Grid.ofRows
private theorem box30493_2_gram27_run32_eq : (box30493_2_gram27_run0.bind (run row30493Orientation.signs 15 0xb065b5a4a58454818451b41084ba81baa185b075b1a4a5b3a1b3b153b860)) = box30493_2_gram27_run32 := by decide +kernel

private theorem box30493_2_gram27_run : box30493_2_gram25_right.bind (run row30493Orientation.signs 47 0xb065b5a4a58454818451b41084ba81baa185b075b1a4a5b3a1b3b153b860b560b1608160b450a3b85496b375b0758173875361536072763275324031b860b560865031206410b07580732153756263526052763295327032503240313120) = box30493_2_gram27_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0xb065b5a4a58454818451b41084ba81baa185b075b1a4a5b3a1b3b153b860b560b1608160b450a3b85496b375b0758173875361536072763275324031b860b560865031206410b07580732153756263526052763295327032503240313120 box30493_2_gram27_run0_eq (box30493_2_gram27_run32_eq)

def box30493_2_gram27 : Tree 12 := .close 47 0xb065b5a4a58454818451b41084ba81baa185b075b1a4a5b3a1b3b153b860b560b1608160b450a3b85496b375b0758173875361536072763275324031b860b560865031206410b07580732153756263526052763295327032503240313120
private theorem box30493_2_gram27_checked : box30493_2_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram27_run (by decide +kernel)

def box30493_2_gram25 : Tree 12 := .split 2 0x87536352 2 3 (80771319620438) box30493_2_gram26 box30493_2_gram27
private theorem box30493_2_gram25_checked : box30493_2_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram25_run box30493_2_gram25_left_eq box30493_2_gram25_right_eq box30493_2_gram26_checked box30493_2_gram27_checked

def box30493_2_gram23 : Tree 12 := .split 9 0xb360765071203120b0752153953270325032 3 5 (-118426847420270) box30493_2_gram24 box30493_2_gram25
private theorem box30493_2_gram23_checked : box30493_2_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram23_run box30493_2_gram23_left_eq box30493_2_gram23_right_eq box30493_2_gram24_checked box30493_2_gram25_checked

def box30493_2_gram15 : Tree 12 := .split 0 0x0 2 3 (74860611466206) box30493_2_gram16 box30493_2_gram23
private theorem box30493_2_gram15_checked : box30493_2_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram15_run box30493_2_gram15_left_eq box30493_2_gram15_right_eq box30493_2_gram16_checked box30493_2_gram23_checked

def box30493_2_gram11 : Tree 12 := .split 2 0x87929832 3 5 (-126528834448940) box30493_2_gram12 box30493_2_gram15
private theorem box30493_2_gram11_checked : box30493_2_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram11_run box30493_2_gram11_left_eq box30493_2_gram11_right_eq box30493_2_gram12_checked box30493_2_gram15_checked

private def box30493_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram10_right.bind (run row30493Orientation.signs 12 0x439261526351423140317120312021538792983295327032))).map Grid.toRows)
private def box30493_2_gram28_run0 : Option (Grid 12) := box30493_2_gram28_run0Rows.map Grid.ofRows
private theorem box30493_2_gram28_run0_eq : (box30493_2_gram10_right.bind (run row30493Orientation.signs 12 0x439261526351423140317120312021538792983295327032)) = box30493_2_gram28_run0 := by decide +kernel

private theorem box30493_2_gram28_run : box30493_2_gram10_right.bind (run row30493Orientation.signs 12 0x439261526351423140317120312021538792983295327032) = box30493_2_gram28_run0 :=
  box30493_2_gram28_run0_eq

private def box30493_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram28_run0 0 0 3 5 (-126528834448940) false).map Grid.toRows)
private def box30493_2_gram28_left : Option (Grid 12) := box30493_2_gram28_leftRows.map Grid.ofRows
private theorem box30493_2_gram28_left_eq : splitChild? row30493Orientation.signs box30493_2_gram28_run0 0 0 3 5 (-126528834448940) false = box30493_2_gram28_left := by decide +kernel

private def box30493_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram28_run0 0 0 3 5 (-126528834448940) true).map Grid.toRows)
private def box30493_2_gram28_right : Option (Grid 12) := box30493_2_gram28_rightRows.map Grid.ofRows
private theorem box30493_2_gram28_right_eq : splitChild? row30493Orientation.signs box30493_2_gram28_run0 0 0 3 5 (-126528834448940) true = box30493_2_gram28_right := by decide +kernel

private def box30493_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram28_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_2_gram29_run0 : Option (Grid 12) := box30493_2_gram29_run0Rows.map Grid.ofRows
private theorem box30493_2_gram29_run0_eq : (box30493_2_gram28_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_2_gram29_run0 := by decide +kernel

private theorem box30493_2_gram29_run : box30493_2_gram28_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_2_gram29_run0 :=
  box30493_2_gram29_run0_eq

def box30493_2_gram29 : Tree 12 := .close 1 0x5032
private theorem box30493_2_gram29_checked : box30493_2_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram29_run (by decide +kernel)

private def box30493_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram28_right.bind (run row30493Orientation.signs 6 0x549664106072763171536352))).map Grid.toRows)
private def box30493_2_gram30_run0 : Option (Grid 12) := box30493_2_gram30_run0Rows.map Grid.ofRows
private theorem box30493_2_gram30_run0_eq : (box30493_2_gram28_right.bind (run row30493Orientation.signs 6 0x549664106072763171536352)) = box30493_2_gram30_run0 := by decide +kernel

private theorem box30493_2_gram30_run : box30493_2_gram28_right.bind (run row30493Orientation.signs 6 0x549664106072763171536352) = box30493_2_gram30_run0 :=
  box30493_2_gram30_run0_eq

private def box30493_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram30_run0 0 0 2 3 (98503444083134) false).map Grid.toRows)
private def box30493_2_gram30_left : Option (Grid 12) := box30493_2_gram30_leftRows.map Grid.ofRows
private theorem box30493_2_gram30_left_eq : splitChild? row30493Orientation.signs box30493_2_gram30_run0 0 0 2 3 (98503444083134) false = box30493_2_gram30_left := by decide +kernel

private def box30493_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram30_run0 0 0 2 3 (98503444083134) true).map Grid.toRows)
private def box30493_2_gram30_right : Option (Grid 12) := box30493_2_gram30_rightRows.map Grid.ofRows
private theorem box30493_2_gram30_right_eq : splitChild? row30493Orientation.signs box30493_2_gram30_run0 0 0 2 3 (98503444083134) true = box30493_2_gram30_right := by decide +kernel

private def box30493_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram30_left.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b371b361a341b560b1604385b075b1a4a1845084b054b4805480b860b560845084ba5497b475b07560727562547176317431b860b560816086507450743071204310b0758073875343926072756263527632703250326351423140313120))).map Grid.toRows)
private def box30493_2_gram31_run0 : Option (Grid 12) := box30493_2_gram31_run0Rows.map Grid.ofRows
private theorem box30493_2_gram31_run0_eq : (box30493_2_gram30_left.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b371b361a341b560b1604385b075b1a4a1845084b054b4805480b860b560845084ba5497b475b07560727562547176317431b860b560816086507450743071204310b0758073875343926072756263527632703250326351423140313120)) = box30493_2_gram31_run0 := by decide +kernel

private def box30493_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram31_run0.bind (run row30493Orientation.signs 18 0xb5a3a583a3b1b371b361a341b560b1604385b075b1a4a1845084b054b4805480b860b560))).map Grid.toRows)
private def box30493_2_gram31_run32 : Option (Grid 12) := box30493_2_gram31_run32Rows.map Grid.ofRows
private theorem box30493_2_gram31_run32_eq : (box30493_2_gram31_run0.bind (run row30493Orientation.signs 18 0xb5a3a583a3b1b371b361a341b560b1604385b075b1a4a1845084b054b4805480b860b560)) = box30493_2_gram31_run32 := by decide +kernel

private theorem box30493_2_gram31_run : box30493_2_gram30_left.bind (run row30493Orientation.signs 50 0xb5a3a583a3b1b371b361a341b560b1604385b075b1a4a1845084b054b4805480b860b560845084ba5497b475b07560727562547176317431b860b560816086507450743071204310b0758073875343926072756263527632703250326351423140313120) = box30493_2_gram31_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xb5a3a583a3b1b371b361a341b560b1604385b075b1a4a1845084b054b4805480b860b560845084ba5497b475b07560727562547176317431b860b560816086507450743071204310b0758073875343926072756263527632703250326351423140313120 box30493_2_gram31_run0_eq (box30493_2_gram31_run32_eq)

def box30493_2_gram31 : Tree 12 := .close 50 0xb5a3a583a3b1b371b361a341b560b1604385b075b1a4a1845084b054b4805480b860b560845084ba5497b475b07560727562547176317431b860b560816086507450743071204310b0758073875343926072756263527632703250326351423140313120
private theorem box30493_2_gram31_checked : box30493_2_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram31_run (by decide +kernel)

private def box30493_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram30_right.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_2_gram32_run0 : Option (Grid 12) := box30493_2_gram32_run0Rows.map Grid.ofRows
private theorem box30493_2_gram32_run0_eq : (box30493_2_gram30_right.bind (run row30493Orientation.signs 1 0x5032)) = box30493_2_gram32_run0 := by decide +kernel

private theorem box30493_2_gram32_run : box30493_2_gram30_right.bind (run row30493Orientation.signs 1 0x5032) = box30493_2_gram32_run0 :=
  box30493_2_gram32_run0_eq

def box30493_2_gram32 : Tree 12 := .close 1 0x5032
private theorem box30493_2_gram32_checked : box30493_2_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram32_run (by decide +kernel)

def box30493_2_gram30 : Tree 12 := .split 6 0x549664106072763171536352 2 3 (98503444083134) box30493_2_gram31 box30493_2_gram32
private theorem box30493_2_gram30_checked : box30493_2_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram30_run box30493_2_gram30_left_eq box30493_2_gram30_right_eq box30493_2_gram31_checked box30493_2_gram32_checked

def box30493_2_gram28 : Tree 12 := .split 12 0x439261526351423140317120312021538792983295327032 3 5 (-126528834448940) box30493_2_gram29 box30493_2_gram30
private theorem box30493_2_gram28_checked : box30493_2_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram28_run box30493_2_gram28_left_eq box30493_2_gram28_right_eq box30493_2_gram29_checked box30493_2_gram30_checked

def box30493_2_gram10 : Tree 12 := .split 0 0x0 2 3 (86682027774670) box30493_2_gram11 box30493_2_gram28
private theorem box30493_2_gram10_checked : box30493_2_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram10_run box30493_2_gram10_left_eq box30493_2_gram10_right_eq box30493_2_gram11_checked box30493_2_gram28_checked

def box30493_2_gram8 : Tree 12 := .split 1 0x2153 3 5 (-142732808506281) box30493_2_gram9 box30493_2_gram10
private theorem box30493_2_gram8_checked : box30493_2_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram8_run box30493_2_gram8_left_eq box30493_2_gram8_right_eq box30493_2_gram9_checked box30493_2_gram10_checked

def box30493_2_gram2 : Tree 12 := .split 0 0x0 2 3 (63039195157742) box30493_2_gram3 box30493_2_gram8
theorem box30493_2_gram2_checked : box30493_2_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram2_run box30493_2_gram2_left_eq box30493_2_gram2_right_eq box30493_2_gram3_checked box30493_2_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
