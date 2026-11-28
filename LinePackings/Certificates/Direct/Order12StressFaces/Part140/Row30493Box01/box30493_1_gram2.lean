module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_1_gram2_run : box30493_1_gram1_left.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram1_left :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram1_left

private def box30493_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram1_left 0 0 2 3 (62142239410324) false).map Grid.toRows)
private def box30493_1_gram2_left : Option (Grid 12) := box30493_1_gram2_leftRows.map Grid.ofRows
private theorem box30493_1_gram2_left_eq : splitChild? row30493Orientation.signs box30493_1_gram1_left 0 0 2 3 (62142239410324) false = box30493_1_gram2_left := by decide +kernel

private def box30493_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram1_left 0 0 2 3 (62142239410324) true).map Grid.toRows)
private def box30493_1_gram2_right : Option (Grid 12) := box30493_1_gram2_rightRows.map Grid.ofRows
private theorem box30493_1_gram2_right_eq : splitChild? row30493Orientation.signs box30493_1_gram1_left 0 0 2 3 (62142239410324) true = box30493_1_gram2_right := by decide +kernel

private def box30493_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram2_left.bind (run row30493Orientation.signs 12 0x703232707032327021507032503232707032327087207032))).map Grid.toRows)
private def box30493_1_gram3_run0 : Option (Grid 12) := box30493_1_gram3_run0Rows.map Grid.ofRows
private theorem box30493_1_gram3_run0_eq : (box30493_1_gram2_left.bind (run row30493Orientation.signs 12 0x703232707032327021507032503232707032327087207032)) = box30493_1_gram3_run0 := by decide +kernel

private theorem box30493_1_gram3_run : box30493_1_gram2_left.bind (run row30493Orientation.signs 12 0x703232707032327021507032503232707032327087207032) = box30493_1_gram3_run0 :=
  box30493_1_gram3_run0_eq

private def box30493_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram3_run0 0 0 3 5 (-131928359011558) false).map Grid.toRows)
private def box30493_1_gram3_left : Option (Grid 12) := box30493_1_gram3_leftRows.map Grid.ofRows
private theorem box30493_1_gram3_left_eq : splitChild? row30493Orientation.signs box30493_1_gram3_run0 0 0 3 5 (-131928359011558) false = box30493_1_gram3_left := by decide +kernel

private def box30493_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram3_run0 0 0 3 5 (-131928359011558) true).map Grid.toRows)
private def box30493_1_gram3_right : Option (Grid 12) := box30493_1_gram3_rightRows.map Grid.ofRows
private theorem box30493_1_gram3_right_eq : splitChild? row30493Orientation.signs box30493_1_gram3_run0 0 0 3 5 (-131928359011558) true = box30493_1_gram3_right := by decide +kernel

private def box30493_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram3_left.bind (run row30493Orientation.signs 32 0x853181ba31baa3b8b375a1b38173756276326351b860b560b360b16086507650a3b8b375b1753175b075807387536072756287327632703250325371506163513270b860b560b36086507650615071203175b0758073715321536052873250325371753171203120))).map Grid.toRows)
private def box30493_1_gram4_run0 : Option (Grid 12) := box30493_1_gram4_run0Rows.map Grid.ofRows
private theorem box30493_1_gram4_run0_eq : (box30493_1_gram3_left.bind (run row30493Orientation.signs 32 0x853181ba31baa3b8b375a1b38173756276326351b860b560b360b16086507650a3b8b375b1753175b075807387536072756287327632703250325371506163513270b860b560b36086507650615071203175b0758073715321536052873250325371753171203120)) = box30493_1_gram4_run0 := by decide +kernel

private def box30493_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram4_run0.bind (run row30493Orientation.signs 20 0x853181ba31baa3b8b375a1b38173756276326351b860b560b360b16086507650a3b8b375b1753175))).map Grid.toRows)
private def box30493_1_gram4_run32 : Option (Grid 12) := box30493_1_gram4_run32Rows.map Grid.ofRows
private theorem box30493_1_gram4_run32_eq : (box30493_1_gram4_run0.bind (run row30493Orientation.signs 20 0x853181ba31baa3b8b375a1b38173756276326351b860b560b360b16086507650a3b8b375b1753175)) = box30493_1_gram4_run32 := by decide +kernel

private theorem box30493_1_gram4_run : box30493_1_gram3_left.bind (run row30493Orientation.signs 52 0x853181ba31baa3b8b375a1b38173756276326351b860b560b360b16086507650a3b8b375b1753175b075807387536072756287327632703250325371506163513270b860b560b36086507650615071203175b0758073715321536052873250325371753171203120) = box30493_1_gram4_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x853181ba31baa3b8b375a1b38173756276326351b860b560b360b16086507650a3b8b375b1753175b075807387536072756287327632703250325371506163513270b860b560b36086507650615071203175b0758073715321536052873250325371753171203120 box30493_1_gram4_run0_eq (box30493_1_gram4_run32_eq)

def box30493_1_gram4 : Tree 12 := .close 52 0x853181ba31baa3b8b375a1b38173756276326351b860b560b360b16086507650a3b8b375b1753175b075807387536072756287327632703250325371506163513270b860b560b36086507650615071203175b0758073715321536052873250325371753171203120
private theorem box30493_1_gram4_checked : box30493_1_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram4_run (by decide +kernel)

private def box30493_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram3_right.bind (run row30493Orientation.signs 32 0xb07550323270b860b560865071209286b07580736052983287327532703250323270b5608650703250323270b075703250323270b560b075807395638253b3626352605287327532703250323270))).map Grid.toRows)
private def box30493_1_gram5_run0 : Option (Grid 12) := box30493_1_gram5_run0Rows.map Grid.ofRows
private theorem box30493_1_gram5_run0_eq : (box30493_1_gram3_right.bind (run row30493Orientation.signs 32 0xb07550323270b860b560865071209286b07580736052983287327532703250323270b5608650703250323270b075703250323270b560b075807395638253b3626352605287327532703250323270)) = box30493_1_gram5_run0 := by decide +kernel

private def box30493_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram5_run0.bind (run row30493Orientation.signs 7 0xb07550323270b860b56086507120))).map Grid.toRows)
private def box30493_1_gram5_run32 : Option (Grid 12) := box30493_1_gram5_run32Rows.map Grid.ofRows
private theorem box30493_1_gram5_run32_eq : (box30493_1_gram5_run0.bind (run row30493Orientation.signs 7 0xb07550323270b860b56086507120)) = box30493_1_gram5_run32 := by decide +kernel

private theorem box30493_1_gram5_run : box30493_1_gram3_right.bind (run row30493Orientation.signs 39 0xb07550323270b860b560865071209286b07580736052983287327532703250323270b5608650703250323270b075703250323270b560b075807395638253b3626352605287327532703250323270) = box30493_1_gram5_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0xb07550323270b860b560865071209286b07580736052983287327532703250323270b5608650703250323270b075703250323270b560b075807395638253b3626352605287327532703250323270 box30493_1_gram5_run0_eq (box30493_1_gram5_run32_eq)

private def box30493_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram5_run32 0 0 3 5 (-120766051801284) false).map Grid.toRows)
private def box30493_1_gram5_left : Option (Grid 12) := box30493_1_gram5_leftRows.map Grid.ofRows
private theorem box30493_1_gram5_left_eq : splitChild? row30493Orientation.signs box30493_1_gram5_run32 0 0 3 5 (-120766051801284) false = box30493_1_gram5_left := by decide +kernel

private def box30493_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram5_run32 0 0 3 5 (-120766051801284) true).map Grid.toRows)
private def box30493_1_gram5_right : Option (Grid 12) := box30493_1_gram5_rightRows.map Grid.ofRows
private theorem box30493_1_gram5_right_eq : splitChild? row30493Orientation.signs box30493_1_gram5_run32 0 0 3 5 (-120766051801284) true = box30493_1_gram5_right := by decide +kernel

private def box30493_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram5_left.bind (run row30493Orientation.signs 32 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b1753175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560))).map Grid.toRows)
private def box30493_1_gram6_run0 : Option (Grid 12) := box30493_1_gram6_run0Rows.map Grid.ofRows
private theorem box30493_1_gram6_run0_eq : (box30493_1_gram5_left.bind (run row30493Orientation.signs 32 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b1753175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560)) = box30493_1_gram6_run0 := by decide +kernel

private def box30493_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram6_run0.bind (run row30493Orientation.signs 15 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286))).map Grid.toRows)
private def box30493_1_gram6_run32 : Option (Grid 12) := box30493_1_gram6_run32Rows.map Grid.ofRows
private theorem box30493_1_gram6_run32_eq : (box30493_1_gram6_run0.bind (run row30493Orientation.signs 15 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286)) = box30493_1_gram6_run32 := by decide +kernel

private theorem box30493_1_gram6_run : box30493_1_gram5_left.bind (run row30493Orientation.signs 47 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b1753175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560) = box30493_1_gram6_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b1753175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560 box30493_1_gram6_run0_eq (box30493_1_gram6_run32_eq)

def box30493_1_gram6 : Tree 12 := .close 47 0xa185a194a5b38173a95395329132a3b1a581b560b160712081baa3b89286a185b375b1753175b075a5b381739832b860b56081608650615021507120a3b89286b3753175b07580739853875386538253215363526052953275325032b560
private theorem box30493_1_gram6_checked : box30493_1_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram6_run (by decide +kernel)

private def box30493_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram5_right.bind (run row30493Orientation.signs 20 0xa194a1b3a982a3823120a2b3a283b263a3b8b8969286b975b375b175917586538253635295327532))).map Grid.toRows)
private def box30493_1_gram7_run0 : Option (Grid 12) := box30493_1_gram7_run0Rows.map Grid.ofRows
private theorem box30493_1_gram7_run0_eq : (box30493_1_gram5_right.bind (run row30493Orientation.signs 20 0xa194a1b3a982a3823120a2b3a283b263a3b8b8969286b975b375b175917586538253635295327532)) = box30493_1_gram7_run0 := by decide +kernel

private theorem box30493_1_gram7_run : box30493_1_gram5_right.bind (run row30493Orientation.signs 20 0xa194a1b3a982a3823120a2b3a283b263a3b8b8969286b975b375b175917586538253635295327532) = box30493_1_gram7_run0 :=
  box30493_1_gram7_run0_eq

def box30493_1_gram7 : Tree 12 := .close 20 0xa194a1b3a982a3823120a2b3a283b263a3b8b8969286b975b375b175917586538253635295327532
private theorem box30493_1_gram7_checked : box30493_1_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram7_run (by decide +kernel)

def box30493_1_gram5 : Tree 12 := .split 39 0xb07550323270b860b560865071209286b07580736052983287327532703250323270b5608650703250323270b075703250323270b560b075807395638253b3626352605287327532703250323270 3 5 (-120766051801284) box30493_1_gram6 box30493_1_gram7
private theorem box30493_1_gram5_checked : box30493_1_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram5_run box30493_1_gram5_left_eq box30493_1_gram5_right_eq box30493_1_gram6_checked box30493_1_gram7_checked

def box30493_1_gram3 : Tree 12 := .split 12 0x703232707032327021507032503232707032327087207032 3 5 (-131928359011558) box30493_1_gram4 box30493_1_gram5
private theorem box30493_1_gram3_checked : box30493_1_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram3_run box30493_1_gram3_left_eq box30493_1_gram3_right_eq box30493_1_gram4_checked box30493_1_gram5_checked

private def box30493_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram2_right.bind (run row30493Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30493_1_gram8_run0 : Option (Grid 12) := box30493_1_gram8_run0Rows.map Grid.ofRows
private theorem box30493_1_gram8_run0_eq : (box30493_1_gram2_right.bind (run row30493Orientation.signs 1 0x3120)) = box30493_1_gram8_run0 := by decide +kernel

private theorem box30493_1_gram8_run : box30493_1_gram2_right.bind (run row30493Orientation.signs 1 0x3120) = box30493_1_gram8_run0 :=
  box30493_1_gram8_run0_eq

private def box30493_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram8_run0 0 0 3 5 (-143073252190452) false).map Grid.toRows)
private def box30493_1_gram8_left : Option (Grid 12) := box30493_1_gram8_leftRows.map Grid.ofRows
private theorem box30493_1_gram8_left_eq : splitChild? row30493Orientation.signs box30493_1_gram8_run0 0 0 3 5 (-143073252190452) false = box30493_1_gram8_left := by decide +kernel

private def box30493_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram8_run0 0 0 3 5 (-143073252190452) true).map Grid.toRows)
private def box30493_1_gram8_right : Option (Grid 12) := box30493_1_gram8_rightRows.map Grid.ofRows
private theorem box30493_1_gram8_right_eq : splitChild? row30493Orientation.signs box30493_1_gram8_run0 0 0 3 5 (-143073252190452) true = box30493_1_gram8_right := by decide +kernel

private def box30493_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram8_left.bind (run row30493Orientation.signs 2 0x65326351))).map Grid.toRows)
private def box30493_1_gram9_run0 : Option (Grid 12) := box30493_1_gram9_run0Rows.map Grid.ofRows
private theorem box30493_1_gram9_run0_eq : (box30493_1_gram8_left.bind (run row30493Orientation.signs 2 0x65326351)) = box30493_1_gram9_run0 := by decide +kernel

private theorem box30493_1_gram9_run : box30493_1_gram8_left.bind (run row30493Orientation.signs 2 0x65326351) = box30493_1_gram9_run0 :=
  box30493_1_gram9_run0_eq

def box30493_1_gram9 : Tree 12 := .close 2 0x65326351
private theorem box30493_1_gram9_checked : box30493_1_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram9_run (by decide +kernel)

private theorem box30493_1_gram10_run : box30493_1_gram8_right.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram8_right :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram8_right

private def box30493_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram8_right 0 0 2 3 (85872992000666) false).map Grid.toRows)
private def box30493_1_gram10_left : Option (Grid 12) := box30493_1_gram10_leftRows.map Grid.ofRows
private theorem box30493_1_gram10_left_eq : splitChild? row30493Orientation.signs box30493_1_gram8_right 0 0 2 3 (85872992000666) false = box30493_1_gram10_left := by decide +kernel

private def box30493_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram8_right 0 0 2 3 (85872992000666) true).map Grid.toRows)
private def box30493_1_gram10_right : Option (Grid 12) := box30493_1_gram10_rightRows.map Grid.ofRows
private theorem box30493_1_gram10_right_eq : splitChild? row30493Orientation.signs box30493_1_gram8_right 0 0 2 3 (85872992000666) true = box30493_1_gram10_right := by decide +kernel

private def box30493_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram10_left.bind (run row30493Orientation.signs 4 0x8732879298327032))).map Grid.toRows)
private def box30493_1_gram11_run0 : Option (Grid 12) := box30493_1_gram11_run0Rows.map Grid.ofRows
private theorem box30493_1_gram11_run0_eq : (box30493_1_gram10_left.bind (run row30493Orientation.signs 4 0x8732879298327032)) = box30493_1_gram11_run0 := by decide +kernel

private theorem box30493_1_gram11_run : box30493_1_gram10_left.bind (run row30493Orientation.signs 4 0x8732879298327032) = box30493_1_gram11_run0 :=
  box30493_1_gram11_run0_eq

private def box30493_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram11_run0 0 0 3 5 (-126338498390731) false).map Grid.toRows)
private def box30493_1_gram11_left : Option (Grid 12) := box30493_1_gram11_leftRows.map Grid.ofRows
private theorem box30493_1_gram11_left_eq : splitChild? row30493Orientation.signs box30493_1_gram11_run0 0 0 3 5 (-126338498390731) false = box30493_1_gram11_left := by decide +kernel

private def box30493_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram11_run0 0 0 3 5 (-126338498390731) true).map Grid.toRows)
private def box30493_1_gram11_right : Option (Grid 12) := box30493_1_gram11_rightRows.map Grid.ofRows
private theorem box30493_1_gram11_right_eq : splitChild? row30493Orientation.signs box30493_1_gram11_run0 0 0 3 5 (-126338498390731) true = box30493_1_gram11_right := by decide +kernel

private def box30493_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram11_left.bind (run row30493Orientation.signs 13 0x6410605250616152403176503120807387537153215395325032))).map Grid.toRows)
private def box30493_1_gram12_run0 : Option (Grid 12) := box30493_1_gram12_run0Rows.map Grid.ofRows
private theorem box30493_1_gram12_run0_eq : (box30493_1_gram11_left.bind (run row30493Orientation.signs 13 0x6410605250616152403176503120807387537153215395325032)) = box30493_1_gram12_run0 := by decide +kernel

private theorem box30493_1_gram12_run : box30493_1_gram11_left.bind (run row30493Orientation.signs 13 0x6410605250616152403176503120807387537153215395325032) = box30493_1_gram12_run0 :=
  box30493_1_gram12_run0_eq

private def box30493_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram12_run0 0 0 2 3 (74007615705495) false).map Grid.toRows)
private def box30493_1_gram12_left : Option (Grid 12) := box30493_1_gram12_leftRows.map Grid.ofRows
private theorem box30493_1_gram12_left_eq : splitChild? row30493Orientation.signs box30493_1_gram12_run0 0 0 2 3 (74007615705495) false = box30493_1_gram12_left := by decide +kernel

private def box30493_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram12_run0 0 0 2 3 (74007615705495) true).map Grid.toRows)
private def box30493_1_gram12_right : Option (Grid 12) := box30493_1_gram12_rightRows.map Grid.ofRows
private theorem box30493_1_gram12_right_eq : splitChild? row30493Orientation.signs box30493_1_gram12_run0 0 0 2 3 (74007615705495) true = box30493_1_gram12_right := by decide +kernel

private def box30493_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram12_left.bind (run row30493Orientation.signs 32 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b48084bab450b075548184bab860b560b4505496b07581737562b5608160865076507120641043104210b07575626052983287327632703250326351423140313120))).map Grid.toRows)
private def box30493_1_gram13_run0 : Option (Grid 12) := box30493_1_gram13_run0Rows.map Grid.ofRows
private theorem box30493_1_gram13_run0_eq : (box30493_1_gram12_left.bind (run row30493Orientation.signs 32 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b48084bab450b075548184bab860b560b4505496b07581737562b5608160865076507120641043104210b07575626052983287327632703250326351423140313120)) = box30493_1_gram13_run0 := by decide +kernel

private def box30493_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram13_run0.bind (run row30493Orientation.signs 32 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b480))).map Grid.toRows)
private def box30493_1_gram13_run32 : Option (Grid 12) := box30493_1_gram13_run32Rows.map Grid.ofRows
private theorem box30493_1_gram13_run32_eq : (box30493_1_gram13_run0.bind (run row30493Orientation.signs 32 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b480)) = box30493_1_gram13_run32 := by decide +kernel

private def box30493_1_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram13_run32.bind (run row30493Orientation.signs 1 0x5483))).map Grid.toRows)
private def box30493_1_gram13_run64 : Option (Grid 12) := box30493_1_gram13_run64Rows.map Grid.ofRows
private theorem box30493_1_gram13_run64_eq : (box30493_1_gram13_run32.bind (run row30493Orientation.signs 1 0x5483)) = box30493_1_gram13_run64 := by decide +kernel

private theorem box30493_1_gram13_run : box30493_1_gram12_left.bind (run row30493Orientation.signs 65 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b48084bab450b075548184bab860b560b4505496b07581737562b5608160865076507120641043104210b07575626052983287327632703250326351423140313120) = box30493_1_gram13_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b48084bab450b075548184bab860b560b4505496b07581737562b5608160865076507120641043104210b07575626052983287327632703250326351423140313120 box30493_1_gram13_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b480 box30493_1_gram13_run32_eq (box30493_1_gram13_run64_eq))

def box30493_1_gram13 : Tree 12 := .close 65 0x5483439243825480421084ba42984085b47574534382984254717431423174507430421084ba40854382547174314231b860b4507430421084ba408543825481b48084bab450b075548184bab860b560b4505496b07581737562b5608160865076507120641043104210b07575626052983287327632703250326351423140313120
private theorem box30493_1_gram13_checked : box30493_1_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram13_run (by decide +kernel)

private def box30493_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram12_right.bind (run row30493Orientation.signs 32 0x5483438243914251548042808450421084ba91659163615254716351b8608650b45074307120312043105496b0753165807321534392756263526052763295327032503263517431423140313120))).map Grid.toRows)
private def box30493_1_gram14_run0 : Option (Grid 12) := box30493_1_gram14_run0Rows.map Grid.ofRows
private theorem box30493_1_gram14_run0_eq : (box30493_1_gram12_right.bind (run row30493Orientation.signs 32 0x5483438243914251548042808450421084ba91659163615254716351b8608650b45074307120312043105496b0753165807321534392756263526052763295327032503263517431423140313120)) = box30493_1_gram14_run0 := by decide +kernel

private def box30493_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram14_run0.bind (run row30493Orientation.signs 7 0x5483438243914251548042808450))).map Grid.toRows)
private def box30493_1_gram14_run32 : Option (Grid 12) := box30493_1_gram14_run32Rows.map Grid.ofRows
private theorem box30493_1_gram14_run32_eq : (box30493_1_gram14_run0.bind (run row30493Orientation.signs 7 0x5483438243914251548042808450)) = box30493_1_gram14_run32 := by decide +kernel

private theorem box30493_1_gram14_run : box30493_1_gram12_right.bind (run row30493Orientation.signs 39 0x5483438243914251548042808450421084ba91659163615254716351b8608650b45074307120312043105496b0753165807321534392756263526052763295327032503263517431423140313120) = box30493_1_gram14_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x5483438243914251548042808450421084ba91659163615254716351b8608650b45074307120312043105496b0753165807321534392756263526052763295327032503263517431423140313120 box30493_1_gram14_run0_eq (box30493_1_gram14_run32_eq)

def box30493_1_gram14 : Tree 12 := .close 39 0x5483438243914251548042808450421084ba91659163615254716351b8608650b45074307120312043105496b0753165807321534392756263526052763295327032503263517431423140313120
private theorem box30493_1_gram14_checked : box30493_1_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram14_run (by decide +kernel)

def box30493_1_gram12 : Tree 12 := .split 13 0x6410605250616152403176503120807387537153215395325032 2 3 (74007615705495) box30493_1_gram13 box30493_1_gram14
private theorem box30493_1_gram12_checked : box30493_1_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram12_run box30493_1_gram12_left_eq box30493_1_gram12_right_eq box30493_1_gram13_checked box30493_1_gram14_checked

private theorem box30493_1_gram15_run : box30493_1_gram11_right.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram11_right :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram11_right

private def box30493_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram11_right 0 0 2 3 (74007615705495) false).map Grid.toRows)
private def box30493_1_gram15_left : Option (Grid 12) := box30493_1_gram15_leftRows.map Grid.ofRows
private theorem box30493_1_gram15_left_eq : splitChild? row30493Orientation.signs box30493_1_gram11_right 0 0 2 3 (74007615705495) false = box30493_1_gram15_left := by decide +kernel

private def box30493_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram11_right 0 0 2 3 (74007615705495) true).map Grid.toRows)
private def box30493_1_gram15_right : Option (Grid 12) := box30493_1_gram15_rightRows.map Grid.ofRows
private theorem box30493_1_gram15_right_eq : splitChild? row30493Orientation.signs box30493_1_gram11_right 0 0 2 3 (74007615705495) true = box30493_1_gram15_right := by decide +kernel

private def box30493_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram15_left.bind (run row30493Orientation.signs 3 0xb36263527032))).map Grid.toRows)
private def box30493_1_gram16_run0 : Option (Grid 12) := box30493_1_gram16_run0Rows.map Grid.ofRows
private theorem box30493_1_gram16_run0_eq : (box30493_1_gram15_left.bind (run row30493Orientation.signs 3 0xb36263527032)) = box30493_1_gram16_run0 := by decide +kernel

private theorem box30493_1_gram16_run : box30493_1_gram15_left.bind (run row30493Orientation.signs 3 0xb36263527032) = box30493_1_gram16_run0 :=
  box30493_1_gram16_run0_eq

private def box30493_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram16_run0 0 0 3 5 (-117971121490871) false).map Grid.toRows)
private def box30493_1_gram16_left : Option (Grid 12) := box30493_1_gram16_leftRows.map Grid.ofRows
private theorem box30493_1_gram16_left_eq : splitChild? row30493Orientation.signs box30493_1_gram16_run0 0 0 3 5 (-117971121490871) false = box30493_1_gram16_left := by decide +kernel

private def box30493_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram16_run0 0 0 3 5 (-117971121490871) true).map Grid.toRows)
private def box30493_1_gram16_right : Option (Grid 12) := box30493_1_gram16_rightRows.map Grid.ofRows
private theorem box30493_1_gram16_right_eq : splitChild? row30493Orientation.signs box30493_1_gram16_run0 0 0 3 5 (-117971121490871) true = box30493_1_gram16_right := by decide +kernel

private def box30493_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram16_left.bind (run row30493Orientation.signs 21 0xa1b3a3b8b860b560b1608650b375b175b075807387537532756276327650312071532153605295325032))).map Grid.toRows)
private def box30493_1_gram17_run0 : Option (Grid 12) := box30493_1_gram17_run0Rows.map Grid.ofRows
private theorem box30493_1_gram17_run0_eq : (box30493_1_gram16_left.bind (run row30493Orientation.signs 21 0xa1b3a3b8b860b560b1608650b375b175b075807387537532756276327650312071532153605295325032)) = box30493_1_gram17_run0 := by decide +kernel

private theorem box30493_1_gram17_run : box30493_1_gram16_left.bind (run row30493Orientation.signs 21 0xa1b3a3b8b860b560b1608650b375b175b075807387537532756276327650312071532153605295325032) = box30493_1_gram17_run0 :=
  box30493_1_gram17_run0_eq

private def box30493_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram17_run0 0 0 2 3 (68074927557909) false).map Grid.toRows)
private def box30493_1_gram17_left : Option (Grid 12) := box30493_1_gram17_leftRows.map Grid.ofRows
private theorem box30493_1_gram17_left_eq : splitChild? row30493Orientation.signs box30493_1_gram17_run0 0 0 2 3 (68074927557909) false = box30493_1_gram17_left := by decide +kernel

private def box30493_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram17_run0 0 0 2 3 (68074927557909) true).map Grid.toRows)
private def box30493_1_gram17_right : Option (Grid 12) := box30493_1_gram17_rightRows.map Grid.ofRows
private theorem box30493_1_gram17_right_eq : splitChild? row30493Orientation.signs box30493_1_gram17_run0 0 0 2 3 (68074927557909) true = box30493_1_gram17_right := by decide +kernel

private def box30493_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram17_left.bind (run row30493Orientation.signs 32 0x984384924392438298429832428084bab4969286b975983297324231b860b56086502150641042109286b075807398639563875386538253635260527532703250324031))).map Grid.toRows)
private def box30493_1_gram18_run0 : Option (Grid 12) := box30493_1_gram18_run0Rows.map Grid.ofRows
private theorem box30493_1_gram18_run0_eq : (box30493_1_gram17_left.bind (run row30493Orientation.signs 32 0x984384924392438298429832428084bab4969286b975983297324231b860b56086502150641042109286b075807398639563875386538253635260527532703250324031)) = box30493_1_gram18_run0 := by decide +kernel

private def box30493_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram18_run0.bind (run row30493Orientation.signs 2 0x98438492))).map Grid.toRows)
private def box30493_1_gram18_run32 : Option (Grid 12) := box30493_1_gram18_run32Rows.map Grid.ofRows
private theorem box30493_1_gram18_run32_eq : (box30493_1_gram18_run0.bind (run row30493Orientation.signs 2 0x98438492)) = box30493_1_gram18_run32 := by decide +kernel

private theorem box30493_1_gram18_run : box30493_1_gram17_left.bind (run row30493Orientation.signs 34 0x984384924392438298429832428084bab4969286b975983297324231b860b56086502150641042109286b075807398639563875386538253635260527532703250324031) = box30493_1_gram18_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x984384924392438298429832428084bab4969286b975983297324231b860b56086502150641042109286b075807398639563875386538253635260527532703250324031 box30493_1_gram18_run0_eq (box30493_1_gram18_run32_eq)

def box30493_1_gram18 : Tree 12 := .close 34 0x984384924392438298429832428084bab4969286b975983297324231b860b56086502150641042109286b075807398639563875386538253635260527532703250324031
private theorem box30493_1_gram18_checked : box30493_1_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram18_run (by decide +kernel)

private def box30493_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram17_right.bind (run row30493Orientation.signs 17 0xb0a8a061a6b0a680b8608650b075a083807387536052753270325032a04140313120))).map Grid.toRows)
private def box30493_1_gram19_run0 : Option (Grid 12) := box30493_1_gram19_run0Rows.map Grid.ofRows
private theorem box30493_1_gram19_run0_eq : (box30493_1_gram17_right.bind (run row30493Orientation.signs 17 0xb0a8a061a6b0a680b8608650b075a083807387536052753270325032a04140313120)) = box30493_1_gram19_run0 := by decide +kernel

private theorem box30493_1_gram19_run : box30493_1_gram17_right.bind (run row30493Orientation.signs 17 0xb0a8a061a6b0a680b8608650b075a083807387536052753270325032a04140313120) = box30493_1_gram19_run0 :=
  box30493_1_gram19_run0_eq

def box30493_1_gram19 : Tree 12 := .close 17 0xb0a8a061a6b0a680b8608650b075a083807387536052753270325032a04140313120
private theorem box30493_1_gram19_checked : box30493_1_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram19_run (by decide +kernel)

def box30493_1_gram17 : Tree 12 := .split 21 0xa1b3a3b8b860b560b1608650b375b175b075807387537532756276327650312071532153605295325032 2 3 (68074927557909) box30493_1_gram18 box30493_1_gram19
private theorem box30493_1_gram17_checked : box30493_1_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram17_run box30493_1_gram17_left_eq box30493_1_gram17_right_eq box30493_1_gram18_checked box30493_1_gram19_checked

private def box30493_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram16_right.bind (run row30493Orientation.signs 16 0xa5b3a3b892869853b860b375b075807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_1_gram20_run0 : Option (Grid 12) := box30493_1_gram20_run0Rows.map Grid.ofRows
private theorem box30493_1_gram20_run0_eq : (box30493_1_gram16_right.bind (run row30493Orientation.signs 16 0xa5b3a3b892869853b860b375b075807395638753865382536352605275325032)) = box30493_1_gram20_run0 := by decide +kernel

private theorem box30493_1_gram20_run : box30493_1_gram16_right.bind (run row30493Orientation.signs 16 0xa5b3a3b892869853b860b375b075807395638753865382536352605275325032) = box30493_1_gram20_run0 :=
  box30493_1_gram20_run0_eq

private def box30493_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram20_run0 0 0 2 3 (68074927557909) false).map Grid.toRows)
private def box30493_1_gram20_left : Option (Grid 12) := box30493_1_gram20_leftRows.map Grid.ofRows
private theorem box30493_1_gram20_left_eq : splitChild? row30493Orientation.signs box30493_1_gram20_run0 0 0 2 3 (68074927557909) false = box30493_1_gram20_left := by decide +kernel

private def box30493_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram20_run0 0 0 2 3 (68074927557909) true).map Grid.toRows)
private def box30493_1_gram20_right : Option (Grid 12) := box30493_1_gram20_rightRows.map Grid.ofRows
private theorem box30493_1_gram20_right_eq : splitChild? row30493Orientation.signs box30493_1_gram20_run0 0 0 2 3 (68074927557909) true = box30493_1_gram20_right := by decide +kernel

private def box30493_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram20_left.bind (run row30493Orientation.signs 22 0xa194a982a1859185a5b3a2b3b253a25398328160a3b8b8969286b975b3759563985386538253635295327532))).map Grid.toRows)
private def box30493_1_gram21_run0 : Option (Grid 12) := box30493_1_gram21_run0Rows.map Grid.ofRows
private theorem box30493_1_gram21_run0_eq : (box30493_1_gram20_left.bind (run row30493Orientation.signs 22 0xa194a982a1859185a5b3a2b3b253a25398328160a3b8b8969286b975b3759563985386538253635295327532)) = box30493_1_gram21_run0 := by decide +kernel

private theorem box30493_1_gram21_run : box30493_1_gram20_left.bind (run row30493Orientation.signs 22 0xa194a982a1859185a5b3a2b3b253a25398328160a3b8b8969286b975b3759563985386538253635295327532) = box30493_1_gram21_run0 :=
  box30493_1_gram21_run0_eq

def box30493_1_gram21 : Tree 12 := .close 22 0xa194a982a1859185a5b3a2b3b253a25398328160a3b8b8969286b975b3759563985386538253635295327532
private theorem box30493_1_gram21_checked : box30493_1_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram21_run (by decide +kernel)

private def box30493_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram20_right.bind (run row30493Orientation.signs 31 0xa185a194a5b3a953a581b56081baa3b8a185b3759175b075a5b3b860b560b16081607120a3b8b375b0758073956387538653215363526052753270325032))).map Grid.toRows)
private def box30493_1_gram22_run0 : Option (Grid 12) := box30493_1_gram22_run0Rows.map Grid.ofRows
private theorem box30493_1_gram22_run0_eq : (box30493_1_gram20_right.bind (run row30493Orientation.signs 31 0xa185a194a5b3a953a581b56081baa3b8a185b3759175b075a5b3b860b560b16081607120a3b8b375b0758073956387538653215363526052753270325032)) = box30493_1_gram22_run0 := by decide +kernel

private theorem box30493_1_gram22_run : box30493_1_gram20_right.bind (run row30493Orientation.signs 31 0xa185a194a5b3a953a581b56081baa3b8a185b3759175b075a5b3b860b560b16081607120a3b8b375b0758073956387538653215363526052753270325032) = box30493_1_gram22_run0 :=
  box30493_1_gram22_run0_eq

def box30493_1_gram22 : Tree 12 := .close 31 0xa185a194a5b3a953a581b56081baa3b8a185b3759175b075a5b3b860b560b16081607120a3b8b375b0758073956387538653215363526052753270325032
private theorem box30493_1_gram22_checked : box30493_1_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram22_run (by decide +kernel)

def box30493_1_gram20 : Tree 12 := .split 16 0xa5b3a3b892869853b860b375b075807395638753865382536352605275325032 2 3 (68074927557909) box30493_1_gram21 box30493_1_gram22
private theorem box30493_1_gram20_checked : box30493_1_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram20_run box30493_1_gram20_left_eq box30493_1_gram20_right_eq box30493_1_gram21_checked box30493_1_gram22_checked

def box30493_1_gram16 : Tree 12 := .split 3 0xb36263527032 3 5 (-117971121490871) box30493_1_gram17 box30493_1_gram20
private theorem box30493_1_gram16_checked : box30493_1_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram16_run box30493_1_gram16_left_eq box30493_1_gram16_right_eq box30493_1_gram17_checked box30493_1_gram20_checked

private def box30493_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram15_right.bind (run row30493Orientation.signs 7 0xb360b07521538732953270325032))).map Grid.toRows)
private def box30493_1_gram23_run0 : Option (Grid 12) := box30493_1_gram23_run0Rows.map Grid.ofRows
private theorem box30493_1_gram23_run0_eq : (box30493_1_gram15_right.bind (run row30493Orientation.signs 7 0xb360b07521538732953270325032)) = box30493_1_gram23_run0 := by decide +kernel

private theorem box30493_1_gram23_run : box30493_1_gram15_right.bind (run row30493Orientation.signs 7 0xb360b07521538732953270325032) = box30493_1_gram23_run0 :=
  box30493_1_gram23_run0_eq

private def box30493_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram23_run0 0 0 3 5 (-117971121490871) false).map Grid.toRows)
private def box30493_1_gram23_left : Option (Grid 12) := box30493_1_gram23_leftRows.map Grid.ofRows
private theorem box30493_1_gram23_left_eq : splitChild? row30493Orientation.signs box30493_1_gram23_run0 0 0 3 5 (-117971121490871) false = box30493_1_gram23_left := by decide +kernel

private def box30493_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram23_run0 0 0 3 5 (-117971121490871) true).map Grid.toRows)
private def box30493_1_gram23_right : Option (Grid 12) := box30493_1_gram23_rightRows.map Grid.ofRows
private theorem box30493_1_gram23_right_eq : splitChild? row30493Orientation.signs box30493_1_gram23_run0 0 0 3 5 (-117971121490871) true = box30493_1_gram23_right := by decide +kernel

private def box30493_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram23_left.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8b061a0414085b1a4a1845481b48084ba4085b0755481b480b860b560b16084ba81608650b4505496b07550614031b860b56086506410b07581534392607275626152763263514231403176503120807387532153635295325032))).map Grid.toRows)
private def box30493_1_gram24_run0 : Option (Grid 12) := box30493_1_gram24_run0Rows.map Grid.ofRows
private theorem box30493_1_gram24_run0_eq : (box30493_1_gram23_left.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8b061a0414085b1a4a1845481b48084ba4085b0755481b480b860b560b16084ba81608650b4505496b07550614031b860b56086506410b07581534392607275626152763263514231403176503120807387532153635295325032)) = box30493_1_gram24_run0 := by decide +kernel

private def box30493_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram24_run0.bind (run row30493Orientation.signs 16 0xb8a0b860b0a8b061a0414085b1a4a1845481b48084ba4085b0755481b480b860))).map Grid.toRows)
private def box30493_1_gram24_run32 : Option (Grid 12) := box30493_1_gram24_run32Rows.map Grid.ofRows
private theorem box30493_1_gram24_run32_eq : (box30493_1_gram24_run0.bind (run row30493Orientation.signs 16 0xb8a0b860b0a8b061a0414085b1a4a1845481b48084ba4085b0755481b480b860)) = box30493_1_gram24_run32 := by decide +kernel

private theorem box30493_1_gram24_run : box30493_1_gram23_left.bind (run row30493Orientation.signs 48 0xb8a0b860b0a8b061a0414085b1a4a1845481b48084ba4085b0755481b480b860b560b16084ba81608650b4505496b07550614031b860b56086506410b07581534392607275626152763263514231403176503120807387532153635295325032) = box30493_1_gram24_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0xb8a0b860b0a8b061a0414085b1a4a1845481b48084ba4085b0755481b480b860b560b16084ba81608650b4505496b07550614031b860b56086506410b07581534392607275626152763263514231403176503120807387532153635295325032 box30493_1_gram24_run0_eq (box30493_1_gram24_run32_eq)

def box30493_1_gram24 : Tree 12 := .close 48 0xb8a0b860b0a8b061a0414085b1a4a1845481b48084ba4085b0755481b480b860b560b16084ba81608650b4505496b07550614031b860b56086506410b07581534392607275626152763263514231403176503120807387532153635295325032
private theorem box30493_1_gram24_checked : box30493_1_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram24_run (by decide +kernel)

private def box30493_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram23_right.bind (run row30493Orientation.signs 10 0x75627632b8608650765080738753635260525032))).map Grid.toRows)
private def box30493_1_gram25_run0 : Option (Grid 12) := box30493_1_gram25_run0Rows.map Grid.ofRows
private theorem box30493_1_gram25_run0_eq : (box30493_1_gram23_right.bind (run row30493Orientation.signs 10 0x75627632b8608650765080738753635260525032)) = box30493_1_gram25_run0 := by decide +kernel

private theorem box30493_1_gram25_run : box30493_1_gram23_right.bind (run row30493Orientation.signs 10 0x75627632b8608650765080738753635260525032) = box30493_1_gram25_run0 :=
  box30493_1_gram25_run0_eq

private def box30493_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram25_run0 0 0 2 3 (79940303853080) false).map Grid.toRows)
private def box30493_1_gram25_left : Option (Grid 12) := box30493_1_gram25_leftRows.map Grid.ofRows
private theorem box30493_1_gram25_left_eq : splitChild? row30493Orientation.signs box30493_1_gram25_run0 0 0 2 3 (79940303853080) false = box30493_1_gram25_left := by decide +kernel

private def box30493_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram25_run0 0 0 2 3 (79940303853080) true).map Grid.toRows)
private def box30493_1_gram25_right : Option (Grid 12) := box30493_1_gram25_rightRows.map Grid.ofRows
private theorem box30493_1_gram25_right_eq : splitChild? row30493Orientation.signs box30493_1_gram25_run0 0 0 2 3 (79940303853080) true = box30493_1_gram25_right := by decide +kernel

private def box30493_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram25_left.bind (run row30493Orientation.signs 26 0x98424231428084bab4969286b975b9539853b860b560865064104210b375b0758073956382536352605275327032503240313120))).map Grid.toRows)
private def box30493_1_gram26_run0 : Option (Grid 12) := box30493_1_gram26_run0Rows.map Grid.ofRows
private theorem box30493_1_gram26_run0_eq : (box30493_1_gram25_left.bind (run row30493Orientation.signs 26 0x98424231428084bab4969286b975b9539853b860b560865064104210b375b0758073956382536352605275327032503240313120)) = box30493_1_gram26_run0 := by decide +kernel

private theorem box30493_1_gram26_run : box30493_1_gram25_left.bind (run row30493Orientation.signs 26 0x98424231428084bab4969286b975b9539853b860b560865064104210b375b0758073956382536352605275327032503240313120) = box30493_1_gram26_run0 :=
  box30493_1_gram26_run0_eq

def box30493_1_gram26 : Tree 12 := .close 26 0x98424231428084bab4969286b975b9539853b860b560865064104210b375b0758073956382536352605275327032503240313120
private theorem box30493_1_gram26_checked : box30493_1_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram26_run (by decide +kernel)

private def box30493_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram25_right.bind (run row30493Orientation.signs 32 0x10a7a7b5a0b5a085a5b3a783a583a073a3b1b560b160a3b8b1a8a185b375b075a5b3817360727632b860b5608160865071203120a3b8b375b07580738753215363526052753270325032))).map Grid.toRows)
private def box30493_1_gram27_run0 : Option (Grid 12) := box30493_1_gram27_run0Rows.map Grid.ofRows
private theorem box30493_1_gram27_run0_eq : (box30493_1_gram25_right.bind (run row30493Orientation.signs 32 0x10a7a7b5a0b5a085a5b3a783a583a073a3b1b560b160a3b8b1a8a185b375b075a5b3817360727632b860b5608160865071203120a3b8b375b07580738753215363526052753270325032)) = box30493_1_gram27_run0 := by decide +kernel

private def box30493_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram27_run0.bind (run row30493Orientation.signs 5 0x10a7a7b5a0b5a085a5b3))).map Grid.toRows)
private def box30493_1_gram27_run32 : Option (Grid 12) := box30493_1_gram27_run32Rows.map Grid.ofRows
private theorem box30493_1_gram27_run32_eq : (box30493_1_gram27_run0.bind (run row30493Orientation.signs 5 0x10a7a7b5a0b5a085a5b3)) = box30493_1_gram27_run32 := by decide +kernel

private theorem box30493_1_gram27_run : box30493_1_gram25_right.bind (run row30493Orientation.signs 37 0x10a7a7b5a0b5a085a5b3a783a583a073a3b1b560b160a3b8b1a8a185b375b075a5b3817360727632b860b5608160865071203120a3b8b375b07580738753215363526052753270325032) = box30493_1_gram27_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x10a7a7b5a0b5a085a5b3a783a583a073a3b1b560b160a3b8b1a8a185b375b075a5b3817360727632b860b5608160865071203120a3b8b375b07580738753215363526052753270325032 box30493_1_gram27_run0_eq (box30493_1_gram27_run32_eq)

def box30493_1_gram27 : Tree 12 := .close 37 0x10a7a7b5a0b5a085a5b3a783a583a073a3b1b560b160a3b8b1a8a185b375b075a5b3817360727632b860b5608160865071203120a3b8b375b07580738753215363526052753270325032
private theorem box30493_1_gram27_checked : box30493_1_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram27_run (by decide +kernel)

def box30493_1_gram25 : Tree 12 := .split 10 0x75627632b8608650765080738753635260525032 2 3 (79940303853080) box30493_1_gram26 box30493_1_gram27
private theorem box30493_1_gram25_checked : box30493_1_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram25_run box30493_1_gram25_left_eq box30493_1_gram25_right_eq box30493_1_gram26_checked box30493_1_gram27_checked

def box30493_1_gram23 : Tree 12 := .split 7 0xb360b07521538732953270325032 3 5 (-117971121490871) box30493_1_gram24 box30493_1_gram25
private theorem box30493_1_gram23_checked : box30493_1_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram23_run box30493_1_gram23_left_eq box30493_1_gram23_right_eq box30493_1_gram24_checked box30493_1_gram25_checked

def box30493_1_gram15 : Tree 12 := .split 0 0x0 2 3 (74007615705495) box30493_1_gram16 box30493_1_gram23
private theorem box30493_1_gram15_checked : box30493_1_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram15_run box30493_1_gram15_left_eq box30493_1_gram15_right_eq box30493_1_gram16_checked box30493_1_gram23_checked

def box30493_1_gram11 : Tree 12 := .split 4 0x8732879298327032 3 5 (-126338498390731) box30493_1_gram12 box30493_1_gram15
private theorem box30493_1_gram11_checked : box30493_1_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram11_run box30493_1_gram11_left_eq box30493_1_gram11_right_eq box30493_1_gram12_checked box30493_1_gram15_checked

private def box30493_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram10_right.bind (run row30493Orientation.signs 13 0x506161524031b36071203120b075215387929832953270325032))).map Grid.toRows)
private def box30493_1_gram28_run0 : Option (Grid 12) := box30493_1_gram28_run0Rows.map Grid.ofRows
private theorem box30493_1_gram28_run0_eq : (box30493_1_gram10_right.bind (run row30493Orientation.signs 13 0x506161524031b36071203120b075215387929832953270325032)) = box30493_1_gram28_run0 := by decide +kernel

private theorem box30493_1_gram28_run : box30493_1_gram10_right.bind (run row30493Orientation.signs 13 0x506161524031b36071203120b075215387929832953270325032) = box30493_1_gram28_run0 :=
  box30493_1_gram28_run0_eq

private def box30493_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram28_run0 0 0 3 5 (-126338498390731) false).map Grid.toRows)
private def box30493_1_gram28_left : Option (Grid 12) := box30493_1_gram28_leftRows.map Grid.ofRows
private theorem box30493_1_gram28_left_eq : splitChild? row30493Orientation.signs box30493_1_gram28_run0 0 0 3 5 (-126338498390731) false = box30493_1_gram28_left := by decide +kernel

private def box30493_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram28_run0 0 0 3 5 (-126338498390731) true).map Grid.toRows)
private def box30493_1_gram28_right : Option (Grid 12) := box30493_1_gram28_rightRows.map Grid.ofRows
private theorem box30493_1_gram28_right_eq : splitChild? row30493Orientation.signs box30493_1_gram28_run0 0 0 3 5 (-126338498390731) true = box30493_1_gram28_right := by decide +kernel

private def box30493_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram28_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_1_gram29_run0 : Option (Grid 12) := box30493_1_gram29_run0Rows.map Grid.ofRows
private theorem box30493_1_gram29_run0_eq : (box30493_1_gram28_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_1_gram29_run0 := by decide +kernel

private theorem box30493_1_gram29_run : box30493_1_gram28_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_1_gram29_run0 :=
  box30493_1_gram29_run0_eq

def box30493_1_gram29 : Tree 12 := .close 1 0x5032
private theorem box30493_1_gram29_checked : box30493_1_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram29_run (by decide +kernel)

private def box30493_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram28_right.bind (run row30493Orientation.signs 7 0x5496641060727631875371536352))).map Grid.toRows)
private def box30493_1_gram30_run0 : Option (Grid 12) := box30493_1_gram30_run0Rows.map Grid.ofRows
private theorem box30493_1_gram30_run0_eq : (box30493_1_gram28_right.bind (run row30493Orientation.signs 7 0x5496641060727631875371536352)) = box30493_1_gram30_run0 := by decide +kernel

private theorem box30493_1_gram30_run : box30493_1_gram28_right.bind (run row30493Orientation.signs 7 0x5496641060727631875371536352) = box30493_1_gram30_run0 :=
  box30493_1_gram30_run0_eq

private def box30493_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram30_run0 0 0 2 3 (97738368295837) false).map Grid.toRows)
private def box30493_1_gram30_left : Option (Grid 12) := box30493_1_gram30_leftRows.map Grid.ofRows
private theorem box30493_1_gram30_left_eq : splitChild? row30493Orientation.signs box30493_1_gram30_run0 0 0 2 3 (97738368295837) false = box30493_1_gram30_left := by decide +kernel

private def box30493_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram30_run0 0 0 2 3 (97738368295837) true).map Grid.toRows)
private def box30493_1_gram30_right : Option (Grid 12) := box30493_1_gram30_rightRows.map Grid.ofRows
private theorem box30493_1_gram30_right_eq : splitChild? row30493Orientation.signs box30493_1_gram30_run0 0 0 2 3 (97738368295837) true = box30493_1_gram30_right := by decide +kernel

private def box30493_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram30_left.bind (run row30493Orientation.signs 32 0xa3b7a7b5b3a5a385a5b3a783a5838753756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184b480b860b56084bab075607275627631b860b5608650b4507120b07581738073607275626352763270325032635140313120))).map Grid.toRows)
private def box30493_1_gram31_run0 : Option (Grid 12) := box30493_1_gram31_run0Rows.map Grid.ofRows
private theorem box30493_1_gram31_run0_eq : (box30493_1_gram30_left.bind (run row30493Orientation.signs 32 0xa3b7a7b5b3a5a385a5b3a783a5838753756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184b480b860b56084bab075607275627631b860b5608650b4507120b07581738073607275626352763270325032635140313120)) = box30493_1_gram31_run0 := by decide +kernel

private def box30493_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram31_run0.bind (run row30493Orientation.signs 13 0xa3b7a7b5b3a5a385a5b3a783a5838753756276b1a3b1b371b361))).map Grid.toRows)
private def box30493_1_gram31_run32 : Option (Grid 12) := box30493_1_gram31_run32Rows.map Grid.ofRows
private theorem box30493_1_gram31_run32_eq : (box30493_1_gram31_run0.bind (run row30493Orientation.signs 13 0xa3b7a7b5b3a5a385a5b3a783a5838753756276b1a3b1b371b361)) = box30493_1_gram31_run32 := by decide +kernel

private theorem box30493_1_gram31_run : box30493_1_gram30_left.bind (run row30493Orientation.signs 45 0xa3b7a7b5b3a5a385a5b3a783a5838753756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184b480b860b56084bab075607275627631b860b5608650b4507120b07581738073607275626352763270325032635140313120) = box30493_1_gram31_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xa3b7a7b5b3a5a385a5b3a783a5838753756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184b480b860b56084bab075607275627631b860b5608650b4507120b07581738073607275626352763270325032635140313120 box30493_1_gram31_run0_eq (box30493_1_gram31_run32_eq)

def box30493_1_gram31 : Tree 12 := .close 45 0xa3b7a7b5b3a5a385a5b3a783a5838753756276b1a3b1b371b361b560b160a3b8b375b075b1a4a184b480b860b56084bab075607275627631b860b5608650b4507120b07581738073607275626352763270325032635140313120
private theorem box30493_1_gram31_checked : box30493_1_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram31_run (by decide +kernel)

private def box30493_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram30_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_1_gram32_run0 : Option (Grid 12) := box30493_1_gram32_run0Rows.map Grid.ofRows
private theorem box30493_1_gram32_run0_eq : (box30493_1_gram30_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_1_gram32_run0 := by decide +kernel

private theorem box30493_1_gram32_run : box30493_1_gram30_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_1_gram32_run0 :=
  box30493_1_gram32_run0_eq

def box30493_1_gram32 : Tree 12 := .close 1 0x2153
private theorem box30493_1_gram32_checked : box30493_1_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram32_run (by decide +kernel)

def box30493_1_gram30 : Tree 12 := .split 7 0x5496641060727631875371536352 2 3 (97738368295837) box30493_1_gram31 box30493_1_gram32
private theorem box30493_1_gram30_checked : box30493_1_gram30.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram30_run box30493_1_gram30_left_eq box30493_1_gram30_right_eq box30493_1_gram31_checked box30493_1_gram32_checked

def box30493_1_gram28 : Tree 12 := .split 13 0x506161524031b36071203120b075215387929832953270325032 3 5 (-126338498390731) box30493_1_gram29 box30493_1_gram30
private theorem box30493_1_gram28_checked : box30493_1_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram28_run box30493_1_gram28_left_eq box30493_1_gram28_right_eq box30493_1_gram29_checked box30493_1_gram30_checked

def box30493_1_gram10 : Tree 12 := .split 0 0x0 2 3 (85872992000666) box30493_1_gram11 box30493_1_gram28
private theorem box30493_1_gram10_checked : box30493_1_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram10_run box30493_1_gram10_left_eq box30493_1_gram10_right_eq box30493_1_gram11_checked box30493_1_gram28_checked

def box30493_1_gram8 : Tree 12 := .split 1 0x3120 3 5 (-143073252190452) box30493_1_gram9 box30493_1_gram10
private theorem box30493_1_gram8_checked : box30493_1_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram8_run box30493_1_gram8_left_eq box30493_1_gram8_right_eq box30493_1_gram9_checked box30493_1_gram10_checked

def box30493_1_gram2 : Tree 12 := .split 0 0x0 2 3 (62142239410324) box30493_1_gram3 box30493_1_gram8
theorem box30493_1_gram2_checked : box30493_1_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram2_run box30493_1_gram2_left_eq box30493_1_gram2_right_eq box30493_1_gram3_checked box30493_1_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
