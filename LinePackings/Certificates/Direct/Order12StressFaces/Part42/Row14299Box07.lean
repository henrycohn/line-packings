module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box14299_7_start : Option (Grid 12) := box14299_7_startRows.map Grid.ofRows
private theorem box14299_7_start_eq : (some (angleStart row14299Pattern row14299Cuts (206743370393976, 207112806300908))) = box14299_7_start := by decide +kernel

private def box14299_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_start.bind (run row14299Orientation.signs 9 0x21303210a83021303210a03121303210a093))).map Grid.toRows)
private def box14299_7_gram0_run0 : Option (Grid 12) := box14299_7_gram0_run0Rows.map Grid.ofRows
private theorem box14299_7_gram0_run0_eq : (box14299_7_start.bind (run row14299Orientation.signs 9 0x21303210a83021303210a03121303210a093)) = box14299_7_gram0_run0 := by decide +kernel

private theorem box14299_7_gram0_run : box14299_7_start.bind (run row14299Orientation.signs 9 0x21303210a83021303210a03121303210a093) = box14299_7_gram0_run0 :=
  box14299_7_gram0_run0_eq

private def box14299_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram0_run0 0 0 3 11 (-95375918205689) false).map Grid.toRows)
private def box14299_7_gram0_left : Option (Grid 12) := box14299_7_gram0_leftRows.map Grid.ofRows
private theorem box14299_7_gram0_left_eq : splitChild? row14299Orientation.signs box14299_7_gram0_run0 0 0 3 11 (-95375918205689) false = box14299_7_gram0_left := by decide +kernel

private def box14299_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram0_run0 0 0 3 11 (-95375918205689) true).map Grid.toRows)
private def box14299_7_gram0_right : Option (Grid 12) := box14299_7_gram0_rightRows.map Grid.ofRows
private theorem box14299_7_gram0_right_eq : splitChild? row14299Orientation.signs box14299_7_gram0_run0 0 0 3 11 (-95375918205689) true = box14299_7_gram0_right := by decide +kernel

private def box14299_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram0_left.bind (run row14299Orientation.signs 32 0xa1949173b07343a14031b3904310a19497839173b07343a1403198b0b3904310a19497839173b07343a1403198b0b3904310a19497839173b07398b0b3909783b073403198b0b390b07343a1b3904310a194b0734031b390b07343a1b390b097b093b073))).map Grid.toRows)
private def box14299_7_gram1_run0 : Option (Grid 12) := box14299_7_gram1_run0Rows.map Grid.ofRows
private theorem box14299_7_gram1_run0_eq : (box14299_7_gram0_left.bind (run row14299Orientation.signs 32 0xa1949173b07343a14031b3904310a19497839173b07343a1403198b0b3904310a19497839173b07343a1403198b0b3904310a19497839173b07398b0b3909783b073403198b0b390b07343a1b3904310a194b0734031b390b07343a1b390b097b093b073)) = box14299_7_gram1_run0 := by decide +kernel

private def box14299_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram1_run0.bind (run row14299Orientation.signs 18 0xa1949173b07343a14031b3904310a19497839173b07343a1403198b0b3904310a1949783))).map Grid.toRows)
private def box14299_7_gram1_run32 : Option (Grid 12) := box14299_7_gram1_run32Rows.map Grid.ofRows
private theorem box14299_7_gram1_run32_eq : (box14299_7_gram1_run0.bind (run row14299Orientation.signs 18 0xa1949173b07343a14031b3904310a19497839173b07343a1403198b0b3904310a1949783)) = box14299_7_gram1_run32 := by decide +kernel

private theorem box14299_7_gram1_run : box14299_7_gram0_left.bind (run row14299Orientation.signs 50 0xa1949173b07343a14031b3904310a19497839173b07343a1403198b0b3904310a19497839173b07343a1403198b0b3904310a19497839173b07398b0b3909783b073403198b0b390b07343a1b3904310a194b0734031b390b07343a1b390b097b093b073) = box14299_7_gram1_run32 :=
  run_from_eq row14299Orientation.signs 32 18 0xa1949173b07343a14031b3904310a19497839173b07343a1403198b0b3904310a19497839173b07343a1403198b0b3904310a19497839173b07398b0b3909783b073403198b0b390b07343a1b3904310a194b0734031b390b07343a1b390b097b093b073 box14299_7_gram1_run0_eq (box14299_7_gram1_run32_eq)

private def box14299_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram1_run32 0 0 3 4 (93417008954739) false).map Grid.toRows)
private def box14299_7_gram1_left : Option (Grid 12) := box14299_7_gram1_leftRows.map Grid.ofRows
private theorem box14299_7_gram1_left_eq : splitChild? row14299Orientation.signs box14299_7_gram1_run32 0 0 3 4 (93417008954739) false = box14299_7_gram1_left := by decide +kernel

private def box14299_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram1_run32 0 0 3 4 (93417008954739) true).map Grid.toRows)
private def box14299_7_gram1_right : Option (Grid 12) := box14299_7_gram1_rightRows.map Grid.ofRows
private theorem box14299_7_gram1_right_eq : splitChild? row14299Orientation.signs box14299_7_gram1_run32 0 0 3 4 (93417008954739) true = box14299_7_gram1_right := by decide +kernel

private def box14299_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram1_left.bind (run row14299Orientation.signs 32 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1a781a231403184b0b940984070b9b097a895a3945394a194538481939783a543914343a1403184b0b940984070b95394a1945384b073914343a1403184b0b390))).map Grid.toRows)
private def box14299_7_gram2_run0 : Option (Grid 12) := box14299_7_gram2_run0Rows.map Grid.ofRows
private theorem box14299_7_gram2_run0_eq : (box14299_7_gram1_left.bind (run row14299Orientation.signs 32 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1a781a231403184b0b940984070b9b097a895a3945394a194538481939783a543914343a1403184b0b940984070b95394a1945384b073914343a1403184b0b390)) = box14299_7_gram2_run0 := by decide +kernel

private def box14299_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram2_run0.bind (run row14299Orientation.signs 32 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1))).map Grid.toRows)
private def box14299_7_gram2_run32 : Option (Grid 12) := box14299_7_gram2_run32Rows.map Grid.ofRows
private theorem box14299_7_gram2_run32_eq : (box14299_7_gram2_run0.bind (run row14299Orientation.signs 32 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1)) = box14299_7_gram2_run32 := by decide +kernel

private def box14299_7_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram2_run32.bind (run row14299Orientation.signs 21 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b097))).map Grid.toRows)
private def box14299_7_gram2_run64 : Option (Grid 12) := box14299_7_gram2_run64Rows.map Grid.ofRows
private theorem box14299_7_gram2_run64_eq : (box14299_7_gram2_run32.bind (run row14299Orientation.signs 21 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b097)) = box14299_7_gram2_run64 := by decide +kernel

private theorem box14299_7_gram2_run : box14299_7_gram1_left.bind (run row14299Orientation.signs 85 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1a781a231403184b0b940984070b9b097a895a3945394a194538481939783a543914343a1403184b0b940984070b95394a1945384b073914343a1403184b0b390) = box14299_7_gram2_run64 :=
  run_from_eq row14299Orientation.signs 32 53 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1a781a231403184b0b940984070b9b097a895a3945394a194538481939783a543914343a1403184b0b940984070b95394a1945384b073914343a1403184b0b390 box14299_7_gram2_run0_eq (run_from_eq row14299Orientation.signs 32 21 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1 box14299_7_gram2_run32_eq (box14299_7_gram2_run64_eq))

def box14299_7_gram2 : Tree 12 := .close 85 0x94a0a0766072a7818731403170b9b09772a6a89581a39783a543a781a271a7318731b940984070b9b09772a6a895a394a194538481a39783a543914343a1a781a271a7318731403184b0b940984070b9b09772a6a895a3945394a194538481a39783a843a543914343a1a781a231403184b0b940984070b9b097a895a3945394a194538481939783a543914343a1403184b0b940984070b95394a1945384b073914343a1403184b0b390
private theorem box14299_7_gram2_checked : box14299_7_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_7_gram2_run (by decide +kernel)

private def box14299_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram1_right.bind (run row14299Orientation.signs 6 0xb073b0434031b34043104031))).map Grid.toRows)
private def box14299_7_gram3_run0 : Option (Grid 12) := box14299_7_gram3_run0Rows.map Grid.ofRows
private theorem box14299_7_gram3_run0_eq : (box14299_7_gram1_right.bind (run row14299Orientation.signs 6 0xb073b0434031b34043104031)) = box14299_7_gram3_run0 := by decide +kernel

private theorem box14299_7_gram3_run : box14299_7_gram1_right.bind (run row14299Orientation.signs 6 0xb073b0434031b34043104031) = box14299_7_gram3_run0 :=
  box14299_7_gram3_run0_eq

def box14299_7_gram3 : Tree 12 := .close 6 0xb073b0434031b34043104031
private theorem box14299_7_gram3_checked : box14299_7_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_7_gram3_run (by decide +kernel)

def box14299_7_gram1 : Tree 12 := .split 50 0xa1949173b07343a14031b3904310a19497839173b07343a1403198b0b3904310a19497839173b07343a1403198b0b3904310a19497839173b07398b0b3909783b073403198b0b390b07343a1b3904310a194b0734031b390b07343a1b390b097b093b073 3 4 (93417008954739) box14299_7_gram2 box14299_7_gram3
private theorem box14299_7_gram1_checked : box14299_7_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_7_gram1_run box14299_7_gram1_left_eq box14299_7_gram1_right_eq box14299_7_gram2_checked box14299_7_gram3_checked

private def box14299_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram0_right.bind (run row14299Orientation.signs 9 0x4310403143104031431040314310403143a1))).map Grid.toRows)
private def box14299_7_gram4_run0 : Option (Grid 12) := box14299_7_gram4_run0Rows.map Grid.ofRows
private theorem box14299_7_gram4_run0_eq : (box14299_7_gram0_right.bind (run row14299Orientation.signs 9 0x4310403143104031431040314310403143a1)) = box14299_7_gram4_run0 := by decide +kernel

private theorem box14299_7_gram4_run : box14299_7_gram0_right.bind (run row14299Orientation.signs 9 0x4310403143104031431040314310403143a1) = box14299_7_gram4_run0 :=
  box14299_7_gram4_run0_eq

private def box14299_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram4_run0 0 0 3 4 (93419714526908) false).map Grid.toRows)
private def box14299_7_gram4_left : Option (Grid 12) := box14299_7_gram4_leftRows.map Grid.ofRows
private theorem box14299_7_gram4_left_eq : splitChild? row14299Orientation.signs box14299_7_gram4_run0 0 0 3 4 (93419714526908) false = box14299_7_gram4_left := by decide +kernel

private def box14299_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram4_run0 0 0 3 4 (93419714526908) true).map Grid.toRows)
private def box14299_7_gram4_right : Option (Grid 12) := box14299_7_gram4_rightRows.map Grid.ofRows
private theorem box14299_7_gram4_right_eq : splitChild? row14299Orientation.signs box14299_7_gram4_run0 0 0 3 4 (93419714526908) true = box14299_7_gram4_right := by decide +kernel

private def box14299_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram4_left.bind (run row14299Orientation.signs 22 0x7093978343a1a731a03198405398a8955394a194a094a23140319840a394a543914343a140315394a1949143))).map Grid.toRows)
private def box14299_7_gram5_run0 : Option (Grid 12) := box14299_7_gram5_run0Rows.map Grid.ofRows
private theorem box14299_7_gram5_run0_eq : (box14299_7_gram4_left.bind (run row14299Orientation.signs 22 0x7093978343a1a731a03198405398a8955394a194a094a23140319840a394a543914343a140315394a1949143)) = box14299_7_gram5_run0 := by decide +kernel

private theorem box14299_7_gram5_run : box14299_7_gram4_left.bind (run row14299Orientation.signs 22 0x7093978343a1a731a03198405398a8955394a194a094a23140319840a394a543914343a140315394a1949143) = box14299_7_gram5_run0 :=
  box14299_7_gram5_run0_eq

private def box14299_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram5_run0 0 0 3 11 (-58803476301891) false).map Grid.toRows)
private def box14299_7_gram5_left : Option (Grid 12) := box14299_7_gram5_leftRows.map Grid.ofRows
private theorem box14299_7_gram5_left_eq : splitChild? row14299Orientation.signs box14299_7_gram5_run0 0 0 3 11 (-58803476301891) false = box14299_7_gram5_left := by decide +kernel

private def box14299_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram5_run0 0 0 3 11 (-58803476301891) true).map Grid.toRows)
private def box14299_7_gram5_right : Option (Grid 12) := box14299_7_gram5_rightRows.map Grid.ofRows
private theorem box14299_7_gram5_right_eq : splitChild? row14299Orientation.signs box14299_7_gram5_run0 0 0 3 11 (-58803476301891) true = box14299_7_gram5_right := by decide +kernel

private def box14299_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram5_left.bind (run row14299Orientation.signs 32 0x72a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a271a83072a6a0766072a27172a6a27172a6a781a27172a681a3a781a27172a6a895a543a27172a65384a78184b087b381a3b093b073a830))).map Grid.toRows)
private def box14299_7_gram6_run0 : Option (Grid 12) := box14299_7_gram6_run0Rows.map Grid.ofRows
private theorem box14299_7_gram6_run0_eq : (box14299_7_gram5_left.bind (run row14299Orientation.signs 32 0x72a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a271a83072a6a0766072a27172a6a27172a6a781a27172a681a3a781a27172a6a895a543a27172a65384a78184b087b381a3b093b073a830)) = box14299_7_gram6_run0 := by decide +kernel

private def box14299_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram6_run0.bind (run row14299Orientation.signs 22 0x72a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a781a271a830))).map Grid.toRows)
private def box14299_7_gram6_run32 : Option (Grid 12) := box14299_7_gram6_run32Rows.map Grid.ofRows
private theorem box14299_7_gram6_run32_eq : (box14299_7_gram6_run0.bind (run row14299Orientation.signs 22 0x72a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a781a271a830)) = box14299_7_gram6_run32 := by decide +kernel

private theorem box14299_7_gram6_run : box14299_7_gram5_left.bind (run row14299Orientation.signs 54 0x72a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a271a83072a6a0766072a27172a6a27172a6a781a27172a681a3a781a27172a6a895a543a27172a65384a78184b087b381a3b093b073a830) = box14299_7_gram6_run32 :=
  run_from_eq row14299Orientation.signs 32 22 0x72a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a271a83072a6a0766072a27172a6a27172a6a781a27172a681a3a781a27172a6a895a543a27172a65384a78184b087b381a3b093b073a830 box14299_7_gram6_run0_eq (box14299_7_gram6_run32_eq)

private def box14299_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram6_run32 0 0 3 4 (74173480849265) false).map Grid.toRows)
private def box14299_7_gram6_left : Option (Grid 12) := box14299_7_gram6_leftRows.map Grid.ofRows
private theorem box14299_7_gram6_left_eq : splitChild? row14299Orientation.signs box14299_7_gram6_run32 0 0 3 4 (74173480849265) false = box14299_7_gram6_left := by decide +kernel

private def box14299_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_7_gram6_run32 0 0 3 4 (74173480849265) true).map Grid.toRows)
private def box14299_7_gram6_right : Option (Grid 12) := box14299_7_gram6_rightRows.map Grid.ofRows
private theorem box14299_7_gram6_right_eq : splitChild? row14299Orientation.signs box14299_7_gram6_run32 0 0 3 4 (74173480849265) true = box14299_7_gram6_right := by decide +kernel

private def box14299_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram6_left.bind (run row14299Orientation.signs 9 0x31a0a0767093a7839783a84398436072a341))).map Grid.toRows)
private def box14299_7_gram7_run0 : Option (Grid 12) := box14299_7_gram7_run0Rows.map Grid.ofRows
private theorem box14299_7_gram7_run0_eq : (box14299_7_gram6_left.bind (run row14299Orientation.signs 9 0x31a0a0767093a7839783a84398436072a341)) = box14299_7_gram7_run0 := by decide +kernel

private theorem box14299_7_gram7_run : box14299_7_gram6_left.bind (run row14299Orientation.signs 9 0x31a0a0767093a7839783a84398436072a341) = box14299_7_gram7_run0 :=
  box14299_7_gram7_run0_eq

def box14299_7_gram7 : Tree 12 := .close 9 0x31a0a0767093a7839783a84398436072a341
private theorem box14299_7_gram7_checked : box14299_7_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box14299_7_gram7_run (by decide +kernel)

private def box14299_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram6_right.bind (run row14299Orientation.signs 5 0x94a0a076708380434031))).map Grid.toRows)
private def box14299_7_gram8_run0 : Option (Grid 12) := box14299_7_gram8_run0Rows.map Grid.ofRows
private theorem box14299_7_gram8_run0_eq : (box14299_7_gram6_right.bind (run row14299Orientation.signs 5 0x94a0a076708380434031)) = box14299_7_gram8_run0 := by decide +kernel

private theorem box14299_7_gram8_run : box14299_7_gram6_right.bind (run row14299Orientation.signs 5 0x94a0a076708380434031) = box14299_7_gram8_run0 :=
  box14299_7_gram8_run0_eq

def box14299_7_gram8 : Tree 12 := .close 5 0x94a0a076708380434031
private theorem box14299_7_gram8_checked : box14299_7_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box14299_7_gram8_run (by decide +kernel)

def box14299_7_gram6 : Tree 12 := .split 54 0x72a6a781a27172a681a3a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a781a271a83072a6a07681a36072a271a83072a6a0766072a27172a6a27172a6a781a27172a681a3a781a27172a6a895a543a27172a65384a78184b087b381a3b093b073a830 3 4 (74173480849265) box14299_7_gram7 box14299_7_gram8
private theorem box14299_7_gram6_checked : box14299_7_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box14299_7_gram6_run box14299_7_gram6_left_eq box14299_7_gram6_right_eq box14299_7_gram7_checked box14299_7_gram8_checked

private def box14299_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram5_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_7_gram9_run0 : Option (Grid 12) := box14299_7_gram9_run0Rows.map Grid.ofRows
private theorem box14299_7_gram9_run0_eq : (box14299_7_gram5_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_7_gram9_run0 := by decide +kernel

private theorem box14299_7_gram9_run : box14299_7_gram5_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_7_gram9_run0 :=
  box14299_7_gram9_run0_eq

def box14299_7_gram9 : Tree 12 := .close 1 0x87b3
private theorem box14299_7_gram9_checked : box14299_7_gram9.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box14299_7_gram9_run (by decide +kernel)

def box14299_7_gram5 : Tree 12 := .split 22 0x7093978343a1a731a03198405398a8955394a194a094a23140319840a394a543914343a140315394a1949143 3 11 (-58803476301891) box14299_7_gram6 box14299_7_gram9
private theorem box14299_7_gram5_checked : box14299_7_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box14299_7_gram5_run box14299_7_gram5_left_eq box14299_7_gram5_right_eq box14299_7_gram6_checked box14299_7_gram9_checked

private def box14299_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_7_gram4_right.bind (run row14299Orientation.signs 25 0xa052a231a5903270723072a6a394a194a0945084a7837083a843914390438043a231403184304310a394a194914380434031))).map Grid.toRows)
private def box14299_7_gram10_run0 : Option (Grid 12) := box14299_7_gram10_run0Rows.map Grid.ofRows
private theorem box14299_7_gram10_run0_eq : (box14299_7_gram4_right.bind (run row14299Orientation.signs 25 0xa052a231a5903270723072a6a394a194a0945084a7837083a843914390438043a231403184304310a394a194914380434031)) = box14299_7_gram10_run0 := by decide +kernel

private theorem box14299_7_gram10_run : box14299_7_gram4_right.bind (run row14299Orientation.signs 25 0xa052a231a5903270723072a6a394a194a0945084a7837083a843914390438043a231403184304310a394a194914380434031) = box14299_7_gram10_run0 :=
  box14299_7_gram10_run0_eq

def box14299_7_gram10 : Tree 12 := .close 25 0xa052a231a5903270723072a6a394a194a0945084a7837083a843914390438043a231403184304310a394a194914380434031
private theorem box14299_7_gram10_checked : box14299_7_gram10.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_7_gram10_run (by decide +kernel)

def box14299_7_gram4 : Tree 12 := .split 9 0x4310403143104031431040314310403143a1 3 4 (93419714526908) box14299_7_gram5 box14299_7_gram10
private theorem box14299_7_gram4_checked : box14299_7_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_7_gram4_run box14299_7_gram4_left_eq box14299_7_gram4_right_eq box14299_7_gram5_checked box14299_7_gram10_checked

def box14299_7_gram0 : Tree 12 := .split 9 0x21303210a83021303210a03121303210a093 3 11 (-95375918205689) box14299_7_gram1 box14299_7_gram4
private theorem box14299_7_gram0_checked : box14299_7_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_7_start = true :=
  Tree.checkToFrom_split_eq box14299_7_gram0_run box14299_7_gram0_left_eq box14299_7_gram0_right_eq box14299_7_gram1_checked box14299_7_gram4_checked

def box14299_7 : CoherenceTree 12 := .box box14299_7_gram0

theorem box14299_7_checked : box14299_7.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box14299_7_gram0)
    box14299_7_start_eq box14299_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
