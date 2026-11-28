module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box14299_12_start : Option (Grid 12) := box14299_12_startRows.map Grid.ofRows
private theorem box14299_12_start_eq : (some (angleStart row14299Pattern row14299Cuts (208590549928640, 208959985835573))) = box14299_12_start := by decide +kernel

private def box14299_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_start.bind (run row14299Orientation.signs 15 0x2130321040312130431032102130321043a14081a0414031849021303210))).map Grid.toRows)
private def box14299_12_gram0_run0 : Option (Grid 12) := box14299_12_gram0_run0Rows.map Grid.ofRows
private theorem box14299_12_gram0_run0_eq : (box14299_12_start.bind (run row14299Orientation.signs 15 0x2130321040312130431032102130321043a14081a0414031849021303210)) = box14299_12_gram0_run0 := by decide +kernel

private theorem box14299_12_gram0_run : box14299_12_start.bind (run row14299Orientation.signs 15 0x2130321040312130431032102130321043a14081a0414031849021303210) = box14299_12_gram0_run0 :=
  box14299_12_gram0_run0_eq

private def box14299_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram0_run0 0 0 3 11 (-99379243848914) false).map Grid.toRows)
private def box14299_12_gram0_left : Option (Grid 12) := box14299_12_gram0_leftRows.map Grid.ofRows
private theorem box14299_12_gram0_left_eq : splitChild? row14299Orientation.signs box14299_12_gram0_run0 0 0 3 11 (-99379243848914) false = box14299_12_gram0_left := by decide +kernel

private def box14299_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram0_run0 0 0 3 11 (-99379243848914) true).map Grid.toRows)
private def box14299_12_gram0_right : Option (Grid 12) := box14299_12_gram0_rightRows.map Grid.ofRows
private theorem box14299_12_gram0_right_eq : splitChild? row14299Orientation.signs box14299_12_gram0_run0 0 0 3 11 (-99379243848914) true = box14299_12_gram0_right := by decide +kernel

private def box14299_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram0_left.bind (run row14299Orientation.signs 32 0x53b95398a19487b390b39173b073807343a1408198b084b0b390a19487b390b3819397839173b07398b0b39087b390b39783b073403198b043b0b39087b390b3b0738073b39087b390b3b07343a1b39090b3b0734031b390a19490b3b073b39090b3b073b390b073b3904310b073b390b073b390b097b0939783b0739840))).map Grid.toRows)
private def box14299_12_gram1_run0 : Option (Grid 12) := box14299_12_gram1_run0Rows.map Grid.ofRows
private theorem box14299_12_gram1_run0_eq : (box14299_12_gram0_left.bind (run row14299Orientation.signs 32 0x53b95398a19487b390b39173b073807343a1408198b084b0b390a19487b390b3819397839173b07398b0b39087b390b39783b073403198b043b0b39087b390b3b0738073b39087b390b3b07343a1b39090b3b0734031b390a19490b3b073b39090b3b073b390b073b3904310b073b390b073b390b097b0939783b0739840)) = box14299_12_gram1_run0 := by decide +kernel

private def box14299_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram1_run0.bind (run row14299Orientation.signs 31 0x53b95398a19487b390b39173b073807343a1408198b084b0b390a19487b390b3819397839173b07398b0b39087b390b39783b073403198b043b0b39087b3))).map Grid.toRows)
private def box14299_12_gram1_run32 : Option (Grid 12) := box14299_12_gram1_run32Rows.map Grid.ofRows
private theorem box14299_12_gram1_run32_eq : (box14299_12_gram1_run0.bind (run row14299Orientation.signs 31 0x53b95398a19487b390b39173b073807343a1408198b084b0b390a19487b390b3819397839173b07398b0b39087b390b39783b073403198b043b0b39087b3)) = box14299_12_gram1_run32 := by decide +kernel

private theorem box14299_12_gram1_run : box14299_12_gram0_left.bind (run row14299Orientation.signs 63 0x53b95398a19487b390b39173b073807343a1408198b084b0b390a19487b390b3819397839173b07398b0b39087b390b39783b073403198b043b0b39087b390b3b0738073b39087b390b3b07343a1b39090b3b0734031b390a19490b3b073b39090b3b073b390b073b3904310b073b390b073b390b097b0939783b0739840) = box14299_12_gram1_run32 :=
  run_from_eq row14299Orientation.signs 32 31 0x53b95398a19487b390b39173b073807343a1408198b084b0b390a19487b390b3819397839173b07398b0b39087b390b39783b073403198b043b0b39087b390b3b0738073b39087b390b3b07343a1b39090b3b0734031b390a19490b3b073b39090b3b073b390b073b3904310b073b390b073b390b097b0939783b0739840 box14299_12_gram1_run0_eq (box14299_12_gram1_run32_eq)

private def box14299_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram1_run32 0 0 3 4 (95531416635104) false).map Grid.toRows)
private def box14299_12_gram1_left : Option (Grid 12) := box14299_12_gram1_leftRows.map Grid.ofRows
private theorem box14299_12_gram1_left_eq : splitChild? row14299Orientation.signs box14299_12_gram1_run32 0 0 3 4 (95531416635104) false = box14299_12_gram1_left := by decide +kernel

private def box14299_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram1_run32 0 0 3 4 (95531416635104) true).map Grid.toRows)
private def box14299_12_gram1_right : Option (Grid 12) := box14299_12_gram1_rightRows.map Grid.ofRows
private theorem box14299_12_gram1_right_eq : splitChild? row14299Orientation.signs box14299_12_gram1_run32 0 0 3 4 (95531416635104) true = box14299_12_gram1_right := by decide +kernel

private def box14299_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram1_left.bind (run row14299Orientation.signs 32 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b370b381a39783b0738073a843a543914343a1403198b084b0b390b940a830a895a3945394a194a094538487b390b3b0738073a543914343a1403198b084b0b390))).map Grid.toRows)
private def box14299_12_gram2_run0 : Option (Grid 12) := box14299_12_gram2_run0Rows.map Grid.ofRows
private theorem box14299_12_gram2_run0_eq : (box14299_12_gram1_left.bind (run row14299Orientation.signs 32 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b370b381a39783b0738073a843a543914343a1403198b084b0b390b940a830a895a3945394a194a094538487b390b3b0738073a543914343a1403198b084b0b390)) = box14299_12_gram2_run0 := by decide +kernel

private def box14299_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram2_run0.bind (run row14299Orientation.signs 32 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b3))).map Grid.toRows)
private def box14299_12_gram2_run32 : Option (Grid 12) := box14299_12_gram2_run32Rows.map Grid.ofRows
private theorem box14299_12_gram2_run32_eq : (box14299_12_gram2_run0.bind (run row14299Orientation.signs 32 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b3)) = box14299_12_gram2_run32 := by decide +kernel

private def box14299_12_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram2_run32.bind (run row14299Orientation.signs 2 0xa052a081))).map Grid.toRows)
private def box14299_12_gram2_run64 : Option (Grid 12) := box14299_12_gram2_run64Rows.map Grid.ofRows
private theorem box14299_12_gram2_run64_eq : (box14299_12_gram2_run32.bind (run row14299Orientation.signs 2 0xa052a081)) = box14299_12_gram2_run64 := by decide +kernel

private theorem box14299_12_gram2_run : box14299_12_gram1_left.bind (run row14299Orientation.signs 66 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b370b381a39783b0738073a843a543914343a1403198b084b0b390b940a830a895a3945394a194a094538487b390b3b0738073a543914343a1403198b084b0b390) = box14299_12_gram2_run64 :=
  run_from_eq row14299Orientation.signs 32 34 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b370b381a39783b0738073a843a543914343a1403198b084b0b390b940a830a895a3945394a194a094538487b390b3b0738073a543914343a1403198b084b0b390 box14299_12_gram2_run0_eq (run_from_eq row14299Orientation.signs 32 2 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b3 box14299_12_gram2_run32_eq (box14299_12_gram2_run64_eq))

def box14299_12_gram2 : Tree 12 := .close 66 0xa052a081a2313270723072a6a276a895a394a1945094508470b381a38073a543914343a1a7818731a231403198b084b0b3907230b097a895a3945394a194538487b390b370b381a39783b0738073a843a543914343a1403198b084b0b390b940a830a895a3945394a194a094538487b390b3b0738073a543914343a1403198b084b0b390
private theorem box14299_12_gram2_checked : box14299_12_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_12_gram2_run (by decide +kernel)

private def box14299_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram1_right.bind (run row14299Orientation.signs 3 0xb043403143b0))).map Grid.toRows)
private def box14299_12_gram3_run0 : Option (Grid 12) := box14299_12_gram3_run0Rows.map Grid.ofRows
private theorem box14299_12_gram3_run0_eq : (box14299_12_gram1_right.bind (run row14299Orientation.signs 3 0xb043403143b0)) = box14299_12_gram3_run0 := by decide +kernel

private theorem box14299_12_gram3_run : box14299_12_gram1_right.bind (run row14299Orientation.signs 3 0xb043403143b0) = box14299_12_gram3_run0 :=
  box14299_12_gram3_run0_eq

def box14299_12_gram3 : Tree 12 := .close 3 0xb043403143b0
private theorem box14299_12_gram3_checked : box14299_12_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_12_gram3_run (by decide +kernel)

def box14299_12_gram1 : Tree 12 := .split 63 0x53b95398a19487b390b39173b073807343a1408198b084b0b390a19487b390b3819397839173b07398b0b39087b390b39783b073403198b043b0b39087b390b3b0738073b39087b390b3b07343a1b39090b3b0734031b390a19490b3b073b39090b3b073b390b073b3904310b073b390b073b390b097b0939783b0739840 3 4 (95531416635104) box14299_12_gram2 box14299_12_gram3
private theorem box14299_12_gram1_checked : box14299_12_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_12_gram1_run box14299_12_gram1_left_eq box14299_12_gram1_right_eq box14299_12_gram2_checked box14299_12_gram3_checked

private def box14299_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram0_right.bind (run row14299Orientation.signs 8 0x97834031984043104031431040314310))).map Grid.toRows)
private def box14299_12_gram4_run0 : Option (Grid 12) := box14299_12_gram4_run0Rows.map Grid.ofRows
private theorem box14299_12_gram4_run0_eq : (box14299_12_gram0_right.bind (run row14299Orientation.signs 8 0x97834031984043104031431040314310)) = box14299_12_gram4_run0 := by decide +kernel

private theorem box14299_12_gram4_run : box14299_12_gram0_right.bind (run row14299Orientation.signs 8 0x97834031984043104031431040314310) = box14299_12_gram4_run0 :=
  box14299_12_gram4_run0_eq

private def box14299_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram4_run0 0 0 3 4 (97482955487629) false).map Grid.toRows)
private def box14299_12_gram4_left : Option (Grid 12) := box14299_12_gram4_leftRows.map Grid.ofRows
private theorem box14299_12_gram4_left_eq : splitChild? row14299Orientation.signs box14299_12_gram4_run0 0 0 3 4 (97482955487629) false = box14299_12_gram4_left := by decide +kernel

private def box14299_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram4_run0 0 0 3 4 (97482955487629) true).map Grid.toRows)
private def box14299_12_gram4_right : Option (Grid 12) := box14299_12_gram4_rightRows.map Grid.ofRows
private theorem box14299_12_gram4_right_eq : splitChild? row14299Orientation.signs box14299_12_gram4_run0 0 0 3 4 (97482955487629) true = box14299_12_gram4_right := by decide +kernel

private def box14299_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram4_left.bind (run row14299Orientation.signs 7 0x53989840403143a15394a1949143))).map Grid.toRows)
private def box14299_12_gram5_run0 : Option (Grid 12) := box14299_12_gram5_run0Rows.map Grid.ofRows
private theorem box14299_12_gram5_run0_eq : (box14299_12_gram4_left.bind (run row14299Orientation.signs 7 0x53989840403143a15394a1949143)) = box14299_12_gram5_run0 := by decide +kernel

private theorem box14299_12_gram5_run : box14299_12_gram4_left.bind (run row14299Orientation.signs 7 0x53989840403143a15394a1949143) = box14299_12_gram5_run0 :=
  box14299_12_gram5_run0_eq

private def box14299_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram5_run0 0 0 3 11 (-63530767975621) false).map Grid.toRows)
private def box14299_12_gram5_left : Option (Grid 12) := box14299_12_gram5_leftRows.map Grid.ofRows
private theorem box14299_12_gram5_left_eq : splitChild? row14299Orientation.signs box14299_12_gram5_run0 0 0 3 11 (-63530767975621) false = box14299_12_gram5_left := by decide +kernel

private def box14299_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram5_run0 0 0 3 11 (-63530767975621) true).map Grid.toRows)
private def box14299_12_gram5_right : Option (Grid 12) := box14299_12_gram5_rightRows.map Grid.ofRows
private theorem box14299_12_gram5_right_eq : splitChild? row14299Orientation.signs box14299_12_gram5_run0 0 0 3 11 (-63530767975621) true = box14299_12_gram5_right := by decide +kernel

private def box14299_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram5_left.bind (run row14299Orientation.signs 2 0x87b3b073))).map Grid.toRows)
private def box14299_12_gram6_run0 : Option (Grid 12) := box14299_12_gram6_run0Rows.map Grid.ofRows
private theorem box14299_12_gram6_run0_eq : (box14299_12_gram5_left.bind (run row14299Orientation.signs 2 0x87b3b073)) = box14299_12_gram6_run0 := by decide +kernel

private theorem box14299_12_gram6_run : box14299_12_gram5_left.bind (run row14299Orientation.signs 2 0x87b3b073) = box14299_12_gram6_run0 :=
  box14299_12_gram6_run0_eq

private def box14299_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram6_run0 0 0 3 4 (78614904671723) false).map Grid.toRows)
private def box14299_12_gram6_left : Option (Grid 12) := box14299_12_gram6_leftRows.map Grid.ofRows
private theorem box14299_12_gram6_left_eq : splitChild? row14299Orientation.signs box14299_12_gram6_run0 0 0 3 4 (78614904671723) false = box14299_12_gram6_left := by decide +kernel

private def box14299_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_12_gram6_run0 0 0 3 4 (78614904671723) true).map Grid.toRows)
private def box14299_12_gram6_right : Option (Grid 12) := box14299_12_gram6_rightRows.map Grid.ofRows
private theorem box14299_12_gram6_right_eq : splitChild? row14299Orientation.signs box14299_12_gram6_run0 0 0 3 4 (78614904671723) true = box14299_12_gram6_right := by decide +kernel

private def box14299_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram6_left.bind (run row14299Orientation.signs 32 0x86a1a8718671a761618060ba60b961a896b786b761b7b6a7b697a895b1a4a19481a3a7839783a583ba4398439143b043804343a1ba41a831a731a830b1976197a8955394a194a094b184409397839843a5439143a341))).map Grid.toRows)
private def box14299_12_gram7_run0 : Option (Grid 12) := box14299_12_gram7_run0Rows.map Grid.ofRows
private theorem box14299_12_gram7_run0_eq : (box14299_12_gram6_left.bind (run row14299Orientation.signs 32 0x86a1a8718671a761618060ba60b961a896b786b761b7b6a7b697a895b1a4a19481a3a7839783a583ba4398439143b043804343a1ba41a831a731a830b1976197a8955394a194a094b184409397839843a5439143a341)) = box14299_12_gram7_run0 := by decide +kernel

private def box14299_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram7_run0.bind (run row14299Orientation.signs 11 0x86a1a8718671a761618060ba60b961a896b786b761b7))).map Grid.toRows)
private def box14299_12_gram7_run32 : Option (Grid 12) := box14299_12_gram7_run32Rows.map Grid.ofRows
private theorem box14299_12_gram7_run32_eq : (box14299_12_gram7_run0.bind (run row14299Orientation.signs 11 0x86a1a8718671a761618060ba60b961a896b786b761b7)) = box14299_12_gram7_run32 := by decide +kernel

private theorem box14299_12_gram7_run : box14299_12_gram6_left.bind (run row14299Orientation.signs 43 0x86a1a8718671a761618060ba60b961a896b786b761b7b6a7b697a895b1a4a19481a3a7839783a583ba4398439143b043804343a1ba41a831a731a830b1976197a8955394a194a094b184409397839843a5439143a341) = box14299_12_gram7_run32 :=
  run_from_eq row14299Orientation.signs 32 11 0x86a1a8718671a761618060ba60b961a896b786b761b7b6a7b697a895b1a4a19481a3a7839783a583ba4398439143b043804343a1ba41a831a731a830b1976197a8955394a194a094b184409397839843a5439143a341 box14299_12_gram7_run0_eq (box14299_12_gram7_run32_eq)

def box14299_12_gram7 : Tree 12 := .close 43 0x86a1a8718671a761618060ba60b961a896b786b761b7b6a7b697a895b1a4a19481a3a7839783a583ba4398439143b043804343a1ba41a831a731a830b1976197a8955394a194a094b184409397839843a5439143a341
private theorem box14299_12_gram7_checked : box14299_12_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box14299_12_gram7_run (by decide +kernel)

private def box14299_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram6_right.bind (run row14299Orientation.signs 20 0x31a0a076a783607272a6a895a783a731a2319840a8307230a895a394a09470839843a54380434031))).map Grid.toRows)
private def box14299_12_gram8_run0 : Option (Grid 12) := box14299_12_gram8_run0Rows.map Grid.ofRows
private theorem box14299_12_gram8_run0_eq : (box14299_12_gram6_right.bind (run row14299Orientation.signs 20 0x31a0a076a783607272a6a895a783a731a2319840a8307230a895a394a09470839843a54380434031)) = box14299_12_gram8_run0 := by decide +kernel

private theorem box14299_12_gram8_run : box14299_12_gram6_right.bind (run row14299Orientation.signs 20 0x31a0a076a783607272a6a895a783a731a2319840a8307230a895a394a09470839843a54380434031) = box14299_12_gram8_run0 :=
  box14299_12_gram8_run0_eq

def box14299_12_gram8 : Tree 12 := .close 20 0x31a0a076a783607272a6a895a783a731a2319840a8307230a895a394a09470839843a54380434031
private theorem box14299_12_gram8_checked : box14299_12_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box14299_12_gram8_run (by decide +kernel)

def box14299_12_gram6 : Tree 12 := .split 2 0x87b3b073 3 4 (78614904671723) box14299_12_gram7 box14299_12_gram8
private theorem box14299_12_gram6_checked : box14299_12_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box14299_12_gram6_run box14299_12_gram6_left_eq box14299_12_gram6_right_eq box14299_12_gram7_checked box14299_12_gram8_checked

private def box14299_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram5_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_12_gram9_run0 : Option (Grid 12) := box14299_12_gram9_run0Rows.map Grid.ofRows
private theorem box14299_12_gram9_run0_eq : (box14299_12_gram5_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_12_gram9_run0 := by decide +kernel

private theorem box14299_12_gram9_run : box14299_12_gram5_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_12_gram9_run0 :=
  box14299_12_gram9_run0_eq

def box14299_12_gram9 : Tree 12 := .close 1 0x87b3
private theorem box14299_12_gram9_checked : box14299_12_gram9.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box14299_12_gram9_run (by decide +kernel)

def box14299_12_gram5 : Tree 12 := .split 7 0x53989840403143a15394a1949143 3 11 (-63530767975621) box14299_12_gram6 box14299_12_gram9
private theorem box14299_12_gram5_checked : box14299_12_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box14299_12_gram5_run box14299_12_gram5_left_eq box14299_12_gram5_right_eq box14299_12_gram6_checked box14299_12_gram9_checked

private def box14299_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram4_right.bind (run row14299Orientation.signs 32 0xa052a581a081a871a841a731a231218032707230713072a6a276a394a194518450848193a7837083a843984391438043a2314031a830843072304310a394a194a094708391739143804340314310))).map Grid.toRows)
private def box14299_12_gram10_run0 : Option (Grid 12) := box14299_12_gram10_run0Rows.map Grid.ofRows
private theorem box14299_12_gram10_run0_eq : (box14299_12_gram4_right.bind (run row14299Orientation.signs 32 0xa052a581a081a871a841a731a231218032707230713072a6a276a394a194518450848193a7837083a843984391438043a2314031a830843072304310a394a194a094708391739143804340314310)) = box14299_12_gram10_run0 := by decide +kernel

private def box14299_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_12_gram10_run0.bind (run row14299Orientation.signs 7 0xa052a581a081a871a841a731a231))).map Grid.toRows)
private def box14299_12_gram10_run32 : Option (Grid 12) := box14299_12_gram10_run32Rows.map Grid.ofRows
private theorem box14299_12_gram10_run32_eq : (box14299_12_gram10_run0.bind (run row14299Orientation.signs 7 0xa052a581a081a871a841a731a231)) = box14299_12_gram10_run32 := by decide +kernel

private theorem box14299_12_gram10_run : box14299_12_gram4_right.bind (run row14299Orientation.signs 39 0xa052a581a081a871a841a731a231218032707230713072a6a276a394a194518450848193a7837083a843984391438043a2314031a830843072304310a394a194a094708391739143804340314310) = box14299_12_gram10_run32 :=
  run_from_eq row14299Orientation.signs 32 7 0xa052a581a081a871a841a731a231218032707230713072a6a276a394a194518450848193a7837083a843984391438043a2314031a830843072304310a394a194a094708391739143804340314310 box14299_12_gram10_run0_eq (box14299_12_gram10_run32_eq)

def box14299_12_gram10 : Tree 12 := .close 39 0xa052a581a081a871a841a731a231218032707230713072a6a276a394a194518450848193a7837083a843984391438043a2314031a830843072304310a394a194a094708391739143804340314310
private theorem box14299_12_gram10_checked : box14299_12_gram10.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_12_gram10_run (by decide +kernel)

def box14299_12_gram4 : Tree 12 := .split 8 0x97834031984043104031431040314310 3 4 (97482955487629) box14299_12_gram5 box14299_12_gram10
private theorem box14299_12_gram4_checked : box14299_12_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_12_gram4_run box14299_12_gram4_left_eq box14299_12_gram4_right_eq box14299_12_gram5_checked box14299_12_gram10_checked

def box14299_12_gram0 : Tree 12 := .split 15 0x2130321040312130431032102130321043a14081a0414031849021303210 3 11 (-99379243848914) box14299_12_gram1 box14299_12_gram4
private theorem box14299_12_gram0_checked : box14299_12_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_12_start = true :=
  Tree.checkToFrom_split_eq box14299_12_gram0_run box14299_12_gram0_left_eq box14299_12_gram0_right_eq box14299_12_gram1_checked box14299_12_gram4_checked

def box14299_12 : CoherenceTree 12 := .box box14299_12_gram0

theorem box14299_12_checked : box14299_12.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box14299_12_gram0)
    box14299_12_start_eq box14299_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
