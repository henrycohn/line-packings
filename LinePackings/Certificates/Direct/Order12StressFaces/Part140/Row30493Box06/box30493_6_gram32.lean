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
private def box30493_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram31_left.bind (run row30493Orientation.signs 4 0xb361312021539532))).map Grid.toRows)
private def box30493_6_gram32_run0 : Option (Grid 12) := box30493_6_gram32_run0Rows.map Grid.ofRows
private theorem box30493_6_gram32_run0_eq : (box30493_6_gram31_left.bind (run row30493Orientation.signs 4 0xb361312021539532)) = box30493_6_gram32_run0 := by decide +kernel

private theorem box30493_6_gram32_run : box30493_6_gram31_left.bind (run row30493Orientation.signs 4 0xb361312021539532) = box30493_6_gram32_run0 :=
  box30493_6_gram32_run0_eq

private def box30493_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram32_run0 0 0 2 3 (78285928836310) false).map Grid.toRows)
private def box30493_6_gram32_left : Option (Grid 12) := box30493_6_gram32_leftRows.map Grid.ofRows
private theorem box30493_6_gram32_left_eq : splitChild? row30493Orientation.signs box30493_6_gram32_run0 0 0 2 3 (78285928836310) false = box30493_6_gram32_left := by decide +kernel

private def box30493_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram32_run0 0 0 2 3 (78285928836310) true).map Grid.toRows)
private def box30493_6_gram32_right : Option (Grid 12) := box30493_6_gram32_rightRows.map Grid.ofRows
private theorem box30493_6_gram32_right_eq : splitChild? row30493Orientation.signs box30493_6_gram32_run0 0 0 2 3 (78285928836310) true = box30493_6_gram32_right := by decide +kernel

private def box30493_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram32_left.bind (run row30493Orientation.signs 3 0x879298327032))).map Grid.toRows)
private def box30493_6_gram33_run0 : Option (Grid 12) := box30493_6_gram33_run0Rows.map Grid.ofRows
private theorem box30493_6_gram33_run0_eq : (box30493_6_gram32_left.bind (run row30493Orientation.signs 3 0x879298327032)) = box30493_6_gram33_run0 := by decide +kernel

private theorem box30493_6_gram33_run : box30493_6_gram32_left.bind (run row30493Orientation.signs 3 0x879298327032) = box30493_6_gram33_run0 :=
  box30493_6_gram33_run0_eq

private def box30493_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram33_run0 0 0 3 5 (-101574657136445) false).map Grid.toRows)
private def box30493_6_gram33_left : Option (Grid 12) := box30493_6_gram33_leftRows.map Grid.ofRows
private theorem box30493_6_gram33_left_eq : splitChild? row30493Orientation.signs box30493_6_gram33_run0 0 0 3 5 (-101574657136445) false = box30493_6_gram33_left := by decide +kernel

private def box30493_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram33_run0 0 0 3 5 (-101574657136445) true).map Grid.toRows)
private def box30493_6_gram33_right : Option (Grid 12) := box30493_6_gram33_rightRows.map Grid.ofRows
private theorem box30493_6_gram33_right_eq : splitChild? row30493Orientation.signs box30493_6_gram33_run0 0 0 3 5 (-101574657136445) true = box30493_6_gram33_right := by decide +kernel

private theorem box30493_6_gram34_run : box30493_6_gram33_left.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram33_left :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram33_left

private def box30493_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram33_left 0 0 2 3 (72463746761277) false).map Grid.toRows)
private def box30493_6_gram34_left : Option (Grid 12) := box30493_6_gram34_leftRows.map Grid.ofRows
private theorem box30493_6_gram34_left_eq : splitChild? row30493Orientation.signs box30493_6_gram33_left 0 0 2 3 (72463746761277) false = box30493_6_gram34_left := by decide +kernel

private def box30493_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram33_left 0 0 2 3 (72463746761277) true).map Grid.toRows)
private def box30493_6_gram34_right : Option (Grid 12) := box30493_6_gram34_rightRows.map Grid.ofRows
private theorem box30493_6_gram34_right_eq : splitChild? row30493Orientation.signs box30493_6_gram33_left 0 0 2 3 (72463746761277) true = box30493_6_gram34_right := by decide +kernel

private def box30493_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram34_left.bind (run row30493Orientation.signs 17 0xb860973271209286985381602150b075807395638753865363526052753270325032))).map Grid.toRows)
private def box30493_6_gram35_run0 : Option (Grid 12) := box30493_6_gram35_run0Rows.map Grid.ofRows
private theorem box30493_6_gram35_run0_eq : (box30493_6_gram34_left.bind (run row30493Orientation.signs 17 0xb860973271209286985381602150b075807395638753865363526052753270325032)) = box30493_6_gram35_run0 := by decide +kernel

private theorem box30493_6_gram35_run : box30493_6_gram34_left.bind (run row30493Orientation.signs 17 0xb860973271209286985381602150b075807395638753865363526052753270325032) = box30493_6_gram35_run0 :=
  box30493_6_gram35_run0_eq

private def box30493_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram35_run0 0 0 3 5 (-107396839211478) false).map Grid.toRows)
private def box30493_6_gram35_left : Option (Grid 12) := box30493_6_gram35_leftRows.map Grid.ofRows
private theorem box30493_6_gram35_left_eq : splitChild? row30493Orientation.signs box30493_6_gram35_run0 0 0 3 5 (-107396839211478) false = box30493_6_gram35_left := by decide +kernel

private def box30493_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram35_run0 0 0 3 5 (-107396839211478) true).map Grid.toRows)
private def box30493_6_gram35_right : Option (Grid 12) := box30493_6_gram35_rightRows.map Grid.ofRows
private theorem box30493_6_gram35_right_eq : splitChild? row30493Orientation.signs box30493_6_gram35_run0 0 0 3 5 (-107396839211478) true = box30493_6_gram35_right := by decide +kernel

private def box30493_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram35_left.bind (run row30493Orientation.signs 32 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b89286b375b1756175b075763243914031b860b560765021507120312091859175b075817380739563b2639853875386538253215363526052953275325032b560))).map Grid.toRows)
private def box30493_6_gram36_run0 : Option (Grid 12) := box30493_6_gram36_run0Rows.map Grid.ofRows
private theorem box30493_6_gram36_run0_eq : (box30493_6_gram35_left.bind (run row30493Orientation.signs 32 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b89286b375b1756175b075763243914031b860b560765021507120312091859175b075817380739563b2639853875386538253215363526052953275325032b560)) = box30493_6_gram36_run0 := by decide +kernel

private def box30493_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram36_run0.bind (run row30493Orientation.signs 32 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b8))).map Grid.toRows)
private def box30493_6_gram36_run32 : Option (Grid 12) := box30493_6_gram36_run32Rows.map Grid.ofRows
private theorem box30493_6_gram36_run32_eq : (box30493_6_gram36_run0.bind (run row30493Orientation.signs 32 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b8)) = box30493_6_gram36_run32 := by decide +kernel

private def box30493_6_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram36_run32.bind (run row30493Orientation.signs 9 0x42a342934283a253a543a3924392a3824382))).map Grid.toRows)
private def box30493_6_gram36_run64 : Option (Grid 12) := box30493_6_gram36_run64Rows.map Grid.ofRows
private theorem box30493_6_gram36_run64_eq : (box30493_6_gram36_run32.bind (run row30493Orientation.signs 9 0x42a342934283a253a543a3924392a3824382)) = box30493_6_gram36_run64 := by decide +kernel

private theorem box30493_6_gram36_run : box30493_6_gram35_left.bind (run row30493Orientation.signs 73 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b89286b375b1756175b075763243914031b860b560765021507120312091859175b075817380739563b2639853875386538253215363526052953275325032b560) = box30493_6_gram36_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b89286b375b1756175b075763243914031b860b560765021507120312091859175b075817380739563b2639853875386538253215363526052953275325032b560 box30493_6_gram36_run0_eq (run_from_eq row30493Orientation.signs 32 9 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b8 box30493_6_gram36_run32_eq (box30493_6_gram36_run64_eq))

def box30493_6_gram36 : Tree 12 := .close 73 0x42a342934283a253a543a3924392a3824382a942a5815481a2814281a2314231318084ba81ba9286a985a185b175a5b3a2b38173a253849243929832b4314231b860b560b1608160b230712031204210a3b89286b375b1756175b075763243914031b860b560765021507120312091859175b075817380739563b2639853875386538253215363526052953275325032b560
private theorem box30493_6_gram36_checked : box30493_6_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram36_run (by decide +kernel)

private def box30493_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram35_right.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382b160b075b194a2b3a283b263b9539853a3b8b8969286b975b375917595639853975386538253635295327532b560))).map Grid.toRows)
private def box30493_6_gram37_run0 : Option (Grid 12) := box30493_6_gram37_run0Rows.map Grid.ofRows
private theorem box30493_6_gram37_run0_eq : (box30493_6_gram35_right.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382b160b075b194a2b3a283b263b9539853a3b8b8969286b975b375917595639853975386538253635295327532b560)) = box30493_6_gram37_run0 := by decide +kernel

private theorem box30493_6_gram37_run : box30493_6_gram35_right.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382b160b075b194a2b3a283b263b9539853a3b8b8969286b975b375917595639853975386538253635295327532b560) = box30493_6_gram37_run0 :=
  box30493_6_gram37_run0_eq

def box30493_6_gram37 : Tree 12 := .close 27 0xa194a1b3a982a382b160b075b194a2b3a283b263b9539853a3b8b8969286b975b375917595639853975386538253635295327532b560
private theorem box30493_6_gram37_checked : box30493_6_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram37_run (by decide +kernel)

def box30493_6_gram35 : Tree 12 := .split 17 0xb860973271209286985381602150b075807395638753865363526052753270325032 3 5 (-107396839211478) box30493_6_gram36 box30493_6_gram37
private theorem box30493_6_gram35_checked : box30493_6_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram35_run box30493_6_gram35_left_eq box30493_6_gram35_right_eq box30493_6_gram36_checked box30493_6_gram37_checked

private def box30493_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram34_right.bind (run row30493Orientation.signs 17 0xa3b8b375b075b860b560b075b560b075807387538653635260529832753270325032))).map Grid.toRows)
private def box30493_6_gram38_run0 : Option (Grid 12) := box30493_6_gram38_run0Rows.map Grid.ofRows
private theorem box30493_6_gram38_run0_eq : (box30493_6_gram34_right.bind (run row30493Orientation.signs 17 0xa3b8b375b075b860b560b075b560b075807387538653635260529832753270325032)) = box30493_6_gram38_run0 := by decide +kernel

private theorem box30493_6_gram38_run : box30493_6_gram34_right.bind (run row30493Orientation.signs 17 0xa3b8b375b075b860b560b075b560b075807387538653635260529832753270325032) = box30493_6_gram38_run0 :=
  box30493_6_gram38_run0_eq

private def box30493_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram38_run0 0 0 3 5 (-107396839211478) false).map Grid.toRows)
private def box30493_6_gram38_left : Option (Grid 12) := box30493_6_gram38_leftRows.map Grid.ofRows
private theorem box30493_6_gram38_left_eq : splitChild? row30493Orientation.signs box30493_6_gram38_run0 0 0 3 5 (-107396839211478) false = box30493_6_gram38_left := by decide +kernel

private def box30493_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram38_run0 0 0 3 5 (-107396839211478) true).map Grid.toRows)
private def box30493_6_gram38_right : Option (Grid 12) := box30493_6_gram38_rightRows.map Grid.ofRows
private theorem box30493_6_gram38_right_eq : splitChild? row30493Orientation.signs box30493_6_gram38_run0 0 0 3 5 (-107396839211478) true = box30493_6_gram38_right := by decide +kernel

private def box30493_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram38_left.bind (run row30493Orientation.signs 31 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b175b075a5b3b860b560b1608160b375b075807387538653715321536352605275325032))).map Grid.toRows)
private def box30493_6_gram39_run0 : Option (Grid 12) := box30493_6_gram39_run0Rows.map Grid.ofRows
private theorem box30493_6_gram39_run0_eq : (box30493_6_gram38_left.bind (run row30493Orientation.signs 31 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b175b075a5b3b860b560b1608160b375b075807387538653715321536352605275325032)) = box30493_6_gram39_run0 := by decide +kernel

private theorem box30493_6_gram39_run : box30493_6_gram38_left.bind (run row30493Orientation.signs 31 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b175b075a5b3b860b560b1608160b375b075807387538653715321536352605275325032) = box30493_6_gram39_run0 :=
  box30493_6_gram39_run0_eq

def box30493_6_gram39 : Tree 12 := .close 31 0x81baa185a5b38173b860b560b1607120312081baa3b8a185b375b175b075a5b3b860b560b1608160b375b075807387538653715321536352605275325032
private theorem box30493_6_gram39_checked : box30493_6_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram39_run (by decide +kernel)

private def box30493_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram38_right.bind (run row30493Orientation.signs 32 0x719591a4a194a1b3b1a3a9829732a941b16071203120a3b89286a1859185b375b075a5b3a2b39853b253a253b860b56081602150a3b8b896b975b375b075a5b3978380739863956387538653825363526052953275325032b560))).map Grid.toRows)
private def box30493_6_gram40_run0 : Option (Grid 12) := box30493_6_gram40_run0Rows.map Grid.ofRows
private theorem box30493_6_gram40_run0_eq : (box30493_6_gram38_right.bind (run row30493Orientation.signs 32 0x719591a4a194a1b3b1a3a9829732a941b16071203120a3b89286a1859185b375b075a5b3a2b39853b253a253b860b56081602150a3b8b896b975b375b075a5b3978380739863956387538653825363526052953275325032b560)) = box30493_6_gram40_run0 := by decide +kernel

private def box30493_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram40_run0.bind (run row30493Orientation.signs 13 0x719591a4a194a1b3b1a3a9829732a941b16071203120a3b89286))).map Grid.toRows)
private def box30493_6_gram40_run32 : Option (Grid 12) := box30493_6_gram40_run32Rows.map Grid.ofRows
private theorem box30493_6_gram40_run32_eq : (box30493_6_gram40_run0.bind (run row30493Orientation.signs 13 0x719591a4a194a1b3b1a3a9829732a941b16071203120a3b89286)) = box30493_6_gram40_run32 := by decide +kernel

private theorem box30493_6_gram40_run : box30493_6_gram38_right.bind (run row30493Orientation.signs 45 0x719591a4a194a1b3b1a3a9829732a941b16071203120a3b89286a1859185b375b075a5b3a2b39853b253a253b860b56081602150a3b8b896b975b375b075a5b3978380739863956387538653825363526052953275325032b560) = box30493_6_gram40_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x719591a4a194a1b3b1a3a9829732a941b16071203120a3b89286a1859185b375b075a5b3a2b39853b253a253b860b56081602150a3b8b896b975b375b075a5b3978380739863956387538653825363526052953275325032b560 box30493_6_gram40_run0_eq (box30493_6_gram40_run32_eq)

def box30493_6_gram40 : Tree 12 := .close 45 0x719591a4a194a1b3b1a3a9829732a941b16071203120a3b89286a1859185b375b075a5b3a2b39853b253a253b860b56081602150a3b8b896b975b375b075a5b3978380739863956387538653825363526052953275325032b560
private theorem box30493_6_gram40_checked : box30493_6_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram40_run (by decide +kernel)

def box30493_6_gram38 : Tree 12 := .split 17 0xa3b8b375b075b860b560b075b560b075807387538653635260529832753270325032 3 5 (-107396839211478) box30493_6_gram39 box30493_6_gram40
private theorem box30493_6_gram38_checked : box30493_6_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram38_run box30493_6_gram38_left_eq box30493_6_gram38_right_eq box30493_6_gram39_checked box30493_6_gram40_checked

def box30493_6_gram34 : Tree 12 := .split 0 0x0 2 3 (72463746761277) box30493_6_gram35 box30493_6_gram38
private theorem box30493_6_gram34_checked : box30493_6_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram34_run box30493_6_gram34_left_eq box30493_6_gram34_right_eq box30493_6_gram35_checked box30493_6_gram38_checked

private def box30493_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram33_right.bind (run row30493Orientation.signs 4 0xb375956363527532))).map Grid.toRows)
private def box30493_6_gram41_run0 : Option (Grid 12) := box30493_6_gram41_run0Rows.map Grid.ofRows
private theorem box30493_6_gram41_run0_eq : (box30493_6_gram33_right.bind (run row30493Orientation.signs 4 0xb375956363527532)) = box30493_6_gram41_run0 := by decide +kernel

private theorem box30493_6_gram41_run : box30493_6_gram33_right.bind (run row30493Orientation.signs 4 0xb375956363527532) = box30493_6_gram41_run0 :=
  box30493_6_gram41_run0_eq

private def box30493_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram41_run0 0 0 3 5 (-95752475061412) false).map Grid.toRows)
private def box30493_6_gram41_left : Option (Grid 12) := box30493_6_gram41_leftRows.map Grid.ofRows
private theorem box30493_6_gram41_left_eq : splitChild? row30493Orientation.signs box30493_6_gram41_run0 0 0 3 5 (-95752475061412) false = box30493_6_gram41_left := by decide +kernel

private def box30493_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram41_run0 0 0 3 5 (-95752475061412) true).map Grid.toRows)
private def box30493_6_gram41_right : Option (Grid 12) := box30493_6_gram41_rightRows.map Grid.ofRows
private theorem box30493_6_gram41_right_eq : splitChild? row30493Orientation.signs box30493_6_gram41_run0 0 0 3 5 (-95752475061412) true = box30493_6_gram41_right := by decide +kernel

private def box30493_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram41_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a38281baa185b1759175a194a5b3a2b38173a982a3828160712031209175a2b3a38221507120a2b35093a283a3b8b8539853b2539032b8609286b375b0759783807395639853875386538253215363526052953275325032))).map Grid.toRows)
private def box30493_6_gram42_run0 : Option (Grid 12) := box30493_6_gram42_run0Rows.map Grid.ofRows
private theorem box30493_6_gram42_run0_eq : (box30493_6_gram41_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a38281baa185b1759175a194a5b3a2b38173a982a3828160712031209175a2b3a38221507120a2b35093a283a3b8b8539853b2539032b8609286b375b0759783807395639853875386538253215363526052953275325032)) = box30493_6_gram42_run0 := by decide +kernel

private def box30493_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram42_run0.bind (run row30493Orientation.signs 18 0x81bab1a8a185a194a5b3a982a38281baa185b1759175a194a5b3a2b38173a982a3828160))).map Grid.toRows)
private def box30493_6_gram42_run32 : Option (Grid 12) := box30493_6_gram42_run32Rows.map Grid.ofRows
private theorem box30493_6_gram42_run32_eq : (box30493_6_gram42_run0.bind (run row30493Orientation.signs 18 0x81bab1a8a185a194a5b3a982a38281baa185b1759175a194a5b3a2b38173a982a3828160)) = box30493_6_gram42_run32 := by decide +kernel

private theorem box30493_6_gram42_run : box30493_6_gram41_left.bind (run row30493Orientation.signs 50 0x81bab1a8a185a194a5b3a982a38281baa185b1759175a194a5b3a2b38173a982a3828160712031209175a2b3a38221507120a2b35093a283a3b8b8539853b2539032b8609286b375b0759783807395639853875386538253215363526052953275325032) = box30493_6_gram42_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x81bab1a8a185a194a5b3a982a38281baa185b1759175a194a5b3a2b38173a982a3828160712031209175a2b3a38221507120a2b35093a283a3b8b8539853b2539032b8609286b375b0759783807395639853875386538253215363526052953275325032 box30493_6_gram42_run0_eq (box30493_6_gram42_run32_eq)

def box30493_6_gram42 : Tree 12 := .close 50 0x81bab1a8a185a194a5b3a982a38281baa185b1759175a194a5b3a2b38173a982a3828160712031209175a2b3a38221507120a2b35093a283a3b8b8539853b2539032b8609286b375b0759783807395639853875386538253215363526052953275325032
private theorem box30493_6_gram42_checked : box30493_6_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram42_run (by decide +kernel)

private def box30493_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram41_right.bind (run row30493Orientation.signs 32 0x31ba3196617591a4a194a1b3a982a382b1759175b194a2b3a3827120312092b69185a2b3a283b95398539753b25381602150a3b8b896b975b3759783768380739563b85398538753865382536352605275325032))).map Grid.toRows)
private def box30493_6_gram43_run0 : Option (Grid 12) := box30493_6_gram43_run0Rows.map Grid.ofRows
private theorem box30493_6_gram43_run0_eq : (box30493_6_gram41_right.bind (run row30493Orientation.signs 32 0x31ba3196617591a4a194a1b3a982a382b1759175b194a2b3a3827120312092b69185a2b3a283b95398539753b25381602150a3b8b896b975b3759783768380739563b85398538753865382536352605275325032)) = box30493_6_gram43_run0 := by decide +kernel

private def box30493_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram43_run0.bind (run row30493Orientation.signs 10 0x31ba3196617591a4a194a1b3a982a382b1759175))).map Grid.toRows)
private def box30493_6_gram43_run32 : Option (Grid 12) := box30493_6_gram43_run32Rows.map Grid.ofRows
private theorem box30493_6_gram43_run32_eq : (box30493_6_gram43_run0.bind (run row30493Orientation.signs 10 0x31ba3196617591a4a194a1b3a982a382b1759175)) = box30493_6_gram43_run32 := by decide +kernel

private theorem box30493_6_gram43_run : box30493_6_gram41_right.bind (run row30493Orientation.signs 42 0x31ba3196617591a4a194a1b3a982a382b1759175b194a2b3a3827120312092b69185a2b3a283b95398539753b25381602150a3b8b896b975b3759783768380739563b85398538753865382536352605275325032) = box30493_6_gram43_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x31ba3196617591a4a194a1b3a982a382b1759175b194a2b3a3827120312092b69185a2b3a283b95398539753b25381602150a3b8b896b975b3759783768380739563b85398538753865382536352605275325032 box30493_6_gram43_run0_eq (box30493_6_gram43_run32_eq)

def box30493_6_gram43 : Tree 12 := .close 42 0x31ba3196617591a4a194a1b3a982a382b1759175b194a2b3a3827120312092b69185a2b3a283b95398539753b25381602150a3b8b896b975b3759783768380739563b85398538753865382536352605275325032
private theorem box30493_6_gram43_checked : box30493_6_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram43_run (by decide +kernel)

def box30493_6_gram41 : Tree 12 := .split 4 0xb375956363527532 3 5 (-95752475061412) box30493_6_gram42 box30493_6_gram43
private theorem box30493_6_gram41_checked : box30493_6_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram41_run box30493_6_gram41_left_eq box30493_6_gram41_right_eq box30493_6_gram42_checked box30493_6_gram43_checked

def box30493_6_gram33 : Tree 12 := .split 3 0x879298327032 3 5 (-101574657136445) box30493_6_gram34 box30493_6_gram41
private theorem box30493_6_gram33_checked : box30493_6_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram33_run box30493_6_gram33_left_eq box30493_6_gram33_right_eq box30493_6_gram34_checked box30493_6_gram41_checked

private def box30493_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram32_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_6_gram44_run0 : Option (Grid 12) := box30493_6_gram44_run0Rows.map Grid.ofRows
private theorem box30493_6_gram44_run0_eq : (box30493_6_gram32_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_6_gram44_run0 := by decide +kernel

private theorem box30493_6_gram44_run : box30493_6_gram32_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_6_gram44_run0 :=
  box30493_6_gram44_run0_eq

private def box30493_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram44_run0 0 0 3 5 (-101574657136445) false).map Grid.toRows)
private def box30493_6_gram44_left : Option (Grid 12) := box30493_6_gram44_leftRows.map Grid.ofRows
private theorem box30493_6_gram44_left_eq : splitChild? row30493Orientation.signs box30493_6_gram44_run0 0 0 3 5 (-101574657136445) false = box30493_6_gram44_left := by decide +kernel

private def box30493_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram44_run0 0 0 3 5 (-101574657136445) true).map Grid.toRows)
private def box30493_6_gram44_right : Option (Grid 12) := box30493_6_gram44_rightRows.map Grid.ofRows
private theorem box30493_6_gram44_right_eq : splitChild? row30493Orientation.signs box30493_6_gram44_run0 0 0 3 5 (-101574657136445) true = box30493_6_gram44_right := by decide +kernel

private def box30493_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram44_left.bind (run row30493Orientation.signs 3 0x8753b1532153))).map Grid.toRows)
private def box30493_6_gram45_run0 : Option (Grid 12) := box30493_6_gram45_run0Rows.map Grid.ofRows
private theorem box30493_6_gram45_run0_eq : (box30493_6_gram44_left.bind (run row30493Orientation.signs 3 0x8753b1532153)) = box30493_6_gram45_run0 := by decide +kernel

private theorem box30493_6_gram45_run : box30493_6_gram44_left.bind (run row30493Orientation.signs 3 0x8753b1532153) = box30493_6_gram45_run0 :=
  box30493_6_gram45_run0_eq

private def box30493_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram45_run0 0 0 2 3 (84108110911343) false).map Grid.toRows)
private def box30493_6_gram45_left : Option (Grid 12) := box30493_6_gram45_leftRows.map Grid.ofRows
private theorem box30493_6_gram45_left_eq : splitChild? row30493Orientation.signs box30493_6_gram45_run0 0 0 2 3 (84108110911343) false = box30493_6_gram45_left := by decide +kernel

private def box30493_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram45_run0 0 0 2 3 (84108110911343) true).map Grid.toRows)
private def box30493_6_gram45_right : Option (Grid 12) := box30493_6_gram45_rightRows.map Grid.ofRows
private theorem box30493_6_gram45_right_eq : splitChild? row30493Orientation.signs box30493_6_gram45_run0 0 0 2 3 (84108110911343) true = box30493_6_gram45_right := by decide +kernel

private def box30493_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram45_left.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0b860b560a0b8b0a8a086a063a061a6b086b0b8a0a680a3b8b375b075a061a6b0a680b860b560a083a041a1b3b160a3b8b375b175b075b860b56086507120b075807363526052873275327032503240313120))).map Grid.toRows)
private def box30493_6_gram46_run0 : Option (Grid 12) := box30493_6_gram46_run0Rows.map Grid.ofRows
private theorem box30493_6_gram46_run0_eq : (box30493_6_gram45_left.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0b860b560a0b8b0a8a086a063a061a6b086b0b8a0a680a3b8b375b075a061a6b0a680b860b560a083a041a1b3b160a3b8b375b175b075b860b56086507120b075807363526052873275327032503240313120)) = box30493_6_gram46_run0 := by decide +kernel

private def box30493_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram46_run0.bind (run row30493Orientation.signs 14 0xb0a880a6b075a061a6b0b860b560a0b8b0a8a086a063a061a6b086b0))).map Grid.toRows)
private def box30493_6_gram46_run32 : Option (Grid 12) := box30493_6_gram46_run32Rows.map Grid.ofRows
private theorem box30493_6_gram46_run32_eq : (box30493_6_gram46_run0.bind (run row30493Orientation.signs 14 0xb0a880a6b075a061a6b0b860b560a0b8b0a8a086a063a061a6b086b0)) = box30493_6_gram46_run32 := by decide +kernel

private theorem box30493_6_gram46_run : box30493_6_gram45_left.bind (run row30493Orientation.signs 46 0xb0a880a6b075a061a6b0b860b560a0b8b0a8a086a063a061a6b086b0b8a0a680a3b8b375b075a061a6b0a680b860b560a083a041a1b3b160a3b8b375b175b075b860b56086507120b075807363526052873275327032503240313120) = box30493_6_gram46_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xb0a880a6b075a061a6b0b860b560a0b8b0a8a086a063a061a6b086b0b8a0a680a3b8b375b075a061a6b0a680b860b560a083a041a1b3b160a3b8b375b175b075b860b56086507120b075807363526052873275327032503240313120 box30493_6_gram46_run0_eq (box30493_6_gram46_run32_eq)

def box30493_6_gram46 : Tree 12 := .close 46 0xb0a880a6b075a061a6b0b860b560a0b8b0a8a086a063a061a6b086b0b8a0a680a3b8b375b075a061a6b0a680b860b560a083a041a1b3b160a3b8b375b175b075b860b56086507120b075807363526052873275327032503240313120
private theorem box30493_6_gram46_checked : box30493_6_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram46_run (by decide +kernel)

private def box30493_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram45_right.bind (run row30493Orientation.signs 32 0x60a8a061a6b0b0a8a0b6a086a063a061a6b086b0b8a0a680a3b8a083a061a6b0b8a0a061a041a6b0a680a3b8a1b3a083a0414031b860a3b8b375b075a1b3b860b560a185b075a5b3b560b160a3b8b375b075b860b56081608650b07575325061615360727562763276503120807321536352873270325032))).map Grid.toRows)
private def box30493_6_gram47_run0 : Option (Grid 12) := box30493_6_gram47_run0Rows.map Grid.ofRows
private theorem box30493_6_gram47_run0_eq : (box30493_6_gram45_right.bind (run row30493Orientation.signs 32 0x60a8a061a6b0b0a8a0b6a086a063a061a6b086b0b8a0a680a3b8a083a061a6b0b8a0a061a041a6b0a680a3b8a1b3a083a0414031b860a3b8b375b075a1b3b860b560a185b075a5b3b560b160a3b8b375b075b860b56081608650b07575325061615360727562763276503120807321536352873270325032)) = box30493_6_gram47_run0 := by decide +kernel

private def box30493_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram47_run0.bind (run row30493Orientation.signs 28 0x60a8a061a6b0b0a8a0b6a086a063a061a6b086b0b8a0a680a3b8a083a061a6b0b8a0a061a041a6b0a680a3b8a1b3a083a0414031b860a3b8))).map Grid.toRows)
private def box30493_6_gram47_run32 : Option (Grid 12) := box30493_6_gram47_run32Rows.map Grid.ofRows
private theorem box30493_6_gram47_run32_eq : (box30493_6_gram47_run0.bind (run row30493Orientation.signs 28 0x60a8a061a6b0b0a8a0b6a086a063a061a6b086b0b8a0a680a3b8a083a061a6b0b8a0a061a041a6b0a680a3b8a1b3a083a0414031b860a3b8)) = box30493_6_gram47_run32 := by decide +kernel

private theorem box30493_6_gram47_run : box30493_6_gram45_right.bind (run row30493Orientation.signs 60 0x60a8a061a6b0b0a8a0b6a086a063a061a6b086b0b8a0a680a3b8a083a061a6b0b8a0a061a041a6b0a680a3b8a1b3a083a0414031b860a3b8b375b075a1b3b860b560a185b075a5b3b560b160a3b8b375b075b860b56081608650b07575325061615360727562763276503120807321536352873270325032) = box30493_6_gram47_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x60a8a061a6b0b0a8a0b6a086a063a061a6b086b0b8a0a680a3b8a083a061a6b0b8a0a061a041a6b0a680a3b8a1b3a083a0414031b860a3b8b375b075a1b3b860b560a185b075a5b3b560b160a3b8b375b075b860b56081608650b07575325061615360727562763276503120807321536352873270325032 box30493_6_gram47_run0_eq (box30493_6_gram47_run32_eq)

def box30493_6_gram47 : Tree 12 := .close 60 0x60a8a061a6b0b0a8a0b6a086a063a061a6b086b0b8a0a680a3b8a083a061a6b0b8a0a061a041a6b0a680a3b8a1b3a083a0414031b860a3b8b375b075a1b3b860b560a185b075a5b3b560b160a3b8b375b075b860b56081608650b07575325061615360727562763276503120807321536352873270325032
private theorem box30493_6_gram47_checked : box30493_6_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram47_run (by decide +kernel)

def box30493_6_gram45 : Tree 12 := .split 3 0x8753b1532153 2 3 (84108110911343) box30493_6_gram46 box30493_6_gram47
private theorem box30493_6_gram45_checked : box30493_6_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram45_run box30493_6_gram45_left_eq box30493_6_gram45_right_eq box30493_6_gram46_checked box30493_6_gram47_checked

private def box30493_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram44_right.bind (run row30493Orientation.signs 1 0xb263))).map Grid.toRows)
private def box30493_6_gram48_run0 : Option (Grid 12) := box30493_6_gram48_run0Rows.map Grid.ofRows
private theorem box30493_6_gram48_run0_eq : (box30493_6_gram44_right.bind (run row30493Orientation.signs 1 0xb263)) = box30493_6_gram48_run0 := by decide +kernel

private theorem box30493_6_gram48_run : box30493_6_gram44_right.bind (run row30493Orientation.signs 1 0xb263) = box30493_6_gram48_run0 :=
  box30493_6_gram48_run0_eq

private def box30493_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram48_run0 0 0 2 3 (84108110911343) false).map Grid.toRows)
private def box30493_6_gram48_left : Option (Grid 12) := box30493_6_gram48_leftRows.map Grid.ofRows
private theorem box30493_6_gram48_left_eq : splitChild? row30493Orientation.signs box30493_6_gram48_run0 0 0 2 3 (84108110911343) false = box30493_6_gram48_left := by decide +kernel

private def box30493_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram48_run0 0 0 2 3 (84108110911343) true).map Grid.toRows)
private def box30493_6_gram48_right : Option (Grid 12) := box30493_6_gram48_rightRows.map Grid.ofRows
private theorem box30493_6_gram48_right_eq : splitChild? row30493Orientation.signs box30493_6_gram48_run0 0 0 2 3 (84108110911343) true = box30493_6_gram48_right := by decide +kernel

private def box30493_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram48_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3b375b560a3b8b375b075a283b253b860b560a3b8b375b075b860b560712031202150b07580739563875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_6_gram49_run0 : Option (Grid 12) := box30493_6_gram49_run0Rows.map Grid.ofRows
private theorem box30493_6_gram49_run0_eq : (box30493_6_gram48_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3b375b560a3b8b375b075a283b253b860b560a3b8b375b075b860b560712031202150b07580739563875386538253635260529832753270325032)) = box30493_6_gram49_run0 := by decide +kernel

private theorem box30493_6_gram49_run : box30493_6_gram48_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3b375b560a3b8b375b075a283b253b860b560a3b8b375b075b860b560712031202150b07580739563875386538253635260529832753270325032) = box30493_6_gram49_run0 :=
  box30493_6_gram49_run0_eq

private def box30493_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram49_run0 0 0 3 5 (-95752475061412) false).map Grid.toRows)
private def box30493_6_gram49_left : Option (Grid 12) := box30493_6_gram49_leftRows.map Grid.ofRows
private theorem box30493_6_gram49_left_eq : splitChild? row30493Orientation.signs box30493_6_gram49_run0 0 0 3 5 (-95752475061412) false = box30493_6_gram49_left := by decide +kernel

private def box30493_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram49_run0 0 0 3 5 (-95752475061412) true).map Grid.toRows)
private def box30493_6_gram49_right : Option (Grid 12) := box30493_6_gram49_rightRows.map Grid.ofRows
private theorem box30493_6_gram49_right_eq : splitChild? row30493Orientation.signs box30493_6_gram49_run0 0 0 3 5 (-95752475061412) true = box30493_6_gram49_right := by decide +kernel

private def box30493_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram49_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b38173a982a3829832b860b5608160712031209286b3759175b075a2b3978380739563a263985387538653b253825371532153a3826352605275325032))).map Grid.toRows)
private def box30493_6_gram50_run0 : Option (Grid 12) := box30493_6_gram50_run0Rows.map Grid.ofRows
private theorem box30493_6_gram50_run0_eq : (box30493_6_gram49_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b38173a982a3829832b860b5608160712031209286b3759175b075a2b3978380739563a263985387538653b253825371532153a3826352605275325032)) = box30493_6_gram50_run0 := by decide +kernel

private def box30493_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram50_run0.bind (run row30493Orientation.signs 4 0x81bab1a8a185b175))).map Grid.toRows)
private def box30493_6_gram50_run32 : Option (Grid 12) := box30493_6_gram50_run32Rows.map Grid.ofRows
private theorem box30493_6_gram50_run32_eq : (box30493_6_gram50_run0.bind (run row30493Orientation.signs 4 0x81bab1a8a185b175)) = box30493_6_gram50_run32 := by decide +kernel

private theorem box30493_6_gram50_run : box30493_6_gram49_left.bind (run row30493Orientation.signs 36 0x81bab1a8a185b175a194a5b38173a982a3829832b860b5608160712031209286b3759175b075a2b3978380739563a263985387538653b253825371532153a3826352605275325032) = box30493_6_gram50_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x81bab1a8a185b175a194a5b38173a982a3829832b860b5608160712031209286b3759175b075a2b3978380739563a263985387538653b253825371532153a3826352605275325032 box30493_6_gram50_run0_eq (box30493_6_gram50_run32_eq)

def box30493_6_gram50 : Tree 12 := .close 36 0x81bab1a8a185b175a194a5b38173a982a3829832b860b5608160712031209286b3759175b075a2b3978380739563a263985387538653b253825371532153a3826352605275325032
private theorem box30493_6_gram50_checked : box30493_6_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram50_run (by decide +kernel)

private def box30493_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram49_right.bind (run row30493Orientation.signs 30 0x31baa3b8b375b175a194a1b3a9829832b860b560b160712092869175b075a2b39783807398639563a2638753865382532153a3826352605275325032))).map Grid.toRows)
private def box30493_6_gram51_run0 : Option (Grid 12) := box30493_6_gram51_run0Rows.map Grid.ofRows
private theorem box30493_6_gram51_run0_eq : (box30493_6_gram49_right.bind (run row30493Orientation.signs 30 0x31baa3b8b375b175a194a1b3a9829832b860b560b160712092869175b075a2b39783807398639563a2638753865382532153a3826352605275325032)) = box30493_6_gram51_run0 := by decide +kernel

private theorem box30493_6_gram51_run : box30493_6_gram49_right.bind (run row30493Orientation.signs 30 0x31baa3b8b375b175a194a1b3a9829832b860b560b160712092869175b075a2b39783807398639563a2638753865382532153a3826352605275325032) = box30493_6_gram51_run0 :=
  box30493_6_gram51_run0_eq

def box30493_6_gram51 : Tree 12 := .close 30 0x31baa3b8b375b175a194a1b3a9829832b860b560b160712092869175b075a2b39783807398639563a2638753865382532153a3826352605275325032
private theorem box30493_6_gram51_checked : box30493_6_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram51_run (by decide +kernel)

def box30493_6_gram49 : Tree 12 := .split 32 0xa2b3a382a2b3b375b560a3b8b375b075a283b253b860b560a3b8b375b075b860b560712031202150b07580739563875386538253635260529832753270325032 3 5 (-95752475061412) box30493_6_gram50 box30493_6_gram51
private theorem box30493_6_gram49_checked : box30493_6_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram49_run box30493_6_gram49_left_eq box30493_6_gram49_right_eq box30493_6_gram50_checked box30493_6_gram51_checked

private def box30493_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram48_right.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0b860b560b0a8a086a063a061a6b0a063a061a6b0b075a083a041a680a1b3b560b160a3b8b375b175b0754031b860b56071203120b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_6_gram52_run0 : Option (Grid 12) := box30493_6_gram52_run0Rows.map Grid.ofRows
private theorem box30493_6_gram52_run0_eq : (box30493_6_gram48_right.bind (run row30493Orientation.signs 32 0xb0a880a6b075a061a6b0b860b560b0a8a086a063a061a6b0a063a061a6b0b075a083a041a680a1b3b560b160a3b8b375b175b0754031b860b56071203120b075807387538653215363526052753270325032)) = box30493_6_gram52_run0 := by decide +kernel

private def box30493_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram52_run0.bind (run row30493Orientation.signs 9 0xb0a880a6b075a061a6b0b860b560b0a8a086))).map Grid.toRows)
private def box30493_6_gram52_run32 : Option (Grid 12) := box30493_6_gram52_run32Rows.map Grid.ofRows
private theorem box30493_6_gram52_run32_eq : (box30493_6_gram52_run0.bind (run row30493Orientation.signs 9 0xb0a880a6b075a061a6b0b860b560b0a8a086)) = box30493_6_gram52_run32 := by decide +kernel

private theorem box30493_6_gram52_run : box30493_6_gram48_right.bind (run row30493Orientation.signs 41 0xb0a880a6b075a061a6b0b860b560b0a8a086a063a061a6b0a063a061a6b0b075a083a041a680a1b3b560b160a3b8b375b175b0754031b860b56071203120b075807387538653215363526052753270325032) = box30493_6_gram52_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0xb0a880a6b075a061a6b0b860b560b0a8a086a063a061a6b0a063a061a6b0b075a083a041a680a1b3b560b160a3b8b375b175b0754031b860b56071203120b075807387538653215363526052753270325032 box30493_6_gram52_run0_eq (box30493_6_gram52_run32_eq)

def box30493_6_gram52 : Tree 12 := .close 41 0xb0a880a6b075a061a6b0b860b560b0a8a086a063a061a6b0a063a061a6b0b075a083a041a680a1b3b560b160a3b8b375b175b0754031b860b56071203120b075807387538653215363526052753270325032
private theorem box30493_6_gram52_checked : box30493_6_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram52_run (by decide +kernel)

def box30493_6_gram48 : Tree 12 := .split 1 0xb263 2 3 (84108110911343) box30493_6_gram49 box30493_6_gram52
private theorem box30493_6_gram48_checked : box30493_6_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram48_run box30493_6_gram48_left_eq box30493_6_gram48_right_eq box30493_6_gram49_checked box30493_6_gram52_checked

def box30493_6_gram44 : Tree 12 := .split 1 0x8720 3 5 (-101574657136445) box30493_6_gram45 box30493_6_gram48
private theorem box30493_6_gram44_checked : box30493_6_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram44_run box30493_6_gram44_left_eq box30493_6_gram44_right_eq box30493_6_gram45_checked box30493_6_gram48_checked

def box30493_6_gram32 : Tree 12 := .split 4 0xb361312021539532 2 3 (78285928836310) box30493_6_gram33 box30493_6_gram44
theorem box30493_6_gram32_checked : box30493_6_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram32_run box30493_6_gram32_left_eq box30493_6_gram32_right_eq box30493_6_gram33_checked box30493_6_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
