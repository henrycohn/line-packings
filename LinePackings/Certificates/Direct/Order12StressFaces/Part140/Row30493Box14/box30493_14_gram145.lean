module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

/-! # Gram checks for row 30493 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram144_left.bind (run row30493Orientation.signs 2 0x98327032))).map Grid.toRows)
private def box30493_14_gram145_run0 : Option (Grid 12) := box30493_14_gram145_run0Rows.map Grid.ofRows
private theorem box30493_14_gram145_run0_eq : (box30493_14_gram144_left.bind (run row30493Orientation.signs 2 0x98327032)) = box30493_14_gram145_run0 := by decide +kernel

private theorem box30493_14_gram145_run : box30493_14_gram144_left.bind (run row30493Orientation.signs 2 0x98327032) = box30493_14_gram145_run0 :=
  box30493_14_gram145_run0_eq

private def box30493_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram145_run0 0 0 3 5 (-79558347738528) false).map Grid.toRows)
private def box30493_14_gram145_left : Option (Grid 12) := box30493_14_gram145_leftRows.map Grid.ofRows
private theorem box30493_14_gram145_left_eq : splitChild? row30493Orientation.signs box30493_14_gram145_run0 0 0 3 5 (-79558347738528) false = box30493_14_gram145_left := by decide +kernel

private def box30493_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram145_run0 0 0 3 5 (-79558347738528) true).map Grid.toRows)
private def box30493_14_gram145_right : Option (Grid 12) := box30493_14_gram145_rightRows.map Grid.ofRows
private theorem box30493_14_gram145_right_eq : splitChild? row30493Orientation.signs box30493_14_gram145_run0 0 0 3 5 (-79558347738528) true = box30493_14_gram145_right := by decide +kernel

private def box30493_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram145_left.bind (run row30493Orientation.signs 5 0x21505493745395325032))).map Grid.toRows)
private def box30493_14_gram146_run0 : Option (Grid 12) := box30493_14_gram146_run0Rows.map Grid.ofRows
private theorem box30493_14_gram146_run0_eq : (box30493_14_gram145_left.bind (run row30493Orientation.signs 5 0x21505493745395325032)) = box30493_14_gram146_run0 := by decide +kernel

private theorem box30493_14_gram146_run : box30493_14_gram145_left.bind (run row30493Orientation.signs 5 0x21505493745395325032) = box30493_14_gram146_run0 :=
  box30493_14_gram146_run0_eq

private def box30493_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram146_run0 0 0 2 3 (88271988336627) false).map Grid.toRows)
private def box30493_14_gram146_left : Option (Grid 12) := box30493_14_gram146_leftRows.map Grid.ofRows
private theorem box30493_14_gram146_left_eq : splitChild? row30493Orientation.signs box30493_14_gram146_run0 0 0 2 3 (88271988336627) false = box30493_14_gram146_left := by decide +kernel

private def box30493_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram146_run0 0 0 2 3 (88271988336627) true).map Grid.toRows)
private def box30493_14_gram146_right : Option (Grid 12) := box30493_14_gram146_rightRows.map Grid.ofRows
private theorem box30493_14_gram146_right_eq : splitChild? row30493Orientation.signs box30493_14_gram146_run0 0 0 2 3 (88271988336627) true = box30493_14_gram146_right := by decide +kernel

private def box30493_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram146_left.bind (run row30493Orientation.signs 32 0x74b5547174b5547174b5547174b5547174b5547174b5b4315431b1a4a1b34392b431423174914391743174504210b175917574934391403171203120a3b89286917598535471b860215071207498b375b07597838073986395638753865363526052753270325032))).map Grid.toRows)
private def box30493_14_gram147_run0 : Option (Grid 12) := box30493_14_gram147_run0Rows.map Grid.ofRows
private theorem box30493_14_gram147_run0_eq : (box30493_14_gram146_left.bind (run row30493Orientation.signs 32 0x74b5547174b5547174b5547174b5547174b5547174b5b4315431b1a4a1b34392b431423174914391743174504210b175917574934391403171203120a3b89286917598535471b860215071207498b375b07597838073986395638753865363526052753270325032)) = box30493_14_gram147_run0 := by decide +kernel

private def box30493_14_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram147_run0.bind (run row30493Orientation.signs 20 0x74b5547174b5547174b5547174b5547174b5547174b5b4315431b1a4a1b34392b431423174914391))).map Grid.toRows)
private def box30493_14_gram147_run32 : Option (Grid 12) := box30493_14_gram147_run32Rows.map Grid.ofRows
private theorem box30493_14_gram147_run32_eq : (box30493_14_gram147_run0.bind (run row30493Orientation.signs 20 0x74b5547174b5547174b5547174b5547174b5547174b5b4315431b1a4a1b34392b431423174914391)) = box30493_14_gram147_run32 := by decide +kernel

private theorem box30493_14_gram147_run : box30493_14_gram146_left.bind (run row30493Orientation.signs 52 0x74b5547174b5547174b5547174b5547174b5547174b5b4315431b1a4a1b34392b431423174914391743174504210b175917574934391403171203120a3b89286917598535471b860215071207498b375b07597838073986395638753865363526052753270325032) = box30493_14_gram147_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x74b5547174b5547174b5547174b5547174b5547174b5b4315431b1a4a1b34392b431423174914391743174504210b175917574934391403171203120a3b89286917598535471b860215071207498b375b07597838073986395638753865363526052753270325032 box30493_14_gram147_run0_eq (box30493_14_gram147_run32_eq)

private def box30493_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram147_run32 0 0 3 5 (-82379458042963) false).map Grid.toRows)
private def box30493_14_gram147_left : Option (Grid 12) := box30493_14_gram147_leftRows.map Grid.ofRows
private theorem box30493_14_gram147_left_eq : splitChild? row30493Orientation.signs box30493_14_gram147_run32 0 0 3 5 (-82379458042963) false = box30493_14_gram147_left := by decide +kernel

private def box30493_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram147_run32 0 0 3 5 (-82379458042963) true).map Grid.toRows)
private def box30493_14_gram147_right : Option (Grid 12) := box30493_14_gram147_rightRows.map Grid.ofRows
private theorem box30493_14_gram147_right_eq : splitChild? row30493Orientation.signs box30493_14_gram147_run32 0 0 3 5 (-82379458042963) true = box30493_14_gram147_right := by decide +kernel

private def box30493_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram147_left.bind (run row30493Orientation.signs 32 0x928498424231312084bab4a89286b4759853849243924231b860b560215084ba4297928674b574954395b475b0759783807395639853875386538253635260529532753250325471))).map Grid.toRows)
private def box30493_14_gram148_run0 : Option (Grid 12) := box30493_14_gram148_run0Rows.map Grid.ofRows
private theorem box30493_14_gram148_run0_eq : (box30493_14_gram147_left.bind (run row30493Orientation.signs 32 0x928498424231312084bab4a89286b4759853849243924231b860b560215084ba4297928674b574954395b475b0759783807395639853875386538253635260529532753250325471)) = box30493_14_gram148_run0 := by decide +kernel

private def box30493_14_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram148_run0.bind (run row30493Orientation.signs 4 0x9284984242313120))).map Grid.toRows)
private def box30493_14_gram148_run32 : Option (Grid 12) := box30493_14_gram148_run32Rows.map Grid.ofRows
private theorem box30493_14_gram148_run32_eq : (box30493_14_gram148_run0.bind (run row30493Orientation.signs 4 0x9284984242313120)) = box30493_14_gram148_run32 := by decide +kernel

private theorem box30493_14_gram148_run : box30493_14_gram147_left.bind (run row30493Orientation.signs 36 0x928498424231312084bab4a89286b4759853849243924231b860b560215084ba4297928674b574954395b475b0759783807395639853875386538253635260529532753250325471) = box30493_14_gram148_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x928498424231312084bab4a89286b4759853849243924231b860b560215084ba4297928674b574954395b475b0759783807395639853875386538253635260529532753250325471 box30493_14_gram148_run0_eq (box30493_14_gram148_run32_eq)

def box30493_14_gram148 : Tree 12 := .close 36 0x928498424231312084bab4a89286b4759853849243924231b860b560215084ba4297928674b574954395b475b0759783807395639853875386538253635260529532753250325471
private theorem box30493_14_gram148_checked : box30493_14_gram148.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram147_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram148_run (by decide +kernel)

private def box30493_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram147_right.bind (run row30493Orientation.signs 32 0x9284425384924392547142317120312084ba4297928674b59853b453439254714231b860215071203120928674b5439580739563985387538653825321536352605250325471))).map Grid.toRows)
private def box30493_14_gram149_run0 : Option (Grid 12) := box30493_14_gram149_run0Rows.map Grid.ofRows
private theorem box30493_14_gram149_run0_eq : (box30493_14_gram147_right.bind (run row30493Orientation.signs 32 0x9284425384924392547142317120312084ba4297928674b59853b453439254714231b860215071203120928674b5439580739563985387538653825321536352605250325471)) = box30493_14_gram149_run0 := by decide +kernel

private def box30493_14_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram149_run0.bind (run row30493Orientation.signs 3 0x928442538492))).map Grid.toRows)
private def box30493_14_gram149_run32 : Option (Grid 12) := box30493_14_gram149_run32Rows.map Grid.ofRows
private theorem box30493_14_gram149_run32_eq : (box30493_14_gram149_run0.bind (run row30493Orientation.signs 3 0x928442538492)) = box30493_14_gram149_run32 := by decide +kernel

private theorem box30493_14_gram149_run : box30493_14_gram147_right.bind (run row30493Orientation.signs 35 0x9284425384924392547142317120312084ba4297928674b59853b453439254714231b860215071203120928674b5439580739563985387538653825321536352605250325471) = box30493_14_gram149_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x9284425384924392547142317120312084ba4297928674b59853b453439254714231b860215071203120928674b5439580739563985387538653825321536352605250325471 box30493_14_gram149_run0_eq (box30493_14_gram149_run32_eq)

def box30493_14_gram149 : Tree 12 := .close 35 0x9284425384924392547142317120312084ba4297928674b59853b453439254714231b860215071203120928674b5439580739563985387538653825321536352605250325471
private theorem box30493_14_gram149_checked : box30493_14_gram149.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram149_run (by decide +kernel)

def box30493_14_gram147 : Tree 12 := .split 52 0x74b5547174b5547174b5547174b5547174b5547174b5b4315431b1a4a1b34392b431423174914391743174504210b175917574934391403171203120a3b89286917598535471b860215071207498b375b07597838073986395638753865363526052753270325032 3 5 (-82379458042963) box30493_14_gram148 box30493_14_gram149
private theorem box30493_14_gram147_checked : box30493_14_gram147.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram146_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram147_run box30493_14_gram147_left_eq box30493_14_gram147_right_eq box30493_14_gram148_checked box30493_14_gram149_checked

private def box30493_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram146_right.bind (run row30493Orientation.signs 32 0xa6b3a382a280a3b8a061b3756175b075a6b3a2b3a1b3a0b3a083a680b860b56071203120a3b8b375b175b075b860b56021507120b0757683a08380739563b263a0638753865382532153635260529832753270325032))).map Grid.toRows)
private def box30493_14_gram150_run0 : Option (Grid 12) := box30493_14_gram150_run0Rows.map Grid.ofRows
private theorem box30493_14_gram150_run0_eq : (box30493_14_gram146_right.bind (run row30493Orientation.signs 32 0xa6b3a382a280a3b8a061b3756175b075a6b3a2b3a1b3a0b3a083a680b860b56071203120a3b8b375b175b075b860b56021507120b0757683a08380739563b263a0638753865382532153635260529832753270325032)) = box30493_14_gram150_run0 := by decide +kernel

private def box30493_14_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram150_run0.bind (run row30493Orientation.signs 11 0xa6b3a382a280a3b8a061b3756175b075a6b3a2b3a1b3))).map Grid.toRows)
private def box30493_14_gram150_run32 : Option (Grid 12) := box30493_14_gram150_run32Rows.map Grid.ofRows
private theorem box30493_14_gram150_run32_eq : (box30493_14_gram150_run0.bind (run row30493Orientation.signs 11 0xa6b3a382a280a3b8a061b3756175b075a6b3a2b3a1b3)) = box30493_14_gram150_run32 := by decide +kernel

private theorem box30493_14_gram150_run : box30493_14_gram146_right.bind (run row30493Orientation.signs 43 0xa6b3a382a280a3b8a061b3756175b075a6b3a2b3a1b3a0b3a083a680b860b56071203120a3b8b375b175b075b860b56021507120b0757683a08380739563b263a0638753865382532153635260529832753270325032) = box30493_14_gram150_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xa6b3a382a280a3b8a061b3756175b075a6b3a2b3a1b3a0b3a083a680b860b56071203120a3b8b375b175b075b860b56021507120b0757683a08380739563b263a0638753865382532153635260529832753270325032 box30493_14_gram150_run0_eq (box30493_14_gram150_run32_eq)

private def box30493_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram150_run32 0 0 3 5 (-82379458042963) false).map Grid.toRows)
private def box30493_14_gram150_left : Option (Grid 12) := box30493_14_gram150_leftRows.map Grid.ofRows
private theorem box30493_14_gram150_left_eq : splitChild? row30493Orientation.signs box30493_14_gram150_run32 0 0 3 5 (-82379458042963) false = box30493_14_gram150_left := by decide +kernel

private def box30493_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram150_run32 0 0 3 5 (-82379458042963) true).map Grid.toRows)
private def box30493_14_gram150_right : Option (Grid 12) := box30493_14_gram150_rightRows.map Grid.ofRows
private theorem box30493_14_gram150_right_eq : splitChild? row30493Orientation.signs box30493_14_gram150_run32 0 0 3 5 (-82379458042963) true = box30493_14_gram150_right := by decide +kernel

private def box30493_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram150_left.bind (run row30493Orientation.signs 32 0x81baa185b175a194a5b38173a982a382a280b86071203120a0b892869175b0759853a061a6b0b860b5602150a0b86175b075978376838073956398538753865382536352605275325032a061))).map Grid.toRows)
private def box30493_14_gram151_run0 : Option (Grid 12) := box30493_14_gram151_run0Rows.map Grid.ofRows
private theorem box30493_14_gram151_run0_eq : (box30493_14_gram150_left.bind (run row30493Orientation.signs 32 0x81baa185b175a194a5b38173a982a382a280b86071203120a0b892869175b0759853a061a6b0b860b5602150a0b86175b075978376838073956398538753865382536352605275325032a061)) = box30493_14_gram151_run0 := by decide +kernel

private def box30493_14_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram151_run0.bind (run row30493Orientation.signs 6 0x81baa185b175a194a5b38173))).map Grid.toRows)
private def box30493_14_gram151_run32 : Option (Grid 12) := box30493_14_gram151_run32Rows.map Grid.ofRows
private theorem box30493_14_gram151_run32_eq : (box30493_14_gram151_run0.bind (run row30493Orientation.signs 6 0x81baa185b175a194a5b38173)) = box30493_14_gram151_run32 := by decide +kernel

private theorem box30493_14_gram151_run : box30493_14_gram150_left.bind (run row30493Orientation.signs 38 0x81baa185b175a194a5b38173a982a382a280b86071203120a0b892869175b0759853a061a6b0b860b5602150a0b86175b075978376838073956398538753865382536352605275325032a061) = box30493_14_gram151_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x81baa185b175a194a5b38173a982a382a280b86071203120a0b892869175b0759853a061a6b0b860b5602150a0b86175b075978376838073956398538753865382536352605275325032a061 box30493_14_gram151_run0_eq (box30493_14_gram151_run32_eq)

def box30493_14_gram151 : Tree 12 := .close 38 0x81baa185b175a194a5b38173a982a382a280b86071203120a0b892869175b0759853a061a6b0b860b5602150a0b86175b075978376838073956398538753865382536352605275325032a061
private theorem box30493_14_gram151_checked : box30493_14_gram151.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram150_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram151_run (by decide +kernel)

private def box30493_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram150_right.bind (run row30493Orientation.signs 32 0x81bab175a1948173a982a280b860b560a16071203120a0b892869175b0759853a061a6b0b860b56021507120a0b86175b0759783768380739563985387538653825321536352605275325032a061b860b560))).map Grid.toRows)
private def box30493_14_gram152_run0 : Option (Grid 12) := box30493_14_gram152_run0Rows.map Grid.ofRows
private theorem box30493_14_gram152_run0_eq : (box30493_14_gram150_right.bind (run row30493Orientation.signs 32 0x81bab175a1948173a982a280b860b560a16071203120a0b892869175b0759853a061a6b0b860b56021507120a0b86175b0759783768380739563985387538653825321536352605275325032a061b860b560)) = box30493_14_gram152_run0 := by decide +kernel

private def box30493_14_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram152_run0.bind (run row30493Orientation.signs 9 0x81bab175a1948173a982a280b860b560a160))).map Grid.toRows)
private def box30493_14_gram152_run32 : Option (Grid 12) := box30493_14_gram152_run32Rows.map Grid.ofRows
private theorem box30493_14_gram152_run32_eq : (box30493_14_gram152_run0.bind (run row30493Orientation.signs 9 0x81bab175a1948173a982a280b860b560a160)) = box30493_14_gram152_run32 := by decide +kernel

private theorem box30493_14_gram152_run : box30493_14_gram150_right.bind (run row30493Orientation.signs 41 0x81bab175a1948173a982a280b860b560a16071203120a0b892869175b0759853a061a6b0b860b56021507120a0b86175b0759783768380739563985387538653825321536352605275325032a061b860b560) = box30493_14_gram152_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81bab175a1948173a982a280b860b560a16071203120a0b892869175b0759853a061a6b0b860b56021507120a0b86175b0759783768380739563985387538653825321536352605275325032a061b860b560 box30493_14_gram152_run0_eq (box30493_14_gram152_run32_eq)

def box30493_14_gram152 : Tree 12 := .close 41 0x81bab175a1948173a982a280b860b560a16071203120a0b892869175b0759853a061a6b0b860b56021507120a0b86175b0759783768380739563985387538653825321536352605275325032a061b860b560
private theorem box30493_14_gram152_checked : box30493_14_gram152.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram150_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram152_run (by decide +kernel)

def box30493_14_gram150 : Tree 12 := .split 43 0xa6b3a382a280a3b8a061b3756175b075a6b3a2b3a1b3a0b3a083a680b860b56071203120a3b8b375b175b075b860b56021507120b0757683a08380739563b263a0638753865382532153635260529832753270325032 3 5 (-82379458042963) box30493_14_gram151 box30493_14_gram152
private theorem box30493_14_gram150_checked : box30493_14_gram150.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram150_run box30493_14_gram150_left_eq box30493_14_gram150_right_eq box30493_14_gram151_checked box30493_14_gram152_checked

def box30493_14_gram146 : Tree 12 := .split 5 0x21505493745395325032 2 3 (88271988336627) box30493_14_gram147 box30493_14_gram150
private theorem box30493_14_gram146_checked : box30493_14_gram146.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram146_run box30493_14_gram146_left_eq box30493_14_gram146_right_eq box30493_14_gram147_checked box30493_14_gram150_checked

private def box30493_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram145_right.bind (run row30493Orientation.signs 7 0x7120215054937453825321535032))).map Grid.toRows)
private def box30493_14_gram153_run0 : Option (Grid 12) := box30493_14_gram153_run0Rows.map Grid.ofRows
private theorem box30493_14_gram153_run0_eq : (box30493_14_gram145_right.bind (run row30493Orientation.signs 7 0x7120215054937453825321535032)) = box30493_14_gram153_run0 := by decide +kernel

private theorem box30493_14_gram153_run : box30493_14_gram145_right.bind (run row30493Orientation.signs 7 0x7120215054937453825321535032) = box30493_14_gram153_run0 :=
  box30493_14_gram153_run0_eq

private def box30493_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram153_run0 0 0 2 3 (88271988336627) false).map Grid.toRows)
private def box30493_14_gram153_left : Option (Grid 12) := box30493_14_gram153_leftRows.map Grid.ofRows
private theorem box30493_14_gram153_left_eq : splitChild? row30493Orientation.signs box30493_14_gram153_run0 0 0 2 3 (88271988336627) false = box30493_14_gram153_left := by decide +kernel

private def box30493_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram153_run0 0 0 2 3 (88271988336627) true).map Grid.toRows)
private def box30493_14_gram153_right : Option (Grid 12) := box30493_14_gram153_rightRows.map Grid.ofRows
private theorem box30493_14_gram153_right_eq : splitChild? row30493Orientation.signs box30493_14_gram153_run0 0 0 2 3 (88271988336627) true = box30493_14_gram153_right := by decide +kernel

private def box30493_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram153_left.bind (run row30493Orientation.signs 32 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450712031209286b1947493b953b853985343915471405121507120312042107498b3759175978398639563b2638753865382532153635275327032503240313120))).map Grid.toRows)
private def box30493_14_gram154_run0 : Option (Grid 12) := box30493_14_gram154_run0Rows.map Grid.ofRows
private theorem box30493_14_gram154_run0_eq : (box30493_14_gram153_left.bind (run row30493Orientation.signs 32 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450712031209286b1947493b953b853985343915471405121507120312042107498b3759175978398639563b2638753865382532153635275327032503240313120)) = box30493_14_gram154_run0 := by decide +kernel

private def box30493_14_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram154_run0.bind (run row30493Orientation.signs 32 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450))).map Grid.toRows)
private def box30493_14_gram154_run32 : Option (Grid 12) := box30493_14_gram154_run32Rows.map Grid.ofRows
private theorem box30493_14_gram154_run32_eq : (box30493_14_gram154_run0.bind (run row30493Orientation.signs 32 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450)) = box30493_14_gram154_run32 := by decide +kernel

private def box30493_14_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram154_run32.bind (run row30493Orientation.signs 32 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392))).map Grid.toRows)
private def box30493_14_gram154_run64 : Option (Grid 12) := box30493_14_gram154_run64Rows.map Grid.ofRows
private theorem box30493_14_gram154_run64_eq : (box30493_14_gram154_run32.bind (run row30493Orientation.signs 32 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392)) = box30493_14_gram154_run64 := by decide +kernel

private def box30493_14_gram154_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram154_run64.bind (run row30493Orientation.signs 18 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571))).map Grid.toRows)
private def box30493_14_gram154_run96 : Option (Grid 12) := box30493_14_gram154_run96Rows.map Grid.ofRows
private theorem box30493_14_gram154_run96_eq : (box30493_14_gram154_run64.bind (run row30493Orientation.signs 18 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571)) = box30493_14_gram154_run96 := by decide +kernel

private theorem box30493_14_gram154_run : box30493_14_gram153_left.bind (run row30493Orientation.signs 114 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450712031209286b1947493b953b853985343915471405121507120312042107498b3759175978398639563b2638753865382532153635275327032503240313120) = box30493_14_gram154_run96 :=
  run_from_eq row30493Orientation.signs 32 82 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450712031209286b1947493b953b853985343915471405121507120312042107498b3759175978398639563b2638753865382532153635275327032503240313120 box30493_14_gram154_run0_eq (run_from_eq row30493Orientation.signs 32 50 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450 box30493_14_gram154_run32_eq (run_from_eq row30493Orientation.signs 32 18 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392 box30493_14_gram154_run64_eq (box30493_14_gram154_run96_eq)))

private def box30493_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram154_run96 0 0 3 5 (-76737237434094) false).map Grid.toRows)
private def box30493_14_gram154_left : Option (Grid 12) := box30493_14_gram154_leftRows.map Grid.ofRows
private theorem box30493_14_gram154_left_eq : splitChild? row30493Orientation.signs box30493_14_gram154_run96 0 0 3 5 (-76737237434094) false = box30493_14_gram154_left := by decide +kernel

private def box30493_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram154_run96 0 0 3 5 (-76737237434094) true).map Grid.toRows)
private def box30493_14_gram154_right : Option (Grid 12) := box30493_14_gram154_rightRows.map Grid.ofRows
private theorem box30493_14_gram154_right_eq : splitChild? row30493Orientation.signs box30493_14_gram154_run96 0 0 3 5 (-76737237434094) true = box30493_14_gram154_right := by decide +kernel

private def box30493_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram154_left.bind (run row30493Orientation.signs 4 0x5296928498538253))).map Grid.toRows)
private def box30493_14_gram155_run0 : Option (Grid 12) := box30493_14_gram155_run0Rows.map Grid.ofRows
private theorem box30493_14_gram155_run0_eq : (box30493_14_gram154_left.bind (run row30493Orientation.signs 4 0x5296928498538253)) = box30493_14_gram155_run0 := by decide +kernel

private theorem box30493_14_gram155_run : box30493_14_gram154_left.bind (run row30493Orientation.signs 4 0x5296928498538253) = box30493_14_gram155_run0 :=
  box30493_14_gram155_run0_eq

def box30493_14_gram155 : Tree 12 := .close 4 0x5296928498538253
private theorem box30493_14_gram155_checked : box30493_14_gram155.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram154_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram155_run (by decide +kernel)

private def box30493_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram154_right.bind (run row30493Orientation.signs 21 0xb4a8b896b4966485b975b8a4b594b954978395839563b953985387538653b45384924392635298427532))).map Grid.toRows)
private def box30493_14_gram156_run0 : Option (Grid 12) := box30493_14_gram156_run0Rows.map Grid.ofRows
private theorem box30493_14_gram156_run0_eq : (box30493_14_gram154_right.bind (run row30493Orientation.signs 21 0xb4a8b896b4966485b975b8a4b594b954978395839563b953985387538653b45384924392635298427532)) = box30493_14_gram156_run0 := by decide +kernel

private theorem box30493_14_gram156_run : box30493_14_gram154_right.bind (run row30493Orientation.signs 21 0xb4a8b896b4966485b975b8a4b594b954978395839563b953985387538653b45384924392635298427532) = box30493_14_gram156_run0 :=
  box30493_14_gram156_run0_eq

def box30493_14_gram156 : Tree 12 := .close 21 0xb4a8b896b4966485b975b8a4b594b954978395839563b953985387538653b45384924392635298427532
private theorem box30493_14_gram156_checked : box30493_14_gram156.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram154_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram156_run (by decide +kernel)

def box30493_14_gram154 : Tree 12 := .split 114 0x84bab4a8429792b674b5b975b475b8a4b95497839583b853b4534253849243929842b571547184ba429792b674b57495b475b375b8a4b194b954b953b853425384924392b571547184ba429792b674b57495b475b375b8a4b194b954b953425384924392b571547184ba429792b674b57495b475b194b954b4534253547174b574954395547174b5547174b5547174b5547174b5b4315431b17591754392749142317450712031209286b1947493b953b853985343915471405121507120312042107498b3759175978398639563b2638753865382532153635275327032503240313120 3 5 (-76737237434094) box30493_14_gram155 box30493_14_gram156
private theorem box30493_14_gram154_checked : box30493_14_gram154.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram153_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram154_run box30493_14_gram154_left_eq box30493_14_gram154_right_eq box30493_14_gram155_checked box30493_14_gram156_checked

private def box30493_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram153_right.bind (run row30493Orientation.signs 32 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175749398537632439154714051b8602150712031207498b975b3759175b075978380739563b2638753865382532153635260529832953275327032503240313120))).map Grid.toRows)
private def box30493_14_gram157_run0 : Option (Grid 12) := box30493_14_gram157_run0Rows.map Grid.ofRows
private theorem box30493_14_gram157_run0_eq : (box30493_14_gram153_right.bind (run row30493Orientation.signs 32 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175749398537632439154714051b8602150712031207498b975b3759175b075978380739563b2638753865382532153635260529832953275327032503240313120)) = box30493_14_gram157_run0 := by decide +kernel

private def box30493_14_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram157_run0.bind (run row30493Orientation.signs 32 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175))).map Grid.toRows)
private def box30493_14_gram157_run32 : Option (Grid 12) := box30493_14_gram157_run32Rows.map Grid.ofRows
private theorem box30493_14_gram157_run32_eq : (box30493_14_gram157_run0.bind (run row30493Orientation.signs 32 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175)) = box30493_14_gram157_run32 := by decide +kernel

private def box30493_14_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram157_run32.bind (run row30493Orientation.signs 22 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b0614297))).map Grid.toRows)
private def box30493_14_gram157_run64 : Option (Grid 12) := box30493_14_gram157_run64Rows.map Grid.ofRows
private theorem box30493_14_gram157_run64_eq : (box30493_14_gram157_run32.bind (run row30493Orientation.signs 22 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b0614297)) = box30493_14_gram157_run64 := by decide +kernel

private theorem box30493_14_gram157_run : box30493_14_gram153_right.bind (run row30493Orientation.signs 86 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175749398537632439154714051b8602150712031207498b975b3759175b075978380739563b2638753865382532153635260529832953275327032503240313120) = box30493_14_gram157_run64 :=
  run_from_eq row30493Orientation.signs 32 54 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175749398537632439154714051b8602150712031207498b975b3759175b075978380739563b2638753865382532153635260529832953275327032503240313120 box30493_14_gram157_run0_eq (run_from_eq row30493Orientation.signs 32 22 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175 box30493_14_gram157_run32_eq (box30493_14_gram157_run64_eq))

private def box30493_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram157_run64 0 0 3 5 (-76737237434094) false).map Grid.toRows)
private def box30493_14_gram157_left : Option (Grid 12) := box30493_14_gram157_leftRows.map Grid.ofRows
private theorem box30493_14_gram157_left_eq : splitChild? row30493Orientation.signs box30493_14_gram157_run64 0 0 3 5 (-76737237434094) false = box30493_14_gram157_left := by decide +kernel

private def box30493_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram157_run64 0 0 3 5 (-76737237434094) true).map Grid.toRows)
private def box30493_14_gram157_right : Option (Grid 12) := box30493_14_gram157_rightRows.map Grid.ofRows
private theorem box30493_14_gram157_right_eq : splitChild? row30493Orientation.signs box30493_14_gram157_run64 0 0 3 5 (-76737237434094) true = box30493_14_gram157_right := by decide +kernel

private def box30493_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram157_left.bind (run row30493Orientation.signs 25 0x92659584928495839853425384929842547184ba429792b6b89643954295b975b95497839563985387538653635295327532))).map Grid.toRows)
private def box30493_14_gram158_run0 : Option (Grid 12) := box30493_14_gram158_run0Rows.map Grid.ofRows
private theorem box30493_14_gram158_run0_eq : (box30493_14_gram157_left.bind (run row30493Orientation.signs 25 0x92659584928495839853425384929842547184ba429792b6b89643954295b975b95497839563985387538653635295327532)) = box30493_14_gram158_run0 := by decide +kernel

private theorem box30493_14_gram158_run : box30493_14_gram157_left.bind (run row30493Orientation.signs 25 0x92659584928495839853425384929842547184ba429792b6b89643954295b975b95497839563985387538653635295327532) = box30493_14_gram158_run0 :=
  box30493_14_gram158_run0_eq

def box30493_14_gram158 : Tree 12 := .close 25 0x92659584928495839853425384929842547184ba429792b6b89643954295b975b95497839563985387538653635295327532
private theorem box30493_14_gram158_checked : box30493_14_gram158.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram157_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram158_run (by decide +kernel)

private def box30493_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram157_right.bind (run row30493Orientation.signs 27 0x8294985342535471712084ba429792b6b89674954395b975b475b8a49574b95497839563b26398538753865321538492635275325471))).map Grid.toRows)
private def box30493_14_gram159_run0 : Option (Grid 12) := box30493_14_gram159_run0Rows.map Grid.ofRows
private theorem box30493_14_gram159_run0_eq : (box30493_14_gram157_right.bind (run row30493Orientation.signs 27 0x8294985342535471712084ba429792b6b89674954395b975b475b8a49574b95497839563b26398538753865321538492635275325471)) = box30493_14_gram159_run0 := by decide +kernel

private theorem box30493_14_gram159_run : box30493_14_gram157_right.bind (run row30493Orientation.signs 27 0x8294985342535471712084ba429792b6b89674954395b975b475b8a49574b95497839563b26398538753865321538492635275325471) = box30493_14_gram159_run0 :=
  box30493_14_gram159_run0_eq

def box30493_14_gram159 : Tree 12 := .close 27 0x8294985342535471712084ba429792b6b89674954395b975b475b8a49574b95497839563b26398538753865321538492635275325471
private theorem box30493_14_gram159_checked : box30493_14_gram159.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram157_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram159_run (by decide +kernel)

def box30493_14_gram157 : Tree 12 := .split 86 0x84ba74b57495b475b8a49574425384925471b86084ba429792b674b574954395b475b95442535471b061429774b574954395b1a4547174b5b475547174b57495547174b5547174b5547174b5b4315431b1a4a1b374914391b431b17591756175b194745071203120a3b89175749398537632439154714051b8602150712031207498b975b3759175b075978380739563b2638753865382532153635260529832953275327032503240313120 3 5 (-76737237434094) box30493_14_gram158 box30493_14_gram159
private theorem box30493_14_gram157_checked : box30493_14_gram157.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram153_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram157_run box30493_14_gram157_left_eq box30493_14_gram157_right_eq box30493_14_gram158_checked box30493_14_gram159_checked

def box30493_14_gram153 : Tree 12 := .split 7 0x7120215054937453825321535032 2 3 (88271988336627) box30493_14_gram154 box30493_14_gram157
private theorem box30493_14_gram153_checked : box30493_14_gram153.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram145_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram153_run box30493_14_gram153_left_eq box30493_14_gram153_right_eq box30493_14_gram154_checked box30493_14_gram157_checked

def box30493_14_gram145 : Tree 12 := .split 2 0x98327032 3 5 (-79558347738528) box30493_14_gram146 box30493_14_gram153
theorem box30493_14_gram145_checked : box30493_14_gram145.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram144_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram145_run box30493_14_gram145_left_eq box30493_14_gram145_right_eq box30493_14_gram146_checked box30493_14_gram153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
