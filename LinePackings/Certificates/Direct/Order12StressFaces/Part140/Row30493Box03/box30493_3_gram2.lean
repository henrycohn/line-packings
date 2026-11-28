module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

/-! # Gram checks for row 30493 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_3_gram2_run : box30493_3_gram1_left.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram1_left :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram1_left

private def box30493_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram1_left 0 0 2 3 (63937605559042) false).map Grid.toRows)
private def box30493_3_gram2_left : Option (Grid 12) := box30493_3_gram2_leftRows.map Grid.ofRows
private theorem box30493_3_gram2_left_eq : splitChild? row30493Orientation.signs box30493_3_gram1_left 0 0 2 3 (63937605559042) false = box30493_3_gram2_left := by decide +kernel

private def box30493_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram1_left 0 0 2 3 (63937605559042) true).map Grid.toRows)
private def box30493_3_gram2_right : Option (Grid 12) := box30493_3_gram2_rightRows.map Grid.ofRows
private theorem box30493_3_gram2_right_eq : splitChild? row30493Orientation.signs box30493_3_gram1_left 0 0 2 3 (63937605559042) true = box30493_3_gram2_right := by decide +kernel

private def box30493_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram2_left.bind (run row30493Orientation.signs 20 0x75627632765063825032327086508073215360528732703250323270703232707032327087207032))).map Grid.toRows)
private def box30493_3_gram3_run0 : Option (Grid 12) := box30493_3_gram3_run0Rows.map Grid.ofRows
private theorem box30493_3_gram3_run0_eq : (box30493_3_gram2_left.bind (run row30493Orientation.signs 20 0x75627632765063825032327086508073215360528732703250323270703232707032327087207032)) = box30493_3_gram3_run0 := by decide +kernel

private theorem box30493_3_gram3_run : box30493_3_gram2_left.bind (run row30493Orientation.signs 20 0x75627632765063825032327086508073215360528732703250323270703232707032327087207032) = box30493_3_gram3_run0 :=
  box30493_3_gram3_run0_eq

private def box30493_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram3_run0 0 0 3 5 (-131083651187699) false).map Grid.toRows)
private def box30493_3_gram3_left : Option (Grid 12) := box30493_3_gram3_leftRows.map Grid.ofRows
private theorem box30493_3_gram3_left_eq : splitChild? row30493Orientation.signs box30493_3_gram3_run0 0 0 3 5 (-131083651187699) false = box30493_3_gram3_left := by decide +kernel

private def box30493_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram3_run0 0 0 3 5 (-131083651187699) true).map Grid.toRows)
private def box30493_3_gram3_right : Option (Grid 12) := box30493_3_gram3_rightRows.map Grid.ofRows
private theorem box30493_3_gram3_right_eq : splitChild? row30493Orientation.signs box30493_3_gram3_run0 0 0 3 5 (-131083651187699) true = box30493_3_gram3_right := by decide +kernel

private def box30493_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram3_left.bind (run row30493Orientation.signs 32 0x821081baa1b3b860b360b1608160a3b8b375b1753175b0758073875360727562763270325032b3715371506163513270b860b560b360b1608650765061507120b1753175b07580738753715321536052703250325371753171203120))).map Grid.toRows)
private def box30493_3_gram4_run0 : Option (Grid 12) := box30493_3_gram4_run0Rows.map Grid.ofRows
private theorem box30493_3_gram4_run0_eq : (box30493_3_gram3_left.bind (run row30493Orientation.signs 32 0x821081baa1b3b860b360b1608160a3b8b375b1753175b0758073875360727562763270325032b3715371506163513270b860b560b360b1608650765061507120b1753175b07580738753715321536052703250325371753171203120)) = box30493_3_gram4_run0 := by decide +kernel

private def box30493_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram4_run0.bind (run row30493Orientation.signs 14 0x821081baa1b3b860b360b1608160a3b8b375b1753175b07580738753))).map Grid.toRows)
private def box30493_3_gram4_run32 : Option (Grid 12) := box30493_3_gram4_run32Rows.map Grid.ofRows
private theorem box30493_3_gram4_run32_eq : (box30493_3_gram4_run0.bind (run row30493Orientation.signs 14 0x821081baa1b3b860b360b1608160a3b8b375b1753175b07580738753)) = box30493_3_gram4_run32 := by decide +kernel

private theorem box30493_3_gram4_run : box30493_3_gram3_left.bind (run row30493Orientation.signs 46 0x821081baa1b3b860b360b1608160a3b8b375b1753175b0758073875360727562763270325032b3715371506163513270b860b560b360b1608650765061507120b1753175b07580738753715321536052703250325371753171203120) = box30493_3_gram4_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x821081baa1b3b860b360b1608160a3b8b375b1753175b0758073875360727562763270325032b3715371506163513270b860b560b360b1608650765061507120b1753175b07580738753715321536052703250325371753171203120 box30493_3_gram4_run0_eq (box30493_3_gram4_run32_eq)

def box30493_3_gram4 : Tree 12 := .close 46 0x821081baa1b3b860b360b1608160a3b8b375b1753175b0758073875360727562763270325032b3715371506163513270b860b560b360b1608650765061507120b1753175b07580738753715321536052703250325371753171203120
private theorem box30493_3_gram4_checked : box30493_3_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram4_run (by decide +kernel)

private def box30493_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram3_right.bind (run row30493Orientation.signs 32 0xa3b83270b860b56081608650765071203120b375b07580736052873275327032503240313270b56021503120b07570323270703250323270b560b07575327032503232708253b3626352605270325032))).map Grid.toRows)
private def box30493_3_gram5_run0 : Option (Grid 12) := box30493_3_gram5_run0Rows.map Grid.ofRows
private theorem box30493_3_gram5_run0_eq : (box30493_3_gram3_right.bind (run row30493Orientation.signs 32 0xa3b83270b860b56081608650765071203120b375b07580736052873275327032503240313270b56021503120b07570323270703250323270b560b07575327032503232708253b3626352605270325032)) = box30493_3_gram5_run0 := by decide +kernel

private def box30493_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram5_run0.bind (run row30493Orientation.signs 8 0xa3b83270b860b5608160865076507120))).map Grid.toRows)
private def box30493_3_gram5_run32 : Option (Grid 12) := box30493_3_gram5_run32Rows.map Grid.ofRows
private theorem box30493_3_gram5_run32_eq : (box30493_3_gram5_run0.bind (run row30493Orientation.signs 8 0xa3b83270b860b5608160865076507120)) = box30493_3_gram5_run32 := by decide +kernel

private theorem box30493_3_gram5_run : box30493_3_gram3_right.bind (run row30493Orientation.signs 40 0xa3b83270b860b56081608650765071203120b375b07580736052873275327032503240313270b56021503120b07570323270703250323270b560b07575327032503232708253b3626352605270325032) = box30493_3_gram5_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0xa3b83270b860b56081608650765071203120b375b07580736052873275327032503240313270b56021503120b07570323270703250323270b560b07575327032503232708253b3626352605270325032 box30493_3_gram5_run0_eq (box30493_3_gram5_run32_eq)

private def box30493_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram5_run32 0 0 3 5 (-121065298574572) false).map Grid.toRows)
private def box30493_3_gram5_left : Option (Grid 12) := box30493_3_gram5_leftRows.map Grid.ofRows
private theorem box30493_3_gram5_left_eq : splitChild? row30493Orientation.signs box30493_3_gram5_run32 0 0 3 5 (-121065298574572) false = box30493_3_gram5_left := by decide +kernel

private def box30493_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram5_run32 0 0 3 5 (-121065298574572) true).map Grid.toRows)
private def box30493_3_gram5_right : Option (Grid 12) := box30493_3_gram5_rightRows.map Grid.ofRows
private theorem box30493_3_gram5_right_eq : splitChild? row30493Orientation.signs box30493_3_gram5_run32 0 0 3 5 (-121065298574572) true = box30493_3_gram5_right := by decide +kernel

private def box30493_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram5_left.bind (run row30493Orientation.signs 31 0xa194a1b3b1a3a982a38298329132b1609286a2b3a1b3a25398328650b230a3b89286b375b275b1753175b075a5b380738753865382536352983275325032))).map Grid.toRows)
private def box30493_3_gram6_run0 : Option (Grid 12) := box30493_3_gram6_run0Rows.map Grid.ofRows
private theorem box30493_3_gram6_run0_eq : (box30493_3_gram5_left.bind (run row30493Orientation.signs 31 0xa194a1b3b1a3a982a38298329132b1609286a2b3a1b3a25398328650b230a3b89286b375b275b1753175b075a5b380738753865382536352983275325032)) = box30493_3_gram6_run0 := by decide +kernel

private theorem box30493_3_gram6_run : box30493_3_gram5_left.bind (run row30493Orientation.signs 31 0xa194a1b3b1a3a982a38298329132b1609286a2b3a1b3a25398328650b230a3b89286b375b275b1753175b075a5b380738753865382536352983275325032) = box30493_3_gram6_run0 :=
  box30493_3_gram6_run0_eq

def box30493_3_gram6 : Tree 12 := .close 31 0xa194a1b3b1a3a982a38298329132b1609286a2b3a1b3a25398328650b230a3b89286b375b275b1753175b075a5b380738753865382536352983275325032
private theorem box30493_3_gram6_checked : box30493_3_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram6_run (by decide +kernel)

private def box30493_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram5_right.bind (run row30493Orientation.signs 32 0x41a3a14343a2a3924392a382a941a2314231918031802180421081baa3b89286a185b3759175a5b3a2b3a28381738073b26398329732873290324391b860b560b160816086502150b230a3b890b6b89692869185b975b37591756175b0758173807398639563875386538253635260529832953275325032))).map Grid.toRows)
private def box30493_3_gram7_run0 : Option (Grid 12) := box30493_3_gram7_run0Rows.map Grid.ofRows
private theorem box30493_3_gram7_run0_eq : (box30493_3_gram5_right.bind (run row30493Orientation.signs 32 0x41a3a14343a2a3924392a382a941a2314231918031802180421081baa3b89286a185b3759175a5b3a2b3a28381738073b26398329732873290324391b860b560b160816086502150b230a3b890b6b89692869185b975b37591756175b0758173807398639563875386538253635260529832953275325032)) = box30493_3_gram7_run0 := by decide +kernel

private def box30493_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram7_run0.bind (run row30493Orientation.signs 28 0x41a3a14343a2a3924392a382a941a2314231918031802180421081baa3b89286a185b3759175a5b3a2b3a28381738073b263983297328732))).map Grid.toRows)
private def box30493_3_gram7_run32 : Option (Grid 12) := box30493_3_gram7_run32Rows.map Grid.ofRows
private theorem box30493_3_gram7_run32_eq : (box30493_3_gram7_run0.bind (run row30493Orientation.signs 28 0x41a3a14343a2a3924392a382a941a2314231918031802180421081baa3b89286a185b3759175a5b3a2b3a28381738073b263983297328732)) = box30493_3_gram7_run32 := by decide +kernel

private theorem box30493_3_gram7_run : box30493_3_gram5_right.bind (run row30493Orientation.signs 60 0x41a3a14343a2a3924392a382a941a2314231918031802180421081baa3b89286a185b3759175a5b3a2b3a28381738073b26398329732873290324391b860b560b160816086502150b230a3b890b6b89692869185b975b37591756175b0758173807398639563875386538253635260529832953275325032) = box30493_3_gram7_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x41a3a14343a2a3924392a382a941a2314231918031802180421081baa3b89286a185b3759175a5b3a2b3a28381738073b26398329732873290324391b860b560b160816086502150b230a3b890b6b89692869185b975b37591756175b0758173807398639563875386538253635260529832953275325032 box30493_3_gram7_run0_eq (box30493_3_gram7_run32_eq)

def box30493_3_gram7 : Tree 12 := .close 60 0x41a3a14343a2a3924392a382a941a2314231918031802180421081baa3b89286a185b3759175a5b3a2b3a28381738073b26398329732873290324391b860b560b160816086502150b230a3b890b6b89692869185b975b37591756175b0758173807398639563875386538253635260529832953275325032
private theorem box30493_3_gram7_checked : box30493_3_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram7_run (by decide +kernel)

def box30493_3_gram5 : Tree 12 := .split 40 0xa3b83270b860b56081608650765071203120b375b07580736052873275327032503240313270b56021503120b07570323270703250323270b560b07575327032503232708253b3626352605270325032 3 5 (-121065298574572) box30493_3_gram6 box30493_3_gram7
private theorem box30493_3_gram5_checked : box30493_3_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram5_run box30493_3_gram5_left_eq box30493_3_gram5_right_eq box30493_3_gram6_checked box30493_3_gram7_checked

def box30493_3_gram3 : Tree 12 := .split 20 0x75627632765063825032327086508073215360528732703250323270703232707032327087207032 3 5 (-131083651187699) box30493_3_gram4 box30493_3_gram5
private theorem box30493_3_gram3_checked : box30493_3_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram3_run box30493_3_gram3_left_eq box30493_3_gram3_right_eq box30493_3_gram4_checked box30493_3_gram5_checked

private theorem box30493_3_gram8_run : box30493_3_gram2_right.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram2_right :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram2_right

private def box30493_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram2_right 0 0 3 5 (-142457260825394) false).map Grid.toRows)
private def box30493_3_gram8_left : Option (Grid 12) := box30493_3_gram8_leftRows.map Grid.ofRows
private theorem box30493_3_gram8_left_eq : splitChild? row30493Orientation.signs box30493_3_gram2_right 0 0 3 5 (-142457260825394) false = box30493_3_gram8_left := by decide +kernel

private def box30493_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram2_right 0 0 3 5 (-142457260825394) true).map Grid.toRows)
private def box30493_3_gram8_right : Option (Grid 12) := box30493_3_gram8_rightRows.map Grid.ofRows
private theorem box30493_3_gram8_right_eq : splitChild? row30493Orientation.signs box30493_3_gram2_right 0 0 3 5 (-142457260825394) true = box30493_3_gram8_right := by decide +kernel

private def box30493_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram8_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_3_gram9_run0 : Option (Grid 12) := box30493_3_gram9_run0Rows.map Grid.ofRows
private theorem box30493_3_gram9_run0_eq : (box30493_3_gram8_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_3_gram9_run0 := by decide +kernel

private theorem box30493_3_gram9_run : box30493_3_gram8_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_3_gram9_run0 :=
  box30493_3_gram9_run0_eq

def box30493_3_gram9 : Tree 12 := .close 1 0x5032
private theorem box30493_3_gram9_checked : box30493_3_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram9_run (by decide +kernel)

private def box30493_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram8_right.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_3_gram10_run0 : Option (Grid 12) := box30493_3_gram10_run0Rows.map Grid.ofRows
private theorem box30493_3_gram10_run0_eq : (box30493_3_gram8_right.bind (run row30493Orientation.signs 1 0x7153)) = box30493_3_gram10_run0 := by decide +kernel

private theorem box30493_3_gram10_run : box30493_3_gram8_right.bind (run row30493Orientation.signs 1 0x7153) = box30493_3_gram10_run0 :=
  box30493_3_gram10_run0_eq

private def box30493_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram10_run0 0 0 2 3 (87492275760242) false).map Grid.toRows)
private def box30493_3_gram10_left : Option (Grid 12) := box30493_3_gram10_leftRows.map Grid.ofRows
private theorem box30493_3_gram10_left_eq : splitChild? row30493Orientation.signs box30493_3_gram10_run0 0 0 2 3 (87492275760242) false = box30493_3_gram10_left := by decide +kernel

private def box30493_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram10_run0 0 0 2 3 (87492275760242) true).map Grid.toRows)
private def box30493_3_gram10_right : Option (Grid 12) := box30493_3_gram10_rightRows.map Grid.ofRows
private theorem box30493_3_gram10_right_eq : splitChild? row30493Orientation.signs box30493_3_gram10_run0 0 0 2 3 (87492275760242) true = box30493_3_gram10_right := by decide +kernel

private def box30493_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram10_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_3_gram11_run0 : Option (Grid 12) := box30493_3_gram11_run0Rows.map Grid.ofRows
private theorem box30493_3_gram11_run0_eq : (box30493_3_gram10_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_3_gram11_run0 := by decide +kernel

private theorem box30493_3_gram11_run : box30493_3_gram10_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_3_gram11_run0 :=
  box30493_3_gram11_run0_eq

private def box30493_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram11_run0 0 0 3 5 (-126752103393419) false).map Grid.toRows)
private def box30493_3_gram11_left : Option (Grid 12) := box30493_3_gram11_leftRows.map Grid.ofRows
private theorem box30493_3_gram11_left_eq : splitChild? row30493Orientation.signs box30493_3_gram11_run0 0 0 3 5 (-126752103393419) false = box30493_3_gram11_left := by decide +kernel

private def box30493_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram11_run0 0 0 3 5 (-126752103393419) true).map Grid.toRows)
private def box30493_3_gram11_right : Option (Grid 12) := box30493_3_gram11_rightRows.map Grid.ofRows
private theorem box30493_3_gram11_right_eq : splitChild? row30493Orientation.signs box30493_3_gram11_run0 0 0 3 5 (-126752103393419) true = box30493_3_gram11_right := by decide +kernel

private def box30493_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram11_left.bind (run row30493Orientation.signs 7 0x5061615254938753715321539532))).map Grid.toRows)
private def box30493_3_gram12_run0 : Option (Grid 12) := box30493_3_gram12_run0Rows.map Grid.ofRows
private theorem box30493_3_gram12_run0_eq : (box30493_3_gram11_left.bind (run row30493Orientation.signs 7 0x5061615254938753715321539532)) = box30493_3_gram12_run0 := by decide +kernel

private theorem box30493_3_gram12_run : box30493_3_gram11_left.bind (run row30493Orientation.signs 7 0x5061615254938753715321539532) = box30493_3_gram12_run0 :=
  box30493_3_gram12_run0_eq

private def box30493_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram12_run0 0 0 2 3 (75363993003722) false).map Grid.toRows)
private def box30493_3_gram12_left : Option (Grid 12) := box30493_3_gram12_leftRows.map Grid.ofRows
private theorem box30493_3_gram12_left_eq : splitChild? row30493Orientation.signs box30493_3_gram12_run0 0 0 2 3 (75363993003722) false = box30493_3_gram12_left := by decide +kernel

private def box30493_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram12_run0 0 0 2 3 (75363993003722) true).map Grid.toRows)
private def box30493_3_gram12_right : Option (Grid 12) := box30493_3_gram12_rightRows.map Grid.ofRows
private theorem box30493_3_gram12_right_eq : splitChild? row30493Orientation.signs box30493_3_gram12_run0 0 0 2 3 (75363993003722) true = box30493_3_gram12_right := by decide +kernel

private def box30493_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram12_left.bind (run row30493Orientation.signs 32 0x54834392421084ba438540855480b45084bab860b560b450b07554717531743140317421b560865071204210b075807343926052873270325032423140313120))).map Grid.toRows)
private def box30493_3_gram13_run0 : Option (Grid 12) := box30493_3_gram13_run0Rows.map Grid.ofRows
private theorem box30493_3_gram13_run0_eq : (box30493_3_gram12_left.bind (run row30493Orientation.signs 32 0x54834392421084ba438540855480b45084bab860b560b450b07554717531743140317421b560865071204210b075807343926052873270325032423140313120)) = box30493_3_gram13_run0 := by decide +kernel

private theorem box30493_3_gram13_run : box30493_3_gram12_left.bind (run row30493Orientation.signs 32 0x54834392421084ba438540855480b45084bab860b560b450b07554717531743140317421b560865071204210b075807343926052873270325032423140313120) = box30493_3_gram13_run0 :=
  box30493_3_gram13_run0_eq

def box30493_3_gram13 : Tree 12 := .close 32 0x54834392421084ba438540855480b45084bab860b560b450b07554717531743140317421b560865071204210b075807343926052873270325032423140313120
private theorem box30493_3_gram13_checked : box30493_3_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram13_run (by decide +kernel)

private def box30493_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram12_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_3_gram14_run0 : Option (Grid 12) := box30493_3_gram14_run0Rows.map Grid.ofRows
private theorem box30493_3_gram14_run0_eq : (box30493_3_gram12_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_3_gram14_run0 := by decide +kernel

private theorem box30493_3_gram14_run : box30493_3_gram12_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_3_gram14_run0 :=
  box30493_3_gram14_run0_eq

def box30493_3_gram14 : Tree 12 := .close 1 0x2153
private theorem box30493_3_gram14_checked : box30493_3_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram14_run (by decide +kernel)

def box30493_3_gram12 : Tree 12 := .split 7 0x5061615254938753715321539532 2 3 (75363993003722) box30493_3_gram13 box30493_3_gram14
private theorem box30493_3_gram12_checked : box30493_3_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram12_run box30493_3_gram12_left_eq box30493_3_gram12_right_eq box30493_3_gram13_checked box30493_3_gram14_checked

private theorem box30493_3_gram15_run : box30493_3_gram11_right.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram11_right :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram11_right

private def box30493_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram11_right 0 0 2 3 (75714940659642) false).map Grid.toRows)
private def box30493_3_gram15_left : Option (Grid 12) := box30493_3_gram15_leftRows.map Grid.ofRows
private theorem box30493_3_gram15_left_eq : splitChild? row30493Orientation.signs box30493_3_gram11_right 0 0 2 3 (75714940659642) false = box30493_3_gram15_left := by decide +kernel

private def box30493_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram11_right 0 0 2 3 (75714940659642) true).map Grid.toRows)
private def box30493_3_gram15_right : Option (Grid 12) := box30493_3_gram15_rightRows.map Grid.ofRows
private theorem box30493_3_gram15_right_eq : splitChild? row30493Orientation.signs box30493_3_gram11_right 0 0 2 3 (75714940659642) true = box30493_3_gram15_right := by decide +kernel

private def box30493_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram15_left.bind (run row30493Orientation.signs 5 0xb360b075873270325032))).map Grid.toRows)
private def box30493_3_gram16_run0 : Option (Grid 12) := box30493_3_gram16_run0Rows.map Grid.ofRows
private theorem box30493_3_gram16_run0_eq : (box30493_3_gram15_left.bind (run row30493Orientation.signs 5 0xb360b075873270325032)) = box30493_3_gram16_run0 := by decide +kernel

private theorem box30493_3_gram16_run : box30493_3_gram15_left.bind (run row30493Orientation.signs 5 0xb360b075873270325032) = box30493_3_gram16_run0 :=
  box30493_3_gram16_run0_eq

private def box30493_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram16_run0 0 0 3 5 (-118899524677432) false).map Grid.toRows)
private def box30493_3_gram16_left : Option (Grid 12) := box30493_3_gram16_leftRows.map Grid.ofRows
private theorem box30493_3_gram16_left_eq : splitChild? row30493Orientation.signs box30493_3_gram16_run0 0 0 3 5 (-118899524677432) false = box30493_3_gram16_left := by decide +kernel

private def box30493_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram16_run0 0 0 3 5 (-118899524677432) true).map Grid.toRows)
private def box30493_3_gram16_right : Option (Grid 12) := box30493_3_gram16_rightRows.map Grid.ofRows
private theorem box30493_3_gram16_right_eq : splitChild? row30493Orientation.signs box30493_3_gram16_run0 0 0 3 5 (-118899524677432) true = box30493_3_gram16_right := by decide +kernel

private def box30493_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram16_left.bind (run row30493Orientation.signs 14 0xb860b075756276328650765080738753715321536352605295325032))).map Grid.toRows)
private def box30493_3_gram17_run0 : Option (Grid 12) := box30493_3_gram17_run0Rows.map Grid.ofRows
private theorem box30493_3_gram17_run0_eq : (box30493_3_gram16_left.bind (run row30493Orientation.signs 14 0xb860b075756276328650765080738753715321536352605295325032)) = box30493_3_gram17_run0 := by decide +kernel

private theorem box30493_3_gram17_run : box30493_3_gram16_left.bind (run row30493Orientation.signs 14 0xb860b075756276328650765080738753715321536352605295325032) = box30493_3_gram17_run0 :=
  box30493_3_gram17_run0_eq

private def box30493_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram17_run0 0 0 2 3 (69826273109342) false).map Grid.toRows)
private def box30493_3_gram17_left : Option (Grid 12) := box30493_3_gram17_leftRows.map Grid.ofRows
private theorem box30493_3_gram17_left_eq : splitChild? row30493Orientation.signs box30493_3_gram17_run0 0 0 2 3 (69826273109342) false = box30493_3_gram17_left := by decide +kernel

private def box30493_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram17_run0 0 0 2 3 (69826273109342) true).map Grid.toRows)
private def box30493_3_gram17_right : Option (Grid 12) := box30493_3_gram17_rightRows.map Grid.ofRows
private theorem box30493_3_gram17_right_eq : splitChild? row30493Orientation.signs box30493_3_gram17_run0 0 0 2 3 (69826273109342) true = box30493_3_gram17_right := by decide +kernel

private def box30493_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram17_left.bind (run row30493Orientation.signs 32 0x54b0548084bab4a8b4964085b97584929832973254816480428084bab4969286b975b9539853b860b5608160865064104210b375b0758073956387538653825363526052753270325032423140313120))).map Grid.toRows)
private def box30493_3_gram18_run0 : Option (Grid 12) := box30493_3_gram18_run0Rows.map Grid.ofRows
private theorem box30493_3_gram18_run0_eq : (box30493_3_gram17_left.bind (run row30493Orientation.signs 32 0x54b0548084bab4a8b4964085b97584929832973254816480428084bab4969286b975b9539853b860b5608160865064104210b375b0758073956387538653825363526052753270325032423140313120)) = box30493_3_gram18_run0 := by decide +kernel

private def box30493_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram18_run0.bind (run row30493Orientation.signs 8 0x54b0548084bab4a8b4964085b9758492))).map Grid.toRows)
private def box30493_3_gram18_run32 : Option (Grid 12) := box30493_3_gram18_run32Rows.map Grid.ofRows
private theorem box30493_3_gram18_run32_eq : (box30493_3_gram18_run0.bind (run row30493Orientation.signs 8 0x54b0548084bab4a8b4964085b9758492)) = box30493_3_gram18_run32 := by decide +kernel

private theorem box30493_3_gram18_run : box30493_3_gram17_left.bind (run row30493Orientation.signs 40 0x54b0548084bab4a8b4964085b97584929832973254816480428084bab4969286b975b9539853b860b5608160865064104210b375b0758073956387538653825363526052753270325032423140313120) = box30493_3_gram18_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x54b0548084bab4a8b4964085b97584929832973254816480428084bab4969286b975b9539853b860b5608160865064104210b375b0758073956387538653825363526052753270325032423140313120 box30493_3_gram18_run0_eq (box30493_3_gram18_run32_eq)

def box30493_3_gram18 : Tree 12 := .close 40 0x54b0548084bab4a8b4964085b97584929832973254816480428084bab4969286b975b9539853b860b5608160865064104210b375b0758073956387538653825363526052753270325032423140313120
private theorem box30493_3_gram18_checked : box30493_3_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram18_run (by decide +kernel)

private def box30493_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram17_right.bind (run row30493Orientation.signs 32 0xb5a3a583a382a361a251a6b0a580b560a0b8b0a8a085b375b075a5b3a2b3a083a253a0414031b860b560b230a3b8b375b275b075a5b3a1b3439261524231b860b560b16086503120a3b8b375b175b07580738253215363526052753270325032))).map Grid.toRows)
private def box30493_3_gram19_run0 : Option (Grid 12) := box30493_3_gram19_run0Rows.map Grid.ofRows
private theorem box30493_3_gram19_run0_eq : (box30493_3_gram17_right.bind (run row30493Orientation.signs 32 0xb5a3a583a382a361a251a6b0a580b560a0b8b0a8a085b375b075a5b3a2b3a083a253a0414031b860b560b230a3b8b375b275b075a5b3a1b3439261524231b860b560b16086503120a3b8b375b175b07580738253215363526052753270325032)) = box30493_3_gram19_run0 := by decide +kernel

private def box30493_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram19_run0.bind (run row30493Orientation.signs 16 0xb5a3a583a382a361a251a6b0a580b560a0b8b0a8a085b375b075a5b3a2b3a083))).map Grid.toRows)
private def box30493_3_gram19_run32 : Option (Grid 12) := box30493_3_gram19_run32Rows.map Grid.ofRows
private theorem box30493_3_gram19_run32_eq : (box30493_3_gram19_run0.bind (run row30493Orientation.signs 16 0xb5a3a583a382a361a251a6b0a580b560a0b8b0a8a085b375b075a5b3a2b3a083)) = box30493_3_gram19_run32 := by decide +kernel

private theorem box30493_3_gram19_run : box30493_3_gram17_right.bind (run row30493Orientation.signs 48 0xb5a3a583a382a361a251a6b0a580b560a0b8b0a8a085b375b075a5b3a2b3a083a253a0414031b860b560b230a3b8b375b275b075a5b3a1b3439261524231b860b560b16086503120a3b8b375b175b07580738253215363526052753270325032) = box30493_3_gram19_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0xb5a3a583a382a361a251a6b0a580b560a0b8b0a8a085b375b075a5b3a2b3a083a253a0414031b860b560b230a3b8b375b275b075a5b3a1b3439261524231b860b560b16086503120a3b8b375b175b07580738253215363526052753270325032 box30493_3_gram19_run0_eq (box30493_3_gram19_run32_eq)

def box30493_3_gram19 : Tree 12 := .close 48 0xb5a3a583a382a361a251a6b0a580b560a0b8b0a8a085b375b075a5b3a2b3a083a253a0414031b860b560b230a3b8b375b275b075a5b3a1b3439261524231b860b560b16086503120a3b8b375b175b07580738253215363526052753270325032
private theorem box30493_3_gram19_checked : box30493_3_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram19_run (by decide +kernel)

def box30493_3_gram17 : Tree 12 := .split 14 0xb860b075756276328650765080738753715321536352605295325032 2 3 (69826273109342) box30493_3_gram18 box30493_3_gram19
private theorem box30493_3_gram17_checked : box30493_3_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram17_run box30493_3_gram17_left_eq box30493_3_gram17_right_eq box30493_3_gram18_checked box30493_3_gram19_checked

private def box30493_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram16_right.bind (run row30493Orientation.signs 1 0x8253))).map Grid.toRows)
private def box30493_3_gram20_run0 : Option (Grid 12) := box30493_3_gram20_run0Rows.map Grid.ofRows
private theorem box30493_3_gram20_run0_eq : (box30493_3_gram16_right.bind (run row30493Orientation.signs 1 0x8253)) = box30493_3_gram20_run0 := by decide +kernel

private theorem box30493_3_gram20_run : box30493_3_gram16_right.bind (run row30493Orientation.signs 1 0x8253) = box30493_3_gram20_run0 :=
  box30493_3_gram20_run0_eq

private def box30493_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram20_run0 0 0 2 3 (69826273109342) false).map Grid.toRows)
private def box30493_3_gram20_left : Option (Grid 12) := box30493_3_gram20_leftRows.map Grid.ofRows
private theorem box30493_3_gram20_left_eq : splitChild? row30493Orientation.signs box30493_3_gram20_run0 0 0 2 3 (69826273109342) false = box30493_3_gram20_left := by decide +kernel

private def box30493_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram20_run0 0 0 2 3 (69826273109342) true).map Grid.toRows)
private def box30493_3_gram20_right : Option (Grid 12) := box30493_3_gram20_rightRows.map Grid.ofRows
private theorem box30493_3_gram20_right_eq : splitChild? row30493Orientation.signs box30493_3_gram20_run0 0 0 2 3 (69826273109342) true = box30493_3_gram20_right := by decide +kernel

private def box30493_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram20_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a2b3a1b3b253a253b2303120a3b89185b375a5b3b860b560b16081602150a3b8b8969286b975b375b075807395638753865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_3_gram21_run0 : Option (Grid 12) := box30493_3_gram21_run0Rows.map Grid.ofRows
private theorem box30493_3_gram21_run0_eq : (box30493_3_gram20_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832a2b3a1b3b253a253b2303120a3b89185b375a5b3b860b560b16081602150a3b8b8969286b975b375b075807395638753865382536352605298329532753270325032)) = box30493_3_gram21_run0 := by decide +kernel

private def box30493_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram21_run0.bind (run row30493Orientation.signs 7 0xa194a1b3b1a3a982a3829832a2b3))).map Grid.toRows)
private def box30493_3_gram21_run32 : Option (Grid 12) := box30493_3_gram21_run32Rows.map Grid.ofRows
private theorem box30493_3_gram21_run32_eq : (box30493_3_gram21_run0.bind (run row30493Orientation.signs 7 0xa194a1b3b1a3a982a3829832a2b3)) = box30493_3_gram21_run32 := by decide +kernel

private theorem box30493_3_gram21_run : box30493_3_gram20_left.bind (run row30493Orientation.signs 39 0xa194a1b3b1a3a982a3829832a2b3a1b3b253a253b2303120a3b89185b375a5b3b860b560b16081602150a3b8b8969286b975b375b075807395638753865382536352605298329532753270325032) = box30493_3_gram21_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0xa194a1b3b1a3a982a3829832a2b3a1b3b253a253b2303120a3b89185b375a5b3b860b560b16081602150a3b8b8969286b975b375b075807395638753865382536352605298329532753270325032 box30493_3_gram21_run0_eq (box30493_3_gram21_run32_eq)

def box30493_3_gram21 : Tree 12 := .close 39 0xa194a1b3b1a3a982a3829832a2b3a1b3b253a253b2303120a3b89185b375a5b3b860b560b16081602150a3b8b8969286b975b375b075807395638753865382536352605298329532753270325032
private theorem box30493_3_gram21_checked : box30493_3_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram21_run (by decide +kernel)

private def box30493_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram20_right.bind (run row30493Orientation.signs 26 0x821081baa185a5b3b860b560b160a3b8b375b0758173b860b560816061503120b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_3_gram22_run0 : Option (Grid 12) := box30493_3_gram22_run0Rows.map Grid.ofRows
private theorem box30493_3_gram22_run0_eq : (box30493_3_gram20_right.bind (run row30493Orientation.signs 26 0x821081baa185a5b3b860b560b160a3b8b375b0758173b860b560816061503120b075807387538653215363526052753270325032)) = box30493_3_gram22_run0 := by decide +kernel

private theorem box30493_3_gram22_run : box30493_3_gram20_right.bind (run row30493Orientation.signs 26 0x821081baa185a5b3b860b560b160a3b8b375b0758173b860b560816061503120b075807387538653215363526052753270325032) = box30493_3_gram22_run0 :=
  box30493_3_gram22_run0_eq

def box30493_3_gram22 : Tree 12 := .close 26 0x821081baa185a5b3b860b560b160a3b8b375b0758173b860b560816061503120b075807387538653215363526052753270325032
private theorem box30493_3_gram22_checked : box30493_3_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram22_run (by decide +kernel)

def box30493_3_gram20 : Tree 12 := .split 1 0x8253 2 3 (69826273109342) box30493_3_gram21 box30493_3_gram22
private theorem box30493_3_gram20_checked : box30493_3_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram20_run box30493_3_gram20_left_eq box30493_3_gram20_right_eq box30493_3_gram21_checked box30493_3_gram22_checked

def box30493_3_gram16 : Tree 12 := .split 5 0xb360b075873270325032 3 5 (-118899524677432) box30493_3_gram17 box30493_3_gram20
private theorem box30493_3_gram16_checked : box30493_3_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram16_run box30493_3_gram16_left_eq box30493_3_gram16_right_eq box30493_3_gram17_checked box30493_3_gram20_checked

private def box30493_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram15_right.bind (run row30493Orientation.signs 13 0x6410421061524031b360765071203120b0752153605270325032))).map Grid.toRows)
private def box30493_3_gram23_run0 : Option (Grid 12) := box30493_3_gram23_run0Rows.map Grid.ofRows
private theorem box30493_3_gram23_run0_eq : (box30493_3_gram15_right.bind (run row30493Orientation.signs 13 0x6410421061524031b360765071203120b0752153605270325032)) = box30493_3_gram23_run0 := by decide +kernel

private theorem box30493_3_gram23_run : box30493_3_gram15_right.bind (run row30493Orientation.signs 13 0x6410421061524031b360765071203120b0752153605270325032) = box30493_3_gram23_run0 :=
  box30493_3_gram23_run0_eq

private def box30493_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram23_run0 0 0 3 5 (-118899524677432) false).map Grid.toRows)
private def box30493_3_gram23_left : Option (Grid 12) := box30493_3_gram23_leftRows.map Grid.ofRows
private theorem box30493_3_gram23_left_eq : splitChild? row30493Orientation.signs box30493_3_gram23_run0 0 0 3 5 (-118899524677432) false = box30493_3_gram23_left := by decide +kernel

private def box30493_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram23_run0 0 0 3 5 (-118899524677432) true).map Grid.toRows)
private def box30493_3_gram23_right : Option (Grid 12) := box30493_3_gram23_rightRows.map Grid.ofRows
private theorem box30493_3_gram23_right_eq : splitChild? row30493Orientation.signs box30493_3_gram23_run0 0 0 3 5 (-118899524677432) true = box30493_3_gram23_right := by decide +kernel

private def box30493_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram23_left.bind (run row30493Orientation.signs 32 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b45043104210a3b8b375b0754392607275626152763254715061635175317431423140317421b860b56086503120b0758073875371536153215363526052543250327531))).map Grid.toRows)
private def box30493_3_gram24_run0 : Option (Grid 12) := box30493_3_gram24_run0Rows.map Grid.ofRows
private theorem box30493_3_gram24_run0_eq : (box30493_3_gram23_left.bind (run row30493Orientation.signs 32 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b45043104210a3b8b375b0754392607275626152763254715061635175317431423140317421b860b56086503120b0758073875371536153215363526052543250327531)) = box30493_3_gram24_run0 := by decide +kernel

private def box30493_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram24_run0.bind (run row30493Orientation.signs 32 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b4504310))).map Grid.toRows)
private def box30493_3_gram24_run32 : Option (Grid 12) := box30493_3_gram24_run32Rows.map Grid.ofRows
private theorem box30493_3_gram24_run32_eq : (box30493_3_gram24_run0.bind (run row30493Orientation.signs 32 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b4504310)) = box30493_3_gram24_run32 := by decide +kernel

private def box30493_3_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram24_run32.bind (run row30493Orientation.signs 6 0x538484534392548042808230))).map Grid.toRows)
private def box30493_3_gram24_run64 : Option (Grid 12) := box30493_3_gram24_run64Rows.map Grid.ofRows
private theorem box30493_3_gram24_run64_eq : (box30493_3_gram24_run32.bind (run row30493Orientation.signs 6 0x538484534392548042808230)) = box30493_3_gram24_run64 := by decide +kernel

private theorem box30493_3_gram24_run : box30493_3_gram23_left.bind (run row30493Orientation.signs 70 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b45043104210a3b8b375b0754392607275626152763254715061635175317431423140317421b860b56086503120b0758073875371536153215363526052543250327531) = box30493_3_gram24_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b45043104210a3b8b375b0754392607275626152763254715061635175317431423140317421b860b56086503120b0758073875371536153215363526052543250327531 box30493_3_gram24_run0_eq (run_from_eq row30493Orientation.signs 32 6 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b4504310 box30493_3_gram24_run32_eq (box30493_3_gram24_run64_eq))

def box30493_3_gram24 : Tree 12 := .close 70 0x53848453439254804280823084ba80ba4385b475b075a083b061a0415480b860b5607450743084baa3b8b375b075b1a4a1b3b153439254715061743142314031b860b560b1608650b45043104210a3b8b375b0754392607275626152763254715061635175317431423140317421b860b56086503120b0758073875371536153215363526052543250327531
private theorem box30493_3_gram24_checked : box30493_3_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram24_run (by decide +kernel)

private def box30493_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram23_right.bind (run row30493Orientation.signs 2 0x75627632))).map Grid.toRows)
private def box30493_3_gram25_run0 : Option (Grid 12) := box30493_3_gram25_run0Rows.map Grid.ofRows
private theorem box30493_3_gram25_run0_eq : (box30493_3_gram23_right.bind (run row30493Orientation.signs 2 0x75627632)) = box30493_3_gram25_run0 := by decide +kernel

private theorem box30493_3_gram25_run : box30493_3_gram23_right.bind (run row30493Orientation.signs 2 0x75627632) = box30493_3_gram25_run0 :=
  box30493_3_gram25_run0_eq

private def box30493_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram25_run0 0 0 2 3 (81603608209942) false).map Grid.toRows)
private def box30493_3_gram25_left : Option (Grid 12) := box30493_3_gram25_leftRows.map Grid.ofRows
private theorem box30493_3_gram25_left_eq : splitChild? row30493Orientation.signs box30493_3_gram25_run0 0 0 2 3 (81603608209942) false = box30493_3_gram25_left := by decide +kernel

private def box30493_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram25_run0 0 0 2 3 (81603608209942) true).map Grid.toRows)
private def box30493_3_gram25_right : Option (Grid 12) := box30493_3_gram25_rightRows.map Grid.ofRows
private theorem box30493_3_gram25_right_eq : splitChild? row30493Orientation.signs box30493_3_gram25_run0 0 0 2 3 (81603608209942) true = box30493_3_gram25_right := by decide +kernel

private def box30493_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram25_left.bind (run row30493Orientation.signs 22 0x821081baa185a5b3b860b560b160a3b8b375b075b860b56081608650b0758173807387536052753270325032))).map Grid.toRows)
private def box30493_3_gram26_run0 : Option (Grid 12) := box30493_3_gram26_run0Rows.map Grid.ofRows
private theorem box30493_3_gram26_run0_eq : (box30493_3_gram25_left.bind (run row30493Orientation.signs 22 0x821081baa185a5b3b860b560b160a3b8b375b075b860b56081608650b0758173807387536052753270325032)) = box30493_3_gram26_run0 := by decide +kernel

private theorem box30493_3_gram26_run : box30493_3_gram25_left.bind (run row30493Orientation.signs 22 0x821081baa185a5b3b860b560b160a3b8b375b075b860b56081608650b0758173807387536052753270325032) = box30493_3_gram26_run0 :=
  box30493_3_gram26_run0_eq

def box30493_3_gram26 : Tree 12 := .close 22 0x821081baa185a5b3b860b560b160a3b8b375b075b860b56081608650b0758173807387536052753270325032
private theorem box30493_3_gram26_checked : box30493_3_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram26_run (by decide +kernel)

private def box30493_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram25_right.bind (run row30493Orientation.signs 32 0xb0a5a0855084a054a5b3a583a073a3b140b140515480b560b16084baa3b840b5b375b075b1a4a1b3b15354815061b480b860b56084baa3b8b375b0758173607275627632b860b56081608650b450712031205496b07580738753615321536072756263527632953270325032635140313120))).map Grid.toRows)
private def box30493_3_gram27_run0 : Option (Grid 12) := box30493_3_gram27_run0Rows.map Grid.ofRows
private theorem box30493_3_gram27_run0_eq : (box30493_3_gram25_right.bind (run row30493Orientation.signs 32 0xb0a5a0855084a054a5b3a583a073a3b140b140515480b560b16084baa3b840b5b375b075b1a4a1b3b15354815061b480b860b56084baa3b8b375b0758173607275627632b860b56081608650b450712031205496b07580738753615321536072756263527632953270325032635140313120)) = box30493_3_gram27_run0 := by decide +kernel

private def box30493_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram27_run0.bind (run row30493Orientation.signs 25 0xb0a5a0855084a054a5b3a583a073a3b140b140515480b560b16084baa3b840b5b375b075b1a4a1b3b15354815061b480b860))).map Grid.toRows)
private def box30493_3_gram27_run32 : Option (Grid 12) := box30493_3_gram27_run32Rows.map Grid.ofRows
private theorem box30493_3_gram27_run32_eq : (box30493_3_gram27_run0.bind (run row30493Orientation.signs 25 0xb0a5a0855084a054a5b3a583a073a3b140b140515480b560b16084baa3b840b5b375b075b1a4a1b3b15354815061b480b860)) = box30493_3_gram27_run32 := by decide +kernel

private theorem box30493_3_gram27_run : box30493_3_gram25_right.bind (run row30493Orientation.signs 57 0xb0a5a0855084a054a5b3a583a073a3b140b140515480b560b16084baa3b840b5b375b075b1a4a1b3b15354815061b480b860b56084baa3b8b375b0758173607275627632b860b56081608650b450712031205496b07580738753615321536072756263527632953270325032635140313120) = box30493_3_gram27_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0xb0a5a0855084a054a5b3a583a073a3b140b140515480b560b16084baa3b840b5b375b075b1a4a1b3b15354815061b480b860b56084baa3b8b375b0758173607275627632b860b56081608650b450712031205496b07580738753615321536072756263527632953270325032635140313120 box30493_3_gram27_run0_eq (box30493_3_gram27_run32_eq)

def box30493_3_gram27 : Tree 12 := .close 57 0xb0a5a0855084a054a5b3a583a073a3b140b140515480b560b16084baa3b840b5b375b075b1a4a1b3b15354815061b480b860b56084baa3b8b375b0758173607275627632b860b56081608650b450712031205496b07580738753615321536072756263527632953270325032635140313120
private theorem box30493_3_gram27_checked : box30493_3_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram27_run (by decide +kernel)

def box30493_3_gram25 : Tree 12 := .split 2 0x75627632 2 3 (81603608209942) box30493_3_gram26 box30493_3_gram27
private theorem box30493_3_gram25_checked : box30493_3_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram25_run box30493_3_gram25_left_eq box30493_3_gram25_right_eq box30493_3_gram26_checked box30493_3_gram27_checked

def box30493_3_gram23 : Tree 12 := .split 13 0x6410421061524031b360765071203120b0752153605270325032 3 5 (-118899524677432) box30493_3_gram24 box30493_3_gram25
private theorem box30493_3_gram23_checked : box30493_3_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram23_run box30493_3_gram23_left_eq box30493_3_gram23_right_eq box30493_3_gram24_checked box30493_3_gram25_checked

def box30493_3_gram15 : Tree 12 := .split 0 0x0 2 3 (75714940659642) box30493_3_gram16 box30493_3_gram23
private theorem box30493_3_gram15_checked : box30493_3_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram15_run box30493_3_gram15_left_eq box30493_3_gram15_right_eq box30493_3_gram16_checked box30493_3_gram23_checked

def box30493_3_gram11 : Tree 12 := .split 2 0x87929832 3 5 (-126752103393419) box30493_3_gram12 box30493_3_gram15
private theorem box30493_3_gram11_checked : box30493_3_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram11_run box30493_3_gram11_left_eq box30493_3_gram11_right_eq box30493_3_gram12_checked box30493_3_gram15_checked

private def box30493_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram10_right.bind (run row30493Orientation.signs 32 0xb0a8a086b075a05440b1a061a6b0a5b0b860b560b1606072756276b1b061a041b1a4a18484bab4755471745074b5547174b5b4755497b860b16081608650745074305496b07580737492439260727562873250617631423140316410431043926072876261526351763142314031865071203120215363526052953270325032))).map Grid.toRows)
private def box30493_3_gram28_run0 : Option (Grid 12) := box30493_3_gram28_run0Rows.map Grid.ofRows
private theorem box30493_3_gram28_run0_eq : (box30493_3_gram10_right.bind (run row30493Orientation.signs 32 0xb0a8a086b075a05440b1a061a6b0a5b0b860b560b1606072756276b1b061a041b1a4a18484bab4755471745074b5547174b5b4755497b860b16081608650745074305496b07580737492439260727562873250617631423140316410431043926072876261526351763142314031865071203120215363526052953270325032)) = box30493_3_gram28_run0 := by decide +kernel

private def box30493_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram28_run0.bind (run row30493Orientation.signs 32 0xb0a8a086b075a05440b1a061a6b0a5b0b860b560b1606072756276b1b061a041b1a4a18484bab4755471745074b5547174b5b4755497b860b160816086507450))).map Grid.toRows)
private def box30493_3_gram28_run32 : Option (Grid 12) := box30493_3_gram28_run32Rows.map Grid.ofRows
private theorem box30493_3_gram28_run32_eq : (box30493_3_gram28_run0.bind (run row30493Orientation.signs 32 0xb0a8a086b075a05440b1a061a6b0a5b0b860b560b1606072756276b1b061a041b1a4a18484bab4755471745074b5547174b5b4755497b860b160816086507450)) = box30493_3_gram28_run32 := by decide +kernel

private theorem box30493_3_gram28_run : box30493_3_gram10_right.bind (run row30493Orientation.signs 64 0xb0a8a086b075a05440b1a061a6b0a5b0b860b560b1606072756276b1b061a041b1a4a18484bab4755471745074b5547174b5b4755497b860b16081608650745074305496b07580737492439260727562873250617631423140316410431043926072876261526351763142314031865071203120215363526052953270325032) = box30493_3_gram28_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xb0a8a086b075a05440b1a061a6b0a5b0b860b560b1606072756276b1b061a041b1a4a18484bab4755471745074b5547174b5b4755497b860b16081608650745074305496b07580737492439260727562873250617631423140316410431043926072876261526351763142314031865071203120215363526052953270325032 box30493_3_gram28_run0_eq (box30493_3_gram28_run32_eq)

def box30493_3_gram28 : Tree 12 := .close 64 0xb0a8a086b075a05440b1a061a6b0a5b0b860b560b1606072756276b1b061a041b1a4a18484bab4755471745074b5547174b5b4755497b860b16081608650745074305496b07580737492439260727562873250617631423140316410431043926072876261526351763142314031865071203120215363526052953270325032
private theorem box30493_3_gram28_checked : box30493_3_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram28_run (by decide +kernel)

def box30493_3_gram10 : Tree 12 := .split 1 0x7153 2 3 (87492275760242) box30493_3_gram11 box30493_3_gram28
private theorem box30493_3_gram10_checked : box30493_3_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram10_run box30493_3_gram10_left_eq box30493_3_gram10_right_eq box30493_3_gram11_checked box30493_3_gram28_checked

def box30493_3_gram8 : Tree 12 := .split 0 0x0 3 5 (-142457260825394) box30493_3_gram9 box30493_3_gram10
private theorem box30493_3_gram8_checked : box30493_3_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram8_run box30493_3_gram8_left_eq box30493_3_gram8_right_eq box30493_3_gram9_checked box30493_3_gram10_checked

def box30493_3_gram2 : Tree 12 := .split 0 0x0 2 3 (63937605559042) box30493_3_gram3 box30493_3_gram8
theorem box30493_3_gram2_checked : box30493_3_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram2_run box30493_3_gram2_left_eq box30493_3_gram2_right_eq box30493_3_gram3_checked box30493_3_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
