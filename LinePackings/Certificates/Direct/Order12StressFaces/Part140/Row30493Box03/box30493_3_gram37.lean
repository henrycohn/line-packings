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
private def box30493_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram36_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_3_gram37_run0 : Option (Grid 12) := box30493_3_gram37_run0Rows.map Grid.ofRows
private theorem box30493_3_gram37_run0_eq : (box30493_3_gram36_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_3_gram37_run0 := by decide +kernel

private theorem box30493_3_gram37_run : box30493_3_gram36_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_3_gram37_run0 :=
  box30493_3_gram37_run0_eq

private def box30493_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram37_run0 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box30493_3_gram37_left : Option (Grid 12) := box30493_3_gram37_leftRows.map Grid.ofRows
private theorem box30493_3_gram37_left_eq : splitChild? row30493Orientation.signs box30493_3_gram37_run0 0 0 3 5 (-87492275760244) false = box30493_3_gram37_left := by decide +kernel

private def box30493_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram37_run0 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box30493_3_gram37_right : Option (Grid 12) := box30493_3_gram37_rightRows.map Grid.ofRows
private theorem box30493_3_gram37_right_eq : splitChild? row30493Orientation.signs box30493_3_gram37_run0 0 0 3 5 (-87492275760244) true = box30493_3_gram37_right := by decide +kernel

private theorem box30493_3_gram38_run : box30493_3_gram37_left.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram37_left :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram37_left

private def box30493_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram37_left 0 0 2 3 (75714940659642) false).map Grid.toRows)
private def box30493_3_gram38_left : Option (Grid 12) := box30493_3_gram38_leftRows.map Grid.ofRows
private theorem box30493_3_gram38_left_eq : splitChild? row30493Orientation.signs box30493_3_gram37_left 0 0 2 3 (75714940659642) false = box30493_3_gram38_left := by decide +kernel

private def box30493_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram37_left 0 0 2 3 (75714940659642) true).map Grid.toRows)
private def box30493_3_gram38_right : Option (Grid 12) := box30493_3_gram38_rightRows.map Grid.ofRows
private theorem box30493_3_gram38_right_eq : splitChild? row30493Orientation.signs box30493_3_gram37_left 0 0 2 3 (75714940659642) true = box30493_3_gram38_right := by decide +kernel

private def box30493_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram38_left.bind (run row30493Orientation.signs 1 0xb263))).map Grid.toRows)
private def box30493_3_gram39_run0 : Option (Grid 12) := box30493_3_gram39_run0Rows.map Grid.ofRows
private theorem box30493_3_gram39_run0_eq : (box30493_3_gram38_left.bind (run row30493Orientation.signs 1 0xb263)) = box30493_3_gram39_run0 := by decide +kernel

private theorem box30493_3_gram39_run : box30493_3_gram38_left.bind (run row30493Orientation.signs 1 0xb263) = box30493_3_gram39_run0 :=
  box30493_3_gram39_run0_eq

private def box30493_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram39_run0 0 0 3 5 (-99269610860844) false).map Grid.toRows)
private def box30493_3_gram39_left : Option (Grid 12) := box30493_3_gram39_leftRows.map Grid.ofRows
private theorem box30493_3_gram39_left_eq : splitChild? row30493Orientation.signs box30493_3_gram39_run0 0 0 3 5 (-99269610860844) false = box30493_3_gram39_left := by decide +kernel

private def box30493_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram39_run0 0 0 3 5 (-99269610860844) true).map Grid.toRows)
private def box30493_3_gram39_right : Option (Grid 12) := box30493_3_gram39_rightRows.map Grid.ofRows
private theorem box30493_3_gram39_right_eq : splitChild? row30493Orientation.signs box30493_3_gram39_run0 0 0 3 5 (-99269610860844) true = box30493_3_gram39_right := by decide +kernel

private theorem box30493_3_gram40_run : box30493_3_gram39_left.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram39_left :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram39_left

private def box30493_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram39_left 0 0 2 3 (69826273109342) false).map Grid.toRows)
private def box30493_3_gram40_left : Option (Grid 12) := box30493_3_gram40_leftRows.map Grid.ofRows
private theorem box30493_3_gram40_left_eq : splitChild? row30493Orientation.signs box30493_3_gram39_left 0 0 2 3 (69826273109342) false = box30493_3_gram40_left := by decide +kernel

private def box30493_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram39_left 0 0 2 3 (69826273109342) true).map Grid.toRows)
private def box30493_3_gram40_right : Option (Grid 12) := box30493_3_gram40_rightRows.map Grid.ofRows
private theorem box30493_3_gram40_right_eq : splitChild? row30493Orientation.signs box30493_3_gram39_left 0 0 2 3 (69826273109342) true = box30493_3_gram40_right := by decide +kernel

private def box30493_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram40_left.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3a982a382a2b3a253b1759175a5b371203120a3b89286b27698537632b86076502150b375b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_3_gram41_run0 : Option (Grid 12) := box30493_3_gram41_run0Rows.map Grid.ofRows
private theorem box30493_3_gram41_run0_eq : (box30493_3_gram40_left.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3a982a382a2b3a253b1759175a5b371203120a3b89286b27698537632b86076502150b375b0758073956387538653825363526052753270325032)) = box30493_3_gram41_run0 := by decide +kernel

private def box30493_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram41_run0.bind (run row30493Orientation.signs 1 0x3196))).map Grid.toRows)
private def box30493_3_gram41_run32 : Option (Grid 12) := box30493_3_gram41_run32Rows.map Grid.ofRows
private theorem box30493_3_gram41_run32_eq : (box30493_3_gram41_run0.bind (run row30493Orientation.signs 1 0x3196)) = box30493_3_gram41_run32 := by decide +kernel

private theorem box30493_3_gram41_run : box30493_3_gram40_left.bind (run row30493Orientation.signs 33 0x319691a4a194a1b3a982a382a2b3a253b1759175a5b371203120a3b89286b27698537632b86076502150b375b0758073956387538653825363526052753270325032) = box30493_3_gram41_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x319691a4a194a1b3a982a382a2b3a253b1759175a5b371203120a3b89286b27698537632b86076502150b375b0758073956387538653825363526052753270325032 box30493_3_gram41_run0_eq (box30493_3_gram41_run32_eq)

def box30493_3_gram41 : Tree 12 := .close 33 0x319691a4a194a1b3a982a382a2b3a253b1759175a5b371203120a3b89286b27698537632b86076502150b375b0758073956387538653825363526052753270325032
private theorem box30493_3_gram41_checked : box30493_3_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram41_run (by decide +kernel)

private def box30493_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram40_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a185b175a194a5b3a982a3829832b860b5609286b3759175b075a2b3b253a25398329732b560b075a5b37120a3b892869832b860b56081602150b375b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_3_gram42_run0 : Option (Grid 12) := box30493_3_gram42_run0Rows.map Grid.ofRows
private theorem box30493_3_gram42_run0_eq : (box30493_3_gram40_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a185b175a194a5b3a982a3829832b860b5609286b3759175b075a2b3b253a25398329732b560b075a5b37120a3b892869832b860b56081602150b375b0758073956387538653825363526052753270325032)) = box30493_3_gram42_run0 := by decide +kernel

private def box30493_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram42_run0.bind (run row30493Orientation.signs 12 0x821081bab1a8a185b175a194a5b3a982a3829832b860b560))).map Grid.toRows)
private def box30493_3_gram42_run32 : Option (Grid 12) := box30493_3_gram42_run32Rows.map Grid.ofRows
private theorem box30493_3_gram42_run32_eq : (box30493_3_gram42_run0.bind (run row30493Orientation.signs 12 0x821081bab1a8a185b175a194a5b3a982a3829832b860b560)) = box30493_3_gram42_run32 := by decide +kernel

private theorem box30493_3_gram42_run : box30493_3_gram40_right.bind (run row30493Orientation.signs 44 0x821081bab1a8a185b175a194a5b3a982a3829832b860b5609286b3759175b075a2b3b253a25398329732b560b075a5b37120a3b892869832b860b56081602150b375b0758073956387538653825363526052753270325032) = box30493_3_gram42_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x821081bab1a8a185b175a194a5b3a982a3829832b860b5609286b3759175b075a2b3b253a25398329732b560b075a5b37120a3b892869832b860b56081602150b375b0758073956387538653825363526052753270325032 box30493_3_gram42_run0_eq (box30493_3_gram42_run32_eq)

def box30493_3_gram42 : Tree 12 := .close 44 0x821081bab1a8a185b175a194a5b3a982a3829832b860b5609286b3759175b075a2b3b253a25398329732b560b075a5b37120a3b892869832b860b56081602150b375b0758073956387538653825363526052753270325032
private theorem box30493_3_gram42_checked : box30493_3_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram42_run (by decide +kernel)

def box30493_3_gram40 : Tree 12 := .split 0 0x0 2 3 (69826273109342) box30493_3_gram41 box30493_3_gram42
private theorem box30493_3_gram40_checked : box30493_3_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram40_run box30493_3_gram40_left_eq box30493_3_gram40_right_eq box30493_3_gram41_checked box30493_3_gram42_checked

private def box30493_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram39_right.bind (run row30493Orientation.signs 6 0xb8539853b375956363527532))).map Grid.toRows)
private def box30493_3_gram43_run0 : Option (Grid 12) := box30493_3_gram43_run0Rows.map Grid.ofRows
private theorem box30493_3_gram43_run0_eq : (box30493_3_gram39_right.bind (run row30493Orientation.signs 6 0xb8539853b375956363527532)) = box30493_3_gram43_run0 := by decide +kernel

private theorem box30493_3_gram43_run : box30493_3_gram39_right.bind (run row30493Orientation.signs 6 0xb8539853b375956363527532) = box30493_3_gram43_run0 :=
  box30493_3_gram43_run0_eq

private def box30493_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram43_run0 0 0 2 3 (69826273109342) false).map Grid.toRows)
private def box30493_3_gram43_left : Option (Grid 12) := box30493_3_gram43_leftRows.map Grid.ofRows
private theorem box30493_3_gram43_left_eq : splitChild? row30493Orientation.signs box30493_3_gram43_run0 0 0 2 3 (69826273109342) false = box30493_3_gram43_left := by decide +kernel

private def box30493_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram43_run0 0 0 2 3 (69826273109342) true).map Grid.toRows)
private def box30493_3_gram43_right : Option (Grid 12) := box30493_3_gram43_rightRows.map Grid.ofRows
private theorem box30493_3_gram43_right_eq : splitChild? row30493Orientation.signs box30493_3_gram43_run0 0 0 2 3 (69826273109342) true = box30493_3_gram43_right := by decide +kernel

private def box30493_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram43_left.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382312092b6b1759175a2b3a283b95371602150a3b8b896b975b3759563b26386537653825363526052753270325032))).map Grid.toRows)
private def box30493_3_gram44_run0 : Option (Grid 12) := box30493_3_gram44_run0Rows.map Grid.ofRows
private theorem box30493_3_gram44_run0_eq : (box30493_3_gram43_left.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382312092b6b1759175a2b3a283b95371602150a3b8b896b975b3759563b26386537653825363526052753270325032)) = box30493_3_gram44_run0 := by decide +kernel

private theorem box30493_3_gram44_run : box30493_3_gram43_left.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382312092b6b1759175a2b3a283b95371602150a3b8b896b975b3759563b26386537653825363526052753270325032) = box30493_3_gram44_run0 :=
  box30493_3_gram44_run0_eq

def box30493_3_gram44 : Tree 12 := .close 27 0xa194a1b3a982a382312092b6b1759175a2b3a283b95371602150a3b8b896b975b3759563b26386537653825363526052753270325032
private theorem box30493_3_gram44_checked : box30493_3_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram43_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram44_run (by decide +kernel)

private def box30493_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram43_right.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a38281608120928691756175a2b3a283807398539753b2538732716076502150a3b8b896b975b375956397538653825363526052983276329532753270325032))).map Grid.toRows)
private def box30493_3_gram45_run0 : Option (Grid 12) := box30493_3_gram45_run0Rows.map Grid.ofRows
private theorem box30493_3_gram45_run0_eq : (box30493_3_gram43_right.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a38281608120928691756175a2b3a283807398539753b2538732716076502150a3b8b896b975b375956397538653825363526052983276329532753270325032)) = box30493_3_gram45_run0 := by decide +kernel

private def box30493_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram45_run0.bind (run row30493Orientation.signs 4 0xa185a194a5b3a982))).map Grid.toRows)
private def box30493_3_gram45_run32 : Option (Grid 12) := box30493_3_gram45_run32Rows.map Grid.ofRows
private theorem box30493_3_gram45_run32_eq : (box30493_3_gram45_run0.bind (run row30493Orientation.signs 4 0xa185a194a5b3a982)) = box30493_3_gram45_run32 := by decide +kernel

private theorem box30493_3_gram45_run : box30493_3_gram43_right.bind (run row30493Orientation.signs 36 0xa185a194a5b3a982a38281608120928691756175a2b3a283807398539753b2538732716076502150a3b8b896b975b375956397538653825363526052983276329532753270325032) = box30493_3_gram45_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xa185a194a5b3a982a38281608120928691756175a2b3a283807398539753b2538732716076502150a3b8b896b975b375956397538653825363526052983276329532753270325032 box30493_3_gram45_run0_eq (box30493_3_gram45_run32_eq)

def box30493_3_gram45 : Tree 12 := .close 36 0xa185a194a5b3a982a38281608120928691756175a2b3a283807398539753b2538732716076502150a3b8b896b975b375956397538653825363526052983276329532753270325032
private theorem box30493_3_gram45_checked : box30493_3_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram45_run (by decide +kernel)

def box30493_3_gram43 : Tree 12 := .split 6 0xb8539853b375956363527532 2 3 (69826273109342) box30493_3_gram44 box30493_3_gram45
private theorem box30493_3_gram43_checked : box30493_3_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram43_run box30493_3_gram43_left_eq box30493_3_gram43_right_eq box30493_3_gram44_checked box30493_3_gram45_checked

def box30493_3_gram39 : Tree 12 := .split 1 0xb263 3 5 (-99269610860844) box30493_3_gram40 box30493_3_gram43
private theorem box30493_3_gram39_checked : box30493_3_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram39_run box30493_3_gram39_left_eq box30493_3_gram39_right_eq box30493_3_gram40_checked box30493_3_gram43_checked

private theorem box30493_3_gram46_run : box30493_3_gram38_right.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram38_right :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram38_right

private def box30493_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram38_right 0 0 3 5 (-99269610860844) false).map Grid.toRows)
private def box30493_3_gram46_left : Option (Grid 12) := box30493_3_gram46_leftRows.map Grid.ofRows
private theorem box30493_3_gram46_left_eq : splitChild? row30493Orientation.signs box30493_3_gram38_right 0 0 3 5 (-99269610860844) false = box30493_3_gram46_left := by decide +kernel

private def box30493_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram38_right 0 0 3 5 (-99269610860844) true).map Grid.toRows)
private def box30493_3_gram46_right : Option (Grid 12) := box30493_3_gram46_rightRows.map Grid.ofRows
private theorem box30493_3_gram46_right_eq : splitChild? row30493Orientation.signs box30493_3_gram38_right 0 0 3 5 (-99269610860844) true = box30493_3_gram46_right := by decide +kernel

private def box30493_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram46_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_3_gram47_run0 : Option (Grid 12) := box30493_3_gram47_run0Rows.map Grid.ofRows
private theorem box30493_3_gram47_run0_eq : (box30493_3_gram46_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_3_gram47_run0 := by decide +kernel

private theorem box30493_3_gram47_run : box30493_3_gram46_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_3_gram47_run0 :=
  box30493_3_gram47_run0_eq

private def box30493_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram47_run0 0 0 2 3 (81603608209942) false).map Grid.toRows)
private def box30493_3_gram47_left : Option (Grid 12) := box30493_3_gram47_leftRows.map Grid.ofRows
private theorem box30493_3_gram47_left_eq : splitChild? row30493Orientation.signs box30493_3_gram47_run0 0 0 2 3 (81603608209942) false = box30493_3_gram47_left := by decide +kernel

private def box30493_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram47_run0 0 0 2 3 (81603608209942) true).map Grid.toRows)
private def box30493_3_gram47_right : Option (Grid 12) := box30493_3_gram47_rightRows.map Grid.ofRows
private theorem box30493_3_gram47_right_eq : splitChild? row30493Orientation.signs box30493_3_gram47_run0 0 0 2 3 (81603608209942) true = box30493_3_gram47_right := by decide +kernel

private def box30493_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram47_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a5b3a382a581b8a081baa185b375a5b3a2b3a083b253a253a041b560b160b23081baa3b8a185b375b075a5b381734031b860b560b1603120a3b8b375b175b075b860b560816021507120b075807387538653825363526052753270325032))).map Grid.toRows)
private def box30493_3_gram48_run0 : Option (Grid 12) := box30493_3_gram48_run0Rows.map Grid.ofRows
private theorem box30493_3_gram48_run0_eq : (box30493_3_gram47_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a5b3a382a581b8a081baa185b375a5b3a2b3a083b253a253a041b560b160b23081baa3b8a185b375b075a5b381734031b860b560b1603120a3b8b375b175b075b860b560816021507120b075807387538653825363526052753270325032)) = box30493_3_gram48_run0 := by decide +kernel

private def box30493_3_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram48_run0.bind (run row30493Orientation.signs 18 0x81bab1a8a185a5b3a382a581b8a081baa185b375a5b3a2b3a083b253a253a041b560b160))).map Grid.toRows)
private def box30493_3_gram48_run32 : Option (Grid 12) := box30493_3_gram48_run32Rows.map Grid.ofRows
private theorem box30493_3_gram48_run32_eq : (box30493_3_gram48_run0.bind (run row30493Orientation.signs 18 0x81bab1a8a185a5b3a382a581b8a081baa185b375a5b3a2b3a083b253a253a041b560b160)) = box30493_3_gram48_run32 := by decide +kernel

private theorem box30493_3_gram48_run : box30493_3_gram47_left.bind (run row30493Orientation.signs 50 0x81bab1a8a185a5b3a382a581b8a081baa185b375a5b3a2b3a083b253a253a041b560b160b23081baa3b8a185b375b075a5b381734031b860b560b1603120a3b8b375b175b075b860b560816021507120b075807387538653825363526052753270325032) = box30493_3_gram48_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x81bab1a8a185a5b3a382a581b8a081baa185b375a5b3a2b3a083b253a253a041b560b160b23081baa3b8a185b375b075a5b381734031b860b560b1603120a3b8b375b175b075b860b560816021507120b075807387538653825363526052753270325032 box30493_3_gram48_run0_eq (box30493_3_gram48_run32_eq)

def box30493_3_gram48 : Tree 12 := .close 50 0x81bab1a8a185a5b3a382a581b8a081baa185b375a5b3a2b3a083b253a253a041b560b160b23081baa3b8a185b375b075a5b381734031b860b560b1603120a3b8b375b175b075b860b560816021507120b075807387538653825363526052753270325032
private theorem box30493_3_gram48_checked : box30493_3_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram48_run (by decide +kernel)

private def box30493_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram47_right.bind (run row30493Orientation.signs 32 0x81a6a18681b56185b1a4a6b086b0b8a0a680b480b56084ba81baa185b075b1a4a5b3a083a041b480b860b560b16084ba81baa3b8b496a185b375b075a5b3b953b860b560b1606410a3b8b175b07581734031b860b5608160865071203120b375b0758073956387532153635260529532753270325032))).map Grid.toRows)
private def box30493_3_gram49_run0 : Option (Grid 12) := box30493_3_gram49_run0Rows.map Grid.ofRows
private theorem box30493_3_gram49_run0_eq : (box30493_3_gram47_right.bind (run row30493Orientation.signs 32 0x81a6a18681b56185b1a4a6b086b0b8a0a680b480b56084ba81baa185b075b1a4a5b3a083a041b480b860b560b16084ba81baa3b8b496a185b375b075a5b3b953b860b560b1606410a3b8b175b07581734031b860b5608160865071203120b375b0758073956387532153635260529532753270325032)) = box30493_3_gram49_run0 := by decide +kernel

private def box30493_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram49_run0.bind (run row30493Orientation.signs 27 0x81a6a18681b56185b1a4a6b086b0b8a0a680b480b56084ba81baa185b075b1a4a5b3a083a041b480b860b560b16084ba81baa3b8b496))).map Grid.toRows)
private def box30493_3_gram49_run32 : Option (Grid 12) := box30493_3_gram49_run32Rows.map Grid.ofRows
private theorem box30493_3_gram49_run32_eq : (box30493_3_gram49_run0.bind (run row30493Orientation.signs 27 0x81a6a18681b56185b1a4a6b086b0b8a0a680b480b56084ba81baa185b075b1a4a5b3a083a041b480b860b560b16084ba81baa3b8b496)) = box30493_3_gram49_run32 := by decide +kernel

private theorem box30493_3_gram49_run : box30493_3_gram47_right.bind (run row30493Orientation.signs 59 0x81a6a18681b56185b1a4a6b086b0b8a0a680b480b56084ba81baa185b075b1a4a5b3a083a041b480b860b560b16084ba81baa3b8b496a185b375b075a5b3b953b860b560b1606410a3b8b175b07581734031b860b5608160865071203120b375b0758073956387532153635260529532753270325032) = box30493_3_gram49_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0x81a6a18681b56185b1a4a6b086b0b8a0a680b480b56084ba81baa185b075b1a4a5b3a083a041b480b860b560b16084ba81baa3b8b496a185b375b075a5b3b953b860b560b1606410a3b8b175b07581734031b860b5608160865071203120b375b0758073956387532153635260529532753270325032 box30493_3_gram49_run0_eq (box30493_3_gram49_run32_eq)

def box30493_3_gram49 : Tree 12 := .close 59 0x81a6a18681b56185b1a4a6b086b0b8a0a680b480b56084ba81baa185b075b1a4a5b3a083a041b480b860b560b16084ba81baa3b8b496a185b375b075a5b3b953b860b560b1606410a3b8b175b07581734031b860b5608160865071203120b375b0758073956387532153635260529532753270325032
private theorem box30493_3_gram49_checked : box30493_3_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram49_run (by decide +kernel)

def box30493_3_gram47 : Tree 12 := .split 1 0x2153 2 3 (81603608209942) box30493_3_gram48 box30493_3_gram49
private theorem box30493_3_gram47_checked : box30493_3_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram47_run box30493_3_gram47_left_eq box30493_3_gram47_right_eq box30493_3_gram48_checked box30493_3_gram49_checked

private def box30493_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram46_right.bind (run row30493Orientation.signs 3 0x215021535032))).map Grid.toRows)
private def box30493_3_gram50_run0 : Option (Grid 12) := box30493_3_gram50_run0Rows.map Grid.ofRows
private theorem box30493_3_gram50_run0_eq : (box30493_3_gram46_right.bind (run row30493Orientation.signs 3 0x215021535032)) = box30493_3_gram50_run0 := by decide +kernel

private theorem box30493_3_gram50_run : box30493_3_gram46_right.bind (run row30493Orientation.signs 3 0x215021535032) = box30493_3_gram50_run0 :=
  box30493_3_gram50_run0_eq

private def box30493_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram50_run0 0 0 2 3 (81603608209942) false).map Grid.toRows)
private def box30493_3_gram50_left : Option (Grid 12) := box30493_3_gram50_leftRows.map Grid.ofRows
private theorem box30493_3_gram50_left_eq : splitChild? row30493Orientation.signs box30493_3_gram50_run0 0 0 2 3 (81603608209942) false = box30493_3_gram50_left := by decide +kernel

private def box30493_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram50_run0 0 0 2 3 (81603608209942) true).map Grid.toRows)
private def box30493_3_gram50_right : Option (Grid 12) := box30493_3_gram50_rightRows.map Grid.ofRows
private theorem box30493_3_gram50_right_eq : splitChild? row30493Orientation.signs box30493_3_gram50_run0 0 0 2 3 (81603608209942) true = box30493_3_gram50_right := by decide +kernel

private def box30493_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram50_left.bind (run row30493Orientation.signs 30 0x31baa194a1b3a982a3829175a2b3a283973271203120a3b892869853b2539832b860b160b375b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_3_gram51_run0 : Option (Grid 12) := box30493_3_gram51_run0Rows.map Grid.ofRows
private theorem box30493_3_gram51_run0_eq : (box30493_3_gram50_left.bind (run row30493Orientation.signs 30 0x31baa194a1b3a982a3829175a2b3a283973271203120a3b892869853b2539832b860b160b375b0758073956387538653825363526052753270325032)) = box30493_3_gram51_run0 := by decide +kernel

private theorem box30493_3_gram51_run : box30493_3_gram50_left.bind (run row30493Orientation.signs 30 0x31baa194a1b3a982a3829175a2b3a283973271203120a3b892869853b2539832b860b160b375b0758073956387538653825363526052753270325032) = box30493_3_gram51_run0 :=
  box30493_3_gram51_run0_eq

def box30493_3_gram51 : Tree 12 := .close 30 0x31baa194a1b3a982a3829175a2b3a283973271203120a3b892869853b2539832b860b160b375b0758073956387538653825363526052753270325032
private theorem box30493_3_gram51_checked : box30493_3_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram51_run (by decide +kernel)

private def box30493_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram50_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a5b3a382b860b56081baa185b375b175b075b194a5b3a2b3a283b2537120a3b8b4969175b953b860b5608160215071206410b975b375b0758073956387538653825363526052953275327032503240313120))).map Grid.toRows)
private def box30493_3_gram52_run0 : Option (Grid 12) := box30493_3_gram52_run0Rows.map Grid.ofRows
private theorem box30493_3_gram52_run0_eq : (box30493_3_gram50_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a185a5b3a382b860b56081baa185b375b175b075b194a5b3a2b3a283b2537120a3b8b4969175b953b860b5608160215071206410b975b375b0758073956387538653825363526052953275327032503240313120)) = box30493_3_gram52_run0 := by decide +kernel

private def box30493_3_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram52_run0.bind (run row30493Orientation.signs 13 0x821081bab1a8a185a5b3a382b860b56081baa185b375b175b075))).map Grid.toRows)
private def box30493_3_gram52_run32 : Option (Grid 12) := box30493_3_gram52_run32Rows.map Grid.ofRows
private theorem box30493_3_gram52_run32_eq : (box30493_3_gram52_run0.bind (run row30493Orientation.signs 13 0x821081bab1a8a185a5b3a382b860b56081baa185b375b175b075)) = box30493_3_gram52_run32 := by decide +kernel

private theorem box30493_3_gram52_run : box30493_3_gram50_right.bind (run row30493Orientation.signs 45 0x821081bab1a8a185a5b3a382b860b56081baa185b375b175b075b194a5b3a2b3a283b2537120a3b8b4969175b953b860b5608160215071206410b975b375b0758073956387538653825363526052953275327032503240313120) = box30493_3_gram52_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x821081bab1a8a185a5b3a382b860b56081baa185b375b175b075b194a5b3a2b3a283b2537120a3b8b4969175b953b860b5608160215071206410b975b375b0758073956387538653825363526052953275327032503240313120 box30493_3_gram52_run0_eq (box30493_3_gram52_run32_eq)

def box30493_3_gram52 : Tree 12 := .close 45 0x821081bab1a8a185a5b3a382b860b56081baa185b375b175b075b194a5b3a2b3a283b2537120a3b8b4969175b953b860b5608160215071206410b975b375b0758073956387538653825363526052953275327032503240313120
private theorem box30493_3_gram52_checked : box30493_3_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram52_run (by decide +kernel)

def box30493_3_gram50 : Tree 12 := .split 3 0x215021535032 2 3 (81603608209942) box30493_3_gram51 box30493_3_gram52
private theorem box30493_3_gram50_checked : box30493_3_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram46_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram50_run box30493_3_gram50_left_eq box30493_3_gram50_right_eq box30493_3_gram51_checked box30493_3_gram52_checked

def box30493_3_gram46 : Tree 12 := .split 0 0x0 3 5 (-99269610860844) box30493_3_gram47 box30493_3_gram50
private theorem box30493_3_gram46_checked : box30493_3_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram46_run box30493_3_gram46_left_eq box30493_3_gram46_right_eq box30493_3_gram47_checked box30493_3_gram50_checked

def box30493_3_gram38 : Tree 12 := .split 0 0x0 2 3 (75714940659642) box30493_3_gram39 box30493_3_gram46
private theorem box30493_3_gram38_checked : box30493_3_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram38_run box30493_3_gram38_left_eq box30493_3_gram38_right_eq box30493_3_gram39_checked box30493_3_gram46_checked

private theorem box30493_3_gram53_run : box30493_3_gram37_right.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram37_right :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram37_right

private def box30493_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram37_right 0 0 3 5 (-75714940659644) false).map Grid.toRows)
private def box30493_3_gram53_left : Option (Grid 12) := box30493_3_gram53_leftRows.map Grid.ofRows
private theorem box30493_3_gram53_left_eq : splitChild? row30493Orientation.signs box30493_3_gram37_right 0 0 3 5 (-75714940659644) false = box30493_3_gram53_left := by decide +kernel

private def box30493_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram37_right 0 0 3 5 (-75714940659644) true).map Grid.toRows)
private def box30493_3_gram53_right : Option (Grid 12) := box30493_3_gram53_rightRows.map Grid.ofRows
private theorem box30493_3_gram53_right_eq : splitChild? row30493Orientation.signs box30493_3_gram37_right 0 0 3 5 (-75714940659644) true = box30493_3_gram53_right := by decide +kernel

private def box30493_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram53_left.bind (run row30493Orientation.signs 2 0xb853b375))).map Grid.toRows)
private def box30493_3_gram54_run0 : Option (Grid 12) := box30493_3_gram54_run0Rows.map Grid.ofRows
private theorem box30493_3_gram54_run0_eq : (box30493_3_gram53_left.bind (run row30493Orientation.signs 2 0xb853b375)) = box30493_3_gram54_run0 := by decide +kernel

private theorem box30493_3_gram54_run : box30493_3_gram53_left.bind (run row30493Orientation.signs 2 0xb853b375) = box30493_3_gram54_run0 :=
  box30493_3_gram54_run0_eq

private def box30493_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram54_run0 0 0 2 3 (75714940659642) false).map Grid.toRows)
private def box30493_3_gram54_left : Option (Grid 12) := box30493_3_gram54_leftRows.map Grid.ofRows
private theorem box30493_3_gram54_left_eq : splitChild? row30493Orientation.signs box30493_3_gram54_run0 0 0 2 3 (75714940659642) false = box30493_3_gram54_left := by decide +kernel

private def box30493_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram54_run0 0 0 2 3 (75714940659642) true).map Grid.toRows)
private def box30493_3_gram54_right : Option (Grid 12) := box30493_3_gram54_rightRows.map Grid.ofRows
private theorem box30493_3_gram54_right_eq : splitChild? row30493Orientation.signs box30493_3_gram54_run0 0 0 2 3 (75714940659642) true = box30493_3_gram54_right := by decide +kernel

private def box30493_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram54_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a382a2b38120a3b8a2b792b6b1759175a7b3b953b8539853b253b860816071602150b375b07576838073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_3_gram55_run0 : Option (Grid 12) := box30493_3_gram55_run0Rows.map Grid.ofRows
private theorem box30493_3_gram55_run0_eq : (box30493_3_gram54_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a382a2b38120a3b8a2b792b6b1759175a7b3b953b8539853b253b860816071602150b375b07576838073956387538653825363526052753270325032)) = box30493_3_gram55_run0 := by decide +kernel

private def box30493_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram55_run0.bind (run row30493Orientation.signs 4 0x81bab1a8a185a194))).map Grid.toRows)
private def box30493_3_gram55_run32 : Option (Grid 12) := box30493_3_gram55_run32Rows.map Grid.ofRows
private theorem box30493_3_gram55_run32_eq : (box30493_3_gram55_run0.bind (run row30493Orientation.signs 4 0x81bab1a8a185a194)) = box30493_3_gram55_run32 := by decide +kernel

private theorem box30493_3_gram55_run : box30493_3_gram54_left.bind (run row30493Orientation.signs 36 0x81bab1a8a185a194a5b3a982a382a2b38120a3b8a2b792b6b1759175a7b3b953b8539853b253b860816071602150b375b07576838073956387538653825363526052753270325032) = box30493_3_gram55_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x81bab1a8a185a194a5b3a982a382a2b38120a3b8a2b792b6b1759175a7b3b953b8539853b253b860816071602150b375b07576838073956387538653825363526052753270325032 box30493_3_gram55_run0_eq (box30493_3_gram55_run32_eq)

def box30493_3_gram55 : Tree 12 := .close 36 0x81bab1a8a185a194a5b3a982a382a2b38120a3b8a2b792b6b1759175a7b3b953b8539853b253b860816071602150b375b07576838073956387538653825363526052753270325032
private theorem box30493_3_gram55_checked : box30493_3_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram54_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram55_run (by decide +kernel)

private def box30493_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram54_right.bind (run row30493Orientation.signs 28 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b37160a3b8a2b7a7b3b8539853b253a3b8b3759563765382532153635260529532753270325032))).map Grid.toRows)
private def box30493_3_gram56_run0 : Option (Grid 12) := box30493_3_gram56_run0Rows.map Grid.ofRows
private theorem box30493_3_gram56_run0_eq : (box30493_3_gram54_right.bind (run row30493Orientation.signs 28 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b37160a3b8a2b7a7b3b8539853b253a3b8b3759563765382532153635260529532753270325032)) = box30493_3_gram56_run0 := by decide +kernel

private theorem box30493_3_gram56_run : box30493_3_gram54_right.bind (run row30493Orientation.signs 28 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b37160a3b8a2b7a7b3b8539853b253a3b8b3759563765382532153635260529532753270325032) = box30493_3_gram56_run0 :=
  box30493_3_gram56_run0_eq

private def box30493_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram56_run0 0 0 2 3 (81603608209942) false).map Grid.toRows)
private def box30493_3_gram56_left : Option (Grid 12) := box30493_3_gram56_leftRows.map Grid.ofRows
private theorem box30493_3_gram56_left_eq : splitChild? row30493Orientation.signs box30493_3_gram56_run0 0 0 2 3 (81603608209942) false = box30493_3_gram56_left := by decide +kernel

private def box30493_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram56_run0 0 0 2 3 (81603608209942) true).map Grid.toRows)
private def box30493_3_gram56_right : Option (Grid 12) := box30493_3_gram56_rightRows.map Grid.ofRows
private theorem box30493_3_gram56_right_eq : splitChild? row30493Orientation.signs box30493_3_gram56_run0 0 0 2 3 (81603608209942) true = box30493_3_gram56_right := by decide +kernel

private def box30493_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram56_left.bind (run row30493Orientation.signs 26 0xa185a194a5b3a982a38298328160a5b792b6b975b3759175a2b380739563b2639753875386538253a38263526052753270325032))).map Grid.toRows)
private def box30493_3_gram57_run0 : Option (Grid 12) := box30493_3_gram57_run0Rows.map Grid.ofRows
private theorem box30493_3_gram57_run0_eq : (box30493_3_gram56_left.bind (run row30493Orientation.signs 26 0xa185a194a5b3a982a38298328160a5b792b6b975b3759175a2b380739563b2639753875386538253a38263526052753270325032)) = box30493_3_gram57_run0 := by decide +kernel

private theorem box30493_3_gram57_run : box30493_3_gram56_left.bind (run row30493Orientation.signs 26 0xa185a194a5b3a982a38298328160a5b792b6b975b3759175a2b380739563b2639753875386538253a38263526052753270325032) = box30493_3_gram57_run0 :=
  box30493_3_gram57_run0_eq

def box30493_3_gram57 : Tree 12 := .close 26 0xa185a194a5b3a982a38298328160a5b792b6b975b3759175a2b380739563b2639753875386538253a38263526052753270325032
private theorem box30493_3_gram57_checked : box30493_3_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram56_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram57_run (by decide +kernel)

private def box30493_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram56_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3b853a982a382b86081607160615081209286b3759175b075a2b380739563975387538653b25382532153a382635260529832763295327532703250323120))).map Grid.toRows)
private def box30493_3_gram58_run0 : Option (Grid 12) := box30493_3_gram58_run0Rows.map Grid.ofRows
private theorem box30493_3_gram58_run0_eq : (box30493_3_gram56_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3b853a982a382b86081607160615081209286b3759175b075a2b380739563975387538653b25382532153a382635260529832763295327532703250323120)) = box30493_3_gram58_run0 := by decide +kernel

private def box30493_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram58_run0.bind (run row30493Orientation.signs 5 0x81bab1a8a185b175a194))).map Grid.toRows)
private def box30493_3_gram58_run32 : Option (Grid 12) := box30493_3_gram58_run32Rows.map Grid.ofRows
private theorem box30493_3_gram58_run32_eq : (box30493_3_gram58_run0.bind (run row30493Orientation.signs 5 0x81bab1a8a185b175a194)) = box30493_3_gram58_run32 := by decide +kernel

private theorem box30493_3_gram58_run : box30493_3_gram56_right.bind (run row30493Orientation.signs 37 0x81bab1a8a185b175a194a5b3b853a982a382b86081607160615081209286b3759175b075a2b380739563975387538653b25382532153a382635260529832763295327532703250323120) = box30493_3_gram58_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x81bab1a8a185b175a194a5b3b853a982a382b86081607160615081209286b3759175b075a2b380739563975387538653b25382532153a382635260529832763295327532703250323120 box30493_3_gram58_run0_eq (box30493_3_gram58_run32_eq)

def box30493_3_gram58 : Tree 12 := .close 37 0x81bab1a8a185b175a194a5b3b853a982a382b86081607160615081209286b3759175b075a2b380739563975387538653b25382532153a382635260529832763295327532703250323120
private theorem box30493_3_gram58_checked : box30493_3_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram58_run (by decide +kernel)

def box30493_3_gram56 : Tree 12 := .split 28 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b37160a3b8a2b7a7b3b8539853b253a3b8b3759563765382532153635260529532753270325032 2 3 (81603608209942) box30493_3_gram57 box30493_3_gram58
private theorem box30493_3_gram56_checked : box30493_3_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram56_run box30493_3_gram56_left_eq box30493_3_gram56_right_eq box30493_3_gram57_checked box30493_3_gram58_checked

def box30493_3_gram54 : Tree 12 := .split 2 0xb853b375 2 3 (75714940659642) box30493_3_gram55 box30493_3_gram56
private theorem box30493_3_gram54_checked : box30493_3_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram53_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram54_run box30493_3_gram54_left_eq box30493_3_gram54_right_eq box30493_3_gram55_checked box30493_3_gram56_checked

private def box30493_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram53_right.bind (run row30493Orientation.signs 8 0xa2b7a7b3b853b253b375956363527532))).map Grid.toRows)
private def box30493_3_gram59_run0 : Option (Grid 12) := box30493_3_gram59_run0Rows.map Grid.ofRows
private theorem box30493_3_gram59_run0_eq : (box30493_3_gram53_right.bind (run row30493Orientation.signs 8 0xa2b7a7b3b853b253b375956363527532)) = box30493_3_gram59_run0 := by decide +kernel

private theorem box30493_3_gram59_run : box30493_3_gram53_right.bind (run row30493Orientation.signs 8 0xa2b7a7b3b853b253b375956363527532) = box30493_3_gram59_run0 :=
  box30493_3_gram59_run0_eq

private def box30493_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram59_run0 0 0 2 3 (75714940659642) false).map Grid.toRows)
private def box30493_3_gram59_left : Option (Grid 12) := box30493_3_gram59_leftRows.map Grid.ofRows
private theorem box30493_3_gram59_left_eq : splitChild? row30493Orientation.signs box30493_3_gram59_run0 0 0 2 3 (75714940659642) false = box30493_3_gram59_left := by decide +kernel

private def box30493_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram59_run0 0 0 2 3 (75714940659642) true).map Grid.toRows)
private def box30493_3_gram59_right : Option (Grid 12) := box30493_3_gram59_rightRows.map Grid.ofRows
private theorem box30493_3_gram59_right_eq : splitChild? row30493Orientation.signs box30493_3_gram59_run0 0 0 2 3 (75714940659642) true = box30493_3_gram59_right := by decide +kernel

private def box30493_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram59_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a38298327120312092b69175a2b3b95395328160716021602150a3b892b6b896b375b953975386537653b2538253635260529532753270325032))).map Grid.toRows)
private def box30493_3_gram60_run0 : Option (Grid 12) := box30493_3_gram60_run0Rows.map Grid.ofRows
private theorem box30493_3_gram60_run0_eq : (box30493_3_gram59_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a38298327120312092b69175a2b3b95395328160716021602150a3b892b6b896b375b953975386537653b2538253635260529532753270325032)) = box30493_3_gram60_run0 := by decide +kernel

private def box30493_3_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram60_run0.bind (run row30493Orientation.signs 4 0x31bab1a8a185b175))).map Grid.toRows)
private def box30493_3_gram60_run32 : Option (Grid 12) := box30493_3_gram60_run32Rows.map Grid.ofRows
private theorem box30493_3_gram60_run32_eq : (box30493_3_gram60_run0.bind (run row30493Orientation.signs 4 0x31bab1a8a185b175)) = box30493_3_gram60_run32 := by decide +kernel

private theorem box30493_3_gram60_run : box30493_3_gram59_left.bind (run row30493Orientation.signs 36 0x31bab1a8a185b175a194a5b3a982a38298327120312092b69175a2b3b95395328160716021602150a3b892b6b896b375b953975386537653b2538253635260529532753270325032) = box30493_3_gram60_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x31bab1a8a185b175a194a5b3a982a38298327120312092b69175a2b3b95395328160716021602150a3b892b6b896b375b953975386537653b2538253635260529532753270325032 box30493_3_gram60_run0_eq (box30493_3_gram60_run32_eq)

def box30493_3_gram60 : Tree 12 := .close 36 0x31bab1a8a185b175a194a5b3a982a38298327120312092b69175a2b3b95395328160716021602150a3b892b6b896b375b953975386537653b2538253635260529532753270325032
private theorem box30493_3_gram60_checked : box30493_3_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram60_run (by decide +kernel)

private def box30493_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram59_right.bind (run row30493Orientation.signs 32 0xb1a4a194a982a291a941b431a185917591a4b194a194a5b3a2b39753a982a38243919571a18591a4a194a5b3a2b3a982a382a185a5b3a2b3a382a2b3a3828160b17591756175a2b3812071203120a3b892b6b953b85398539753b253b860716021602150b375807395638753865376538253b07263526052753270325032))).map Grid.toRows)
private def box30493_3_gram61_run0 : Option (Grid 12) := box30493_3_gram61_run0Rows.map Grid.ofRows
private theorem box30493_3_gram61_run0_eq : (box30493_3_gram59_right.bind (run row30493Orientation.signs 32 0xb1a4a194a982a291a941b431a185917591a4b194a194a5b3a2b39753a982a38243919571a18591a4a194a5b3a2b3a982a382a185a5b3a2b3a382a2b3a3828160b17591756175a2b3812071203120a3b892b6b953b85398539753b253b860716021602150b375807395638753865376538253b07263526052753270325032)) = box30493_3_gram61_run0 := by decide +kernel

private def box30493_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram61_run0.bind (run row30493Orientation.signs 31 0xb1a4a194a982a291a941b431a185917591a4b194a194a5b3a2b39753a982a38243919571a18591a4a194a5b3a2b3a982a382a185a5b3a2b3a382a2b3a382))).map Grid.toRows)
private def box30493_3_gram61_run32 : Option (Grid 12) := box30493_3_gram61_run32Rows.map Grid.ofRows
private theorem box30493_3_gram61_run32_eq : (box30493_3_gram61_run0.bind (run row30493Orientation.signs 31 0xb1a4a194a982a291a941b431a185917591a4b194a194a5b3a2b39753a982a38243919571a18591a4a194a5b3a2b3a982a382a185a5b3a2b3a382a2b3a382)) = box30493_3_gram61_run32 := by decide +kernel

private theorem box30493_3_gram61_run : box30493_3_gram59_right.bind (run row30493Orientation.signs 63 0xb1a4a194a982a291a941b431a185917591a4b194a194a5b3a2b39753a982a38243919571a18591a4a194a5b3a2b3a982a382a185a5b3a2b3a382a2b3a3828160b17591756175a2b3812071203120a3b892b6b953b85398539753b253b860716021602150b375807395638753865376538253b07263526052753270325032) = box30493_3_gram61_run32 :=
  run_from_eq row30493Orientation.signs 32 31 0xb1a4a194a982a291a941b431a185917591a4b194a194a5b3a2b39753a982a38243919571a18591a4a194a5b3a2b3a982a382a185a5b3a2b3a382a2b3a3828160b17591756175a2b3812071203120a3b892b6b953b85398539753b253b860716021602150b375807395638753865376538253b07263526052753270325032 box30493_3_gram61_run0_eq (box30493_3_gram61_run32_eq)

def box30493_3_gram61 : Tree 12 := .close 63 0xb1a4a194a982a291a941b431a185917591a4b194a194a5b3a2b39753a982a38243919571a18591a4a194a5b3a2b3a982a382a185a5b3a2b3a382a2b3a3828160b17591756175a2b3812071203120a3b892b6b953b85398539753b253b860716021602150b375807395638753865376538253b07263526052753270325032
private theorem box30493_3_gram61_checked : box30493_3_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram61_run (by decide +kernel)

def box30493_3_gram59 : Tree 12 := .split 8 0xa2b7a7b3b853b253b375956363527532 2 3 (75714940659642) box30493_3_gram60 box30493_3_gram61
private theorem box30493_3_gram59_checked : box30493_3_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram53_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram59_run box30493_3_gram59_left_eq box30493_3_gram59_right_eq box30493_3_gram60_checked box30493_3_gram61_checked

def box30493_3_gram53 : Tree 12 := .split 0 0x0 3 5 (-75714940659644) box30493_3_gram54 box30493_3_gram59
private theorem box30493_3_gram53_checked : box30493_3_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram53_run box30493_3_gram53_left_eq box30493_3_gram53_right_eq box30493_3_gram54_checked box30493_3_gram59_checked

def box30493_3_gram37 : Tree 12 := .split 2 0x87929832 3 5 (-87492275760244) box30493_3_gram38 box30493_3_gram53
theorem box30493_3_gram37_checked : box30493_3_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram37_run box30493_3_gram37_left_eq box30493_3_gram37_right_eq box30493_3_gram38_checked box30493_3_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
