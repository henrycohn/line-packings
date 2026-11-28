module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram709_run : box17503_1_gram627_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram627_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram627_right

private def box17503_1_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram627_right 0 0 1 8 (144961716234878) false).map Grid.toRows)
private def box17503_1_gram709_left : Option (Grid 11) := box17503_1_gram709_leftRows.map Grid.ofRows
private theorem box17503_1_gram709_left_eq : splitChild? row17503Orientation.signs box17503_1_gram627_right 0 0 1 8 (144961716234878) false = box17503_1_gram709_left := by decide +kernel

private def box17503_1_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram627_right 0 0 1 8 (144961716234878) true).map Grid.toRows)
private def box17503_1_gram709_right : Option (Grid 11) := box17503_1_gram709_rightRows.map Grid.ofRows
private theorem box17503_1_gram709_right_eq : splitChild? row17503Orientation.signs box17503_1_gram627_right 0 0 1 8 (144961716234878) true = box17503_1_gram709_right := by decide +kernel

private theorem box17503_1_gram710_run : box17503_1_gram709_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram709_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram709_left

private def box17503_1_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram709_left 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram710_left : Option (Grid 11) := box17503_1_gram710_leftRows.map Grid.ofRows
private theorem box17503_1_gram710_left_eq : splitChild? row17503Orientation.signs box17503_1_gram709_left 0 0 1 10 (117323378788146) false = box17503_1_gram710_left := by decide +kernel

private def box17503_1_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram709_left 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram710_right : Option (Grid 11) := box17503_1_gram710_rightRows.map Grid.ofRows
private theorem box17503_1_gram710_right_eq : splitChild? row17503Orientation.signs box17503_1_gram709_left 0 0 1 10 (117323378788146) true = box17503_1_gram710_right := by decide +kernel

private def box17503_1_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram710_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram711_run0 : Option (Grid 11) := box17503_1_gram711_run0Rows.map Grid.ofRows
private theorem box17503_1_gram711_run0_eq : (box17503_1_gram710_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram711_run0 := by decide +kernel

private theorem box17503_1_gram711_run : box17503_1_gram710_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram711_run0 :=
  box17503_1_gram711_run0_eq

def box17503_1_gram711 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram711_checked : box17503_1_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram710_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram711_run (by decide +kernel)

private def box17503_1_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram710_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram712_run0 : Option (Grid 11) := box17503_1_gram712_run0Rows.map Grid.ofRows
private theorem box17503_1_gram712_run0_eq : (box17503_1_gram710_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram712_run0 := by decide +kernel

private theorem box17503_1_gram712_run : box17503_1_gram710_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram712_run0 :=
  box17503_1_gram712_run0_eq

private def box17503_1_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram712_run0 0 0 8 10 (-13651265089218) false).map Grid.toRows)
private def box17503_1_gram712_left : Option (Grid 11) := box17503_1_gram712_leftRows.map Grid.ofRows
private theorem box17503_1_gram712_left_eq : splitChild? row17503Orientation.signs box17503_1_gram712_run0 0 0 8 10 (-13651265089218) false = box17503_1_gram712_left := by decide +kernel

private def box17503_1_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram712_run0 0 0 8 10 (-13651265089218) true).map Grid.toRows)
private def box17503_1_gram712_right : Option (Grid 11) := box17503_1_gram712_rightRows.map Grid.ofRows
private theorem box17503_1_gram712_right_eq : splitChild? row17503Orientation.signs box17503_1_gram712_run0 0 0 8 10 (-13651265089218) true = box17503_1_gram712_right := by decide +kernel

private def box17503_1_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram712_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_1_gram713_run0 : Option (Grid 11) := box17503_1_gram713_run0Rows.map Grid.ofRows
private theorem box17503_1_gram713_run0_eq : (box17503_1_gram712_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_1_gram713_run0 := by decide +kernel

private theorem box17503_1_gram713_run : box17503_1_gram712_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_1_gram713_run0 :=
  box17503_1_gram713_run0_eq

private def box17503_1_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram713_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram713_left : Option (Grid 11) := box17503_1_gram713_leftRows.map Grid.ofRows
private theorem box17503_1_gram713_left_eq : splitChild? row17503Orientation.signs box17503_1_gram713_run0 0 0 1 8 (119903842321146) false = box17503_1_gram713_left := by decide +kernel

private def box17503_1_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram713_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram713_right : Option (Grid 11) := box17503_1_gram713_rightRows.map Grid.ofRows
private theorem box17503_1_gram713_right_eq : splitChild? row17503Orientation.signs box17503_1_gram713_run0 0 0 1 8 (119903842321146) true = box17503_1_gram713_right := by decide +kernel

private def box17503_1_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram713_left.bind (run row17503Orientation.signs 7 0x817387a1a87171a887a3a3818731))).map Grid.toRows)
private def box17503_1_gram714_run0 : Option (Grid 11) := box17503_1_gram714_run0Rows.map Grid.ofRows
private theorem box17503_1_gram714_run0_eq : (box17503_1_gram713_left.bind (run row17503Orientation.signs 7 0x817387a1a87171a887a3a3818731)) = box17503_1_gram714_run0 := by decide +kernel

private theorem box17503_1_gram714_run : box17503_1_gram713_left.bind (run row17503Orientation.signs 7 0x817387a1a87171a887a3a3818731) = box17503_1_gram714_run0 :=
  box17503_1_gram714_run0_eq

def box17503_1_gram714 : Tree 11 := .close 7 0x817387a1a87171a887a3a3818731
private theorem box17503_1_gram714_checked : box17503_1_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram713_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram714_run (by decide +kernel)

private def box17503_1_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram713_right.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a85183408184a0538053a850a8a381a08140818031))).map Grid.toRows)
private def box17503_1_gram715_run0 : Option (Grid 11) := box17503_1_gram715_run0Rows.map Grid.ofRows
private theorem box17503_1_gram715_run0_eq : (box17503_1_gram713_right.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a85183408184a0538053a850a8a381a08140818031)) = box17503_1_gram715_run0 := by decide +kernel

private def box17503_1_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram715_run0.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a851834081))).map Grid.toRows)
private def box17503_1_gram715_run8 : Option (Grid 11) := box17503_1_gram715_run8Rows.map Grid.ofRows
private theorem box17503_1_gram715_run8_eq : (box17503_1_gram715_run0.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a851834081)) = box17503_1_gram715_run8 := by decide +kernel

private def box17503_1_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram715_run8.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285))).map Grid.toRows)
private def box17503_1_gram715_run16 : Option (Grid 11) := box17503_1_gram715_run16Rows.map Grid.ofRows
private theorem box17503_1_gram715_run16_eq : (box17503_1_gram715_run8.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285)) = box17503_1_gram715_run16 := by decide +kernel

private def box17503_1_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram715_run16.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130))).map Grid.toRows)
private def box17503_1_gram715_run24 : Option (Grid 11) := box17503_1_gram715_run24Rows.map Grid.ofRows
private theorem box17503_1_gram715_run24_eq : (box17503_1_gram715_run16.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130)) = box17503_1_gram715_run24 := by decide +kernel

private def box17503_1_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram715_run24.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a285))).map Grid.toRows)
private def box17503_1_gram715_run32 : Option (Grid 11) := box17503_1_gram715_run32Rows.map Grid.ofRows
private theorem box17503_1_gram715_run32_eq : (box17503_1_gram715_run24.bind (run row17503Orientation.signs 8 0x90629042603263719231903142a021a0324042986198a285)) = box17503_1_gram715_run32 := by decide +kernel

private def box17503_1_gram715_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram715_run32.bind (run row17503Orientation.signs 4 0x9062904260326371))).map Grid.toRows)
private def box17503_1_gram715_run40 : Option (Grid 11) := box17503_1_gram715_run40Rows.map Grid.ofRows
private theorem box17503_1_gram715_run40_eq : (box17503_1_gram715_run32.bind (run row17503Orientation.signs 4 0x9062904260326371)) = box17503_1_gram715_run40 := by decide +kernel

private theorem box17503_1_gram715_run : box17503_1_gram713_right.bind (run row17503Orientation.signs 44 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a85183408184a0538053a850a8a381a08140818031) = box17503_1_gram715_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a85183408184a0538053a850a8a381a08140818031 box17503_1_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a851834081 box17503_1_gram715_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285 box17503_1_gram715_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130 box17503_1_gram715_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x90629042603263719231903142a021a0324042986198a285 box17503_1_gram715_run32_eq (box17503_1_gram715_run40_eq)))))

def box17503_1_gram715 : Tree 11 := .close 44 0x90629042603263719231903142a021a0324042986198a28591a4a98286529231403182a042a02130321021a8a2859381438184a082a0a285918482a04081a25184a051a85183408184a0538053a850a8a381a08140818031
private theorem box17503_1_gram715_checked : box17503_1_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram713_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram715_run (by decide +kernel)

def box17503_1_gram713 : Tree 11 := .split 1 0x40a1 1 8 (119903842321146) box17503_1_gram714 box17503_1_gram715
private theorem box17503_1_gram713_checked : box17503_1_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram712_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram713_run box17503_1_gram713_left_eq box17503_1_gram713_right_eq box17503_1_gram714_checked box17503_1_gram715_checked

private def box17503_1_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram712_right.bind (run row17503Orientation.signs 8 0x817387a1a84071a887a3a3414310439884a04031439884a0431040a1a081a083a381))).map Grid.toRows)
private def box17503_1_gram716_run0 : Option (Grid 11) := box17503_1_gram716_run0Rows.map Grid.ofRows
private theorem box17503_1_gram716_run0_eq : (box17503_1_gram712_right.bind (run row17503Orientation.signs 8 0x817387a1a84071a887a3a3414310439884a04031439884a0431040a1a081a083a381)) = box17503_1_gram716_run0 := by decide +kernel

private def box17503_1_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram716_run0.bind (run row17503Orientation.signs 8 0x817387a1a84071a887a3a3414310439884a0))).map Grid.toRows)
private def box17503_1_gram716_run8 : Option (Grid 11) := box17503_1_gram716_run8Rows.map Grid.ofRows
private theorem box17503_1_gram716_run8_eq : (box17503_1_gram716_run0.bind (run row17503Orientation.signs 8 0x817387a1a84071a887a3a3414310439884a0)) = box17503_1_gram716_run8 := by decide +kernel

private def box17503_1_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram716_run8.bind (run row17503Orientation.signs 1 0x8173))).map Grid.toRows)
private def box17503_1_gram716_run16 : Option (Grid 11) := box17503_1_gram716_run16Rows.map Grid.ofRows
private theorem box17503_1_gram716_run16_eq : (box17503_1_gram716_run8.bind (run row17503Orientation.signs 1 0x8173)) = box17503_1_gram716_run16 := by decide +kernel

private theorem box17503_1_gram716_run : box17503_1_gram712_right.bind (run row17503Orientation.signs 17 0x817387a1a84071a887a3a3414310439884a04031439884a0431040a1a081a083a381) = box17503_1_gram716_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x817387a1a84071a887a3a3414310439884a04031439884a0431040a1a081a083a381 box17503_1_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x817387a1a84071a887a3a3414310439884a0 box17503_1_gram716_run8_eq (box17503_1_gram716_run16_eq))

def box17503_1_gram716 : Tree 11 := .close 17 0x817387a1a84071a887a3a3414310439884a04031439884a0431040a1a081a083a381
private theorem box17503_1_gram716_checked : box17503_1_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram712_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram716_run (by decide +kernel)

def box17503_1_gram712 : Tree 11 := .split 1 0xa041 8 10 (-13651265089218) box17503_1_gram713 box17503_1_gram716
private theorem box17503_1_gram712_checked : box17503_1_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram710_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram712_run box17503_1_gram712_left_eq box17503_1_gram712_right_eq box17503_1_gram713_checked box17503_1_gram716_checked

def box17503_1_gram710 : Tree 11 := .split 0 0x0 1 10 (117323378788146) box17503_1_gram711 box17503_1_gram712
private theorem box17503_1_gram710_checked : box17503_1_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram709_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram710_run box17503_1_gram710_left_eq box17503_1_gram710_right_eq box17503_1_gram711_checked box17503_1_gram712_checked

private def box17503_1_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram709_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_1_gram717_run0 : Option (Grid 11) := box17503_1_gram717_run0Rows.map Grid.ofRows
private theorem box17503_1_gram717_run0_eq : (box17503_1_gram709_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram717_run0 := by decide +kernel

private theorem box17503_1_gram717_run : box17503_1_gram709_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram717_run0 :=
  box17503_1_gram717_run0_eq

private def box17503_1_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram717_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram717_left : Option (Grid 11) := box17503_1_gram717_leftRows.map Grid.ofRows
private theorem box17503_1_gram717_left_eq : splitChild? row17503Orientation.signs box17503_1_gram717_run0 0 0 1 10 (117323378788146) false = box17503_1_gram717_left := by decide +kernel

private def box17503_1_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram717_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram717_right : Option (Grid 11) := box17503_1_gram717_rightRows.map Grid.ofRows
private theorem box17503_1_gram717_right_eq : splitChild? row17503Orientation.signs box17503_1_gram717_run0 0 0 1 10 (117323378788146) true = box17503_1_gram717_right := by decide +kernel

private def box17503_1_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram717_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram718_run0 : Option (Grid 11) := box17503_1_gram718_run0Rows.map Grid.ofRows
private theorem box17503_1_gram718_run0_eq : (box17503_1_gram717_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram718_run0 := by decide +kernel

private theorem box17503_1_gram718_run : box17503_1_gram717_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram718_run0 :=
  box17503_1_gram718_run0_eq

private def box17503_1_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram718_run0 0 0 8 10 (-13651265089218) false).map Grid.toRows)
private def box17503_1_gram718_left : Option (Grid 11) := box17503_1_gram718_leftRows.map Grid.ofRows
private theorem box17503_1_gram718_left_eq : splitChild? row17503Orientation.signs box17503_1_gram718_run0 0 0 8 10 (-13651265089218) false = box17503_1_gram718_left := by decide +kernel

private def box17503_1_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram718_run0 0 0 8 10 (-13651265089218) true).map Grid.toRows)
private def box17503_1_gram718_right : Option (Grid 11) := box17503_1_gram718_rightRows.map Grid.ofRows
private theorem box17503_1_gram718_right_eq : splitChild? row17503Orientation.signs box17503_1_gram718_run0 0 0 8 10 (-13651265089218) true = box17503_1_gram718_right := by decide +kernel

private theorem box17503_1_gram719_run : box17503_1_gram718_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram718_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram718_left

private def box17503_1_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram718_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram719_left : Option (Grid 11) := box17503_1_gram719_leftRows.map Grid.ofRows
private theorem box17503_1_gram719_left_eq : splitChild? row17503Orientation.signs box17503_1_gram718_left 0 0 1 8 (170019590148610) false = box17503_1_gram719_left := by decide +kernel

private def box17503_1_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram718_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram719_right : Option (Grid 11) := box17503_1_gram719_rightRows.map Grid.ofRows
private theorem box17503_1_gram719_right_eq : splitChild? row17503Orientation.signs box17503_1_gram718_left 0 0 1 8 (170019590148610) true = box17503_1_gram719_right := by decide +kernel

private def box17503_1_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram719_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a19381a081918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_1_gram720_run0 : Option (Grid 11) := box17503_1_gram720_run0Rows.map Grid.ofRows
private theorem box17503_1_gram720_run0_eq : (box17503_1_gram719_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a19381a081918487a3a08384a1a3818031)) = box17503_1_gram720_run0 := by decide +kernel

private def box17503_1_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram720_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a1))).map Grid.toRows)
private def box17503_1_gram720_run8 : Option (Grid 11) := box17503_1_gram720_run8Rows.map Grid.ofRows
private theorem box17503_1_gram720_run8_eq : (box17503_1_gram720_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a1)) = box17503_1_gram720_run8 := by decide +kernel

private def box17503_1_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram720_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a8))).map Grid.toRows)
private def box17503_1_gram720_run16 : Option (Grid 11) := box17503_1_gram720_run16Rows.map Grid.ofRows
private theorem box17503_1_gram720_run16_eq : (box17503_1_gram720_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a8)) = box17503_1_gram720_run16 := by decide +kernel

private def box17503_1_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram720_run16.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859285))).map Grid.toRows)
private def box17503_1_gram720_run24 : Option (Grid 11) := box17503_1_gram720_run24Rows.map Grid.ofRows
private theorem box17503_1_gram720_run24_eq : (box17503_1_gram720_run16.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859285)) = box17503_1_gram720_run24 := by decide +kernel

private theorem box17503_1_gram720_run : box17503_1_gram719_left.bind (run row17503Orientation.signs 31 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a19381a081918487a3a08384a1a3818031) = box17503_1_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a19381a081918487a3a08384a1a3818031 box17503_1_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a1 box17503_1_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a8 box17503_1_gram720_run16_eq (box17503_1_gram720_run24_eq)))

def box17503_1_gram720 : Tree 11 := .close 31 0x21a72197a28772969276a285928572859781a871957182a0a25075a871a851a850a881a7a187a0879183718387a19381a081918487a3a08384a1a3818031
private theorem box17503_1_gram720_checked : box17503_1_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram719_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram720_run (by decide +kernel)

private def box17503_1_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram719_right.bind (run row17503Orientation.signs 8 0x9183938190319183938151a891849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_1_gram721_run0 : Option (Grid 11) := box17503_1_gram721_run0Rows.map Grid.ofRows
private theorem box17503_1_gram721_run0_eq : (box17503_1_gram719_right.bind (run row17503Orientation.signs 8 0x9183938190319183938151a891849183a08384a1a38184318031)) = box17503_1_gram721_run0 := by decide +kernel

private def box17503_1_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram721_run0.bind (run row17503Orientation.signs 5 0x91839381903191839381))).map Grid.toRows)
private def box17503_1_gram721_run8 : Option (Grid 11) := box17503_1_gram721_run8Rows.map Grid.ofRows
private theorem box17503_1_gram721_run8_eq : (box17503_1_gram721_run0.bind (run row17503Orientation.signs 5 0x91839381903191839381)) = box17503_1_gram721_run8 := by decide +kernel

private theorem box17503_1_gram721_run : box17503_1_gram719_right.bind (run row17503Orientation.signs 13 0x9183938190319183938151a891849183a08384a1a38184318031) = box17503_1_gram721_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9183938190319183938151a891849183a08384a1a38184318031 box17503_1_gram721_run0_eq (box17503_1_gram721_run8_eq)

private def box17503_1_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram721_run8 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram721_left : Option (Grid 11) := box17503_1_gram721_leftRows.map Grid.ofRows
private theorem box17503_1_gram721_left_eq : splitChild? row17503Orientation.signs box17503_1_gram721_run8 0 0 1 10 (104364364575780) false = box17503_1_gram721_left := by decide +kernel

private def box17503_1_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram721_run8 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram721_right : Option (Grid 11) := box17503_1_gram721_rightRows.map Grid.ofRows
private theorem box17503_1_gram721_right_eq : splitChild? row17503Orientation.signs box17503_1_gram721_run8 0 0 1 10 (104364364575780) true = box17503_1_gram721_right := by decide +kernel

private def box17503_1_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram721_left.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8918487a375a184a154a1a3819381a081))).map Grid.toRows)
private def box17503_1_gram722_run0 : Option (Grid 11) := box17503_1_gram722_run0Rows.map Grid.ofRows
private theorem box17503_1_gram722_run0_eq : (box17503_1_gram721_left.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8918487a375a184a154a1a3819381a081)) = box17503_1_gram722_run0 := by decide +kernel

private def box17503_1_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram722_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8))).map Grid.toRows)
private def box17503_1_gram722_run8 : Option (Grid 11) := box17503_1_gram722_run8Rows.map Grid.ofRows
private theorem box17503_1_gram722_run8_eq : (box17503_1_gram722_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8)) = box17503_1_gram722_run8 := by decide +kernel

private def box17503_1_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram722_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a1))).map Grid.toRows)
private def box17503_1_gram722_run16 : Option (Grid 11) := box17503_1_gram722_run16Rows.map Grid.ofRows
private theorem box17503_1_gram722_run16_eq : (box17503_1_gram722_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a1)) = box17503_1_gram722_run16 := by decide +kernel

private def box17503_1_gram722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram722_run16.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187))).map Grid.toRows)
private def box17503_1_gram722_run24 : Option (Grid 11) := box17503_1_gram722_run24Rows.map Grid.ofRows
private theorem box17503_1_gram722_run24_eq : (box17503_1_gram722_run16.bind (run row17503Orientation.signs 8 0x8094905292a140a19571a25121a091a850a85187)) = box17503_1_gram722_run24 := by decide +kernel

private def box17503_1_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram722_run24.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_1_gram722_run32 : Option (Grid 11) := box17503_1_gram722_run32Rows.map Grid.ofRows
private theorem box17503_1_gram722_run32_eq : (box17503_1_gram722_run24.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_1_gram722_run32 := by decide +kernel

private theorem box17503_1_gram722_run : box17503_1_gram721_left.bind (run row17503Orientation.signs 34 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8918487a375a184a154a1a3819381a081) = box17503_1_gram722_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8918487a375a184a154a1a3819381a081 box17503_1_gram722_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8 box17503_1_gram722_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a1 box17503_1_gram722_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a140a19571a25121a091a850a85187 box17503_1_gram722_run24_eq (box17503_1_gram722_run32_eq))))

def box17503_1_gram722 : Tree 11 := .close 34 0x8094905292a140a19571a25121a091a850a85187a087927671a4a974918397a187a175a174a17451a2517251a94175a871a851a8918487a375a184a154a1a3819381a081
private theorem box17503_1_gram722_checked : box17503_1_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram721_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram722_run (by decide +kernel)

private def box17503_1_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram721_right.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a851a851a4918487a384a154a1a381a371))).map Grid.toRows)
private def box17503_1_gram723_run0 : Option (Grid 11) := box17503_1_gram723_run0Rows.map Grid.ofRows
private theorem box17503_1_gram723_run0_eq : (box17503_1_gram721_right.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a851a851a4918487a384a154a1a381a371)) = box17503_1_gram723_run0 := by decide +kernel

private def box17503_1_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram723_run0.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a8))).map Grid.toRows)
private def box17503_1_gram723_run8 : Option (Grid 11) := box17503_1_gram723_run8Rows.map Grid.ofRows
private theorem box17503_1_gram723_run8_eq : (box17503_1_gram723_run0.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a8)) = box17503_1_gram723_run8 := by decide +kernel

private def box17503_1_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram723_run8.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a0879276619497a17251a941703164a75087))).map Grid.toRows)
private def box17503_1_gram723_run16 : Option (Grid 11) := box17503_1_gram723_run16Rows.map Grid.ofRows
private theorem box17503_1_gram723_run16_eq : (box17503_1_gram723_run8.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a0879276619497a17251a941703164a75087)) = box17503_1_gram723_run16 := by decide +kernel

private def box17503_1_gram723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram723_run16.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a087))).map Grid.toRows)
private def box17503_1_gram723_run24 : Option (Grid 11) := box17503_1_gram723_run24Rows.map Grid.ofRows
private theorem box17503_1_gram723_run24_eq : (box17503_1_gram723_run16.bind (run row17503Orientation.signs 8 0x409880949062605240a1657150a8a087)) = box17503_1_gram723_run24 := by decide +kernel

private theorem box17503_1_gram723_run : box17503_1_gram721_right.bind (run row17503Orientation.signs 32 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a851a851a4918487a384a154a1a381a371) = box17503_1_gram723_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a851a851a4918487a384a154a1a381a371 box17503_1_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a8 box17503_1_gram723_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x409880949062605240a1657150a8a0879276619497a17251a941703164a75087 box17503_1_gram723_run16_eq (box17503_1_gram723_run24_eq)))

def box17503_1_gram723 : Tree 11 := .close 32 0x409880949062605240a1657150a8a0879276619497a17251a941703164a7508797a471a4708387a175a174a1745175a851a851a4918487a384a154a1a381a371
private theorem box17503_1_gram723_checked : box17503_1_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram721_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram723_run (by decide +kernel)

def box17503_1_gram721 : Tree 11 := .split 13 0x9183938190319183938151a891849183a08384a1a38184318031 1 10 (104364364575780) box17503_1_gram722 box17503_1_gram723
private theorem box17503_1_gram721_checked : box17503_1_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram719_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram721_run box17503_1_gram721_left_eq box17503_1_gram721_right_eq box17503_1_gram722_checked box17503_1_gram723_checked

def box17503_1_gram719 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram720 box17503_1_gram721
private theorem box17503_1_gram719_checked : box17503_1_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram718_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram719_run box17503_1_gram719_left_eq box17503_1_gram719_right_eq box17503_1_gram720_checked box17503_1_gram721_checked

private def box17503_1_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram718_right.bind (run row17503Orientation.signs 7 0xa38784a587a354a151a775a851a8))).map Grid.toRows)
private def box17503_1_gram724_run0 : Option (Grid 11) := box17503_1_gram724_run0Rows.map Grid.ofRows
private theorem box17503_1_gram724_run0_eq : (box17503_1_gram718_right.bind (run row17503Orientation.signs 7 0xa38784a587a354a151a775a851a8)) = box17503_1_gram724_run0 := by decide +kernel

private theorem box17503_1_gram724_run : box17503_1_gram718_right.bind (run row17503Orientation.signs 7 0xa38784a587a354a151a775a851a8) = box17503_1_gram724_run0 :=
  box17503_1_gram724_run0_eq

private def box17503_1_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram724_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram724_left : Option (Grid 11) := box17503_1_gram724_leftRows.map Grid.ofRows
private theorem box17503_1_gram724_left_eq : splitChild? row17503Orientation.signs box17503_1_gram724_run0 0 0 1 8 (170019590148610) false = box17503_1_gram724_left := by decide +kernel

private def box17503_1_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram724_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram724_right : Option (Grid 11) := box17503_1_gram724_rightRows.map Grid.ofRows
private theorem box17503_1_gram724_right_eq : splitChild? row17503Orientation.signs box17503_1_gram724_run0 0 0 1 8 (170019590148610) true = box17503_1_gram724_right := by decide +kernel

private def box17503_1_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram724_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram725_run0 : Option (Grid 11) := box17503_1_gram725_run0Rows.map Grid.ofRows
private theorem box17503_1_gram725_run0_eq : (box17503_1_gram724_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram725_run0 := by decide +kernel

private theorem box17503_1_gram725_run : box17503_1_gram724_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram725_run0 :=
  box17503_1_gram725_run0_eq

def box17503_1_gram725 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram725_checked : box17503_1_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram724_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram725_run (by decide +kernel)

private def box17503_1_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram724_right.bind (run row17503Orientation.signs 8 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a174819381a94171a8918487a3918384a1a381))).map Grid.toRows)
private def box17503_1_gram726_run0 : Option (Grid 11) := box17503_1_gram726_run0Rows.map Grid.ofRows
private theorem box17503_1_gram726_run0_eq : (box17503_1_gram724_right.bind (run row17503Orientation.signs 8 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a174819381a94171a8918487a3918384a1a381)) = box17503_1_gram726_run0 := by decide +kernel

private def box17503_1_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram726_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a17481))).map Grid.toRows)
private def box17503_1_gram726_run8 : Option (Grid 11) := box17503_1_gram726_run8Rows.map Grid.ofRows
private theorem box17503_1_gram726_run8_eq : (box17503_1_gram726_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a17481)) = box17503_1_gram726_run8 := by decide +kernel

private def box17503_1_gram726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram726_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927697a491a4a98374a1a37192317230))).map Grid.toRows)
private def box17503_1_gram726_run16 : Option (Grid 11) := box17503_1_gram726_run16Rows.map Grid.ofRows
private theorem box17503_1_gram726_run16_eq : (box17503_1_gram726_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927697a491a4a98374a1a37192317230)) = box17503_1_gram726_run16 := by decide +kernel

private def box17503_1_gram726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram726_run16.bind (run row17503Orientation.signs 5 0x93212130321021977296))).map Grid.toRows)
private def box17503_1_gram726_run24 : Option (Grid 11) := box17503_1_gram726_run24Rows.map Grid.ofRows
private theorem box17503_1_gram726_run24_eq : (box17503_1_gram726_run16.bind (run row17503Orientation.signs 5 0x93212130321021977296)) = box17503_1_gram726_run24 := by decide +kernel

private theorem box17503_1_gram726_run : box17503_1_gram724_right.bind (run row17503Orientation.signs 29 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a174819381a94171a8918487a3918384a1a381) = box17503_1_gram726_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a174819381a94171a8918487a3918384a1a381 box17503_1_gram726_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a17481 box17503_1_gram726_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021977296927697a491a4a98374a1a37192317230 box17503_1_gram726_run16_eq (box17503_1_gram726_run24_eq)))

def box17503_1_gram726 : Tree 11 := .close 29 0x93212130321021977296927697a491a4a98374a1a3719231723093a871a8a387a1879183708387a174819381a94171a8918487a3918384a1a381
private theorem box17503_1_gram726_checked : box17503_1_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram724_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram726_run (by decide +kernel)

def box17503_1_gram724 : Tree 11 := .split 7 0xa38784a587a354a151a775a851a8 1 8 (170019590148610) box17503_1_gram725 box17503_1_gram726
private theorem box17503_1_gram724_checked : box17503_1_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram718_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram724_run box17503_1_gram724_left_eq box17503_1_gram724_right_eq box17503_1_gram725_checked box17503_1_gram726_checked

def box17503_1_gram718 : Tree 11 := .split 1 0xa371 8 10 (-13651265089218) box17503_1_gram719 box17503_1_gram724
private theorem box17503_1_gram718_checked : box17503_1_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram717_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram718_run box17503_1_gram718_left_eq box17503_1_gram718_right_eq box17503_1_gram719_checked box17503_1_gram724_checked

private def box17503_1_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram717_right.bind (run row17503Orientation.signs 4 0x91a451a4a371a041))).map Grid.toRows)
private def box17503_1_gram727_run0 : Option (Grid 11) := box17503_1_gram727_run0Rows.map Grid.ofRows
private theorem box17503_1_gram727_run0_eq : (box17503_1_gram717_right.bind (run row17503Orientation.signs 4 0x91a451a4a371a041)) = box17503_1_gram727_run0 := by decide +kernel

private theorem box17503_1_gram727_run : box17503_1_gram717_right.bind (run row17503Orientation.signs 4 0x91a451a4a371a041) = box17503_1_gram727_run0 :=
  box17503_1_gram727_run0_eq

private def box17503_1_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram727_run0 0 0 8 10 (-13651265089218) false).map Grid.toRows)
private def box17503_1_gram727_left : Option (Grid 11) := box17503_1_gram727_leftRows.map Grid.ofRows
private theorem box17503_1_gram727_left_eq : splitChild? row17503Orientation.signs box17503_1_gram727_run0 0 0 8 10 (-13651265089218) false = box17503_1_gram727_left := by decide +kernel

private def box17503_1_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram727_run0 0 0 8 10 (-13651265089218) true).map Grid.toRows)
private def box17503_1_gram727_right : Option (Grid 11) := box17503_1_gram727_rightRows.map Grid.ofRows
private theorem box17503_1_gram727_right_eq : splitChild? row17503Orientation.signs box17503_1_gram727_run0 0 0 8 10 (-13651265089218) true = box17503_1_gram727_right := by decide +kernel

private theorem box17503_1_gram728_run : box17503_1_gram727_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram727_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram727_left

private def box17503_1_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram727_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram728_left : Option (Grid 11) := box17503_1_gram728_leftRows.map Grid.ofRows
private theorem box17503_1_gram728_left_eq : splitChild? row17503Orientation.signs box17503_1_gram727_left 0 0 1 8 (170019590148610) false = box17503_1_gram728_left := by decide +kernel

private def box17503_1_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram727_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram728_right : Option (Grid 11) := box17503_1_gram728_rightRows.map Grid.ofRows
private theorem box17503_1_gram728_right_eq : splitChild? row17503Orientation.signs box17503_1_gram727_left 0 0 1 8 (170019590148610) true = box17503_1_gram728_right := by decide +kernel

private def box17503_1_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram728_left.bind (run row17503Orientation.signs 5 0xa0819183a083a3818031))).map Grid.toRows)
private def box17503_1_gram729_run0 : Option (Grid 11) := box17503_1_gram729_run0Rows.map Grid.ofRows
private theorem box17503_1_gram729_run0_eq : (box17503_1_gram728_left.bind (run row17503Orientation.signs 5 0xa0819183a083a3818031)) = box17503_1_gram729_run0 := by decide +kernel

private theorem box17503_1_gram729_run : box17503_1_gram728_left.bind (run row17503Orientation.signs 5 0xa0819183a083a3818031) = box17503_1_gram729_run0 :=
  box17503_1_gram729_run0_eq

private def box17503_1_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram729_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram729_left : Option (Grid 11) := box17503_1_gram729_leftRows.map Grid.ofRows
private theorem box17503_1_gram729_left_eq : splitChild? row17503Orientation.signs box17503_1_gram729_run0 0 0 1 10 (130282393000512) false = box17503_1_gram729_left := by decide +kernel

private def box17503_1_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram729_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram729_right : Option (Grid 11) := box17503_1_gram729_rightRows.map Grid.ofRows
private theorem box17503_1_gram729_right_eq : splitChild? row17503Orientation.signs box17503_1_gram729_run0 0 0 1 10 (130282393000512) true = box17503_1_gram729_right := by decide +kernel

private def box17503_1_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram729_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram730_run0 : Option (Grid 11) := box17503_1_gram730_run0Rows.map Grid.ofRows
private theorem box17503_1_gram730_run0_eq : (box17503_1_gram729_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a19381a25151a8918487a384a1a381a081)) = box17503_1_gram730_run0 := by decide +kernel

private def box17503_1_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram730_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a1))).map Grid.toRows)
private def box17503_1_gram730_run8 : Option (Grid 11) := box17503_1_gram730_run8Rows.map Grid.ofRows
private theorem box17503_1_gram730_run8_eq : (box17503_1_gram730_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a1)) = box17503_1_gram730_run8 := by decide +kernel

private def box17503_1_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram730_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a285728575a19781))).map Grid.toRows)
private def box17503_1_gram730_run16 : Option (Grid 11) := box17503_1_gram730_run16Rows.map Grid.ofRows
private theorem box17503_1_gram730_run16_eq : (box17503_1_gram730_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a285728575a19781)) = box17503_1_gram730_run16 := by decide +kernel

private def box17503_1_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram730_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_1_gram730_run24 : Option (Grid 11) := box17503_1_gram730_run24Rows.map Grid.ofRows
private theorem box17503_1_gram730_run24_eq : (box17503_1_gram730_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_1_gram730_run24 := by decide +kernel

private theorem box17503_1_gram730_run : box17503_1_gram729_left.bind (run row17503Orientation.signs 25 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a19381a25151a8918487a384a1a381a081) = box17503_1_gram730_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a19381a25151a8918487a384a1a381a081 box17503_1_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a1 box17503_1_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a89276a285728575a19781 box17503_1_gram730_run16_eq (box17503_1_gram730_run24_eq)))

def box17503_1_gram730 : Tree 11 := .close 25 0x321032a921a993a89276a285728575a19781a371a94182a075a871a8a087918387a19381a25151a8918487a384a1a381a081
private theorem box17503_1_gram730_checked : box17503_1_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram729_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram730_run (by decide +kernel)

private def box17503_1_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram729_right.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a25151a851a4918484a140a1a381a371a041))).map Grid.toRows)
private def box17503_1_gram731_run0 : Option (Grid 11) := box17503_1_gram731_run0Rows.map Grid.ofRows
private theorem box17503_1_gram731_run0_eq : (box17503_1_gram729_right.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a25151a851a4918484a140a1a381a371a041)) = box17503_1_gram731_run0 := by decide +kernel

private def box17503_1_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram731_run0.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a251))).map Grid.toRows)
private def box17503_1_gram731_run8 : Option (Grid 11) := box17503_1_gram731_run8Rows.map Grid.ofRows
private theorem box17503_1_gram731_run8_eq : (box17503_1_gram731_run0.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a251)) = box17503_1_gram731_run8 := by decide +kernel

private def box17503_1_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram731_run8.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285))).map Grid.toRows)
private def box17503_1_gram731_run16 : Option (Grid 11) := box17503_1_gram731_run16Rows.map Grid.ofRows
private theorem box17503_1_gram731_run16_eq : (box17503_1_gram731_run8.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285)) = box17503_1_gram731_run16 := by decide +kernel

private def box17503_1_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram731_run16.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1))).map Grid.toRows)
private def box17503_1_gram731_run24 : Option (Grid 11) := box17503_1_gram731_run24Rows.map Grid.ofRows
private theorem box17503_1_gram731_run24_eq : (box17503_1_gram731_run16.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1)) = box17503_1_gram731_run24 := by decide +kernel

private def box17503_1_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram731_run24.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a1))).map Grid.toRows)
private def box17503_1_gram731_run32 : Option (Grid 11) := box17503_1_gram731_run32Rows.map Grid.ofRows
private theorem box17503_1_gram731_run32_eq : (box17503_1_gram731_run24.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a1)) = box17503_1_gram731_run32 := by decide +kernel

private def box17503_1_gram731_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram731_run32.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298))).map Grid.toRows)
private def box17503_1_gram731_run40 : Option (Grid 11) := box17503_1_gram731_run40Rows.map Grid.ofRows
private theorem box17503_1_gram731_run40_eq : (box17503_1_gram731_run32.bind (run row17503Orientation.signs 8 0x21a44293321093a8a28521a4a94182a021a04298)) = box17503_1_gram731_run40 := by decide +kernel

private def box17503_1_gram731_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram731_run40.bind (run row17503Orientation.signs 2 0x21a44293))).map Grid.toRows)
private def box17503_1_gram731_run48 : Option (Grid 11) := box17503_1_gram731_run48Rows.map Grid.ofRows
private theorem box17503_1_gram731_run48_eq : (box17503_1_gram731_run40.bind (run row17503Orientation.signs 2 0x21a44293)) = box17503_1_gram731_run48 := by decide +kernel

private theorem box17503_1_gram731_run : box17503_1_gram729_right.bind (run row17503Orientation.signs 50 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a25151a851a4918484a140a1a381a371a041) = box17503_1_gram731_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a25151a851a4918484a140a1a381a371a041 box17503_1_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a251 box17503_1_gram731_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285 box17503_1_gram731_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1 box17503_1_gram731_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a1 box17503_1_gram731_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x21a44293321093a8a28521a4a94182a021a04298 box17503_1_gram731_run40_eq (box17503_1_gram731_run48_eq))))))

def box17503_1_gram731 : Tree 11 := .close 50 0x21a44293321093a8a28521a4a94182a021a04298a28591a4a98282a092a8a285924342a182a021a0324093a832a84298a28592a1a94182a0a285918382a042a093a8a285a94182a0a285918382a093814381a25151a851a4918484a140a1a381a371a041
private theorem box17503_1_gram731_checked : box17503_1_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram729_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram731_run (by decide +kernel)

def box17503_1_gram729 : Tree 11 := .split 5 0xa0819183a083a3818031 1 10 (130282393000512) box17503_1_gram730 box17503_1_gram731
private theorem box17503_1_gram729_checked : box17503_1_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram728_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram729_run box17503_1_gram729_left_eq box17503_1_gram729_right_eq box17503_1_gram730_checked box17503_1_gram731_checked

private def box17503_1_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram728_right.bind (run row17503Orientation.signs 5 0x91839381918351a88431))).map Grid.toRows)
private def box17503_1_gram732_run0 : Option (Grid 11) := box17503_1_gram732_run0Rows.map Grid.ofRows
private theorem box17503_1_gram732_run0_eq : (box17503_1_gram728_right.bind (run row17503Orientation.signs 5 0x91839381918351a88431)) = box17503_1_gram732_run0 := by decide +kernel

private theorem box17503_1_gram732_run : box17503_1_gram728_right.bind (run row17503Orientation.signs 5 0x91839381918351a88431) = box17503_1_gram732_run0 :=
  box17503_1_gram732_run0_eq

private def box17503_1_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram732_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram732_left : Option (Grid 11) := box17503_1_gram732_leftRows.map Grid.ofRows
private theorem box17503_1_gram732_left_eq : splitChild? row17503Orientation.signs box17503_1_gram732_run0 0 0 1 10 (130282393000512) false = box17503_1_gram732_left := by decide +kernel

private def box17503_1_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram732_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram732_right : Option (Grid 11) := box17503_1_gram732_rightRows.map Grid.ofRows
private theorem box17503_1_gram732_right_eq : splitChild? row17503Orientation.signs box17503_1_gram732_run0 0 0 1 10 (130282393000512) true = box17503_1_gram732_right := by decide +kernel

private def box17503_1_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram732_left.bind (run row17503Orientation.signs 8 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a174a19381745151a8918484a154a1a381))).map Grid.toRows)
private def box17503_1_gram733_run0 : Option (Grid 11) := box17503_1_gram733_run0Rows.map Grid.ofRows
private theorem box17503_1_gram733_run0_eq : (box17503_1_gram732_left.bind (run row17503Orientation.signs 8 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a174a19381745151a8918484a154a1a381)) = box17503_1_gram733_run0 := by decide +kernel

private def box17503_1_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram733_run0.bind (run row17503Orientation.signs 8 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a1))).map Grid.toRows)
private def box17503_1_gram733_run8 : Option (Grid 11) := box17503_1_gram733_run8Rows.map Grid.ofRows
private theorem box17503_1_gram733_run8_eq : (box17503_1_gram733_run0.bind (run row17503Orientation.signs 8 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a1)) = box17503_1_gram733_run8 := by decide +kernel

private def box17503_1_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram733_run8.bind (run row17503Orientation.signs 8 0x91a8918393a8a941918393a8a941918393a8))).map Grid.toRows)
private def box17503_1_gram733_run16 : Option (Grid 11) := box17503_1_gram733_run16Rows.map Grid.ofRows
private theorem box17503_1_gram733_run16_eq : (box17503_1_gram733_run8.bind (run row17503Orientation.signs 8 0x91a8918393a8a941918393a8a941918393a8)) = box17503_1_gram733_run16 := by decide +kernel

private def box17503_1_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram733_run16.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_1_gram733_run24 : Option (Grid 11) := box17503_1_gram733_run24Rows.map Grid.ofRows
private theorem box17503_1_gram733_run24_eq : (box17503_1_gram733_run16.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_1_gram733_run24 := by decide +kernel

private theorem box17503_1_gram733_run : box17503_1_gram732_left.bind (run row17503Orientation.signs 25 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a174a19381745151a8918484a154a1a381) = box17503_1_gram733_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a174a19381745151a8918484a154a1a381 box17503_1_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a1 box17503_1_gram733_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x91a8918393a8a941918393a8a941918393a8 box17503_1_gram733_run16_eq (box17503_1_gram733_run24_eq)))

private def box17503_1_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram733_run24 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram733_left : Option (Grid 11) := box17503_1_gram733_leftRows.map Grid.ofRows
private theorem box17503_1_gram733_left_eq : splitChild? row17503Orientation.signs box17503_1_gram733_run24 0 0 8 10 (-26610279301584) false = box17503_1_gram733_left := by decide +kernel

private def box17503_1_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram733_run24 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram733_right : Option (Grid 11) := box17503_1_gram733_rightRows.map Grid.ofRows
private theorem box17503_1_gram733_right_eq : splitChild? row17503Orientation.signs box17503_1_gram733_run24 0 0 8 10 (-26610279301584) true = box17503_1_gram733_right := by decide +kernel

private def box17503_1_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram733_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8927692a1a251725197a875a851a8a941))).map Grid.toRows)
private def box17503_1_gram734_run0 : Option (Grid 11) := box17503_1_gram734_run0Rows.map Grid.ofRows
private theorem box17503_1_gram734_run0_eq : (box17503_1_gram733_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8927692a1a251725197a875a851a8a941)) = box17503_1_gram734_run0 := by decide +kernel

private def box17503_1_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram734_run0.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_1_gram734_run8 : Option (Grid 11) := box17503_1_gram734_run8Rows.map Grid.ofRows
private theorem box17503_1_gram734_run8_eq : (box17503_1_gram734_run0.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_1_gram734_run8 := by decide +kernel

private theorem box17503_1_gram734_run : box17503_1_gram733_left.bind (run row17503Orientation.signs 12 0x312032a921a993a8927692a1a251725197a875a851a8a941) = box17503_1_gram734_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a8927692a1a251725197a875a851a8a941 box17503_1_gram734_run0_eq (box17503_1_gram734_run8_eq)

def box17503_1_gram734 : Tree 11 := .close 12 0x312032a921a993a8927692a1a251725197a875a851a8a941
private theorem box17503_1_gram734_checked : box17503_1_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram733_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram734_run (by decide +kernel)

private def box17503_1_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram733_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2517251a94197a875a891a851a887a1))).map Grid.toRows)
private def box17503_1_gram735_run0 : Option (Grid 11) := box17503_1_gram735_run0Rows.map Grid.ofRows
private theorem box17503_1_gram735_run0_eq : (box17503_1_gram733_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a2517251a94197a875a891a851a887a1)) = box17503_1_gram735_run0 := by decide +kernel

private def box17503_1_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram735_run0.bind (run row17503Orientation.signs 5 0x321032a921a993a89276))).map Grid.toRows)
private def box17503_1_gram735_run8 : Option (Grid 11) := box17503_1_gram735_run8Rows.map Grid.ofRows
private theorem box17503_1_gram735_run8_eq : (box17503_1_gram735_run0.bind (run row17503Orientation.signs 5 0x321032a921a993a89276)) = box17503_1_gram735_run8 := by decide +kernel

private theorem box17503_1_gram735_run : box17503_1_gram733_right.bind (run row17503Orientation.signs 13 0x321032a921a993a89276a2517251a94197a875a891a851a887a1) = box17503_1_gram735_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a89276a2517251a94197a875a891a851a887a1 box17503_1_gram735_run0_eq (box17503_1_gram735_run8_eq)

def box17503_1_gram735 : Tree 11 := .close 13 0x321032a921a993a89276a2517251a94197a875a891a851a887a1
private theorem box17503_1_gram735_checked : box17503_1_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram733_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram735_run (by decide +kernel)

def box17503_1_gram733 : Tree 11 := .split 25 0x91a8918393a8a941918393a8a941918393a887a1a371a94187a597a471a4918375a174a19381745151a8918484a154a1a381 8 10 (-26610279301584) box17503_1_gram734 box17503_1_gram735
private theorem box17503_1_gram733_checked : box17503_1_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram732_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram733_run box17503_1_gram733_left_eq box17503_1_gram733_right_eq box17503_1_gram734_checked box17503_1_gram735_checked

private def box17503_1_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram732_right.bind (run row17503Orientation.signs 4 0x91a484a154a19381))).map Grid.toRows)
private def box17503_1_gram736_run0 : Option (Grid 11) := box17503_1_gram736_run0Rows.map Grid.ofRows
private theorem box17503_1_gram736_run0_eq : (box17503_1_gram732_right.bind (run row17503Orientation.signs 4 0x91a484a154a19381)) = box17503_1_gram736_run0 := by decide +kernel

private theorem box17503_1_gram736_run : box17503_1_gram732_right.bind (run row17503Orientation.signs 4 0x91a484a154a19381) = box17503_1_gram736_run0 :=
  box17503_1_gram736_run0_eq

private def box17503_1_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram736_run0 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram736_left : Option (Grid 11) := box17503_1_gram736_leftRows.map Grid.ofRows
private theorem box17503_1_gram736_left_eq : splitChild? row17503Orientation.signs box17503_1_gram736_run0 0 0 8 10 (-26610279301584) false = box17503_1_gram736_left := by decide +kernel

private def box17503_1_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram736_run0 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram736_right : Option (Grid 11) := box17503_1_gram736_rightRows.map Grid.ofRows
private theorem box17503_1_gram736_right_eq : splitChild? row17503Orientation.signs box17503_1_gram736_run0 0 0 8 10 (-26610279301584) true = box17503_1_gram736_right := by decide +kernel

private def box17503_1_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram736_left.bind (run row17503Orientation.signs 8 0x93a8a94153a887a59183a37193a871a475a174a154a17451a251a94151a89183a3819031))).map Grid.toRows)
private def box17503_1_gram737_run0 : Option (Grid 11) := box17503_1_gram737_run0Rows.map Grid.ofRows
private theorem box17503_1_gram737_run0_eq : (box17503_1_gram736_left.bind (run row17503Orientation.signs 8 0x93a8a94153a887a59183a37193a871a475a174a154a17451a251a94151a89183a3819031)) = box17503_1_gram737_run0 := by decide +kernel

private def box17503_1_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram737_run0.bind (run row17503Orientation.signs 8 0x93a8a94153a887a59183a37193a871a475a174a1))).map Grid.toRows)
private def box17503_1_gram737_run8 : Option (Grid 11) := box17503_1_gram737_run8Rows.map Grid.ofRows
private theorem box17503_1_gram737_run8_eq : (box17503_1_gram737_run0.bind (run row17503Orientation.signs 8 0x93a8a94153a887a59183a37193a871a475a174a1)) = box17503_1_gram737_run8 := by decide +kernel

private def box17503_1_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram737_run8.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_1_gram737_run16 : Option (Grid 11) := box17503_1_gram737_run16Rows.map Grid.ofRows
private theorem box17503_1_gram737_run16_eq : (box17503_1_gram737_run8.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_1_gram737_run16 := by decide +kernel

private theorem box17503_1_gram737_run : box17503_1_gram736_left.bind (run row17503Orientation.signs 18 0x93a8a94153a887a59183a37193a871a475a174a154a17451a251a94151a89183a3819031) = box17503_1_gram737_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a94153a887a59183a37193a871a475a174a154a17451a251a94151a89183a3819031 box17503_1_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a94153a887a59183a37193a871a475a174a1 box17503_1_gram737_run8_eq (box17503_1_gram737_run16_eq))

private def box17503_1_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram737_run16 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram737_left : Option (Grid 11) := box17503_1_gram737_leftRows.map Grid.ofRows
private theorem box17503_1_gram737_left_eq : splitChild? row17503Orientation.signs box17503_1_gram737_run16 0 0 1 8 (182548527105476) false = box17503_1_gram737_left := by decide +kernel

private def box17503_1_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram737_run16 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram737_right : Option (Grid 11) := box17503_1_gram737_rightRows.map Grid.ofRows
private theorem box17503_1_gram737_right_eq : splitChild? row17503Orientation.signs box17503_1_gram737_run16 0 0 1 8 (182548527105476) true = box17503_1_gram737_right := by decide +kernel

private def box17503_1_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram737_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a143817251425182a0215097a875a851a850a8978387a1a0818031))).map Grid.toRows)
private def box17503_1_gram738_run0 : Option (Grid 11) := box17503_1_gram738_run0Rows.map Grid.ofRows
private theorem box17503_1_gram738_run0_eq : (box17503_1_gram737_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a143817251425182a0215097a875a851a850a8978387a1a0818031)) = box17503_1_gram738_run0 := by decide +kernel

private def box17503_1_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram738_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a143817251425182a02150))).map Grid.toRows)
private def box17503_1_gram738_run8 : Option (Grid 11) := box17503_1_gram738_run8Rows.map Grid.ofRows
private theorem box17503_1_gram738_run8_eq : (box17503_1_gram738_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a143817251425182a02150)) = box17503_1_gram738_run8 := by decide +kernel

private def box17503_1_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram738_run8.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_1_gram738_run16 : Option (Grid 11) := box17503_1_gram738_run16Rows.map Grid.ofRows
private theorem box17503_1_gram738_run16_eq : (box17503_1_gram738_run8.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_1_gram738_run16 := by decide +kernel

private theorem box17503_1_gram738_run : box17503_1_gram737_left.bind (run row17503Orientation.signs 22 0x429882a742a772969276a2859285954354a143817251425182a0215097a875a851a850a8978387a1a0818031) = box17503_1_gram738_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a2859285954354a143817251425182a0215097a875a851a850a8978387a1a0818031 box17503_1_gram738_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a2859285954354a143817251425182a02150 box17503_1_gram738_run8_eq (box17503_1_gram738_run16_eq))

def box17503_1_gram738 : Tree 11 := .close 22 0x429882a742a772969276a2859285954354a143817251425182a0215097a875a851a850a8978387a1a0818031
private theorem box17503_1_gram738_checked : box17503_1_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram737_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram738_run (by decide +kernel)

private def box17503_1_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram737_right.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985849391839543a3814381a08150818031))).map Grid.toRows)
private def box17503_1_gram739_run0 : Option (Grid 11) := box17503_1_gram739_run0Rows.map Grid.ofRows
private theorem box17503_1_gram739_run0_eq : (box17503_1_gram737_right.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985849391839543a3814381a08150818031)) = box17503_1_gram739_run0 := by decide +kernel

private def box17503_1_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram739_run0.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985))).map Grid.toRows)
private def box17503_1_gram739_run8 : Option (Grid 11) := box17503_1_gram739_run8Rows.map Grid.ofRows
private theorem box17503_1_gram739_run8_eq : (box17503_1_gram739_run0.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985)) = box17503_1_gram739_run8 := by decide +kernel

private def box17503_1_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram739_run8.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1))).map Grid.toRows)
private def box17503_1_gram739_run16 : Option (Grid 11) := box17503_1_gram739_run16Rows.map Grid.ofRows
private theorem box17503_1_gram739_run16_eq : (box17503_1_gram739_run8.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1)) = box17503_1_gram739_run16 := by decide +kernel

private def box17503_1_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram739_run16.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a8))).map Grid.toRows)
private def box17503_1_gram739_run24 : Option (Grid 11) := box17503_1_gram739_run24Rows.map Grid.ofRows
private theorem box17503_1_gram739_run24_eq : (box17503_1_gram739_run16.bind (run row17503Orientation.signs 8 0x905290a19251a941a04121a0a9809130952095a893a890a8)) = box17503_1_gram739_run24 := by decide +kernel

private def box17503_1_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram739_run24.bind (run row17503Orientation.signs 4 0x905290a19251a941))).map Grid.toRows)
private def box17503_1_gram739_run32 : Option (Grid 11) := box17503_1_gram739_run32Rows.map Grid.ofRows
private theorem box17503_1_gram739_run32_eq : (box17503_1_gram739_run24.bind (run row17503Orientation.signs 4 0x905290a19251a941)) = box17503_1_gram739_run32 := by decide +kernel

private theorem box17503_1_gram739_run : box17503_1_gram737_right.bind (run row17503Orientation.signs 36 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985849391839543a3814381a08150818031) = box17503_1_gram739_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985849391839543a3814381a08150818031 box17503_1_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985 box17503_1_gram739_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1 box17503_1_gram739_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905290a19251a941a04121a0a9809130952095a893a890a8 box17503_1_gram739_run24_eq (box17503_1_gram739_run32_eq))))

def box17503_1_gram739 : Tree 11 := .close 36 0x905290a19251a941a04121a0a9809130952095a893a890a850a8a0984098a285928591a4905292a1a251a94182a0215095a851a850a8a985849391839543a3814381a08150818031
private theorem box17503_1_gram739_checked : box17503_1_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram737_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram739_run (by decide +kernel)

def box17503_1_gram737 : Tree 11 := .split 18 0x93a8a94153a887a59183a37193a871a475a174a154a17451a251a94151a89183a3819031 1 8 (182548527105476) box17503_1_gram738 box17503_1_gram739
private theorem box17503_1_gram737_checked : box17503_1_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram736_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram737_run box17503_1_gram737_left_eq box17503_1_gram737_right_eq box17503_1_gram738_checked box17503_1_gram739_checked

private def box17503_1_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram736_right.bind (run row17503Orientation.signs 8 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1745193a851a8918484a1a381a9419031))).map Grid.toRows)
private def box17503_1_gram740_run0 : Option (Grid 11) := box17503_1_gram740_run0Rows.map Grid.ofRows
private theorem box17503_1_gram740_run0_eq : (box17503_1_gram736_right.bind (run row17503Orientation.signs 8 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1745193a851a8918484a1a381a9419031)) = box17503_1_gram740_run0 := by decide +kernel

private def box17503_1_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram740_run0.bind (run row17503Orientation.signs 8 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1))).map Grid.toRows)
private def box17503_1_gram740_run8 : Option (Grid 11) := box17503_1_gram740_run8Rows.map Grid.ofRows
private theorem box17503_1_gram740_run8_eq : (box17503_1_gram740_run0.bind (run row17503Orientation.signs 8 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1)) = box17503_1_gram740_run8 := by decide +kernel

private def box17503_1_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram740_run8.bind (run row17503Orientation.signs 8 0x97a893a891a8a9419183725193a891a887a1))).map Grid.toRows)
private def box17503_1_gram740_run16 : Option (Grid 11) := box17503_1_gram740_run16Rows.map Grid.ofRows
private theorem box17503_1_gram740_run16_eq : (box17503_1_gram740_run8.bind (run row17503Orientation.signs 8 0x97a893a891a8a9419183725193a891a887a1)) = box17503_1_gram740_run16 := by decide +kernel

private def box17503_1_gram740_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram740_run16.bind (run row17503Orientation.signs 1 0x97a8))).map Grid.toRows)
private def box17503_1_gram740_run24 : Option (Grid 11) := box17503_1_gram740_run24Rows.map Grid.ofRows
private theorem box17503_1_gram740_run24_eq : (box17503_1_gram740_run16.bind (run row17503Orientation.signs 1 0x97a8)) = box17503_1_gram740_run24 := by decide +kernel

private theorem box17503_1_gram740_run : box17503_1_gram736_right.bind (run row17503Orientation.signs 25 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1745193a851a8918484a1a381a9419031) = box17503_1_gram740_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1745193a851a8918484a1a381a9419031 box17503_1_gram740_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1 box17503_1_gram740_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x97a893a891a8a9419183725193a891a887a1 box17503_1_gram740_run16_eq (box17503_1_gram740_run24_eq)))

private def box17503_1_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram740_run24 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram740_left : Option (Grid 11) := box17503_1_gram740_leftRows.map Grid.ofRows
private theorem box17503_1_gram740_left_eq : splitChild? row17503Orientation.signs box17503_1_gram740_run24 0 0 1 8 (182548527105476) false = box17503_1_gram740_left := by decide +kernel

private def box17503_1_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram740_run24 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram740_right : Option (Grid 11) := box17503_1_gram740_rightRows.map Grid.ofRows
private theorem box17503_1_gram740_right_eq : splitChild? row17503Orientation.signs box17503_1_gram740_run24 0 0 1 8 (182548527105476) true = box17503_1_gram740_right := by decide +kernel

private def box17503_1_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram740_left.bind (run row17503Orientation.signs 8 0x905295a192a1a25191a851a890a850a89276a081a9418031))).map Grid.toRows)
private def box17503_1_gram741_run0 : Option (Grid 11) := box17503_1_gram741_run0Rows.map Grid.ofRows
private theorem box17503_1_gram741_run0_eq : (box17503_1_gram740_left.bind (run row17503Orientation.signs 8 0x905295a192a1a25191a851a890a850a89276a081a9418031)) = box17503_1_gram741_run0 := by decide +kernel

private def box17503_1_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram741_run0.bind (run row17503Orientation.signs 4 0x905295a192a1a251))).map Grid.toRows)
private def box17503_1_gram741_run8 : Option (Grid 11) := box17503_1_gram741_run8Rows.map Grid.ofRows
private theorem box17503_1_gram741_run8_eq : (box17503_1_gram741_run0.bind (run row17503Orientation.signs 4 0x905295a192a1a251)) = box17503_1_gram741_run8 := by decide +kernel

private theorem box17503_1_gram741_run : box17503_1_gram740_left.bind (run row17503Orientation.signs 12 0x905295a192a1a25191a851a890a850a89276a081a9418031) = box17503_1_gram741_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905295a192a1a25191a851a890a850a89276a081a9418031 box17503_1_gram741_run0_eq (box17503_1_gram741_run8_eq)

def box17503_1_gram741 : Tree 11 := .close 12 0x905295a192a1a25191a851a890a850a89276a081a9418031
private theorem box17503_1_gram741_checked : box17503_1_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram741_run (by decide +kernel)

private def box17503_1_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram740_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a850a8927691848493918384a14381a0815081a9418031))).map Grid.toRows)
private def box17503_1_gram742_run0 : Option (Grid 11) := box17503_1_gram742_run0Rows.map Grid.ofRows
private theorem box17503_1_gram742_run0_eq : (box17503_1_gram740_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a850a8927691848493918384a14381a0815081a9418031)) = box17503_1_gram742_run0 := by decide +kernel

private def box17503_1_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram742_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a850a892769184))).map Grid.toRows)
private def box17503_1_gram742_run8 : Option (Grid 11) := box17503_1_gram742_run8Rows.map Grid.ofRows
private theorem box17503_1_gram742_run8_eq : (box17503_1_gram742_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941215051a890a850a892769184)) = box17503_1_gram742_run8 := by decide +kernel

private def box17503_1_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram742_run8.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_1_gram742_run16 : Option (Grid 11) := box17503_1_gram742_run16Rows.map Grid.ofRows
private theorem box17503_1_gram742_run16_eq : (box17503_1_gram742_run8.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_1_gram742_run16 := by decide +kernel

private theorem box17503_1_gram742_run : box17503_1_gram740_right.bind (run row17503Orientation.signs 19 0x905295a192a1a251a941215051a890a850a8927691848493918384a14381a0815081a9418031) = box17503_1_gram742_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905295a192a1a251a941215051a890a850a8927691848493918384a14381a0815081a9418031 box17503_1_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a1a251a941215051a890a850a892769184 box17503_1_gram742_run8_eq (box17503_1_gram742_run16_eq))

def box17503_1_gram742 : Tree 11 := .close 19 0x905295a192a1a251a941215051a890a850a8927691848493918384a14381a0815081a9418031
private theorem box17503_1_gram742_checked : box17503_1_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram742_run (by decide +kernel)

def box17503_1_gram740 : Tree 11 := .split 25 0x97a893a891a8a9419183725193a891a887a175a1a371a94187a571a4918375a174a1745193a851a8918484a1a381a9419031 1 8 (182548527105476) box17503_1_gram741 box17503_1_gram742
private theorem box17503_1_gram740_checked : box17503_1_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram736_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram740_run box17503_1_gram740_left_eq box17503_1_gram740_right_eq box17503_1_gram741_checked box17503_1_gram742_checked

def box17503_1_gram736 : Tree 11 := .split 4 0x91a484a154a19381 8 10 (-26610279301584) box17503_1_gram737 box17503_1_gram740
private theorem box17503_1_gram736_checked : box17503_1_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram732_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram736_run box17503_1_gram736_left_eq box17503_1_gram736_right_eq box17503_1_gram737_checked box17503_1_gram740_checked

def box17503_1_gram732 : Tree 11 := .split 5 0x91839381918351a88431 1 10 (130282393000512) box17503_1_gram733 box17503_1_gram736
private theorem box17503_1_gram732_checked : box17503_1_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram728_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram732_run box17503_1_gram732_left_eq box17503_1_gram732_right_eq box17503_1_gram733_checked box17503_1_gram736_checked

def box17503_1_gram728 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram729 box17503_1_gram732
private theorem box17503_1_gram728_checked : box17503_1_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram727_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram728_run box17503_1_gram728_left_eq box17503_1_gram728_right_eq box17503_1_gram729_checked box17503_1_gram732_checked

private def box17503_1_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram727_right.bind (run row17503Orientation.signs 3 0x84a554a151a8))).map Grid.toRows)
private def box17503_1_gram743_run0 : Option (Grid 11) := box17503_1_gram743_run0Rows.map Grid.ofRows
private theorem box17503_1_gram743_run0_eq : (box17503_1_gram727_right.bind (run row17503Orientation.signs 3 0x84a554a151a8)) = box17503_1_gram743_run0 := by decide +kernel

private theorem box17503_1_gram743_run : box17503_1_gram727_right.bind (run row17503Orientation.signs 3 0x84a554a151a8) = box17503_1_gram743_run0 :=
  box17503_1_gram743_run0_eq

private def box17503_1_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram743_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram743_left : Option (Grid 11) := box17503_1_gram743_leftRows.map Grid.ofRows
private theorem box17503_1_gram743_left_eq : splitChild? row17503Orientation.signs box17503_1_gram743_run0 0 0 1 8 (170019590148610) false = box17503_1_gram743_left := by decide +kernel

private def box17503_1_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram743_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram743_right : Option (Grid 11) := box17503_1_gram743_rightRows.map Grid.ofRows
private theorem box17503_1_gram743_right_eq : splitChild? row17503Orientation.signs box17503_1_gram743_run0 0 0 1 8 (170019590148610) true = box17503_1_gram743_right := by decide +kernel

private def box17503_1_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram743_left.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081903140319183a08384a1938143818031))).map Grid.toRows)
private def box17503_1_gram744_run0 : Option (Grid 11) := box17503_1_gram744_run0Rows.map Grid.ofRows
private theorem box17503_1_gram744_run0_eq : (box17503_1_gram743_left.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081903140319183a08384a1938143818031)) = box17503_1_gram744_run0 := by decide +kernel

private def box17503_1_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_run0.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081))).map Grid.toRows)
private def box17503_1_gram744_run8 : Option (Grid 11) := box17503_1_gram744_run8Rows.map Grid.ofRows
private theorem box17503_1_gram744_run8_eq : (box17503_1_gram744_run0.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081)) = box17503_1_gram744_run8 := by decide +kernel

private def box17503_1_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_run8.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a043989184918393814031))).map Grid.toRows)
private def box17503_1_gram744_run16 : Option (Grid 11) := box17503_1_gram744_run16Rows.map Grid.ofRows
private theorem box17503_1_gram744_run16_eq : (box17503_1_gram744_run8.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a043989184918393814031)) = box17503_1_gram744_run16 := by decide +kernel

private def box17503_1_gram744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_run16.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941))).map Grid.toRows)
private def box17503_1_gram744_run24 : Option (Grid 11) := box17503_1_gram744_run24Rows.map Grid.ofRows
private theorem box17503_1_gram744_run24_eq : (box17503_1_gram744_run16.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941)) = box17503_1_gram744_run24 := by decide +kernel

private def box17503_1_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_run24.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183))).map Grid.toRows)
private def box17503_1_gram744_run32 : Option (Grid 11) := box17503_1_gram744_run32Rows.map Grid.ofRows
private theorem box17503_1_gram744_run32_eq : (box17503_1_gram744_run24.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183)) = box17503_1_gram744_run32 := by decide +kernel

private def box17503_1_gram744_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_run32.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a843989184))).map Grid.toRows)
private def box17503_1_gram744_run40 : Option (Grid 11) := box17503_1_gram744_run40Rows.map Grid.ofRows
private theorem box17503_1_gram744_run40_eq : (box17503_1_gram744_run32.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a843989184)) = box17503_1_gram744_run40 := by decide +kernel

private def box17503_1_gram744_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_run40.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a0))).map Grid.toRows)
private def box17503_1_gram744_run48 : Option (Grid 11) := box17503_1_gram744_run48Rows.map Grid.ofRows
private theorem box17503_1_gram744_run48_eq : (box17503_1_gram744_run40.bind (run row17503Orientation.signs 8 0x93a870a89183a981a94193a8439891849183a981a94184a0)) = box17503_1_gram744_run48 := by decide +kernel

private def box17503_1_gram744_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_run48.bind (run row17503Orientation.signs 4 0x93a870a89183a981))).map Grid.toRows)
private def box17503_1_gram744_run56 : Option (Grid 11) := box17503_1_gram744_run56Rows.map Grid.ofRows
private theorem box17503_1_gram744_run56_eq : (box17503_1_gram744_run48.bind (run row17503Orientation.signs 4 0x93a870a89183a981)) = box17503_1_gram744_run56 := by decide +kernel

private theorem box17503_1_gram744_run : box17503_1_gram743_left.bind (run row17503Orientation.signs 60 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081903140319183a08384a1938143818031) = box17503_1_gram744_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081903140319183a08384a1938143818031 box17503_1_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081 box17503_1_gram744_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a043989184918393814031 box17503_1_gram744_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941 box17503_1_gram744_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183 box17503_1_gram744_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a843989184 box17503_1_gram744_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x93a870a89183a981a94193a8439891849183a981a94184a0 box17503_1_gram744_run48_eq (box17503_1_gram744_run56_eq)))))))

private def box17503_1_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram744_run56 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram744_left : Option (Grid 11) := box17503_1_gram744_leftRows.map Grid.ofRows
private theorem box17503_1_gram744_left_eq : splitChild? row17503Orientation.signs box17503_1_gram744_run56 0 0 1 10 (130282393000512) false = box17503_1_gram744_left := by decide +kernel

private def box17503_1_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram744_run56 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram744_right : Option (Grid 11) := box17503_1_gram744_rightRows.map Grid.ofRows
private theorem box17503_1_gram744_right_eq : splitChild? row17503Orientation.signs box17503_1_gram744_run56 0 0 1 10 (130282393000512) true = box17503_1_gram744_right := by decide +kernel

private def box17503_1_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_left.bind (run row17503Orientation.signs 8 0x907690847083607297a187a1703184a071a8729697a487a374a1a981a381a08192317430))).map Grid.toRows)
private def box17503_1_gram745_run0 : Option (Grid 11) := box17503_1_gram745_run0Rows.map Grid.ofRows
private theorem box17503_1_gram745_run0_eq : (box17503_1_gram744_left.bind (run row17503Orientation.signs 8 0x907690847083607297a187a1703184a071a8729697a487a374a1a981a381a08192317430)) = box17503_1_gram745_run0 := by decide +kernel

private def box17503_1_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram745_run0.bind (run row17503Orientation.signs 8 0x907690847083607297a187a1703184a071a87296))).map Grid.toRows)
private def box17503_1_gram745_run8 : Option (Grid 11) := box17503_1_gram745_run8Rows.map Grid.ofRows
private theorem box17503_1_gram745_run8_eq : (box17503_1_gram745_run0.bind (run row17503Orientation.signs 8 0x907690847083607297a187a1703184a071a87296)) = box17503_1_gram745_run8 := by decide +kernel

private def box17503_1_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram745_run8.bind (run row17503Orientation.signs 2 0x90769084))).map Grid.toRows)
private def box17503_1_gram745_run16 : Option (Grid 11) := box17503_1_gram745_run16Rows.map Grid.ofRows
private theorem box17503_1_gram745_run16_eq : (box17503_1_gram745_run8.bind (run row17503Orientation.signs 2 0x90769084)) = box17503_1_gram745_run16 := by decide +kernel

private theorem box17503_1_gram745_run : box17503_1_gram744_left.bind (run row17503Orientation.signs 18 0x907690847083607297a187a1703184a071a8729697a487a374a1a981a381a08192317430) = box17503_1_gram745_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x907690847083607297a187a1703184a071a8729697a487a374a1a981a381a08192317430 box17503_1_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x907690847083607297a187a1703184a071a87296 box17503_1_gram745_run8_eq (box17503_1_gram745_run16_eq))

def box17503_1_gram745 : Tree 11 := .close 18 0x907690847083607297a187a1703184a071a8729697a487a374a1a981a381a08192317430
private theorem box17503_1_gram745_checked : box17503_1_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram744_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram745_run (by decide +kernel)

private def box17503_1_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram744_right.bind (run row17503Orientation.signs 8 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a0743093a870a887a39183a981a941a341a041))).map Grid.toRows)
private def box17503_1_gram746_run0 : Option (Grid 11) := box17503_1_gram746_run0Rows.map Grid.ofRows
private theorem box17503_1_gram746_run0_eq : (box17503_1_gram744_right.bind (run row17503Orientation.signs 8 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a0743093a870a887a39183a981a941a341a041)) = box17503_1_gram746_run0 := by decide +kernel

private def box17503_1_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram746_run0.bind (run row17503Orientation.signs 8 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a07430))).map Grid.toRows)
private def box17503_1_gram746_run8 : Option (Grid 11) := box17503_1_gram746_run8Rows.map Grid.ofRows
private theorem box17503_1_gram746_run8_eq : (box17503_1_gram746_run0.bind (run row17503Orientation.signs 8 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a07430)) = box17503_1_gram746_run8 := by decide +kernel

private def box17503_1_gram746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram746_run8.bind (run row17503Orientation.signs 8 0x9076607297629781923172302130321071a890a870a82187729671a49184))).map Grid.toRows)
private def box17503_1_gram746_run16 : Option (Grid 11) := box17503_1_gram746_run16Rows.map Grid.ofRows
private theorem box17503_1_gram746_run16_eq : (box17503_1_gram746_run8.bind (run row17503Orientation.signs 8 0x9076607297629781923172302130321071a890a870a82187729671a49184)) = box17503_1_gram746_run16 := by decide +kernel

private def box17503_1_gram746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram746_run16.bind (run row17503Orientation.signs 7 0x9076607297629781923172302130))).map Grid.toRows)
private def box17503_1_gram746_run24 : Option (Grid 11) := box17503_1_gram746_run24Rows.map Grid.ofRows
private theorem box17503_1_gram746_run24_eq : (box17503_1_gram746_run16.bind (run row17503Orientation.signs 7 0x9076607297629781923172302130)) = box17503_1_gram746_run24 := by decide +kernel

private theorem box17503_1_gram746_run : box17503_1_gram744_right.bind (run row17503Orientation.signs 31 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a0743093a870a887a39183a981a941a341a041) = box17503_1_gram746_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a0743093a870a887a39183a981a941a341a041 box17503_1_gram746_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a07430 box17503_1_gram746_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9076607297629781923172302130321071a890a870a82187729671a49184 box17503_1_gram746_run16_eq (box17503_1_gram746_run24_eq)))

def box17503_1_gram746 : Tree 11 := .close 31 0x9076607297629781923172302130321071a890a870a82187729671a491849783918387a174a1a941923184a0743093a870a887a39183a981a941a341a041
private theorem box17503_1_gram746_checked : box17503_1_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram744_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram746_run (by decide +kernel)

def box17503_1_gram744 : Tree 11 := .split 60 0x93a870a89183a981a94193a8439891849183a981a94184a093a89183a981a941403193a84398918487a39183a981a94184a093a891849183a941403184a093a843989184a981a941a341403184a04398918491839381403184a043989184408184a0a380a0814081903140319183a08384a1938143818031 1 10 (130282393000512) box17503_1_gram745 box17503_1_gram746
private theorem box17503_1_gram744_checked : box17503_1_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram743_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram744_run box17503_1_gram744_left_eq box17503_1_gram744_right_eq box17503_1_gram745_checked box17503_1_gram746_checked

private def box17503_1_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram743_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a1938151a89184918384a1))).map Grid.toRows)
private def box17503_1_gram747_run0 : Option (Grid 11) := box17503_1_gram747_run0Rows.map Grid.ofRows
private theorem box17503_1_gram747_run0_eq : (box17503_1_gram743_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a1938151a89184918384a1)) = box17503_1_gram747_run0 := by decide +kernel

private def box17503_1_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram747_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451))).map Grid.toRows)
private def box17503_1_gram747_run8 : Option (Grid 11) := box17503_1_gram747_run8Rows.map Grid.ofRows
private theorem box17503_1_gram747_run8_eq : (box17503_1_gram747_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451)) = box17503_1_gram747_run8 := by decide +kernel

private def box17503_1_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram747_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_1_gram747_run16 : Option (Grid 11) := box17503_1_gram747_run16Rows.map Grid.ofRows
private theorem box17503_1_gram747_run16_eq : (box17503_1_gram747_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183)) = box17503_1_gram747_run16 := by decide +kernel

private def box17503_1_gram747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram747_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_1_gram747_run24 : Option (Grid 11) := box17503_1_gram747_run24Rows.map Grid.ofRows
private theorem box17503_1_gram747_run24_eq : (box17503_1_gram747_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183)) = box17503_1_gram747_run24 := by decide +kernel

private def box17503_1_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram747_run24.bind (run row17503Orientation.signs 7 0x93a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_1_gram747_run32 : Option (Grid 11) := box17503_1_gram747_run32Rows.map Grid.ofRows
private theorem box17503_1_gram747_run32_eq : (box17503_1_gram747_run24.bind (run row17503Orientation.signs 7 0x93a891a89183a94193a891a89183)) = box17503_1_gram747_run32 := by decide +kernel

private theorem box17503_1_gram747_run : box17503_1_gram743_right.bind (run row17503Orientation.signs 39 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a1938151a89184918384a1) = box17503_1_gram747_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a1938151a89184918384a1 box17503_1_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451 box17503_1_gram747_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183 box17503_1_gram747_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183 box17503_1_gram747_run24_eq (box17503_1_gram747_run32_eq))))

private def box17503_1_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram747_run32 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram747_left : Option (Grid 11) := box17503_1_gram747_leftRows.map Grid.ofRows
private theorem box17503_1_gram747_left_eq : splitChild? row17503Orientation.signs box17503_1_gram747_run32 0 0 1 10 (130282393000512) false = box17503_1_gram747_left := by decide +kernel

private def box17503_1_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram747_run32 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram747_right : Option (Grid 11) := box17503_1_gram747_rightRows.map Grid.ofRows
private theorem box17503_1_gram747_right_eq : splitChild? row17503Orientation.signs box17503_1_gram747_run32 0 0 1 10 (130282393000512) true = box17503_1_gram747_right := by decide +kernel

private def box17503_1_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram747_left.bind (run row17503Orientation.signs 8 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a571a4918397a175a174a192a1a251a941))).map Grid.toRows)
private def box17503_1_gram748_run0 : Option (Grid 11) := box17503_1_gram748_run0Rows.map Grid.ofRows
private theorem box17503_1_gram748_run0_eq : (box17503_1_gram747_left.bind (run row17503Orientation.signs 8 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a571a4918397a175a174a192a1a251a941)) = box17503_1_gram748_run0 := by decide +kernel

private def box17503_1_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram748_run0.bind (run row17503Orientation.signs 8 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a5))).map Grid.toRows)
private def box17503_1_gram748_run8 : Option (Grid 11) := box17503_1_gram748_run8Rows.map Grid.ofRows
private theorem box17503_1_gram748_run8_eq : (box17503_1_gram748_run0.bind (run row17503Orientation.signs 8 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a5)) = box17503_1_gram748_run8 := by decide +kernel

private def box17503_1_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram748_run8.bind (run row17503Orientation.signs 8 0x9173719291729762927172512130321093a891a82197a3877296927697a1))).map Grid.toRows)
private def box17503_1_gram748_run16 : Option (Grid 11) := box17503_1_gram748_run16Rows.map Grid.ofRows
private theorem box17503_1_gram748_run16_eq : (box17503_1_gram748_run8.bind (run row17503Orientation.signs 8 0x9173719291729762927172512130321093a891a82197a3877296927697a1)) = box17503_1_gram748_run16 := by decide +kernel

private def box17503_1_gram748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram748_run16.bind (run row17503Orientation.signs 7 0x9173719291729762927172512130))).map Grid.toRows)
private def box17503_1_gram748_run24 : Option (Grid 11) := box17503_1_gram748_run24Rows.map Grid.ofRows
private theorem box17503_1_gram748_run24_eq : (box17503_1_gram748_run16.bind (run row17503Orientation.signs 7 0x9173719291729762927172512130)) = box17503_1_gram748_run24 := by decide +kernel

private theorem box17503_1_gram748_run : box17503_1_gram747_left.bind (run row17503Orientation.signs 31 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a571a4918397a175a174a192a1a251a941) = box17503_1_gram748_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a571a4918397a175a174a192a1a251a941 box17503_1_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a5 box17503_1_gram748_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9173719291729762927172512130321093a891a82197a3877296927697a1 box17503_1_gram748_run16_eq (box17503_1_gram748_run24_eq)))

def box17503_1_gram748 : Tree 11 := .close 31 0x9173719291729762927172512130321093a891a82197a3877296927697a187a192717251a94191a851a8729687a571a4918397a175a174a192a1a251a941
private theorem box17503_1_gram748_checked : box17503_1_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram747_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram748_run (by decide +kernel)

private def box17503_1_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram747_right.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1a251a94193a891a851a851a4a371a941))).map Grid.toRows)
private def box17503_1_gram749_run0 : Option (Grid 11) := box17503_1_gram749_run0Rows.map Grid.ofRows
private theorem box17503_1_gram749_run0_eq : (box17503_1_gram747_right.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1a251a94193a891a851a851a4a371a941)) = box17503_1_gram749_run0 := by decide +kernel

private def box17503_1_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram749_run0.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1))).map Grid.toRows)
private def box17503_1_gram749_run8 : Option (Grid 11) := box17503_1_gram749_run8Rows.map Grid.ofRows
private theorem box17503_1_gram749_run8_eq : (box17503_1_gram749_run0.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1)) = box17503_1_gram749_run8 := by decide +kernel

private def box17503_1_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram749_run8.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a941))).map Grid.toRows)
private def box17503_1_gram749_run16 : Option (Grid 11) := box17503_1_gram749_run16Rows.map Grid.ofRows
private theorem box17503_1_gram749_run16_eq : (box17503_1_gram749_run8.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a941)) = box17503_1_gram749_run16 := by decide +kernel

private def box17503_1_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram749_run16.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a87296))).map Grid.toRows)
private def box17503_1_gram749_run24 : Option (Grid 11) := box17503_1_gram749_run24Rows.map Grid.ofRows
private theorem box17503_1_gram749_run24_eq : (box17503_1_gram749_run16.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a87296)) = box17503_1_gram749_run24 := by decide +kernel

private def box17503_1_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram749_run24.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a82197))).map Grid.toRows)
private def box17503_1_gram749_run32 : Option (Grid 11) := box17503_1_gram749_run32Rows.map Grid.ofRows
private theorem box17503_1_gram749_run32_eq : (box17503_1_gram749_run24.bind (run row17503Orientation.signs 8 0x9172976292a1a291a271a25172512130321091a82197)) = box17503_1_gram749_run32 := by decide +kernel

private def box17503_1_gram749_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram749_run32.bind (run row17503Orientation.signs 3 0x9172976292a1))).map Grid.toRows)
private def box17503_1_gram749_run40 : Option (Grid 11) := box17503_1_gram749_run40Rows.map Grid.ofRows
private theorem box17503_1_gram749_run40_eq : (box17503_1_gram749_run32.bind (run row17503Orientation.signs 3 0x9172976292a1)) = box17503_1_gram749_run40 := by decide +kernel

private theorem box17503_1_gram749_run : box17503_1_gram747_right.bind (run row17503Orientation.signs 43 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1a251a94193a891a851a851a4a371a941) = box17503_1_gram749_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1a251a94193a891a851a851a4a371a941 box17503_1_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1 box17503_1_gram749_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a941 box17503_1_gram749_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a87296 box17503_1_gram749_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9172976292a1a291a271a25172512130321091a82197 box17503_1_gram749_run32_eq (box17503_1_gram749_run40_eq)))))

def box17503_1_gram749 : Tree 11 := .close 43 0x9172976292a1a291a271a25172512130321091a821977296927692717251a94197a891a8729671a4918397a187a174a192717251a94193a891a8729687a5918397a175a192a1a251a94193a891a851a851a4a371a941
private theorem box17503_1_gram749_checked : box17503_1_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram747_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram749_run (by decide +kernel)

def box17503_1_gram747 : Tree 11 := .split 39 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a1938151a89184918384a1 1 10 (130282393000512) box17503_1_gram748 box17503_1_gram749
private theorem box17503_1_gram747_checked : box17503_1_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram743_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram747_run box17503_1_gram747_left_eq box17503_1_gram747_right_eq box17503_1_gram748_checked box17503_1_gram749_checked

def box17503_1_gram743 : Tree 11 := .split 3 0x84a554a151a8 1 8 (170019590148610) box17503_1_gram744 box17503_1_gram747
private theorem box17503_1_gram743_checked : box17503_1_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram727_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram743_run box17503_1_gram743_left_eq box17503_1_gram743_right_eq box17503_1_gram744_checked box17503_1_gram747_checked

def box17503_1_gram727 : Tree 11 := .split 4 0x91a451a4a371a041 8 10 (-13651265089218) box17503_1_gram728 box17503_1_gram743
private theorem box17503_1_gram727_checked : box17503_1_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram717_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram727_run box17503_1_gram727_left_eq box17503_1_gram727_right_eq box17503_1_gram728_checked box17503_1_gram743_checked

def box17503_1_gram717 : Tree 11 := .split 1 0x8431 1 10 (117323378788146) box17503_1_gram718 box17503_1_gram727
private theorem box17503_1_gram717_checked : box17503_1_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram709_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram717_run box17503_1_gram717_left_eq box17503_1_gram717_right_eq box17503_1_gram718_checked box17503_1_gram727_checked

def box17503_1_gram709 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram710 box17503_1_gram717
theorem box17503_1_gram709_checked : box17503_1_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram627_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram709_run box17503_1_gram709_left_eq box17503_1_gram709_right_eq box17503_1_gram710_checked box17503_1_gram717_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
