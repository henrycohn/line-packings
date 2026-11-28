module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram79_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_3_gram113_run0 : Option (Grid 11) := box17503_3_gram113_run0Rows.map Grid.ofRows
private theorem box17503_3_gram113_run0_eq : (box17503_3_gram79_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram113_run0 := by decide +kernel

private theorem box17503_3_gram113_run : box17503_3_gram79_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram113_run0 :=
  box17503_3_gram113_run0_eq

private def box17503_3_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram113_run0 0 0 1 10 (67299320061414) false).map Grid.toRows)
private def box17503_3_gram113_left : Option (Grid 11) := box17503_3_gram113_leftRows.map Grid.ofRows
private theorem box17503_3_gram113_left_eq : splitChild? row17503Orientation.signs box17503_3_gram113_run0 0 0 1 10 (67299320061414) false = box17503_3_gram113_left := by decide +kernel

private def box17503_3_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram113_run0 0 0 1 10 (67299320061414) true).map Grid.toRows)
private def box17503_3_gram113_right : Option (Grid 11) := box17503_3_gram113_rightRows.map Grid.ofRows
private theorem box17503_3_gram113_right_eq : splitChild? row17503Orientation.signs box17503_3_gram113_run0 0 0 1 10 (67299320061414) true = box17503_3_gram113_right := by decide +kernel

private def box17503_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram113_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_3_gram114_run0 : Option (Grid 11) := box17503_3_gram114_run0Rows.map Grid.ofRows
private theorem box17503_3_gram114_run0_eq : (box17503_3_gram113_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_3_gram114_run0 := by decide +kernel

private theorem box17503_3_gram114_run : box17503_3_gram113_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_3_gram114_run0 :=
  box17503_3_gram114_run0_eq

private def box17503_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram114_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram114_left : Option (Grid 11) := box17503_3_gram114_leftRows.map Grid.ofRows
private theorem box17503_3_gram114_left_eq : splitChild? row17503Orientation.signs box17503_3_gram114_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram114_left := by decide +kernel

private def box17503_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram114_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram114_right : Option (Grid 11) := box17503_3_gram114_rightRows.map Grid.ofRows
private theorem box17503_3_gram114_right_eq : splitChild? row17503Orientation.signs box17503_3_gram114_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram114_right := by decide +kernel

private def box17503_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram114_left.bind (run row17503Orientation.signs 4 0x4031438191a884a1))).map Grid.toRows)
private def box17503_3_gram115_run0 : Option (Grid 11) := box17503_3_gram115_run0Rows.map Grid.ofRows
private theorem box17503_3_gram115_run0_eq : (box17503_3_gram114_left.bind (run row17503Orientation.signs 4 0x4031438191a884a1)) = box17503_3_gram115_run0 := by decide +kernel

private theorem box17503_3_gram115_run : box17503_3_gram114_left.bind (run row17503Orientation.signs 4 0x4031438191a884a1) = box17503_3_gram115_run0 :=
  box17503_3_gram115_run0_eq

private def box17503_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram115_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram115_left : Option (Grid 11) := box17503_3_gram115_leftRows.map Grid.ofRows
private theorem box17503_3_gram115_left_eq : splitChild? row17503Orientation.signs box17503_3_gram115_run0 0 0 1 8 (171043600849265) false = box17503_3_gram115_left := by decide +kernel

private def box17503_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram115_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram115_right : Option (Grid 11) := box17503_3_gram115_rightRows.map Grid.ofRows
private theorem box17503_3_gram115_right_eq : splitChild? row17503Orientation.signs box17503_3_gram115_run0 0 0 1 8 (171043600849265) true = box17503_3_gram115_right := by decide +kernel

private def box17503_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram115_left.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031))).map Grid.toRows)
private def box17503_3_gram116_run0 : Option (Grid 11) := box17503_3_gram116_run0Rows.map Grid.ofRows
private theorem box17503_3_gram116_run0_eq : (box17503_3_gram115_left.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031)) = box17503_3_gram116_run0 := by decide +kernel

private def box17503_3_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram116_run0.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381))).map Grid.toRows)
private def box17503_3_gram116_run8 : Option (Grid 11) := box17503_3_gram116_run8Rows.map Grid.ofRows
private theorem box17503_3_gram116_run8_eq : (box17503_3_gram116_run0.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381)) = box17503_3_gram116_run8 := by decide +kernel

private def box17503_3_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram116_run8.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a1))).map Grid.toRows)
private def box17503_3_gram116_run16 : Option (Grid 11) := box17503_3_gram116_run16Rows.map Grid.ofRows
private theorem box17503_3_gram116_run16_eq : (box17503_3_gram116_run8.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a1)) = box17503_3_gram116_run16 := by decide +kernel

private def box17503_3_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram116_run16.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a9))).map Grid.toRows)
private def box17503_3_gram116_run24 : Option (Grid 11) := box17503_3_gram116_run24Rows.map Grid.ofRows
private theorem box17503_3_gram116_run24_eq : (box17503_3_gram116_run16.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a9)) = box17503_3_gram116_run24 := by decide +kernel

private def box17503_3_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram116_run24.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a972969276))).map Grid.toRows)
private def box17503_3_gram116_run32 : Option (Grid 11) := box17503_3_gram116_run32Rows.map Grid.ofRows
private theorem box17503_3_gram116_run32_eq : (box17503_3_gram116_run24.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a972969276)) = box17503_3_gram116_run32 := by decide +kernel

private def box17503_3_gram116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram116_run32.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_3_gram116_run40 : Option (Grid 11) := box17503_3_gram116_run40Rows.map Grid.ofRows
private theorem box17503_3_gram116_run40_eq : (box17503_3_gram116_run32.bind (run row17503Orientation.signs 1 0xa852)) = box17503_3_gram116_run40 := by decide +kernel

private theorem box17503_3_gram116_run : box17503_3_gram115_left.bind (run row17503Orientation.signs 41 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031) = box17503_3_gram116_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031 box17503_3_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381 box17503_3_gram116_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a1 box17503_3_gram116_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a9 box17503_3_gram116_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a271823121802130321021a972969276 box17503_3_gram116_run32_eq (box17503_3_gram116_run40_eq)))))

def box17503_3_gram116 : Tree 11 := .close 41 0xa852a271823121802130321021a97296927682a592a172a1a271a9802130321021a97296927697a192a190a1a98072a190a121a0a98090a1a0414031a98090a14381a0419041403184a1a9814381a0818031
private theorem box17503_3_gram116_checked : box17503_3_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram116_run (by decide +kernel)

private def box17503_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram115_right.bind (run row17503Orientation.signs 8 0xa852823121a0a210321021a99276a984a08497a184a1a981a0818431))).map Grid.toRows)
private def box17503_3_gram117_run0 : Option (Grid 11) := box17503_3_gram117_run0Rows.map Grid.ofRows
private theorem box17503_3_gram117_run0_eq : (box17503_3_gram115_right.bind (run row17503Orientation.signs 8 0xa852823121a0a210321021a99276a984a08497a184a1a981a0818431)) = box17503_3_gram117_run0 := by decide +kernel

private def box17503_3_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram117_run0.bind (run row17503Orientation.signs 6 0xa852823121a0a210321021a9))).map Grid.toRows)
private def box17503_3_gram117_run8 : Option (Grid 11) := box17503_3_gram117_run8Rows.map Grid.ofRows
private theorem box17503_3_gram117_run8_eq : (box17503_3_gram117_run0.bind (run row17503Orientation.signs 6 0xa852823121a0a210321021a9)) = box17503_3_gram117_run8 := by decide +kernel

private theorem box17503_3_gram117_run : box17503_3_gram115_right.bind (run row17503Orientation.signs 14 0xa852823121a0a210321021a99276a984a08497a184a1a981a0818431) = box17503_3_gram117_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa852823121a0a210321021a99276a984a08497a184a1a981a0818431 box17503_3_gram117_run0_eq (box17503_3_gram117_run8_eq)

def box17503_3_gram117 : Tree 11 := .close 14 0xa852823121a0a210321021a99276a984a08497a184a1a981a0818431
private theorem box17503_3_gram117_checked : box17503_3_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram117_run (by decide +kernel)

def box17503_3_gram115 : Tree 11 := .split 4 0x4031438191a884a1 1 8 (171043600849265) box17503_3_gram116 box17503_3_gram117
private theorem box17503_3_gram115_checked : box17503_3_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram114_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram115_run box17503_3_gram115_left_eq box17503_3_gram115_right_eq box17503_3_gram116_checked box17503_3_gram117_checked

private def box17503_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram114_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_3_gram118_run0 : Option (Grid 11) := box17503_3_gram118_run0Rows.map Grid.ofRows
private theorem box17503_3_gram118_run0_eq : (box17503_3_gram114_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_3_gram118_run0 := by decide +kernel

private theorem box17503_3_gram118_run : box17503_3_gram114_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_3_gram118_run0 :=
  box17503_3_gram118_run0_eq

private def box17503_3_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram118_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram118_left : Option (Grid 11) := box17503_3_gram118_leftRows.map Grid.ofRows
private theorem box17503_3_gram118_left_eq : splitChild? row17503Orientation.signs box17503_3_gram118_run0 0 0 1 8 (171043600849265) false = box17503_3_gram118_left := by decide +kernel

private def box17503_3_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram118_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram118_right : Option (Grid 11) := box17503_3_gram118_rightRows.map Grid.ofRows
private theorem box17503_3_gram118_right_eq : splitChild? row17503Orientation.signs box17503_3_gram118_run0 0 0 1 8 (171043600849265) true = box17503_3_gram118_right := by decide +kernel

private def box17503_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram118_left.bind (run row17503Orientation.signs 3 0xa34143818031))).map Grid.toRows)
private def box17503_3_gram119_run0 : Option (Grid 11) := box17503_3_gram119_run0Rows.map Grid.ofRows
private theorem box17503_3_gram119_run0_eq : (box17503_3_gram118_left.bind (run row17503Orientation.signs 3 0xa34143818031)) = box17503_3_gram119_run0 := by decide +kernel

private theorem box17503_3_gram119_run : box17503_3_gram118_left.bind (run row17503Orientation.signs 3 0xa34143818031) = box17503_3_gram119_run0 :=
  box17503_3_gram119_run0_eq

private def box17503_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram119_run0 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram119_left : Option (Grid 11) := box17503_3_gram119_leftRows.map Grid.ofRows
private theorem box17503_3_gram119_left_eq : splitChild? row17503Orientation.signs box17503_3_gram119_run0 0 0 8 10 (-157345831954458) false = box17503_3_gram119_left := by decide +kernel

private def box17503_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram119_run0 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram119_right : Option (Grid 11) := box17503_3_gram119_rightRows.map Grid.ofRows
private theorem box17503_3_gram119_right_eq : splitChild? row17503Orientation.signs box17503_3_gram119_run0 0 0 8 10 (-157345831954458) true = box17503_3_gram119_right := by decide +kernel

private def box17503_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram119_left.bind (run row17503Orientation.signs 7 0x4031908393814381918484a1a081))).map Grid.toRows)
private def box17503_3_gram120_run0 : Option (Grid 11) := box17503_3_gram120_run0Rows.map Grid.ofRows
private theorem box17503_3_gram120_run0_eq : (box17503_3_gram119_left.bind (run row17503Orientation.signs 7 0x4031908393814381918484a1a081)) = box17503_3_gram120_run0 := by decide +kernel

private theorem box17503_3_gram120_run : box17503_3_gram119_left.bind (run row17503Orientation.signs 7 0x4031908393814381918484a1a081) = box17503_3_gram120_run0 :=
  box17503_3_gram120_run0_eq

private def box17503_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram120_run0 0 0 1 10 (54435532648122) false).map Grid.toRows)
private def box17503_3_gram120_left : Option (Grid 11) := box17503_3_gram120_leftRows.map Grid.ofRows
private theorem box17503_3_gram120_left_eq : splitChild? row17503Orientation.signs box17503_3_gram120_run0 0 0 1 10 (54435532648122) false = box17503_3_gram120_left := by decide +kernel

private def box17503_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram120_run0 0 0 1 10 (54435532648122) true).map Grid.toRows)
private def box17503_3_gram120_right : Option (Grid 11) := box17503_3_gram120_rightRows.map Grid.ofRows
private theorem box17503_3_gram120_right_eq : splitChild? row17503Orientation.signs box17503_3_gram120_run0 0 0 1 10 (54435532648122) true = box17503_3_gram120_right := by decide +kernel

private def box17503_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram120_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a890a19041512050a840a1a981a041))).map Grid.toRows)
private def box17503_3_gram121_run0 : Option (Grid 11) := box17503_3_gram121_run0Rows.map Grid.ofRows
private theorem box17503_3_gram121_run0_eq : (box17503_3_gram120_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a98051a890a19041512050a840a1a981a041)) = box17503_3_gram121_run0 := by decide +kernel

private def box17503_3_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram121_run0.bind (run row17503Orientation.signs 7 0x512021a9927697a172a1a251a980))).map Grid.toRows)
private def box17503_3_gram121_run8 : Option (Grid 11) := box17503_3_gram121_run8Rows.map Grid.ofRows
private theorem box17503_3_gram121_run8_eq : (box17503_3_gram121_run0.bind (run row17503Orientation.signs 7 0x512021a9927697a172a1a251a980)) = box17503_3_gram121_run8 := by decide +kernel

private theorem box17503_3_gram121_run : box17503_3_gram120_left.bind (run row17503Orientation.signs 15 0x512021a9927697a172a1a251a98051a890a19041512050a840a1a981a041) = box17503_3_gram121_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a9927697a172a1a251a98051a890a19041512050a840a1a981a041 box17503_3_gram121_run0_eq (box17503_3_gram121_run8_eq)

def box17503_3_gram121 : Tree 11 := .close 15 0x512021a9927697a172a1a251a98051a890a19041512050a840a1a981a041
private theorem box17503_3_gram121_checked : box17503_3_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram120_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram121_run (by decide +kernel)

private def box17503_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram120_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081))).map Grid.toRows)
private def box17503_3_gram122_run0 : Option (Grid 11) := box17503_3_gram122_run0Rows.map Grid.ofRows
private theorem box17503_3_gram122_run0_eq : (box17503_3_gram120_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081)) = box17503_3_gram122_run0 := by decide +kernel

private def box17503_3_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram122_run0.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341))).map Grid.toRows)
private def box17503_3_gram122_run8 : Option (Grid 11) := box17503_3_gram122_run8Rows.map Grid.ofRows
private theorem box17503_3_gram122_run8_eq : (box17503_3_gram122_run0.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341)) = box17503_3_gram122_run8 := by decide +kernel

private def box17503_3_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram122_run8.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98075a154a172a1))).map Grid.toRows)
private def box17503_3_gram122_run16 : Option (Grid 11) := box17503_3_gram122_run16Rows.map Grid.ofRows
private theorem box17503_3_gram122_run16_eq : (box17503_3_gram122_run8.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98075a154a172a1)) = box17503_3_gram122_run16 := by decide +kernel

private theorem box17503_3_gram122_run : box17503_3_gram120_right.bind (run row17503Orientation.signs 23 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081) = box17503_3_gram122_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081 box17503_3_gram122_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341 box17503_3_gram122_run8_eq (box17503_3_gram122_run16_eq))

private def box17503_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram122_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram122_left : Option (Grid 11) := box17503_3_gram122_leftRows.map Grid.ofRows
private theorem box17503_3_gram122_left_eq : splitChild? row17503Orientation.signs box17503_3_gram122_run16 0 0 1 8 (158596804176731) false = box17503_3_gram122_left := by decide +kernel

private def box17503_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram122_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram122_right : Option (Grid 11) := box17503_3_gram122_rightRows.map Grid.ofRows
private theorem box17503_3_gram122_right_eq : splitChild? row17503Orientation.signs box17503_3_gram122_run16 0 0 1 8 (158596804176731) true = box17503_3_gram122_right := by decide +kernel

private def box17503_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram122_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a184a192a190a140a14381a0818031a980))).map Grid.toRows)
private def box17503_3_gram123_run0 : Option (Grid 11) := box17503_3_gram123_run0Rows.map Grid.ofRows
private theorem box17503_3_gram123_run0_eq : (box17503_3_gram122_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a184a192a190a140a14381a0818031a980)) = box17503_3_gram123_run0 := by decide +kernel

private def box17503_3_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram123_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a1))).map Grid.toRows)
private def box17503_3_gram123_run8 : Option (Grid 11) := box17503_3_gram123_run8Rows.map Grid.ofRows
private theorem box17503_3_gram123_run8_eq : (box17503_3_gram123_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a1)) = box17503_3_gram123_run8 := by decide +kernel

private def box17503_3_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram123_run8.bind (run row17503Orientation.signs 7 0x976297a192a172a1a25121a0a980))).map Grid.toRows)
private def box17503_3_gram123_run16 : Option (Grid 11) := box17503_3_gram123_run16Rows.map Grid.ofRows
private theorem box17503_3_gram123_run16_eq : (box17503_3_gram123_run8.bind (run row17503Orientation.signs 7 0x976297a192a172a1a25121a0a980)) = box17503_3_gram123_run16 := by decide +kernel

private theorem box17503_3_gram123_run : box17503_3_gram122_left.bind (run row17503Orientation.signs 23 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a184a192a190a140a14381a0818031a980) = box17503_3_gram123_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a184a192a190a140a14381a0818031a980 box17503_3_gram123_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a1 box17503_3_gram123_run8_eq (box17503_3_gram123_run16_eq))

def box17503_3_gram123 : Tree 11 := .close 23 0x976297a192a172a1a25121a0a98051a87296927671a491849084745397a184a192a190a140a14381a0818031a980
private theorem box17503_3_gram123_checked : box17503_3_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram122_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram123_run (by decide +kernel)

private def box17503_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram122_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8a0818031))).map Grid.toRows)
private def box17503_3_gram124_run0 : Option (Grid 11) := box17503_3_gram124_run0Rows.map Grid.ofRows
private theorem box17503_3_gram124_run0_eq : (box17503_3_gram122_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512051a850a8a0818031)) = box17503_3_gram124_run0 := by decide +kernel

private def box17503_3_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram124_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_3_gram124_run8 : Option (Grid 11) := box17503_3_gram124_run8Rows.map Grid.ofRows
private theorem box17503_3_gram124_run8_eq : (box17503_3_gram124_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_3_gram124_run8 := by decide +kernel

private theorem box17503_3_gram124_run : box17503_3_gram122_right.bind (run row17503Orientation.signs 12 0x927697a192a172a1a25121a0a980512051a850a8a0818031) = box17503_3_gram124_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a25121a0a980512051a850a8a0818031 box17503_3_gram124_run0_eq (box17503_3_gram124_run8_eq)

def box17503_3_gram124 : Tree 11 := .close 12 0x927697a192a172a1a25121a0a980512051a850a8a0818031
private theorem box17503_3_gram124_checked : box17503_3_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram122_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram124_run (by decide +kernel)

def box17503_3_gram122 : Tree 11 := .split 23 0x90a1a98090a1a98075a154a172a190a121a0a980512053a850a890a1a341a04140314381a94151a8918484a1a081 1 8 (158596804176731) box17503_3_gram123 box17503_3_gram124
private theorem box17503_3_gram122_checked : box17503_3_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram120_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram122_run box17503_3_gram122_left_eq box17503_3_gram122_right_eq box17503_3_gram123_checked box17503_3_gram124_checked

def box17503_3_gram120 : Tree 11 := .split 7 0x4031908393814381918484a1a081 1 10 (54435532648122) box17503_3_gram121 box17503_3_gram122
private theorem box17503_3_gram120_checked : box17503_3_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram119_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram120_run box17503_3_gram120_left_eq box17503_3_gram120_right_eq box17503_3_gram121_checked box17503_3_gram122_checked

private def box17503_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram119_right.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_3_gram125_run0 : Option (Grid 11) := box17503_3_gram125_run0Rows.map Grid.ofRows
private theorem box17503_3_gram125_run0_eq : (box17503_3_gram119_right.bind (run row17503Orientation.signs 1 0x4031)) = box17503_3_gram125_run0 := by decide +kernel

private theorem box17503_3_gram125_run : box17503_3_gram119_right.bind (run row17503Orientation.signs 1 0x4031) = box17503_3_gram125_run0 :=
  box17503_3_gram125_run0_eq

private def box17503_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram125_run0 0 0 1 10 (54435532648122) false).map Grid.toRows)
private def box17503_3_gram125_left : Option (Grid 11) := box17503_3_gram125_leftRows.map Grid.ofRows
private theorem box17503_3_gram125_left_eq : splitChild? row17503Orientation.signs box17503_3_gram125_run0 0 0 1 10 (54435532648122) false = box17503_3_gram125_left := by decide +kernel

private def box17503_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram125_run0 0 0 1 10 (54435532648122) true).map Grid.toRows)
private def box17503_3_gram125_right : Option (Grid 11) := box17503_3_gram125_rightRows.map Grid.ofRows
private theorem box17503_3_gram125_right_eq : splitChild? row17503Orientation.signs box17503_3_gram125_run0 0 0 1 10 (54435532648122) true = box17503_3_gram125_right := by decide +kernel

private def box17503_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram125_left.bind (run row17503Orientation.signs 8 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a850a8a984918487a384a1a381a081a041))).map Grid.toRows)
private def box17503_3_gram126_run0 : Option (Grid 11) := box17503_3_gram126_run0Rows.map Grid.ofRows
private theorem box17503_3_gram126_run0_eq : (box17503_3_gram125_left.bind (run row17503Orientation.signs 8 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a850a8a984918487a384a1a381a081a041)) = box17503_3_gram126_run0 := by decide +kernel

private def box17503_3_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram126_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a8))).map Grid.toRows)
private def box17503_3_gram126_run8 : Option (Grid 11) := box17503_3_gram126_run8Rows.map Grid.ofRows
private theorem box17503_3_gram126_run8_eq : (box17503_3_gram126_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a8)) = box17503_3_gram126_run8 := by decide +kernel

private def box17503_3_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram126_run8.bind (run row17503Orientation.signs 8 0x512021a951879276a97497a175a174a172a19781))).map Grid.toRows)
private def box17503_3_gram126_run16 : Option (Grid 11) := box17503_3_gram126_run16Rows.map Grid.ofRows
private theorem box17503_3_gram126_run16_eq : (box17503_3_gram126_run8.bind (run row17503Orientation.signs 8 0x512021a951879276a97497a175a174a172a19781)) = box17503_3_gram126_run16 := by decide +kernel

private def box17503_3_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram126_run16.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_3_gram126_run24 : Option (Grid 11) := box17503_3_gram126_run24Rows.map Grid.ofRows
private theorem box17503_3_gram126_run24_eq : (box17503_3_gram126_run16.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_3_gram126_run24 := by decide +kernel

private theorem box17503_3_gram126_run : box17503_3_gram125_left.bind (run row17503Orientation.signs 26 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a850a8a984918487a384a1a381a081a041) = box17503_3_gram126_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a850a8a984918487a384a1a381a081a041 box17503_3_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a8 box17503_3_gram126_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a951879276a97497a175a174a172a19781 box17503_3_gram126_run16_eq (box17503_3_gram126_run24_eq)))

def box17503_3_gram126 : Tree 11 := .close 26 0x512021a951879276a97497a175a174a172a197817481a25151a8518787a175a1512051a850a8a984918487a384a1a381a081a041
private theorem box17503_3_gram126_checked : box17503_3_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram125_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram126_run (by decide +kernel)

private def box17503_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram125_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8a081a041403197a14381a941918484a1))).map Grid.toRows)
private def box17503_3_gram127_run0 : Option (Grid 11) := box17503_3_gram127_run0Rows.map Grid.ofRows
private theorem box17503_3_gram127_run0_eq : (box17503_3_gram125_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8a081a041403197a14381a941918484a1)) = box17503_3_gram127_run0 := by decide +kernel

private def box17503_3_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram127_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8))).map Grid.toRows)
private def box17503_3_gram127_run8 : Option (Grid 11) := box17503_3_gram127_run8Rows.map Grid.ofRows
private theorem box17503_3_gram127_run8_eq : (box17503_3_gram127_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8)) = box17503_3_gram127_run8 := by decide +kernel

private def box17503_3_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram127_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298))).map Grid.toRows)
private def box17503_3_gram127_run16 : Option (Grid 11) := box17503_3_gram127_run16Rows.map Grid.ofRows
private theorem box17503_3_gram127_run16_eq : (box17503_3_gram127_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298)) = box17503_3_gram127_run16 := by decide +kernel

private def box17503_3_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram127_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a1))).map Grid.toRows)
private def box17503_3_gram127_run24 : Option (Grid 11) := box17503_3_gram127_run24Rows.map Grid.ofRows
private theorem box17503_3_gram127_run24_eq : (box17503_3_gram127_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28571a4824392a1)) = box17503_3_gram127_run24 := by decide +kernel

private def box17503_3_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram127_run24.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_3_gram127_run32 : Option (Grid 11) := box17503_3_gram127_run32Rows.map Grid.ofRows
private theorem box17503_3_gram127_run32_eq : (box17503_3_gram127_run24.bind (run row17503Orientation.signs 1 0x2198)) = box17503_3_gram127_run32 := by decide +kernel

private theorem box17503_3_gram127_run : box17503_3_gram125_right.bind (run row17503Orientation.signs 33 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8a081a041403197a14381a941918484a1) = box17503_3_gram127_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8a081a041403197a14381a941918484a1 box17503_3_gram127_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8 box17503_3_gram127_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298 box17503_3_gram127_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a77296927682a5a28571a4824392a1 box17503_3_gram127_run24_eq (box17503_3_gram127_run32_eq))))

def box17503_3_gram127 : Tree 11 := .close 33 0x219821a77296927682a5a28571a4824392a17451a2517251425121a0321021a94298927675a154a172a1a25151a8512050a8a081a041403197a14381a941918484a1
private theorem box17503_3_gram127_checked : box17503_3_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram125_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram127_run (by decide +kernel)

def box17503_3_gram125 : Tree 11 := .split 1 0x4031 1 10 (54435532648122) box17503_3_gram126 box17503_3_gram127
private theorem box17503_3_gram125_checked : box17503_3_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram119_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram125_run box17503_3_gram125_left_eq box17503_3_gram125_right_eq box17503_3_gram126_checked box17503_3_gram127_checked

def box17503_3_gram119 : Tree 11 := .split 3 0xa34143818031 8 10 (-157345831954458) box17503_3_gram120 box17503_3_gram125
private theorem box17503_3_gram119_checked : box17503_3_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram118_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram119_run box17503_3_gram119_left_eq box17503_3_gram119_right_eq box17503_3_gram120_checked box17503_3_gram125_checked

private def box17503_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram118_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a08184318031))).map Grid.toRows)
private def box17503_3_gram128_run0 : Option (Grid 11) := box17503_3_gram128_run0Rows.map Grid.ofRows
private theorem box17503_3_gram128_run0_eq : (box17503_3_gram118_right.bind (run row17503Orientation.signs 8 0xa041403143819041918484a140a1a08184318031)) = box17503_3_gram128_run0 := by decide +kernel

private def box17503_3_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram128_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_3_gram128_run8 : Option (Grid 11) := box17503_3_gram128_run8Rows.map Grid.ofRows
private theorem box17503_3_gram128_run8_eq : (box17503_3_gram128_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_3_gram128_run8 := by decide +kernel

private theorem box17503_3_gram128_run : box17503_3_gram118_right.bind (run row17503Orientation.signs 10 0xa041403143819041918484a140a1a08184318031) = box17503_3_gram128_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403143819041918484a140a1a08184318031 box17503_3_gram128_run0_eq (box17503_3_gram128_run8_eq)

private def box17503_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram128_run8 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram128_left : Option (Grid 11) := box17503_3_gram128_leftRows.map Grid.ofRows
private theorem box17503_3_gram128_left_eq : splitChild? row17503Orientation.signs box17503_3_gram128_run8 0 0 8 10 (-157345831954458) false = box17503_3_gram128_left := by decide +kernel

private def box17503_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram128_run8 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram128_right : Option (Grid 11) := box17503_3_gram128_rightRows.map Grid.ofRows
private theorem box17503_3_gram128_right_eq : splitChild? row17503Orientation.signs box17503_3_gram128_run8 0 0 8 10 (-157345831954458) true = box17503_3_gram128_right := by decide +kernel

private def box17503_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram128_left.bind (run row17503Orientation.signs 8 0xa852a271a25182315120321021a97296927697a192a172a1a94121a091a851a850a8a081))).map Grid.toRows)
private def box17503_3_gram129_run0 : Option (Grid 11) := box17503_3_gram129_run0Rows.map Grid.ofRows
private theorem box17503_3_gram129_run0_eq : (box17503_3_gram128_left.bind (run row17503Orientation.signs 8 0xa852a271a25182315120321021a97296927697a192a172a1a94121a091a851a850a8a081)) = box17503_3_gram129_run0 := by decide +kernel

private def box17503_3_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram129_run0.bind (run row17503Orientation.signs 8 0xa852a271a25182315120321021a97296927697a1))).map Grid.toRows)
private def box17503_3_gram129_run8 : Option (Grid 11) := box17503_3_gram129_run8Rows.map Grid.ofRows
private theorem box17503_3_gram129_run8_eq : (box17503_3_gram129_run0.bind (run row17503Orientation.signs 8 0xa852a271a25182315120321021a97296927697a1)) = box17503_3_gram129_run8 := by decide +kernel

private def box17503_3_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram129_run8.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_3_gram129_run16 : Option (Grid 11) := box17503_3_gram129_run16Rows.map Grid.ofRows
private theorem box17503_3_gram129_run16_eq : (box17503_3_gram129_run8.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_3_gram129_run16 := by decide +kernel

private theorem box17503_3_gram129_run : box17503_3_gram128_left.bind (run row17503Orientation.signs 18 0xa852a271a25182315120321021a97296927697a192a172a1a94121a091a851a850a8a081) = box17503_3_gram129_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa852a271a25182315120321021a97296927697a192a172a1a94121a091a851a850a8a081 box17503_3_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a271a25182315120321021a97296927697a1 box17503_3_gram129_run8_eq (box17503_3_gram129_run16_eq))

def box17503_3_gram129 : Tree 11 := .close 18 0xa852a271a25182315120321021a97296927697a192a172a1a94121a091a851a850a8a081
private theorem box17503_3_gram129_checked : box17503_3_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram128_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram129_run (by decide +kernel)

private def box17503_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram128_right.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_3_gram130_run0 : Option (Grid 11) := box17503_3_gram130_run0Rows.map Grid.ofRows
private theorem box17503_3_gram130_run0_eq : (box17503_3_gram128_right.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_3_gram130_run0 := by decide +kernel

private theorem box17503_3_gram130_run : box17503_3_gram128_right.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_3_gram130_run0 :=
  box17503_3_gram130_run0_eq

private def box17503_3_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram130_run0 0 0 1 10 (54435532648122) false).map Grid.toRows)
private def box17503_3_gram130_left : Option (Grid 11) := box17503_3_gram130_leftRows.map Grid.ofRows
private theorem box17503_3_gram130_left_eq : splitChild? row17503Orientation.signs box17503_3_gram130_run0 0 0 1 10 (54435532648122) false = box17503_3_gram130_left := by decide +kernel

private def box17503_3_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram130_run0 0 0 1 10 (54435532648122) true).map Grid.toRows)
private def box17503_3_gram130_right : Option (Grid 11) := box17503_3_gram130_rightRows.map Grid.ofRows
private theorem box17503_3_gram130_right_eq : splitChild? row17503Orientation.signs box17503_3_gram130_run0 0 0 1 10 (54435532648122) true = box17503_3_gram130_right := by decide +kernel

private def box17503_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram130_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512021a951a850a89276908497a184a172a190a140a1a941a04121a0))).map Grid.toRows)
private def box17503_3_gram131_run0 : Option (Grid 11) := box17503_3_gram131_run0Rows.map Grid.ofRows
private theorem box17503_3_gram131_run0_eq : (box17503_3_gram130_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512021a951a850a89276908497a184a172a190a140a1a941a04121a0)) = box17503_3_gram131_run0 := by decide +kernel

private def box17503_3_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram131_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512021a951a850a892769084))).map Grid.toRows)
private def box17503_3_gram131_run8 : Option (Grid 11) := box17503_3_gram131_run8Rows.map Grid.ofRows
private theorem box17503_3_gram131_run8_eq : (box17503_3_gram131_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a25121a0a980512021a951a850a892769084)) = box17503_3_gram131_run8 := by decide +kernel

private def box17503_3_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram131_run8.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251))).map Grid.toRows)
private def box17503_3_gram131_run16 : Option (Grid 11) := box17503_3_gram131_run16Rows.map Grid.ofRows
private theorem box17503_3_gram131_run16_eq : (box17503_3_gram131_run8.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251)) = box17503_3_gram131_run16 := by decide +kernel

private theorem box17503_3_gram131_run : box17503_3_gram130_left.bind (run row17503Orientation.signs 22 0x512021a9927697a172a1a25121a0a980512021a951a850a89276908497a184a172a190a140a1a941a04121a0) = box17503_3_gram131_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a9927697a172a1a25121a0a980512021a951a850a89276908497a184a172a190a140a1a941a04121a0 box17503_3_gram131_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a172a1a25121a0a980512021a951a850a892769084 box17503_3_gram131_run8_eq (box17503_3_gram131_run16_eq))

def box17503_3_gram131 : Tree 11 := .close 22 0x512021a9927697a172a1a25121a0a980512021a951a850a89276908497a184a172a190a140a1a941a04121a0
private theorem box17503_3_gram131_checked : box17503_3_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram130_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram131_run (by decide +kernel)

private def box17503_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram130_right.bind (run row17503Orientation.signs 8 0x7521512021a97296927697a175a192a172a1a251a94121a0512091a851a850a8a081))).map Grid.toRows)
private def box17503_3_gram132_run0 : Option (Grid 11) := box17503_3_gram132_run0Rows.map Grid.ofRows
private theorem box17503_3_gram132_run0_eq : (box17503_3_gram130_right.bind (run row17503Orientation.signs 8 0x7521512021a97296927697a175a192a172a1a251a94121a0512091a851a850a8a081)) = box17503_3_gram132_run0 := by decide +kernel

private def box17503_3_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram132_run0.bind (run row17503Orientation.signs 8 0x7521512021a97296927697a175a192a172a1))).map Grid.toRows)
private def box17503_3_gram132_run8 : Option (Grid 11) := box17503_3_gram132_run8Rows.map Grid.ofRows
private theorem box17503_3_gram132_run8_eq : (box17503_3_gram132_run0.bind (run row17503Orientation.signs 8 0x7521512021a97296927697a175a192a172a1)) = box17503_3_gram132_run8 := by decide +kernel

private def box17503_3_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram132_run8.bind (run row17503Orientation.signs 1 0x7521))).map Grid.toRows)
private def box17503_3_gram132_run16 : Option (Grid 11) := box17503_3_gram132_run16Rows.map Grid.ofRows
private theorem box17503_3_gram132_run16_eq : (box17503_3_gram132_run8.bind (run row17503Orientation.signs 1 0x7521)) = box17503_3_gram132_run16 := by decide +kernel

private theorem box17503_3_gram132_run : box17503_3_gram130_right.bind (run row17503Orientation.signs 17 0x7521512021a97296927697a175a192a172a1a251a94121a0512091a851a850a8a081) = box17503_3_gram132_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x7521512021a97296927697a175a192a172a1a251a94121a0512091a851a850a8a081 box17503_3_gram132_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x7521512021a97296927697a175a192a172a1 box17503_3_gram132_run8_eq (box17503_3_gram132_run16_eq))

def box17503_3_gram132 : Tree 11 := .close 17 0x7521512021a97296927697a175a192a172a1a251a94121a0512091a851a850a8a081
private theorem box17503_3_gram132_checked : box17503_3_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram130_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram132_run (by decide +kernel)

def box17503_3_gram130 : Tree 11 := .split 2 0x91a8a285 1 10 (54435532648122) box17503_3_gram131 box17503_3_gram132
private theorem box17503_3_gram130_checked : box17503_3_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram128_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram130_run box17503_3_gram130_left_eq box17503_3_gram130_right_eq box17503_3_gram131_checked box17503_3_gram132_checked

def box17503_3_gram128 : Tree 11 := .split 10 0xa041403143819041918484a140a1a08184318031 8 10 (-157345831954458) box17503_3_gram129 box17503_3_gram130
private theorem box17503_3_gram128_checked : box17503_3_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram128_run box17503_3_gram128_left_eq box17503_3_gram128_right_eq box17503_3_gram129_checked box17503_3_gram130_checked

def box17503_3_gram118 : Tree 11 := .split 1 0xa285 1 8 (171043600849265) box17503_3_gram119 box17503_3_gram128
private theorem box17503_3_gram118_checked : box17503_3_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram118_run box17503_3_gram118_left_eq box17503_3_gram118_right_eq box17503_3_gram119_checked box17503_3_gram128_checked

def box17503_3_gram114 : Tree 11 := .split 1 0x72a1 8 10 (-170209619367750) box17503_3_gram115 box17503_3_gram118
private theorem box17503_3_gram114_checked : box17503_3_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram113_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram114_run box17503_3_gram114_left_eq box17503_3_gram114_right_eq box17503_3_gram115_checked box17503_3_gram118_checked

private theorem box17503_3_gram133_run : box17503_3_gram113_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram113_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram113_right

private def box17503_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram113_right 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram133_left : Option (Grid 11) := box17503_3_gram133_leftRows.map Grid.ofRows
private theorem box17503_3_gram133_left_eq : splitChild? row17503Orientation.signs box17503_3_gram113_right 0 0 8 10 (-170209619367750) false = box17503_3_gram133_left := by decide +kernel

private def box17503_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram113_right 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram133_right : Option (Grid 11) := box17503_3_gram133_rightRows.map Grid.ofRows
private theorem box17503_3_gram133_right_eq : splitChild? row17503Orientation.signs box17503_3_gram113_right 0 0 8 10 (-170209619367750) true = box17503_3_gram133_right := by decide +kernel

private def box17503_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram133_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_3_gram134_run0 : Option (Grid 11) := box17503_3_gram134_run0Rows.map Grid.ofRows
private theorem box17503_3_gram134_run0_eq : (box17503_3_gram133_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_3_gram134_run0 := by decide +kernel

private theorem box17503_3_gram134_run : box17503_3_gram133_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_3_gram134_run0 :=
  box17503_3_gram134_run0_eq

private def box17503_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram134_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram134_left : Option (Grid 11) := box17503_3_gram134_leftRows.map Grid.ofRows
private theorem box17503_3_gram134_left_eq : splitChild? row17503Orientation.signs box17503_3_gram134_run0 0 0 1 8 (171043600849265) false = box17503_3_gram134_left := by decide +kernel

private def box17503_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram134_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram134_right : Option (Grid 11) := box17503_3_gram134_rightRows.map Grid.ofRows
private theorem box17503_3_gram134_right_eq : splitChild? row17503Orientation.signs box17503_3_gram134_run0 0 0 1 8 (171043600849265) true = box17503_3_gram134_right := by decide +kernel

private def box17503_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram134_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a041403171a47483718387a184a14381a0818031))).map Grid.toRows)
private def box17503_3_gram135_run0 : Option (Grid 11) := box17503_3_gram135_run0Rows.map Grid.ofRows
private theorem box17503_3_gram135_run0_eq : (box17503_3_gram134_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a041403171a47483718387a184a14381a0818031)) = box17503_3_gram135_run0 := by decide +kernel

private def box17503_3_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram135_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a0414031))).map Grid.toRows)
private def box17503_3_gram135_run8 : Option (Grid 11) := box17503_3_gram135_run8Rows.map Grid.ofRows
private theorem box17503_3_gram135_run8_eq : (box17503_3_gram135_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a0414031)) = box17503_3_gram135_run8 := by decide +kernel

private def box17503_3_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram135_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271))).map Grid.toRows)
private def box17503_3_gram135_run16 : Option (Grid 11) := box17503_3_gram135_run16Rows.map Grid.ofRows
private theorem box17503_3_gram135_run16_eq : (box17503_3_gram135_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a271)) = box17503_3_gram135_run16 := by decide +kernel

private def box17503_3_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram135_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_3_gram135_run24 : Option (Grid 11) := box17503_3_gram135_run24Rows.map Grid.ofRows
private theorem box17503_3_gram135_run24_eq : (box17503_3_gram135_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_3_gram135_run24 := by decide +kernel

private theorem box17503_3_gram135_run : box17503_3_gram134_left.bind (run row17503Orientation.signs 25 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a041403171a47483718387a184a14381a0818031) = box17503_3_gram135_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a041403171a47483718387a184a14381a0818031 box17503_3_gram135_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a0414031 box17503_3_gram135_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182312180321082a5a271 box17503_3_gram135_run16_eq (box17503_3_gram135_run24_eq)))

def box17503_3_gram135 : Tree 11 := .close 25 0x21a77296a28592a182312180321082a5a2717296718397a187a192a121a0a041403171a47483718387a184a14381a0818031
private theorem box17503_3_gram135_checked : box17503_3_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram135_run (by decide +kernel)

private def box17503_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram134_right.bind (run row17503Orientation.signs 3 0xa18484a18431))).map Grid.toRows)
private def box17503_3_gram136_run0 : Option (Grid 11) := box17503_3_gram136_run0Rows.map Grid.ofRows
private theorem box17503_3_gram136_run0_eq : (box17503_3_gram134_right.bind (run row17503Orientation.signs 3 0xa18484a18431)) = box17503_3_gram136_run0 := by decide +kernel

private theorem box17503_3_gram136_run : box17503_3_gram134_right.bind (run row17503Orientation.signs 3 0xa18484a18431) = box17503_3_gram136_run0 :=
  box17503_3_gram136_run0_eq

def box17503_3_gram136 : Tree 11 := .close 3 0xa18484a18431
private theorem box17503_3_gram136_checked : box17503_3_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram134_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram136_run (by decide +kernel)

def box17503_3_gram134 : Tree 11 := .split 3 0xa94191a884a1 1 8 (171043600849265) box17503_3_gram135 box17503_3_gram136
private theorem box17503_3_gram134_checked : box17503_3_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram133_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram134_run box17503_3_gram134_left_eq box17503_3_gram134_right_eq box17503_3_gram135_checked box17503_3_gram136_checked

private theorem box17503_3_gram137_run : box17503_3_gram133_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram133_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram133_right

private def box17503_3_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram133_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram137_left : Option (Grid 11) := box17503_3_gram137_leftRows.map Grid.ofRows
private theorem box17503_3_gram137_left_eq : splitChild? row17503Orientation.signs box17503_3_gram133_right 0 0 1 8 (171043600849265) false = box17503_3_gram137_left := by decide +kernel

private def box17503_3_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram133_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram137_right : Option (Grid 11) := box17503_3_gram137_rightRows.map Grid.ofRows
private theorem box17503_3_gram137_right_eq : splitChild? row17503Orientation.signs box17503_3_gram133_right 0 0 1 8 (171043600849265) true = box17503_3_gram137_right := by decide +kernel

private def box17503_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram137_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram138_run0 : Option (Grid 11) := box17503_3_gram138_run0Rows.map Grid.ofRows
private theorem box17503_3_gram138_run0_eq : (box17503_3_gram137_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram138_run0 := by decide +kernel

private theorem box17503_3_gram138_run : box17503_3_gram137_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram138_run0 :=
  box17503_3_gram138_run0_eq

private def box17503_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram138_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram138_left : Option (Grid 11) := box17503_3_gram138_leftRows.map Grid.ofRows
private theorem box17503_3_gram138_left_eq : splitChild? row17503Orientation.signs box17503_3_gram138_run0 0 0 1 10 (80163107474706) false = box17503_3_gram138_left := by decide +kernel

private def box17503_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram138_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram138_right : Option (Grid 11) := box17503_3_gram138_rightRows.map Grid.ofRows
private theorem box17503_3_gram138_right_eq : splitChild? row17503Orientation.signs box17503_3_gram138_run0 0 0 1 10 (80163107474706) true = box17503_3_gram138_right := by decide +kernel

private def box17503_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram138_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_3_gram139_run0 : Option (Grid 11) := box17503_3_gram139_run0Rows.map Grid.ofRows
private theorem box17503_3_gram139_run0_eq : (box17503_3_gram138_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_3_gram139_run0 := by decide +kernel

private theorem box17503_3_gram139_run : box17503_3_gram138_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_3_gram139_run0 :=
  box17503_3_gram139_run0_eq

private def box17503_3_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram139_run0 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram139_left : Option (Grid 11) := box17503_3_gram139_leftRows.map Grid.ofRows
private theorem box17503_3_gram139_left_eq : splitChild? row17503Orientation.signs box17503_3_gram139_run0 0 0 8 10 (-157345831954458) false = box17503_3_gram139_left := by decide +kernel

private def box17503_3_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram139_run0 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram139_right : Option (Grid 11) := box17503_3_gram139_rightRows.map Grid.ofRows
private theorem box17503_3_gram139_right_eq : splitChild? row17503Orientation.signs box17503_3_gram139_run0 0 0 8 10 (-157345831954458) true = box17503_3_gram139_right := by decide +kernel

private def box17503_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram139_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081))).map Grid.toRows)
private def box17503_3_gram140_run0 : Option (Grid 11) := box17503_3_gram140_run0Rows.map Grid.ofRows
private theorem box17503_3_gram140_run0_eq : (box17503_3_gram139_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081)) = box17503_3_gram140_run0 := by decide +kernel

private def box17503_3_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram140_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271))).map Grid.toRows)
private def box17503_3_gram140_run8 : Option (Grid 11) := box17503_3_gram140_run8Rows.map Grid.ofRows
private theorem box17503_3_gram140_run8_eq : (box17503_3_gram140_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271)) = box17503_3_gram140_run8 := by decide +kernel

private theorem box17503_3_gram140_run : box17503_3_gram139_left.bind (run row17503Orientation.signs 16 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081) = box17503_3_gram140_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081 box17503_3_gram140_run0_eq (box17503_3_gram140_run8_eq)

def box17503_3_gram140 : Tree 11 := .close 16 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a8a081
private theorem box17503_3_gram140_checked : box17503_3_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram139_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram140_run (by decide +kernel)

private theorem box17503_3_gram141_run : box17503_3_gram139_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram139_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram139_right

private def box17503_3_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram139_right 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram141_left : Option (Grid 11) := box17503_3_gram141_leftRows.map Grid.ofRows
private theorem box17503_3_gram141_left_eq : splitChild? row17503Orientation.signs box17503_3_gram139_right 0 0 1 8 (158596804176731) false = box17503_3_gram141_left := by decide +kernel

private def box17503_3_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram139_right 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram141_right : Option (Grid 11) := box17503_3_gram141_rightRows.map Grid.ofRows
private theorem box17503_3_gram141_right_eq : splitChild? row17503Orientation.signs box17503_3_gram139_right 0 0 1 8 (158596804176731) true = box17503_3_gram141_right := by decide +kernel

private def box17503_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram141_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0512051a850a89184a981a0818031))).map Grid.toRows)
private def box17503_3_gram142_run0 : Option (Grid 11) := box17503_3_gram142_run0Rows.map Grid.ofRows
private theorem box17503_3_gram142_run0_eq : (box17503_3_gram141_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0512051a850a89184a981a0818031)) = box17503_3_gram142_run0 := by decide +kernel

private def box17503_3_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram142_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a25182a0))).map Grid.toRows)
private def box17503_3_gram142_run8 : Option (Grid 11) := box17503_3_gram142_run8Rows.map Grid.ofRows
private theorem box17503_3_gram142_run8_eq : (box17503_3_gram142_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a25182a0)) = box17503_3_gram142_run8 := by decide +kernel

private theorem box17503_3_gram142_run : box17503_3_gram141_left.bind (run row17503Orientation.signs 15 0x21a77296a28597a192a1a25182a021a0512051a850a89184a981a0818031) = box17503_3_gram142_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28597a192a1a25182a021a0512051a850a89184a981a0818031 box17503_3_gram142_run0_eq (box17503_3_gram142_run8_eq)

def box17503_3_gram142 : Tree 11 := .close 15 0x21a77296a28597a192a1a25182a021a0512051a850a89184a981a0818031
private theorem box17503_3_gram142_checked : box17503_3_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram141_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram142_run (by decide +kernel)

private def box17503_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram141_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251a941823121a0512091a851a850a8a0818031))).map Grid.toRows)
private def box17503_3_gram143_run0 : Option (Grid 11) := box17503_3_gram143_run0Rows.map Grid.ofRows
private theorem box17503_3_gram143_run0_eq : (box17503_3_gram141_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251a941823121a0512091a851a850a8a0818031)) = box17503_3_gram143_run0 := by decide +kernel

private def box17503_3_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram143_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251a941))).map Grid.toRows)
private def box17503_3_gram143_run8 : Option (Grid 11) := box17503_3_gram143_run8Rows.map Grid.ofRows
private theorem box17503_3_gram143_run8_eq : (box17503_3_gram143_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a251a941)) = box17503_3_gram143_run8 := by decide +kernel

private def box17503_3_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram143_run8.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_3_gram143_run16 : Option (Grid 11) := box17503_3_gram143_run16Rows.map Grid.ofRows
private theorem box17503_3_gram143_run16_eq : (box17503_3_gram143_run8.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_3_gram143_run16 := by decide +kernel

private theorem box17503_3_gram143_run : box17503_3_gram141_right.bind (run row17503Orientation.signs 18 0x21a921a772969276a28597a192a172a1a251a941823121a0512091a851a850a8a0818031) = box17503_3_gram143_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a921a772969276a28597a192a172a1a251a941823121a0512091a851a850a8a0818031 box17503_3_gram143_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a772969276a28597a192a172a1a251a941 box17503_3_gram143_run8_eq (box17503_3_gram143_run16_eq))

def box17503_3_gram143 : Tree 11 := .close 18 0x21a921a772969276a28597a192a172a1a251a941823121a0512091a851a850a8a0818031
private theorem box17503_3_gram143_checked : box17503_3_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram141_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram143_run (by decide +kernel)

def box17503_3_gram141 : Tree 11 := .split 0 0x0 1 8 (158596804176731) box17503_3_gram142 box17503_3_gram143
private theorem box17503_3_gram141_checked : box17503_3_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram139_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram141_run box17503_3_gram141_left_eq box17503_3_gram141_right_eq box17503_3_gram142_checked box17503_3_gram143_checked

def box17503_3_gram139 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-157345831954458) box17503_3_gram140 box17503_3_gram141
private theorem box17503_3_gram139_checked : box17503_3_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram138_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram139_run box17503_3_gram139_left_eq box17503_3_gram139_right_eq box17503_3_gram140_checked box17503_3_gram141_checked

private def box17503_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram138_right.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a891a451a484a1))).map Grid.toRows)
private def box17503_3_gram144_run0 : Option (Grid 11) := box17503_3_gram144_run0Rows.map Grid.ofRows
private theorem box17503_3_gram144_run0_eq : (box17503_3_gram138_right.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a891a451a484a1)) = box17503_3_gram144_run0 := by decide +kernel

private def box17503_3_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram144_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram144_run8 : Option (Grid 11) := box17503_3_gram144_run8Rows.map Grid.ofRows
private theorem box17503_3_gram144_run8_eq : (box17503_3_gram144_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram144_run8 := by decide +kernel

private theorem box17503_3_gram144_run : box17503_3_gram138_right.bind (run row17503Orientation.signs 9 0xa041403197a14381a94191a891a451a484a1) = box17503_3_gram144_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041403197a14381a94191a891a451a484a1 box17503_3_gram144_run0_eq (box17503_3_gram144_run8_eq)

private def box17503_3_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram144_run8 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram144_left : Option (Grid 11) := box17503_3_gram144_leftRows.map Grid.ofRows
private theorem box17503_3_gram144_left_eq : splitChild? row17503Orientation.signs box17503_3_gram144_run8 0 0 8 10 (-157345831954458) false = box17503_3_gram144_left := by decide +kernel

private def box17503_3_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram144_run8 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram144_right : Option (Grid 11) := box17503_3_gram144_rightRows.map Grid.ofRows
private theorem box17503_3_gram144_right_eq : splitChild? row17503Orientation.signs box17503_3_gram144_run8 0 0 8 10 (-157345831954458) true = box17503_3_gram144_right := by decide +kernel

private def box17503_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram144_left.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a053a891a871a47483718387a184a1a081))).map Grid.toRows)
private def box17503_3_gram145_run0 : Option (Grid 11) := box17503_3_gram145_run0Rows.map Grid.ofRows
private theorem box17503_3_gram145_run0_eq : (box17503_3_gram144_left.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a053a891a871a47483718387a184a1a081)) = box17503_3_gram145_run0 := by decide +kernel

private def box17503_3_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram145_run0.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a0))).map Grid.toRows)
private def box17503_3_gram145_run8 : Option (Grid 11) := box17503_3_gram145_run8Rows.map Grid.ofRows
private theorem box17503_3_gram145_run8_eq : (box17503_3_gram145_run0.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a0)) = box17503_3_gram145_run8 := by decide +kernel

private def box17503_3_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram145_run8.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a27132107296))).map Grid.toRows)
private def box17503_3_gram145_run16 : Option (Grid 11) := box17503_3_gram145_run16Rows.map Grid.ofRows
private theorem box17503_3_gram145_run16_eq : (box17503_3_gram145_run8.bind (run row17503Orientation.signs 8 0x81323281213032a882a5a27132107296)) = box17503_3_gram145_run16 := by decide +kernel

private theorem box17503_3_gram145_run : box17503_3_gram144_left.bind (run row17503Orientation.signs 24 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a053a891a871a47483718387a184a1a081) = box17503_3_gram145_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a053a891a871a47483718387a184a1a081 box17503_3_gram145_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a0 box17503_3_gram145_run8_eq (box17503_3_gram145_run16_eq))

def box17503_3_gram145 : Tree 11 := .close 24 0x81323281213032a882a5a27132107296a385718397a187a192a1a371a94121a053a891a871a47483718387a184a1a081
private theorem box17503_3_gram145_checked : box17503_3_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram144_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram145_run (by decide +kernel)

private def box17503_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram144_right.bind (run row17503Orientation.signs 5 0x53a8a38554a153a851a8))).map Grid.toRows)
private def box17503_3_gram146_run0 : Option (Grid 11) := box17503_3_gram146_run0Rows.map Grid.ofRows
private theorem box17503_3_gram146_run0_eq : (box17503_3_gram144_right.bind (run row17503Orientation.signs 5 0x53a8a38554a153a851a8)) = box17503_3_gram146_run0 := by decide +kernel

private theorem box17503_3_gram146_run : box17503_3_gram144_right.bind (run row17503Orientation.signs 5 0x53a8a38554a153a851a8) = box17503_3_gram146_run0 :=
  box17503_3_gram146_run0_eq

private def box17503_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram146_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram146_left : Option (Grid 11) := box17503_3_gram146_leftRows.map Grid.ofRows
private theorem box17503_3_gram146_left_eq : splitChild? row17503Orientation.signs box17503_3_gram146_run0 0 0 1 8 (158596804176731) false = box17503_3_gram146_left := by decide +kernel

private def box17503_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram146_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram146_right : Option (Grid 11) := box17503_3_gram146_rightRows.map Grid.ofRows
private theorem box17503_3_gram146_right_eq : splitChild? row17503Orientation.signs box17503_3_gram146_run0 0 0 1 8 (158596804176731) true = box17503_3_gram146_right := by decide +kernel

private def box17503_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram146_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a851987483954387a184a1a381938143818031))).map Grid.toRows)
private def box17503_3_gram147_run0 : Option (Grid 11) := box17503_3_gram147_run0Rows.map Grid.ofRows
private theorem box17503_3_gram147_run0_eq : (box17503_3_gram146_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a851987483954387a184a1a381938143818031)) = box17503_3_gram147_run0 := by decide +kernel

private def box17503_3_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram147_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a85198))).map Grid.toRows)
private def box17503_3_gram147_run8 : Option (Grid 11) := box17503_3_gram147_run8Rows.map Grid.ofRows
private theorem box17503_3_gram147_run8_eq : (box17503_3_gram147_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a85198)) = box17503_3_gram147_run8 := by decide +kernel

private def box17503_3_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram147_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a1))).map Grid.toRows)
private def box17503_3_gram147_run16 : Option (Grid 11) := box17503_3_gram147_run16Rows.map Grid.ofRows
private theorem box17503_3_gram147_run16_eq : (box17503_3_gram147_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a1)) = box17503_3_gram147_run16 := by decide +kernel

private def box17503_3_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram147_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1))).map Grid.toRows)
private def box17503_3_gram147_run24 : Option (Grid 11) := box17503_3_gram147_run24Rows.map Grid.ofRows
private theorem box17503_3_gram147_run24_eq : (box17503_3_gram147_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28571838753976287a175a192a172a1)) = box17503_3_gram147_run24 := by decide +kernel

private def box17503_3_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram147_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_3_gram147_run32 : Option (Grid 11) := box17503_3_gram147_run32Rows.map Grid.ofRows
private theorem box17503_3_gram147_run32_eq : (box17503_3_gram147_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_3_gram147_run32 := by decide +kernel

private theorem box17503_3_gram147_run : box17503_3_gram146_left.bind (run row17503Orientation.signs 36 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a851987483954387a184a1a381938143818031) = box17503_3_gram147_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a851987483954387a184a1a381938143818031 box17503_3_gram147_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a85198 box17503_3_gram147_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a1 box17503_3_gram147_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a28571838753976287a175a192a172a1 box17503_3_gram147_run24_eq (box17503_3_gram147_run32_eq))))

def box17503_3_gram147 : Tree 11 := .close 36 0x21a7219772969276a28571838753976287a175a192a172a1a25182a021a051a8519871a4954374a154a14381a081a041403153a851a851987483954387a184a1a381938143818031
private theorem box17503_3_gram147_checked : box17503_3_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram146_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram147_run (by decide +kernel)

private def box17503_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram146_right.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a4918474837183954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_3_gram148_run0 : Option (Grid 11) := box17503_3_gram148_run0Rows.map Grid.ofRows
private theorem box17503_3_gram148_run0_eq : (box17503_3_gram146_right.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a4918474837183954387a184a1a38193814381a08184318031)) = box17503_3_gram148_run0 := by decide +kernel

private def box17503_3_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram148_run0.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a49184748371839543))).map Grid.toRows)
private def box17503_3_gram148_run8 : Option (Grid 11) := box17503_3_gram148_run8Rows.map Grid.ofRows
private theorem box17503_3_gram148_run8_eq : (box17503_3_gram148_run0.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a49184748371839543)) = box17503_3_gram148_run8 := by decide +kernel

private def box17503_3_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram148_run8.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a8))).map Grid.toRows)
private def box17503_3_gram148_run16 : Option (Grid 11) := box17503_3_gram148_run16Rows.map Grid.ofRows
private theorem box17503_3_gram148_run16_eq : (box17503_3_gram148_run8.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a8)) = box17503_3_gram148_run16 := by decide +kernel

private def box17503_3_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram148_run16.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a1))).map Grid.toRows)
private def box17503_3_gram148_run24 : Option (Grid 11) := box17503_3_gram148_run24Rows.map Grid.ofRows
private theorem box17503_3_gram148_run24_eq : (box17503_3_gram148_run16.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a1)) = box17503_3_gram148_run24 := by decide +kernel

private def box17503_3_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram148_run24.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a85198))).map Grid.toRows)
private def box17503_3_gram148_run32 : Option (Grid 11) := box17503_3_gram148_run32Rows.map Grid.ofRows
private theorem box17503_3_gram148_run32_eq : (box17503_3_gram148_run24.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a85198)) = box17503_3_gram148_run32 := by decide +kernel

private def box17503_3_gram148_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram148_run32.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1))).map Grid.toRows)
private def box17503_3_gram148_run40 : Option (Grid 11) := box17503_3_gram148_run40Rows.map Grid.ofRows
private theorem box17503_3_gram148_run40_eq : (box17503_3_gram148_run32.bind (run row17503Orientation.signs 8 0x21a77296a28571838753824375a192a142a1)) = box17503_3_gram148_run40 := by decide +kernel

private def box17503_3_gram148_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram148_run40.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_3_gram148_run48 : Option (Grid 11) := box17503_3_gram148_run48Rows.map Grid.ofRows
private theorem box17503_3_gram148_run48_eq : (box17503_3_gram148_run40.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_3_gram148_run48 := by decide +kernel

private theorem box17503_3_gram148_run : box17503_3_gram146_right.bind (run row17503Orientation.signs 49 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a4918474837183954387a184a1a38193814381a08184318031) = box17503_3_gram148_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a4918474837183954387a184a1a38193814381a08184318031 box17503_3_gram148_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a49184748371839543 box17503_3_gram148_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a8 box17503_3_gram148_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a1 box17503_3_gram148_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a85198 box17503_3_gram148_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28571838753824375a192a142a1 box17503_3_gram148_run40_eq (box17503_3_gram148_run48_eq))))))

def box17503_3_gram148 : Tree 11 := .close 49 0x21a77296a28571838753824375a192a142a1a271a2517251425121a0321053a8519872967183954397a187a175a154a192a193814381a941a341a041403121a053a891a851a8519871a4918474837183954387a184a1a38193814381a08184318031
private theorem box17503_3_gram148_checked : box17503_3_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram146_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram148_run (by decide +kernel)

def box17503_3_gram146 : Tree 11 := .split 5 0x53a8a38554a153a851a8 1 8 (158596804176731) box17503_3_gram147 box17503_3_gram148
private theorem box17503_3_gram146_checked : box17503_3_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram144_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram146_run box17503_3_gram146_left_eq box17503_3_gram146_right_eq box17503_3_gram147_checked box17503_3_gram148_checked

def box17503_3_gram144 : Tree 11 := .split 9 0xa041403197a14381a94191a891a451a484a1 8 10 (-157345831954458) box17503_3_gram145 box17503_3_gram146
private theorem box17503_3_gram144_checked : box17503_3_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram138_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram144_run box17503_3_gram144_left_eq box17503_3_gram144_right_eq box17503_3_gram145_checked box17503_3_gram146_checked

def box17503_3_gram138 : Tree 11 := .split 1 0x8031 1 10 (80163107474706) box17503_3_gram139 box17503_3_gram144
private theorem box17503_3_gram138_checked : box17503_3_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram137_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram138_run box17503_3_gram138_left_eq box17503_3_gram138_right_eq box17503_3_gram139_checked box17503_3_gram144_checked

private def box17503_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram137_right.bind (run row17503Orientation.signs 8 0x321021a0a04140317483438191a887a184a1a08184318031))).map Grid.toRows)
private def box17503_3_gram149_run0 : Option (Grid 11) := box17503_3_gram149_run0Rows.map Grid.ofRows
private theorem box17503_3_gram149_run0_eq : (box17503_3_gram137_right.bind (run row17503Orientation.signs 8 0x321021a0a04140317483438191a887a184a1a08184318031)) = box17503_3_gram149_run0 := by decide +kernel

private def box17503_3_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram149_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031))).map Grid.toRows)
private def box17503_3_gram149_run8 : Option (Grid 11) := box17503_3_gram149_run8Rows.map Grid.ofRows
private theorem box17503_3_gram149_run8_eq : (box17503_3_gram149_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031)) = box17503_3_gram149_run8 := by decide +kernel

private theorem box17503_3_gram149_run : box17503_3_gram137_right.bind (run row17503Orientation.signs 12 0x321021a0a04140317483438191a887a184a1a08184318031) = box17503_3_gram149_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321021a0a04140317483438191a887a184a1a08184318031 box17503_3_gram149_run0_eq (box17503_3_gram149_run8_eq)

private def box17503_3_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram149_run8 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram149_left : Option (Grid 11) := box17503_3_gram149_leftRows.map Grid.ofRows
private theorem box17503_3_gram149_left_eq : splitChild? row17503Orientation.signs box17503_3_gram149_run8 0 0 1 10 (80163107474706) false = box17503_3_gram149_left := by decide +kernel

private def box17503_3_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram149_run8 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram149_right : Option (Grid 11) := box17503_3_gram149_rightRows.map Grid.ofRows
private theorem box17503_3_gram149_right_eq : splitChild? row17503Orientation.signs box17503_3_gram149_run8 0 0 1 10 (80163107474706) true = box17503_3_gram149_right := by decide +kernel

private def box17503_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram149_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a0321097a1a941a04121a0))).map Grid.toRows)
private def box17503_3_gram150_run0 : Option (Grid 11) := box17503_3_gram150_run0Rows.map Grid.ofRows
private theorem box17503_3_gram150_run0_eq : (box17503_3_gram149_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a0321097a1a941a04121a0)) = box17503_3_gram150_run0 := by decide +kernel

private def box17503_3_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram150_run0.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_3_gram150_run8 : Option (Grid 11) := box17503_3_gram150_run8Rows.map Grid.ofRows
private theorem box17503_3_gram150_run8_eq : (box17503_3_gram150_run0.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_3_gram150_run8 := by decide +kernel

private theorem box17503_3_gram150_run : box17503_3_gram149_left.bind (run row17503Orientation.signs 11 0x21a77296a28592a1823121a0321097a1a941a04121a0) = box17503_3_gram150_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a1823121a0321097a1a941a04121a0 box17503_3_gram150_run0_eq (box17503_3_gram150_run8_eq)

def box17503_3_gram150 : Tree 11 := .close 11 0x21a77296a28592a1823121a0321097a1a941a04121a0
private theorem box17503_3_gram150_checked : box17503_3_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram149_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram150_run (by decide +kernel)

private def box17503_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram149_right.bind (run row17503Orientation.signs 8 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8729691a471a497a174a192a1a081a941))).map Grid.toRows)
private def box17503_3_gram151_run0 : Option (Grid 11) := box17503_3_gram151_run0Rows.map Grid.ofRows
private theorem box17503_3_gram151_run0_eq : (box17503_3_gram149_right.bind (run row17503Orientation.signs 8 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8729691a471a497a174a192a1a081a941)) = box17503_3_gram151_run0 := by decide +kernel

private def box17503_3_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram151_run0.bind (run row17503Orientation.signs 8 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8))).map Grid.toRows)
private def box17503_3_gram151_run8 : Option (Grid 11) := box17503_3_gram151_run8Rows.map Grid.ofRows
private theorem box17503_3_gram151_run8_eq : (box17503_3_gram151_run0.bind (run row17503Orientation.signs 8 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8)) = box17503_3_gram151_run8 := by decide +kernel

private def box17503_3_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram151_run8.bind (run row17503Orientation.signs 8 0x823132802130321032a821a7729682a5a28597a1))).map Grid.toRows)
private def box17503_3_gram151_run16 : Option (Grid 11) := box17503_3_gram151_run16Rows.map Grid.ofRows
private theorem box17503_3_gram151_run16_eq : (box17503_3_gram151_run8.bind (run row17503Orientation.signs 8 0x823132802130321032a821a7729682a5a28597a1)) = box17503_3_gram151_run16 := by decide +kernel

private def box17503_3_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram151_run16.bind (run row17503Orientation.signs 2 0x82313280))).map Grid.toRows)
private def box17503_3_gram151_run24 : Option (Grid 11) := box17503_3_gram151_run24Rows.map Grid.ofRows
private theorem box17503_3_gram151_run24_eq : (box17503_3_gram151_run16.bind (run row17503Orientation.signs 2 0x82313280)) = box17503_3_gram151_run24 := by decide +kernel

private theorem box17503_3_gram151_run : box17503_3_gram149_right.bind (run row17503Orientation.signs 26 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8729691a471a497a174a192a1a081a941) = box17503_3_gram151_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8729691a471a497a174a192a1a081a941 box17503_3_gram151_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8 box17503_3_gram151_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x823132802130321032a821a7729682a5a28597a1 box17503_3_gram151_run16_eq (box17503_3_gram151_run24_eq)))

def box17503_3_gram151 : Tree 11 := .close 26 0x823132802130321032a821a7729682a5a28597a192a1a271a941823121a0a310a21091a8729691a471a497a174a192a1a081a941
private theorem box17503_3_gram151_checked : box17503_3_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram149_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram151_run (by decide +kernel)

def box17503_3_gram149 : Tree 11 := .split 12 0x321021a0a04140317483438191a887a184a1a08184318031 1 10 (80163107474706) box17503_3_gram150 box17503_3_gram151
private theorem box17503_3_gram149_checked : box17503_3_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram137_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram149_run box17503_3_gram149_left_eq box17503_3_gram149_right_eq box17503_3_gram150_checked box17503_3_gram151_checked

def box17503_3_gram137 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram138 box17503_3_gram149
private theorem box17503_3_gram137_checked : box17503_3_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram137_run box17503_3_gram137_left_eq box17503_3_gram137_right_eq box17503_3_gram138_checked box17503_3_gram149_checked

def box17503_3_gram133 : Tree 11 := .split 0 0x0 8 10 (-170209619367750) box17503_3_gram134 box17503_3_gram137
private theorem box17503_3_gram133_checked : box17503_3_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram113_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram133_run box17503_3_gram133_left_eq box17503_3_gram133_right_eq box17503_3_gram134_checked box17503_3_gram137_checked

def box17503_3_gram113 : Tree 11 := .split 1 0x8431 1 10 (67299320061414) box17503_3_gram114 box17503_3_gram133
theorem box17503_3_gram113_checked : box17503_3_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram79_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram113_run box17503_3_gram113_left_eq box17503_3_gram113_right_eq box17503_3_gram114_checked box17503_3_gram133_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
