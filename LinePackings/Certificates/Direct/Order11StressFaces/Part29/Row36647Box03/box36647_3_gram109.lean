module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_3_gram109_run : box36647_3_gram108_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram108_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram108_left

private def box36647_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram108_left 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram109_left : Option (Grid 11) := box36647_3_gram109_leftRows.map Grid.ofRows
private theorem box36647_3_gram109_left_eq : splitChild? row36647Orientation.signs box36647_3_gram108_left 0 0 4 6 (-170209619367750) false = box36647_3_gram109_left := by decide +kernel

private def box36647_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram108_left 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram109_right : Option (Grid 11) := box36647_3_gram109_rightRows.map Grid.ofRows
private theorem box36647_3_gram109_right_eq : splitChild? row36647Orientation.signs box36647_3_gram108_left 0 0 4 6 (-170209619367750) true = box36647_3_gram109_right := by decide +kernel

private def box36647_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram109_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_3_gram110_run0 : Option (Grid 11) := box36647_3_gram110_run0Rows.map Grid.ofRows
private theorem box36647_3_gram110_run0_eq : (box36647_3_gram109_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_3_gram110_run0 := by decide +kernel

private theorem box36647_3_gram110_run : box36647_3_gram109_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_3_gram110_run0 :=
  box36647_3_gram110_run0_eq

private def box36647_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram110_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram110_left : Option (Grid 11) := box36647_3_gram110_leftRows.map Grid.ofRows
private theorem box36647_3_gram110_left_eq : splitChild? row36647Orientation.signs box36647_3_gram110_run0 0 0 5 6 (118754469714581) false = box36647_3_gram110_left := by decide +kernel

private def box36647_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram110_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram110_right : Option (Grid 11) := box36647_3_gram110_rightRows.map Grid.ofRows
private theorem box36647_3_gram110_right_eq : splitChild? row36647Orientation.signs box36647_3_gram110_run0 0 0 5 6 (118754469714581) true = box36647_3_gram110_right := by decide +kernel

private def box36647_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram110_left.bind (run row36647Orientation.signs 7 0x21a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_3_gram111_run0 : Option (Grid 11) := box36647_3_gram111_run0Rows.map Grid.ofRows
private theorem box36647_3_gram111_run0_eq : (box36647_3_gram110_left.bind (run row36647Orientation.signs 7 0x21a642656194915442a6a2659564)) = box36647_3_gram111_run0 := by decide +kernel

private theorem box36647_3_gram111_run : box36647_3_gram110_left.bind (run row36647Orientation.signs 7 0x21a642656194915442a6a2659564) = box36647_3_gram111_run0 :=
  box36647_3_gram111_run0_eq

private def box36647_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram111_run0 0 0 4 5 (54435532648122) false).map Grid.toRows)
private def box36647_3_gram111_left : Option (Grid 11) := box36647_3_gram111_leftRows.map Grid.ofRows
private theorem box36647_3_gram111_left_eq : splitChild? row36647Orientation.signs box36647_3_gram111_run0 0 0 4 5 (54435532648122) false = box36647_3_gram111_left := by decide +kernel

private def box36647_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram111_run0 0 0 4 5 (54435532648122) true).map Grid.toRows)
private def box36647_3_gram111_right : Option (Grid 11) := box36647_3_gram111_rightRows.map Grid.ofRows
private theorem box36647_3_gram111_right_eq : splitChild? row36647Orientation.signs box36647_3_gram111_run0 0 0 4 5 (54435532648122) true = box36647_3_gram111_right := by decide +kernel

private def box36647_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram111_left.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819491649154615464526152654242a6a4659564a45264524251426521544251))).map Grid.toRows)
private def box36647_3_gram112_run0 : Option (Grid 11) := box36647_3_gram112_run0Rows.map Grid.ofRows
private theorem box36647_3_gram112_run0_eq : (box36647_3_gram111_left.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819491649154615464526152654242a6a4659564a45264524251426521544251)) = box36647_3_gram112_run0 := by decide +kernel

private def box36647_3_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram112_run0.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819491649154615464526152654242a6))).map Grid.toRows)
private def box36647_3_gram112_run8 : Option (Grid 11) := box36647_3_gram112_run8Rows.map Grid.ofRows
private theorem box36647_3_gram112_run8_eq : (box36647_3_gram112_run0.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819491649154615464526152654242a6)) = box36647_3_gram112_run8 := by decide +kernel

private def box36647_3_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram112_run8.bind (run row36647Orientation.signs 4 0x61a881a6a1658694))).map Grid.toRows)
private def box36647_3_gram112_run16 : Option (Grid 11) := box36647_3_gram112_run16Rows.map Grid.ofRows
private theorem box36647_3_gram112_run16_eq : (box36647_3_gram112_run8.bind (run row36647Orientation.signs 4 0x61a881a6a1658694)) = box36647_3_gram112_run16 := by decide +kernel

private theorem box36647_3_gram112_run : box36647_3_gram111_left.bind (run row36647Orientation.signs 20 0x61a881a6a1658694819491649154615464526152654242a6a4659564a45264524251426521544251) = box36647_3_gram112_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x61a881a6a1658694819491649154615464526152654242a6a4659564a45264524251426521544251 box36647_3_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x61a881a6a1658694819491649154615464526152654242a6 box36647_3_gram112_run8_eq (box36647_3_gram112_run16_eq))

def box36647_3_gram112 : Tree 11 := .close 20 0x61a881a6a1658694819491649154615464526152654242a6a4659564a45264524251426521544251
private theorem box36647_3_gram112_checked : box36647_3_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram111_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram112_run (by decide +kernel)

private def box36647_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram111_right.bind (run row36647Orientation.signs 8 0x54616154645261526542425142a6a4652154a4524251))).map Grid.toRows)
private def box36647_3_gram113_run0 : Option (Grid 11) := box36647_3_gram113_run0Rows.map Grid.ofRows
private theorem box36647_3_gram113_run0_eq : (box36647_3_gram111_right.bind (run row36647Orientation.signs 8 0x54616154645261526542425142a6a4652154a4524251)) = box36647_3_gram113_run0 := by decide +kernel

private def box36647_3_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram113_run0.bind (run row36647Orientation.signs 3 0x546161546452))).map Grid.toRows)
private def box36647_3_gram113_run8 : Option (Grid 11) := box36647_3_gram113_run8Rows.map Grid.ofRows
private theorem box36647_3_gram113_run8_eq : (box36647_3_gram113_run0.bind (run row36647Orientation.signs 3 0x546161546452)) = box36647_3_gram113_run8 := by decide +kernel

private theorem box36647_3_gram113_run : box36647_3_gram111_right.bind (run row36647Orientation.signs 11 0x54616154645261526542425142a6a4652154a4524251) = box36647_3_gram113_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x54616154645261526542425142a6a4652154a4524251 box36647_3_gram113_run0_eq (box36647_3_gram113_run8_eq)

def box36647_3_gram113 : Tree 11 := .close 11 0x54616154645261526542425142a6a4652154a4524251
private theorem box36647_3_gram113_checked : box36647_3_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram111_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram113_run (by decide +kernel)

def box36647_3_gram111 : Tree 11 := .split 7 0x21a642656194915442a6a2659564 4 5 (54435532648122) box36647_3_gram112 box36647_3_gram113
private theorem box36647_3_gram111_checked : box36647_3_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram111_run box36647_3_gram111_left_eq box36647_3_gram111_right_eq box36647_3_gram112_checked box36647_3_gram113_checked

private theorem box36647_3_gram114_run : box36647_3_gram110_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram110_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram110_right

private def box36647_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram110_right 0 0 5 6 (131618257127873) false).map Grid.toRows)
private def box36647_3_gram114_left : Option (Grid 11) := box36647_3_gram114_leftRows.map Grid.ofRows
private theorem box36647_3_gram114_left_eq : splitChild? row36647Orientation.signs box36647_3_gram110_right 0 0 5 6 (131618257127873) false = box36647_3_gram114_left := by decide +kernel

private def box36647_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram110_right 0 0 5 6 (131618257127873) true).map Grid.toRows)
private def box36647_3_gram114_right : Option (Grid 11) := box36647_3_gram114_rightRows.map Grid.ofRows
private theorem box36647_3_gram114_right_eq : splitChild? row36647Orientation.signs box36647_3_gram110_right 0 0 5 6 (131618257127873) true = box36647_3_gram114_right := by decide +kernel

private def box36647_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram114_left.bind (run row36647Orientation.signs 5 0x42a69276a26595647652))).map Grid.toRows)
private def box36647_3_gram115_run0 : Option (Grid 11) := box36647_3_gram115_run0Rows.map Grid.ofRows
private theorem box36647_3_gram115_run0_eq : (box36647_3_gram114_left.bind (run row36647Orientation.signs 5 0x42a69276a26595647652)) = box36647_3_gram115_run0 := by decide +kernel

private theorem box36647_3_gram115_run : box36647_3_gram114_left.bind (run row36647Orientation.signs 5 0x42a69276a26595647652) = box36647_3_gram115_run0 :=
  box36647_3_gram115_run0_eq

private def box36647_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram115_run0 0 0 4 5 (54435532648122) false).map Grid.toRows)
private def box36647_3_gram115_left : Option (Grid 11) := box36647_3_gram115_leftRows.map Grid.ofRows
private theorem box36647_3_gram115_left_eq : splitChild? row36647Orientation.signs box36647_3_gram115_run0 0 0 4 5 (54435532648122) false = box36647_3_gram115_left := by decide +kernel

private def box36647_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram115_run0 0 0 4 5 (54435532648122) true).map Grid.toRows)
private def box36647_3_gram115_right : Option (Grid 11) := box36647_3_gram115_rightRows.map Grid.ofRows
private theorem box36647_3_gram115_right_eq : splitChild? row36647Orientation.signs box36647_3_gram115_run0 0 0 4 5 (54435532648122) true = box36647_3_gram115_right := by decide +kernel

private def box36647_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram115_left.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a452645261526052425121a6a4654265619495649154))).map Grid.toRows)
private def box36647_3_gram116_run0 : Option (Grid 11) := box36647_3_gram116_run0Rows.map Grid.ofRows
private theorem box36647_3_gram116_run0_eq : (box36647_3_gram115_left.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a452645261526052425121a6a4654265619495649154)) = box36647_3_gram116_run0 := by decide +kernel

private def box36647_3_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram116_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a45264526152))).map Grid.toRows)
private def box36647_3_gram116_run8 : Option (Grid 11) := box36647_3_gram116_run8Rows.map Grid.ofRows
private theorem box36647_3_gram116_run8_eq : (box36647_3_gram116_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a45264526152)) = box36647_3_gram116_run8 := by decide +kernel

private def box36647_3_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram116_run8.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964))).map Grid.toRows)
private def box36647_3_gram116_run16 : Option (Grid 11) := box36647_3_gram116_run16Rows.map Grid.ofRows
private theorem box36647_3_gram116_run16_eq : (box36647_3_gram116_run8.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964)) = box36647_3_gram116_run16 := by decide +kernel

private def box36647_3_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram116_run16.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a0215021))).map Grid.toRows)
private def box36647_3_gram116_run24 : Option (Grid 11) := box36647_3_gram116_run24Rows.map Grid.ofRows
private theorem box36647_3_gram116_run24_eq : (box36647_3_gram116_run16.bind (run row36647Orientation.signs 8 0x9420421090a840a89085806586a498546052a061905140518541a0215021)) = box36647_3_gram116_run24 := by decide +kernel

private def box36647_3_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram116_run24.bind (run row36647Orientation.signs 7 0x9420421090a840a89085806586a4))).map Grid.toRows)
private def box36647_3_gram116_run32 : Option (Grid 11) := box36647_3_gram116_run32Rows.map Grid.ofRows
private theorem box36647_3_gram116_run32_eq : (box36647_3_gram116_run24.bind (run row36647Orientation.signs 7 0x9420421090a840a89085806586a4)) = box36647_3_gram116_run32 := by decide +kernel

private theorem box36647_3_gram116_run : box36647_3_gram115_left.bind (run row36647Orientation.signs 39 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a452645261526052425121a6a4654265619495649154) = box36647_3_gram116_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a452645261526052425121a6a4654265619495649154 box36647_3_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a45264526152 box36647_3_gram116_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964 box36647_3_gram116_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x9420421090a840a89085806586a498546052a061905140518541a0215021 box36647_3_gram116_run24_eq (box36647_3_gram116_run32_eq))))

def box36647_3_gram116 : Tree 11 := .close 39 0x9420421090a840a89085806586a498546052a061905140518541a021502181a985a6a465a16586a486946194a964956491542154a462a062a452645261526052425121a6a4654265619495649154
private theorem box36647_3_gram116_checked : box36647_3_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram115_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram116_run (by decide +kernel)

private def box36647_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram115_right.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a45264526052425121a6a465426561949154))).map Grid.toRows)
private def box36647_3_gram117_run0 : Option (Grid 11) := box36647_3_gram117_run0Rows.map Grid.ofRows
private theorem box36647_3_gram117_run0_eq : (box36647_3_gram115_right.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a45264526052425121a6a465426561949154)) = box36647_3_gram117_run0 := by decide +kernel

private def box36647_3_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram117_run0.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a452))).map Grid.toRows)
private def box36647_3_gram117_run8 : Option (Grid 11) := box36647_3_gram117_run8Rows.map Grid.ofRows
private theorem box36647_3_gram117_run8_eq : (box36647_3_gram117_run0.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a452)) = box36647_3_gram117_run8 := by decide +kernel

private def box36647_3_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram117_run8.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a9))).map Grid.toRows)
private def box36647_3_gram117_run16 : Option (Grid 11) := box36647_3_gram117_run16Rows.map Grid.ofRows
private theorem box36647_3_gram117_run16_eq : (box36647_3_gram117_run8.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a9)) = box36647_3_gram117_run16 := by decide +kernel

private def box36647_3_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram117_run16.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452))).map Grid.toRows)
private def box36647_3_gram117_run24 : Option (Grid 11) := box36647_3_gram117_run24Rows.map Grid.ofRows
private theorem box36647_3_gram117_run24_eq : (box36647_3_gram117_run16.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452)) = box36647_3_gram117_run24 := by decide +kernel

private def box36647_3_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram117_run24.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5))).map Grid.toRows)
private def box36647_3_gram117_run32 : Option (Grid 11) := box36647_3_gram117_run32Rows.map Grid.ofRows
private theorem box36647_3_gram117_run32_eq : (box36647_3_gram117_run24.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5)) = box36647_3_gram117_run32 := by decide +kernel

private def box36647_3_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram117_run32.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a96150614051))).map Grid.toRows)
private def box36647_3_gram117_run40 : Option (Grid 11) := box36647_3_gram117_run40Rows.map Grid.ofRows
private theorem box36647_3_gram117_run40_eq : (box36647_3_gram117_run32.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a96150614051)) = box36647_3_gram117_run40 := by decide +kernel

private def box36647_3_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram117_run40.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083))).map Grid.toRows)
private def box36647_3_gram117_run48 : Option (Grid 11) := box36647_3_gram117_run48Rows.map Grid.ofRows
private theorem box36647_3_gram117_run48_eq : (box36647_3_gram117_run40.bind (run row36647Orientation.signs 8 0x403232a131603240314063a843a840a842a686a5a083)) = box36647_3_gram117_run48 := by decide +kernel

private def box36647_3_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram117_run48.bind (run row36647Orientation.signs 3 0x403232a13160))).map Grid.toRows)
private def box36647_3_gram117_run56 : Option (Grid 11) := box36647_3_gram117_run56Rows.map Grid.ofRows
private theorem box36647_3_gram117_run56_eq : (box36647_3_gram117_run48.bind (run row36647Orientation.signs 3 0x403232a13160)) = box36647_3_gram117_run56 := by decide +kernel

private theorem box36647_3_gram117_run : box36647_3_gram115_right.bind (run row36647Orientation.signs 59 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a45264526052425121a6a465426561949154) = box36647_3_gram117_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a45264526052425121a6a465426561949154 box36647_3_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a452 box36647_3_gram117_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a9 box36647_3_gram117_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452 box36647_3_gram117_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5 box36647_3_gram117_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a96150614051 box36647_3_gram117_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x403232a131603240314063a843a840a842a686a5a083 box36647_3_gram117_run48_eq (box36647_3_gram117_run56_eq)))))))

def box36647_3_gram117 : Tree 11 := .close 59 0x403232a131603240314063a843a840a842a686a5a083a392605293a192a14081a961506140518041a02150213120321085a681a686a5a465a165869463549154615421546452615260524251405185415021312081a942a6a465a964986495642154a062a45264526052425121a6a465426561949154
private theorem box36647_3_gram117_checked : box36647_3_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram115_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram117_run (by decide +kernel)

def box36647_3_gram115 : Tree 11 := .split 5 0x42a69276a26595647652 4 5 (54435532648122) box36647_3_gram116 box36647_3_gram117
private theorem box36647_3_gram115_checked : box36647_3_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram114_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram115_run box36647_3_gram115_left_eq box36647_3_gram115_right_eq box36647_3_gram116_checked box36647_3_gram117_checked

private def box36647_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram114_right.bind (run row36647Orientation.signs 8 0x615285a642a6927621a5a26595647652))).map Grid.toRows)
private def box36647_3_gram118_run0 : Option (Grid 11) := box36647_3_gram118_run0Rows.map Grid.ofRows
private theorem box36647_3_gram118_run0_eq : (box36647_3_gram114_right.bind (run row36647Orientation.signs 8 0x615285a642a6927621a5a26595647652)) = box36647_3_gram118_run0 := by decide +kernel

private theorem box36647_3_gram118_run : box36647_3_gram114_right.bind (run row36647Orientation.signs 8 0x615285a642a6927621a5a26595647652) = box36647_3_gram118_run0 :=
  box36647_3_gram118_run0_eq

private def box36647_3_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram118_run0 0 0 4 5 (54435532648122) false).map Grid.toRows)
private def box36647_3_gram118_left : Option (Grid 11) := box36647_3_gram118_leftRows.map Grid.ofRows
private theorem box36647_3_gram118_left_eq : splitChild? row36647Orientation.signs box36647_3_gram118_run0 0 0 4 5 (54435532648122) false = box36647_3_gram118_left := by decide +kernel

private def box36647_3_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram118_run0 0 0 4 5 (54435532648122) true).map Grid.toRows)
private def box36647_3_gram118_right : Option (Grid 11) := box36647_3_gram118_rightRows.map Grid.ofRows
private theorem box36647_3_gram118_right_eq : splitChild? row36647Orientation.signs box36647_3_gram118_run0 0 0 4 5 (54435532648122) true = box36647_3_gram118_right := by decide +kernel

private def box36647_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram118_left.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a452645260529542425121a6a4654265619495649154))).map Grid.toRows)
private def box36647_3_gram119_run0 : Option (Grid 11) := box36647_3_gram119_run0Rows.map Grid.ofRows
private theorem box36647_3_gram119_run0_eq : (box36647_3_gram118_left.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a452645260529542425121a6a4654265619495649154)) = box36647_3_gram119_run0 := by decide +kernel

private def box36647_3_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run0.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a45264526052))).map Grid.toRows)
private def box36647_3_gram119_run8 : Option (Grid 11) := box36647_3_gram119_run8Rows.map Grid.ofRows
private theorem box36647_3_gram119_run8_eq : (box36647_3_gram119_run0.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a45264526052)) = box36647_3_gram119_run8 := by decide +kernel

private def box36647_3_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run8.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a964))).map Grid.toRows)
private def box36647_3_gram119_run16 : Option (Grid 11) := box36647_3_gram119_run16Rows.map Grid.ofRows
private theorem box36647_3_gram119_run16_eq : (box36647_3_gram119_run8.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a964)) = box36647_3_gram119_run16 := by decide +kernel

private def box36647_3_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run16.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a4526452))).map Grid.toRows)
private def box36647_3_gram119_run24 : Option (Grid 11) := box36647_3_gram119_run24Rows.map Grid.ofRows
private theorem box36647_3_gram119_run24_eq : (box36647_3_gram119_run16.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a4526452)) = box36647_3_gram119_run24 := by decide +kernel

private def box36647_3_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run24.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5))).map Grid.toRows)
private def box36647_3_gram119_run32 : Option (Grid 11) := box36647_3_gram119_run32Rows.map Grid.ofRows
private theorem box36647_3_gram119_run32_eq : (box36647_3_gram119_run24.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5)) = box36647_3_gram119_run32 := by decide +kernel

private def box36647_3_gram119_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run32.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a9615061))).map Grid.toRows)
private def box36647_3_gram119_run40 : Option (Grid 11) := box36647_3_gram119_run40Rows.map Grid.ofRows
private theorem box36647_3_gram119_run40_eq : (box36647_3_gram119_run32.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a9615061)) = box36647_3_gram119_run40 := by decide +kernel

private def box36647_3_gram119_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run40.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a59854))).map Grid.toRows)
private def box36647_3_gram119_run48 : Option (Grid 11) := box36647_3_gram119_run48Rows.map Grid.ofRows
private theorem box36647_3_gram119_run48_eq : (box36647_3_gram119_run40.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a59854)) = box36647_3_gram119_run48 := by decide +kernel

private def box36647_3_gram119_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run48.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a061806182103210))).map Grid.toRows)
private def box36647_3_gram119_run56 : Option (Grid 11) := box36647_3_gram119_run56Rows.map Grid.ofRows
private theorem box36647_3_gram119_run56_eq : (box36647_3_gram119_run48.bind (run row36647Orientation.signs 8 0x60a550a4a083a4825082a3424081a061806182103210)) = box36647_3_gram119_run56 := by decide +kernel

private def box36647_3_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram119_run56.bind (run row36647Orientation.signs 3 0x60a550a4a083))).map Grid.toRows)
private def box36647_3_gram119_run64 : Option (Grid 11) := box36647_3_gram119_run64Rows.map Grid.ofRows
private theorem box36647_3_gram119_run64_eq : (box36647_3_gram119_run56.bind (run row36647Orientation.signs 3 0x60a550a4a083)) = box36647_3_gram119_run64 := by decide +kernel

private theorem box36647_3_gram119_run : box36647_3_gram118_left.bind (run row36647Orientation.signs 67 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a452645260529542425121a6a4654265619495649154) = box36647_3_gram119_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a452645260529542425121a6a4654265619495649154 box36647_3_gram119_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a45264526052 box36647_3_gram119_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a964 box36647_3_gram119_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a4526452 box36647_3_gram119_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5 box36647_3_gram119_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a9615061 box36647_3_gram119_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a59854 box36647_3_gram119_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x60a550a4a083a4825082a3424081a061806182103210 box36647_3_gram119_run56_eq (box36647_3_gram119_run64_eq))))))))

def box36647_3_gram119 : Tree 11 := .close 67 0x60a550a4a083a4825082a3424081a06180618210321085a982a981a943a882a6927686a598549154a3929562605293a192a1a96150617651854180413120321085a681a686a5a465a1658694956491546154a452645261524251405185415021312081a9a9649564985491542154a062a452645260529542425121a6a4654265619495649154
private theorem box36647_3_gram119_checked : box36647_3_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram118_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram119_run (by decide +kernel)

private def box36647_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram118_right.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a29562615292a1a96121a96194a9649154a4524251))).map Grid.toRows)
private def box36647_3_gram120_run0 : Option (Grid 11) := box36647_3_gram120_run0Rows.map Grid.ofRows
private theorem box36647_3_gram120_run0_eq : (box36647_3_gram118_right.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a29562615292a1a96121a96194a9649154a4524251)) = box36647_3_gram120_run0 := by decide +kernel

private def box36647_3_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram120_run0.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a295626152))).map Grid.toRows)
private def box36647_3_gram120_run8 : Option (Grid 11) := box36647_3_gram120_run8Rows.map Grid.ofRows
private theorem box36647_3_gram120_run8_eq : (box36647_3_gram120_run0.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a295626152)) = box36647_3_gram120_run8 := by decide +kernel

private def box36647_3_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram120_run8.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a96142518541))).map Grid.toRows)
private def box36647_3_gram120_run16 : Option (Grid 11) := box36647_3_gram120_run16Rows.map Grid.ofRows
private theorem box36647_3_gram120_run16_eq : (box36647_3_gram120_run8.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a96142518541)) = box36647_3_gram120_run16 := by decide +kernel

private def box36647_3_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram120_run16.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854))).map Grid.toRows)
private def box36647_3_gram120_run24 : Option (Grid 11) := box36647_3_gram120_run24Rows.map Grid.ofRows
private theorem box36647_3_gram120_run24_eq : (box36647_3_gram120_run16.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854)) = box36647_3_gram120_run24 := by decide +kernel

private def box36647_3_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram120_run24.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1))).map Grid.toRows)
private def box36647_3_gram120_run32 : Option (Grid 11) := box36647_3_gram120_run32Rows.map Grid.ofRows
private theorem box36647_3_gram120_run32_eq : (box36647_3_gram120_run24.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1)) = box36647_3_gram120_run32 := by decide +kernel

private def box36647_3_gram120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram120_run32.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854))).map Grid.toRows)
private def box36647_3_gram120_run40 : Option (Grid 11) := box36647_3_gram120_run40Rows.map Grid.ofRows
private theorem box36647_3_gram120_run40_eq : (box36647_3_gram120_run32.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854)) = box36647_3_gram120_run40 := by decide +kernel

private def box36647_3_gram120_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram120_run40.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296))).map Grid.toRows)
private def box36647_3_gram120_run48 : Option (Grid 11) := box36647_3_gram120_run48Rows.map Grid.ofRows
private theorem box36647_3_gram120_run48_eq : (box36647_3_gram120_run40.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296)) = box36647_3_gram120_run48 := by decide +kernel

private def box36647_3_gram120_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram120_run48.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742))).map Grid.toRows)
private def box36647_3_gram120_run56 : Option (Grid 11) := box36647_3_gram120_run56Rows.map Grid.ofRows
private theorem box36647_3_gram120_run56_eq : (box36647_3_gram120_run48.bind (run row36647Orientation.signs 8 0x408540755084708374a2a48250828742)) = box36647_3_gram120_run56 := by decide +kernel

private theorem box36647_3_gram120_run : box36647_3_gram118_right.bind (run row36647Orientation.signs 64 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a29562615292a1a96121a96194a9649154a4524251) = box36647_3_gram120_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a29562615292a1a96121a96194a9649154a4524251 box36647_3_gram120_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a295626152 box36647_3_gram120_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a96142518541 box36647_3_gram120_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854 box36647_3_gram120_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1 box36647_3_gram120_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854 box36647_3_gram120_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x408540755084708374a2a48250828742405180215021821085a982a981a94296 box36647_3_gram120_run48_eq (box36647_3_gram120_run56_eq)))))))

def box36647_3_gram120 : Tree 11 := .close 64 0x408540755084708374a2a48250828742405180215021821085a982a981a94296927682a57495a1658065619492649854915421547692956264526152605292a1a9615061502185a9429686a561949854915421549562615292a1a9614251854181a921a942966194915491a29562615292a1a96121a96194a9649154a4524251
private theorem box36647_3_gram120_checked : box36647_3_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram118_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram120_run (by decide +kernel)

def box36647_3_gram118 : Tree 11 := .split 8 0x615285a642a6927621a5a26595647652 4 5 (54435532648122) box36647_3_gram119 box36647_3_gram120
private theorem box36647_3_gram118_checked : box36647_3_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram114_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram118_run box36647_3_gram118_left_eq box36647_3_gram118_right_eq box36647_3_gram119_checked box36647_3_gram120_checked

def box36647_3_gram114 : Tree 11 := .split 0 0x0 5 6 (131618257127873) box36647_3_gram115 box36647_3_gram118
private theorem box36647_3_gram114_checked : box36647_3_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram114_run box36647_3_gram114_left_eq box36647_3_gram114_right_eq box36647_3_gram115_checked box36647_3_gram118_checked

def box36647_3_gram110 : Tree 11 := .split 3 0x9864a4968694 5 6 (118754469714581) box36647_3_gram111 box36647_3_gram114
private theorem box36647_3_gram110_checked : box36647_3_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram109_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram110_run box36647_3_gram110_left_eq box36647_3_gram110_right_eq box36647_3_gram111_checked box36647_3_gram114_checked

private def box36647_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram109_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_3_gram121_run0 : Option (Grid 11) := box36647_3_gram121_run0Rows.map Grid.ofRows
private theorem box36647_3_gram121_run0_eq : (box36647_3_gram109_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_3_gram121_run0 := by decide +kernel

private theorem box36647_3_gram121_run : box36647_3_gram109_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_3_gram121_run0 :=
  box36647_3_gram121_run0_eq

private def box36647_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram121_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram121_left : Option (Grid 11) := box36647_3_gram121_leftRows.map Grid.ofRows
private theorem box36647_3_gram121_left_eq : splitChild? row36647Orientation.signs box36647_3_gram121_run0 0 0 5 6 (118754469714581) false = box36647_3_gram121_left := by decide +kernel

private def box36647_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram121_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram121_right : Option (Grid 11) := box36647_3_gram121_rightRows.map Grid.ofRows
private theorem box36647_3_gram121_right_eq : splitChild? row36647Orientation.signs box36647_3_gram121_run0 0 0 5 6 (118754469714581) true = box36647_3_gram121_right := by decide +kernel

private def box36647_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram121_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265))).map Grid.toRows)
private def box36647_3_gram122_run0 : Option (Grid 11) := box36647_3_gram122_run0Rows.map Grid.ofRows
private theorem box36647_3_gram122_run0_eq : (box36647_3_gram121_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265)) = box36647_3_gram122_run0 := by decide +kernel

private theorem box36647_3_gram122_run : box36647_3_gram121_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265) = box36647_3_gram122_run0 :=
  box36647_3_gram122_run0_eq

def box36647_3_gram122 : Tree 11 := .close 6 0x6542425142a621a6a465a265
private theorem box36647_3_gram122_checked : box36647_3_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram121_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram122_run (by decide +kernel)

private def box36647_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram121_right.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a2659564))).map Grid.toRows)
private def box36647_3_gram123_run0 : Option (Grid 11) := box36647_3_gram123_run0Rows.map Grid.ofRows
private theorem box36647_3_gram123_run0_eq : (box36647_3_gram121_right.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a2659564)) = box36647_3_gram123_run0 := by decide +kernel

private def box36647_3_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram123_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram123_run8 : Option (Grid 11) := box36647_3_gram123_run8Rows.map Grid.ofRows
private theorem box36647_3_gram123_run8_eq : (box36647_3_gram123_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram123_run8 := by decide +kernel

private theorem box36647_3_gram123_run : box36647_3_gram121_right.bind (run row36647Orientation.signs 10 0x6542425121a6426561949154615242a6a2659564) = box36647_3_gram123_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425121a6426561949154615242a6a2659564 box36647_3_gram123_run0_eq (box36647_3_gram123_run8_eq)

def box36647_3_gram123 : Tree 11 := .close 10 0x6542425121a6426561949154615242a6a2659564
private theorem box36647_3_gram123_checked : box36647_3_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram121_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram123_run (by decide +kernel)

def box36647_3_gram121 : Tree 11 := .split 3 0x619491549564 5 6 (118754469714581) box36647_3_gram122 box36647_3_gram123
private theorem box36647_3_gram121_checked : box36647_3_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram109_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram121_run box36647_3_gram121_left_eq box36647_3_gram121_right_eq box36647_3_gram122_checked box36647_3_gram123_checked

def box36647_3_gram109 : Tree 11 := .split 0 0x0 4 6 (-170209619367750) box36647_3_gram110 box36647_3_gram121
theorem box36647_3_gram109_checked : box36647_3_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram108_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram109_run box36647_3_gram109_left_eq box36647_3_gram109_right_eq box36647_3_gram110_checked box36647_3_gram121_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
