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
private theorem box36647_3_gram39_run : box36647_3_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram3_right

private def box36647_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram3_right 0 0 4 6 (-144482044541166) false).map Grid.toRows)
private def box36647_3_gram39_left : Option (Grid 11) := box36647_3_gram39_leftRows.map Grid.ofRows
private theorem box36647_3_gram39_left_eq : splitChild? row36647Orientation.signs box36647_3_gram3_right 0 0 4 6 (-144482044541166) false = box36647_3_gram39_left := by decide +kernel

private def box36647_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram3_right 0 0 4 6 (-144482044541166) true).map Grid.toRows)
private def box36647_3_gram39_right : Option (Grid 11) := box36647_3_gram39_rightRows.map Grid.ofRows
private theorem box36647_3_gram39_right_eq : splitChild? row36647Orientation.signs box36647_3_gram3_right 0 0 4 6 (-144482044541166) true = box36647_3_gram39_right := by decide +kernel

private def box36647_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram39_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_3_gram40_run0 : Option (Grid 11) := box36647_3_gram40_run0Rows.map Grid.ofRows
private theorem box36647_3_gram40_run0_eq : (box36647_3_gram39_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_3_gram40_run0 := by decide +kernel

private theorem box36647_3_gram40_run : box36647_3_gram39_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_3_gram40_run0 :=
  box36647_3_gram40_run0_eq

private def box36647_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram40_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram40_left : Option (Grid 11) := box36647_3_gram40_leftRows.map Grid.ofRows
private theorem box36647_3_gram40_left_eq : splitChild? row36647Orientation.signs box36647_3_gram40_run0 0 0 5 6 (41571745234831) false = box36647_3_gram40_left := by decide +kernel

private def box36647_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram40_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram40_right : Option (Grid 11) := box36647_3_gram40_rightRows.map Grid.ofRows
private theorem box36647_3_gram40_right_eq : splitChild? row36647Orientation.signs box36647_3_gram40_run0 0 0 5 6 (41571745234831) true = box36647_3_gram40_right := by decide +kernel

private def box36647_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram40_left.bind (run row36647Orientation.signs 8 0x65a2a26565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_3_gram41_run0 : Option (Grid 11) := box36647_3_gram41_run0Rows.map Grid.ofRows
private theorem box36647_3_gram41_run0_eq : (box36647_3_gram40_left.bind (run row36647Orientation.signs 8 0x65a2a26565a221a6a2656194915465a261a5a2659564)) = box36647_3_gram41_run0 := by decide +kernel

private def box36647_3_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram41_run0.bind (run row36647Orientation.signs 3 0x65a2a26565a2))).map Grid.toRows)
private def box36647_3_gram41_run8 : Option (Grid 11) := box36647_3_gram41_run8Rows.map Grid.ofRows
private theorem box36647_3_gram41_run8_eq : (box36647_3_gram41_run0.bind (run row36647Orientation.signs 3 0x65a2a26565a2)) = box36647_3_gram41_run8 := by decide +kernel

private theorem box36647_3_gram41_run : box36647_3_gram40_left.bind (run row36647Orientation.signs 11 0x65a2a26565a221a6a2656194915465a261a5a2659564) = box36647_3_gram41_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x65a2a26565a221a6a2656194915465a261a5a2659564 box36647_3_gram41_run0_eq (box36647_3_gram41_run8_eq)

private def box36647_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram41_run8 0 0 4 5 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram41_left : Option (Grid 11) := box36647_3_gram41_leftRows.map Grid.ofRows
private theorem box36647_3_gram41_left_eq : splitChild? row36647Orientation.signs box36647_3_gram41_run8 0 0 4 5 (67299320061414) false = box36647_3_gram41_left := by decide +kernel

private def box36647_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram41_run8 0 0 4 5 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram41_right : Option (Grid 11) := box36647_3_gram41_rightRows.map Grid.ofRows
private theorem box36647_3_gram41_right_eq : splitChild? row36647Orientation.signs box36647_3_gram41_run8 0 0 4 5 (67299320061414) true = box36647_3_gram41_right := by decide +kernel

private def box36647_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram41_left.bind (run row36647Orientation.signs 8 0x90413210a4526052645140515021312032104265216591544251312021a5a16595646154))).map Grid.toRows)
private def box36647_3_gram42_run0 : Option (Grid 11) := box36647_3_gram42_run0Rows.map Grid.ofRows
private theorem box36647_3_gram42_run0_eq : (box36647_3_gram41_left.bind (run row36647Orientation.signs 8 0x90413210a4526052645140515021312032104265216591544251312021a5a16595646154)) = box36647_3_gram42_run0 := by decide +kernel

private def box36647_3_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram42_run0.bind (run row36647Orientation.signs 8 0x90413210a4526052645140515021312032104265))).map Grid.toRows)
private def box36647_3_gram42_run8 : Option (Grid 11) := box36647_3_gram42_run8Rows.map Grid.ofRows
private theorem box36647_3_gram42_run8_eq : (box36647_3_gram42_run0.bind (run row36647Orientation.signs 8 0x90413210a4526052645140515021312032104265)) = box36647_3_gram42_run8 := by decide +kernel

private def box36647_3_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram42_run8.bind (run row36647Orientation.signs 2 0x90413210))).map Grid.toRows)
private def box36647_3_gram42_run16 : Option (Grid 11) := box36647_3_gram42_run16Rows.map Grid.ofRows
private theorem box36647_3_gram42_run16_eq : (box36647_3_gram42_run8.bind (run row36647Orientation.signs 2 0x90413210)) = box36647_3_gram42_run16 := by decide +kernel

private theorem box36647_3_gram42_run : box36647_3_gram41_left.bind (run row36647Orientation.signs 18 0x90413210a4526052645140515021312032104265216591544251312021a5a16595646154) = box36647_3_gram42_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x90413210a4526052645140515021312032104265216591544251312021a5a16595646154 box36647_3_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x90413210a4526052645140515021312032104265 box36647_3_gram42_run8_eq (box36647_3_gram42_run16_eq))

private def box36647_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram42_run16 0 0 4 6 (-173367814606155) false).map Grid.toRows)
private def box36647_3_gram42_left : Option (Grid 11) := box36647_3_gram42_leftRows.map Grid.ofRows
private theorem box36647_3_gram42_left_eq : splitChild? row36647Orientation.signs box36647_3_gram42_run16 0 0 4 6 (-173367814606155) false = box36647_3_gram42_left := by decide +kernel

private def box36647_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram42_run16 0 0 4 6 (-173367814606155) true).map Grid.toRows)
private def box36647_3_gram42_right : Option (Grid 11) := box36647_3_gram42_rightRows.map Grid.ofRows
private theorem box36647_3_gram42_right_eq : splitChild? row36647Orientation.signs box36647_3_gram42_run16 0 0 4 6 (-173367814606155) true = box36647_3_gram42_right := by decide +kernel

private def box36647_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram42_left.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495a465a16521658694a96495646154a062))).map Grid.toRows)
private def box36647_3_gram43_run0 : Option (Grid 11) := box36647_3_gram43_run0Rows.map Grid.ofRows
private theorem box36647_3_gram43_run0_eq : (box36647_3_gram42_left.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495a465a16521658694a96495646154a062)) = box36647_3_gram43_run0 := by decide +kernel

private def box36647_3_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram43_run0.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495))).map Grid.toRows)
private def box36647_3_gram43_run8 : Option (Grid 11) := box36647_3_gram43_run8Rows.map Grid.ofRows
private theorem box36647_3_gram43_run8_eq : (box36647_3_gram43_run0.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495)) = box36647_3_gram43_run8 := by decide +kernel

private def box36647_3_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram43_run8.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a964986492547254))).map Grid.toRows)
private def box36647_3_gram43_run16 : Option (Grid 11) := box36647_3_gram43_run16Rows.map Grid.ofRows
private theorem box36647_3_gram43_run16_eq : (box36647_3_gram43_run8.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a964986492547254)) = box36647_3_gram43_run16 := by decide +kernel

private def box36647_3_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram43_run16.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a1))).map Grid.toRows)
private def box36647_3_gram43_run24 : Option (Grid 11) := box36647_3_gram43_run24Rows.map Grid.ofRows
private theorem box36647_3_gram43_run24_eq : (box36647_3_gram43_run16.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a1)) = box36647_3_gram43_run24 := by decide +kernel

private def box36647_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram43_run24.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a7659864))).map Grid.toRows)
private def box36647_3_gram43_run32 : Option (Grid 11) := box36647_3_gram43_run32Rows.map Grid.ofRows
private theorem box36647_3_gram43_run32_eq : (box36647_3_gram43_run24.bind (run row36647Orientation.signs 8 0x659495747492745171207083874270a180a9a7659864)) = box36647_3_gram43_run32 := by decide +kernel

private def box36647_3_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram43_run32.bind (run row36647Orientation.signs 3 0x659495747492))).map Grid.toRows)
private def box36647_3_gram43_run40 : Option (Grid 11) := box36647_3_gram43_run40Rows.map Grid.ofRows
private theorem box36647_3_gram43_run40_eq : (box36647_3_gram43_run32.bind (run row36647Orientation.signs 3 0x659495747492)) = box36647_3_gram43_run40 := by decide +kernel

private theorem box36647_3_gram43_run : box36647_3_gram42_left.bind (run row36647Orientation.signs 43 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495a465a16521658694a96495646154a062) = box36647_3_gram43_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495a465a16521658694a96495646154a062 box36647_3_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495 box36647_3_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a964986492547254 box36647_3_gram43_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a1 box36647_3_gram43_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x659495747492745171207083874270a180a9a7659864 box36647_3_gram43_run32_eq (box36647_3_gram43_run40_eq)))))

def box36647_3_gram43 : Tree 11 := .close 43 0x659495747492745171207083874270a180a9a765986476547254715482737492a062874290a160a182a982a686a4a96498649254725491547492a062605260a1502192a67495a465a16521658694a96495646154a062
private theorem box36647_3_gram43_checked : box36647_3_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram43_run (by decide +kernel)

private def box36647_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram42_right.bind (run row36647Orientation.signs 8 0x321031a7a765a3843274a754765472547154749243929372a461546164519251954143a8a4654265216591646154a462))).map Grid.toRows)
private def box36647_3_gram44_run0 : Option (Grid 11) := box36647_3_gram44_run0Rows.map Grid.ofRows
private theorem box36647_3_gram44_run0_eq : (box36647_3_gram42_right.bind (run row36647Orientation.signs 8 0x321031a7a765a3843274a754765472547154749243929372a461546164519251954143a8a4654265216591646154a462)) = box36647_3_gram44_run0 := by decide +kernel

private def box36647_3_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram44_run0.bind (run row36647Orientation.signs 8 0x321031a7a765a3843274a754765472547154749243929372a461546164519251))).map Grid.toRows)
private def box36647_3_gram44_run8 : Option (Grid 11) := box36647_3_gram44_run8Rows.map Grid.ofRows
private theorem box36647_3_gram44_run8_eq : (box36647_3_gram44_run0.bind (run row36647Orientation.signs 8 0x321031a7a765a3843274a754765472547154749243929372a461546164519251)) = box36647_3_gram44_run8 := by decide +kernel

private def box36647_3_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram44_run8.bind (run row36647Orientation.signs 8 0x321031a7a765a3843274a75476547254))).map Grid.toRows)
private def box36647_3_gram44_run16 : Option (Grid 11) := box36647_3_gram44_run16Rows.map Grid.ofRows
private theorem box36647_3_gram44_run16_eq : (box36647_3_gram44_run8.bind (run row36647Orientation.signs 8 0x321031a7a765a3843274a75476547254)) = box36647_3_gram44_run16 := by decide +kernel

private theorem box36647_3_gram44_run : box36647_3_gram42_right.bind (run row36647Orientation.signs 24 0x321031a7a765a3843274a754765472547154749243929372a461546164519251954143a8a4654265216591646154a462) = box36647_3_gram44_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x321031a7a765a3843274a754765472547154749243929372a461546164519251954143a8a4654265216591646154a462 box36647_3_gram44_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x321031a7a765a3843274a754765472547154749243929372a461546164519251 box36647_3_gram44_run8_eq (box36647_3_gram44_run16_eq))

def box36647_3_gram44 : Tree 11 := .close 24 0x321031a7a765a3843274a754765472547154749243929372a461546164519251954143a8a4654265216591646154a462
private theorem box36647_3_gram44_checked : box36647_3_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram44_run (by decide +kernel)

def box36647_3_gram42 : Tree 11 := .split 18 0x90413210a4526052645140515021312032104265216591544251312021a5a16595646154 4 6 (-173367814606155) box36647_3_gram43 box36647_3_gram44
private theorem box36647_3_gram42_checked : box36647_3_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram42_run box36647_3_gram42_left_eq box36647_3_gram42_right_eq box36647_3_gram43_checked box36647_3_gram44_checked

private def box36647_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram41_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a96164514251502121a5a965a165956491546154))).map Grid.toRows)
private def box36647_3_gram45_run0 : Option (Grid 11) := box36647_3_gram45_run0Rows.map Grid.ofRows
private theorem box36647_3_gram45_run0_eq : (box36647_3_gram41_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a96164514251502121a5a965a165956491546154)) = box36647_3_gram45_run0 := by decide +kernel

private def box36647_3_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram45_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a9616451))).map Grid.toRows)
private def box36647_3_gram45_run8 : Option (Grid 11) := box36647_3_gram45_run8Rows.map Grid.ofRows
private theorem box36647_3_gram45_run8_eq : (box36647_3_gram45_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a9616451)) = box36647_3_gram45_run8 := by decide +kernel

private def box36647_3_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram45_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a642652165))).map Grid.toRows)
private def box36647_3_gram45_run16 : Option (Grid 11) := box36647_3_gram45_run16Rows.map Grid.ofRows
private theorem box36647_3_gram45_run16_eq : (box36647_3_gram45_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a642652165)) = box36647_3_gram45_run16 := by decide +kernel

private def box36647_3_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram45_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a9915471546154))).map Grid.toRows)
private def box36647_3_gram45_run24 : Option (Grid 11) := box36647_3_gram45_run24Rows.map Grid.ofRows
private theorem box36647_3_gram45_run24_eq : (box36647_3_gram45_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a9915471546154)) = box36647_3_gram45_run24 := by decide +kernel

private def box36647_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram45_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a06298428742))).map Grid.toRows)
private def box36647_3_gram45_run32 : Option (Grid 11) := box36647_3_gram45_run32Rows.map Grid.ofRows
private theorem box36647_3_gram45_run32_eq : (box36647_3_gram45_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4658073a06298428742)) = box36647_3_gram45_run32 := by decide +kernel

private def box36647_3_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram45_run32.bind (run row36647Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box36647_3_gram45_run40 : Option (Grid 11) := box36647_3_gram45_run40Rows.map Grid.ofRows
private theorem box36647_3_gram45_run40_eq : (box36647_3_gram45_run32.bind (run row36647Orientation.signs 1 0x40a9)) = box36647_3_gram45_run40 := by decide +kernel

private theorem box36647_3_gram45_run : box36647_3_gram41_right.bind (run row36647Orientation.signs 41 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a96164514251502121a5a965a165956491546154) = box36647_3_gram45_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a96164514251502121a5a965a165956491546154 box36647_3_gram45_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a9616451 box36647_3_gram45_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a642652165 box36647_3_gram45_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a9915471546154 box36647_3_gram45_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x40a990a840a8a098a4658073a06298428742 box36647_3_gram45_run32_eq (box36647_3_gram45_run40_eq)))))

def box36647_3_gram45 : Tree 11 := .close 41 0x40a990a840a8a098a4658073a0629842874290a160a1a961702182a99154715461547492a062984282a992a682a6426521658694986495649062a4526052a96164514251502121a5a965a165956491546154
private theorem box36647_3_gram45_checked : box36647_3_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram45_run (by decide +kernel)

def box36647_3_gram41 : Tree 11 := .split 11 0x65a2a26565a221a6a2656194915465a261a5a2659564 4 5 (67299320061414) box36647_3_gram42 box36647_3_gram45
private theorem box36647_3_gram41_checked : box36647_3_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram41_run box36647_3_gram41_left_eq box36647_3_gram41_right_eq box36647_3_gram42_checked box36647_3_gram45_checked

private theorem box36647_3_gram46_run : box36647_3_gram40_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram40_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram40_right

private def box36647_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram40_right 0 0 4 5 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram46_left : Option (Grid 11) := box36647_3_gram46_leftRows.map Grid.ofRows
private theorem box36647_3_gram46_left_eq : splitChild? row36647Orientation.signs box36647_3_gram40_right 0 0 4 5 (67299320061414) false = box36647_3_gram46_left := by decide +kernel

private def box36647_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram40_right 0 0 4 5 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram46_right : Option (Grid 11) := box36647_3_gram46_rightRows.map Grid.ofRows
private theorem box36647_3_gram46_right_eq : splitChild? row36647Orientation.signs box36647_3_gram40_right 0 0 4 5 (67299320061414) true = box36647_3_gram46_right := by decide +kernel

private def box36647_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram46_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564))).map Grid.toRows)
private def box36647_3_gram47_run0 : Option (Grid 11) := box36647_3_gram47_run0Rows.map Grid.ofRows
private theorem box36647_3_gram47_run0_eq : (box36647_3_gram46_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564)) = box36647_3_gram47_run0 := by decide +kernel

private theorem box36647_3_gram47_run : box36647_3_gram46_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564) = box36647_3_gram47_run0 :=
  box36647_3_gram47_run0_eq

private def box36647_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram47_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram47_left : Option (Grid 11) := box36647_3_gram47_leftRows.map Grid.ofRows
private theorem box36647_3_gram47_left_eq : splitChild? row36647Orientation.signs box36647_3_gram47_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram47_left := by decide +kernel

private def box36647_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram47_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram47_right : Option (Grid 11) := box36647_3_gram47_rightRows.map Grid.ofRows
private theorem box36647_3_gram47_right_eq : splitChild? row36647Orientation.signs box36647_3_gram47_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram47_right := by decide +kernel

private def box36647_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram47_left.bind (run row36647Orientation.signs 7 0x4265425142a621a6a49686946194))).map Grid.toRows)
private def box36647_3_gram48_run0 : Option (Grid 11) := box36647_3_gram48_run0Rows.map Grid.ofRows
private theorem box36647_3_gram48_run0_eq : (box36647_3_gram47_left.bind (run row36647Orientation.signs 7 0x4265425142a621a6a49686946194)) = box36647_3_gram48_run0 := by decide +kernel

private theorem box36647_3_gram48_run : box36647_3_gram47_left.bind (run row36647Orientation.signs 7 0x4265425142a621a6a49686946194) = box36647_3_gram48_run0 :=
  box36647_3_gram48_run0_eq

private def box36647_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram48_run0 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram48_left : Option (Grid 11) := box36647_3_gram48_leftRows.map Grid.ofRows
private theorem box36647_3_gram48_left_eq : splitChild? row36647Orientation.signs box36647_3_gram48_run0 0 0 5 6 (67299320061414) false = box36647_3_gram48_left := by decide +kernel

private def box36647_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram48_run0 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram48_right : Option (Grid 11) := box36647_3_gram48_rightRows.map Grid.ofRows
private theorem box36647_3_gram48_right_eq : splitChild? row36647Orientation.signs box36647_3_gram48_run0 0 0 5 6 (67299320061414) true = box36647_3_gram48_right := by decide +kernel

private def box36647_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram48_left.bind (run row36647Orientation.signs 8 0x321031203210312092a6a96482a67495a465a2654265216595646154a4526152))).map Grid.toRows)
private def box36647_3_gram49_run0 : Option (Grid 11) := box36647_3_gram49_run0Rows.map Grid.ofRows
private theorem box36647_3_gram49_run0_eq : (box36647_3_gram48_left.bind (run row36647Orientation.signs 8 0x321031203210312092a6a96482a67495a465a2654265216595646154a4526152)) = box36647_3_gram49_run0 := by decide +kernel

private def box36647_3_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram49_run0.bind (run row36647Orientation.signs 8 0x321031203210312092a6a96482a67495))).map Grid.toRows)
private def box36647_3_gram49_run8 : Option (Grid 11) := box36647_3_gram49_run8Rows.map Grid.ofRows
private theorem box36647_3_gram49_run8_eq : (box36647_3_gram49_run0.bind (run row36647Orientation.signs 8 0x321031203210312092a6a96482a67495)) = box36647_3_gram49_run8 := by decide +kernel

private theorem box36647_3_gram49_run : box36647_3_gram48_left.bind (run row36647Orientation.signs 16 0x321031203210312092a6a96482a67495a465a2654265216595646154a4526152) = box36647_3_gram49_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x321031203210312092a6a96482a67495a465a2654265216595646154a4526152 box36647_3_gram49_run0_eq (box36647_3_gram49_run8_eq)

private def box36647_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram49_run8 0 0 4 5 (54435532648122) false).map Grid.toRows)
private def box36647_3_gram49_left : Option (Grid 11) := box36647_3_gram49_leftRows.map Grid.ofRows
private theorem box36647_3_gram49_left_eq : splitChild? row36647Orientation.signs box36647_3_gram49_run8 0 0 4 5 (54435532648122) false = box36647_3_gram49_left := by decide +kernel

private def box36647_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram49_run8 0 0 4 5 (54435532648122) true).map Grid.toRows)
private def box36647_3_gram49_right : Option (Grid 11) := box36647_3_gram49_rightRows.map Grid.ofRows
private theorem box36647_3_gram49_right_eq : splitChild? row36647Orientation.signs box36647_3_gram49_run8 0 0 4 5 (54435532648122) true = box36647_3_gram49_right := by decide +kernel

private def box36647_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram49_left.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548273749287424051502181a69254725421547492426595647254615474924251))).map Grid.toRows)
private def box36647_3_gram50_run0 : Option (Grid 11) := box36647_3_gram50_run0Rows.map Grid.ofRows
private theorem box36647_3_gram50_run0_eq : (box36647_3_gram49_left.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548273749287424051502181a69254725421547492426595647254615474924251)) = box36647_3_gram50_run0 := by decide +kernel

private def box36647_3_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram50_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548273749287424051502181a692547254))).map Grid.toRows)
private def box36647_3_gram50_run8 : Option (Grid 11) := box36647_3_gram50_run8Rows.map Grid.ofRows
private theorem box36647_3_gram50_run8_eq : (box36647_3_gram50_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804172548273749287424051502181a692547254)) = box36647_3_gram50_run8 := by decide +kernel

private def box36647_3_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram50_run8.bind (run row36647Orientation.signs 7 0x7210715470837492874280417254))).map Grid.toRows)
private def box36647_3_gram50_run16 : Option (Grid 11) := box36647_3_gram50_run16Rows.map Grid.ofRows
private theorem box36647_3_gram50_run16_eq : (box36647_3_gram50_run8.bind (run row36647Orientation.signs 7 0x7210715470837492874280417254)) = box36647_3_gram50_run16 := by decide +kernel

private theorem box36647_3_gram50_run : box36647_3_gram49_left.bind (run row36647Orientation.signs 23 0x72107154708374928742804172548273749287424051502181a69254725421547492426595647254615474924251) = box36647_3_gram50_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x72107154708374928742804172548273749287424051502181a69254725421547492426595647254615474924251 box36647_3_gram50_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x72107154708374928742804172548273749287424051502181a692547254 box36647_3_gram50_run8_eq (box36647_3_gram50_run16_eq))

def box36647_3_gram50 : Tree 11 := .close 23 0x72107154708374928742804172548273749287424051502181a69254725421547492426595647254615474924251
private theorem box36647_3_gram50_checked : box36647_3_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram50_run (by decide +kernel)

private def box36647_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram49_right.bind (run row36647Orientation.signs 8 0x87323210318443728742725482737492874292547254749281a6426595647254615474924251))).map Grid.toRows)
private def box36647_3_gram51_run0 : Option (Grid 11) := box36647_3_gram51_run0Rows.map Grid.ofRows
private theorem box36647_3_gram51_run0_eq : (box36647_3_gram49_right.bind (run row36647Orientation.signs 8 0x87323210318443728742725482737492874292547254749281a6426595647254615474924251)) = box36647_3_gram51_run0 := by decide +kernel

private def box36647_3_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram51_run0.bind (run row36647Orientation.signs 8 0x87323210318443728742725482737492874292547254))).map Grid.toRows)
private def box36647_3_gram51_run8 : Option (Grid 11) := box36647_3_gram51_run8Rows.map Grid.ofRows
private theorem box36647_3_gram51_run8_eq : (box36647_3_gram51_run0.bind (run row36647Orientation.signs 8 0x87323210318443728742725482737492874292547254)) = box36647_3_gram51_run8 := by decide +kernel

private def box36647_3_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram51_run8.bind (run row36647Orientation.signs 3 0x873232103184))).map Grid.toRows)
private def box36647_3_gram51_run16 : Option (Grid 11) := box36647_3_gram51_run16Rows.map Grid.ofRows
private theorem box36647_3_gram51_run16_eq : (box36647_3_gram51_run8.bind (run row36647Orientation.signs 3 0x873232103184)) = box36647_3_gram51_run16 := by decide +kernel

private theorem box36647_3_gram51_run : box36647_3_gram49_right.bind (run row36647Orientation.signs 19 0x87323210318443728742725482737492874292547254749281a6426595647254615474924251) = box36647_3_gram51_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x87323210318443728742725482737492874292547254749281a6426595647254615474924251 box36647_3_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x87323210318443728742725482737492874292547254 box36647_3_gram51_run8_eq (box36647_3_gram51_run16_eq))

def box36647_3_gram51 : Tree 11 := .close 19 0x87323210318443728742725482737492874292547254749281a6426595647254615474924251
private theorem box36647_3_gram51_checked : box36647_3_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram51_run (by decide +kernel)

def box36647_3_gram49 : Tree 11 := .split 16 0x321031203210312092a6a96482a67495a465a2654265216595646154a4526152 4 5 (54435532648122) box36647_3_gram50 box36647_3_gram51
private theorem box36647_3_gram49_checked : box36647_3_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram49_run box36647_3_gram49_left_eq box36647_3_gram49_right_eq box36647_3_gram50_checked box36647_3_gram51_checked

private theorem box36647_3_gram52_run : box36647_3_gram48_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram48_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram48_right

private def box36647_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram48_right 0 0 5 6 (80163107474706) false).map Grid.toRows)
private def box36647_3_gram52_left : Option (Grid 11) := box36647_3_gram52_leftRows.map Grid.ofRows
private theorem box36647_3_gram52_left_eq : splitChild? row36647Orientation.signs box36647_3_gram48_right 0 0 5 6 (80163107474706) false = box36647_3_gram52_left := by decide +kernel

private def box36647_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram48_right 0 0 5 6 (80163107474706) true).map Grid.toRows)
private def box36647_3_gram52_right : Option (Grid 11) := box36647_3_gram52_rightRows.map Grid.ofRows
private theorem box36647_3_gram52_right_eq : splitChild? row36647Orientation.signs box36647_3_gram48_right 0 0 5 6 (80163107474706) true = box36647_3_gram52_right := by decide +kernel

private def box36647_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram52_left.bind (run row36647Orientation.signs 8 0x804191844051502181a6a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_3_gram53_run0 : Option (Grid 11) := box36647_3_gram53_run0Rows.map Grid.ofRows
private theorem box36647_3_gram53_run0_eq : (box36647_3_gram52_left.bind (run row36647Orientation.signs 8 0x804191844051502181a6a2654265a1652165956461546152)) = box36647_3_gram53_run0 := by decide +kernel

private def box36647_3_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram53_run0.bind (run row36647Orientation.signs 4 0x8041918440515021))).map Grid.toRows)
private def box36647_3_gram53_run8 : Option (Grid 11) := box36647_3_gram53_run8Rows.map Grid.ofRows
private theorem box36647_3_gram53_run8_eq : (box36647_3_gram53_run0.bind (run row36647Orientation.signs 4 0x8041918440515021)) = box36647_3_gram53_run8 := by decide +kernel

private theorem box36647_3_gram53_run : box36647_3_gram52_left.bind (run row36647Orientation.signs 12 0x804191844051502181a6a2654265a1652165956461546152) = box36647_3_gram53_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x804191844051502181a6a2654265a1652165956461546152 box36647_3_gram53_run0_eq (box36647_3_gram53_run8_eq)

private def box36647_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram53_run8 0 0 4 5 (54435532648122) false).map Grid.toRows)
private def box36647_3_gram53_left : Option (Grid 11) := box36647_3_gram53_leftRows.map Grid.ofRows
private theorem box36647_3_gram53_left_eq : splitChild? row36647Orientation.signs box36647_3_gram53_run8 0 0 4 5 (54435532648122) false = box36647_3_gram53_left := by decide +kernel

private def box36647_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram53_run8 0 0 4 5 (54435532648122) true).map Grid.toRows)
private def box36647_3_gram53_right : Option (Grid 11) := box36647_3_gram53_rightRows.map Grid.ofRows
private theorem box36647_3_gram53_right_eq : splitChild? row36647Orientation.signs box36647_3_gram53_run8 0 0 4 5 (54435532648122) true = box36647_3_gram53_right := by decide +kernel

private def box36647_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram53_left.bind (run row36647Orientation.signs 8 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a486948194916491546154a45264524251))).map Grid.toRows)
private def box36647_3_gram54_run0 : Option (Grid 11) := box36647_3_gram54_run0Rows.map Grid.ofRows
private theorem box36647_3_gram54_run0_eq : (box36647_3_gram53_left.bind (run row36647Orientation.signs 8 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a486948194916491546154a45264524251)) = box36647_3_gram54_run0 := by decide +kernel

private def box36647_3_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram54_run0.bind (run row36647Orientation.signs 8 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a4))).map Grid.toRows)
private def box36647_3_gram54_run8 : Option (Grid 11) := box36647_3_gram54_run8Rows.map Grid.ofRows
private theorem box36647_3_gram54_run8_eq : (box36647_3_gram54_run0.bind (run row36647Orientation.signs 8 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a4)) = box36647_3_gram54_run8 := by decide +kernel

private def box36647_3_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram54_run8.bind (run row36647Orientation.signs 8 0x7054708387927492984240819251405195418041))).map Grid.toRows)
private def box36647_3_gram54_run16 : Option (Grid 11) := box36647_3_gram54_run16Rows.map Grid.ofRows
private theorem box36647_3_gram54_run16_eq : (box36647_3_gram54_run8.bind (run row36647Orientation.signs 8 0x7054708387927492984240819251405195418041)) = box36647_3_gram54_run16 := by decide +kernel

private def box36647_3_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram54_run16.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_3_gram54_run24 : Option (Grid 11) := box36647_3_gram54_run24Rows.map Grid.ofRows
private theorem box36647_3_gram54_run24_eq : (box36647_3_gram54_run16.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_3_gram54_run24 := by decide +kernel

private theorem box36647_3_gram54_run : box36647_3_gram53_left.bind (run row36647Orientation.signs 26 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a486948194916491546154a45264524251) = box36647_3_gram54_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a486948194916491546154a45264524251 box36647_3_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a4 box36647_3_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x7054708387927492984240819251405195418041 box36647_3_gram54_run16_eq (box36647_3_gram54_run24_eq)))

def box36647_3_gram54 : Tree 11 := .close 26 0x70547083879274929842408192514051954180415021821082a681a621a64265a16586a486948194916491546154a45264524251
private theorem box36647_3_gram54_checked : box36647_3_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram54_run (by decide +kernel)

private def box36647_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram53_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_3_gram55_run0 : Option (Grid 11) := box36647_3_gram55_run0Rows.map Grid.ofRows
private theorem box36647_3_gram55_run0_eq : (box36647_3_gram53_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_3_gram55_run0 := by decide +kernel

private theorem box36647_3_gram55_run : box36647_3_gram53_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_3_gram55_run0 :=
  box36647_3_gram55_run0_eq

def box36647_3_gram55 : Tree 11 := .close 1 0x6541
private theorem box36647_3_gram55_checked : box36647_3_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram53_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram55_run (by decide +kernel)

def box36647_3_gram53 : Tree 11 := .split 12 0x804191844051502181a6a2654265a1652165956461546152 4 5 (54435532648122) box36647_3_gram54 box36647_3_gram55
private theorem box36647_3_gram53_checked : box36647_3_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram53_run box36647_3_gram53_left_eq box36647_3_gram53_right_eq box36647_3_gram54_checked box36647_3_gram55_checked

private def box36647_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram52_right.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819498649164915461546452615254614251654142a695646154a45264525461a265426561546152))).map Grid.toRows)
private def box36647_3_gram56_run0 : Option (Grid 11) := box36647_3_gram56_run0Rows.map Grid.ofRows
private theorem box36647_3_gram56_run0_eq : (box36647_3_gram52_right.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819498649164915461546452615254614251654142a695646154a45264525461a265426561546152)) = box36647_3_gram56_run0 := by decide +kernel

private def box36647_3_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram56_run0.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819498649164915461546452615254614251654142a69564))).map Grid.toRows)
private def box36647_3_gram56_run8 : Option (Grid 11) := box36647_3_gram56_run8Rows.map Grid.ofRows
private theorem box36647_3_gram56_run8_eq : (box36647_3_gram56_run0.bind (run row36647Orientation.signs 8 0x61a881a6a1658694819498649164915461546452615254614251654142a69564)) = box36647_3_gram56_run8 := by decide +kernel

private def box36647_3_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram56_run8.bind (run row36647Orientation.signs 8 0x61a881a6a16586948194986491649154))).map Grid.toRows)
private def box36647_3_gram56_run16 : Option (Grid 11) := box36647_3_gram56_run16Rows.map Grid.ofRows
private theorem box36647_3_gram56_run16_eq : (box36647_3_gram56_run8.bind (run row36647Orientation.signs 8 0x61a881a6a16586948194986491649154)) = box36647_3_gram56_run16 := by decide +kernel

private theorem box36647_3_gram56_run : box36647_3_gram52_right.bind (run row36647Orientation.signs 24 0x61a881a6a1658694819498649164915461546452615254614251654142a695646154a45264525461a265426561546152) = box36647_3_gram56_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x61a881a6a1658694819498649164915461546452615254614251654142a695646154a45264525461a265426561546152 box36647_3_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x61a881a6a1658694819498649164915461546452615254614251654142a69564 box36647_3_gram56_run8_eq (box36647_3_gram56_run16_eq))

def box36647_3_gram56 : Tree 11 := .close 24 0x61a881a6a1658694819498649164915461546452615254614251654142a695646154a45264525461a265426561546152
private theorem box36647_3_gram56_checked : box36647_3_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram56_run (by decide +kernel)

def box36647_3_gram52 : Tree 11 := .split 0 0x0 5 6 (80163107474706) box36647_3_gram53 box36647_3_gram56
private theorem box36647_3_gram52_checked : box36647_3_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram52_run box36647_3_gram52_left_eq box36647_3_gram52_right_eq box36647_3_gram53_checked box36647_3_gram56_checked

def box36647_3_gram48 : Tree 11 := .split 7 0x4265425142a621a6a49686946194 5 6 (67299320061414) box36647_3_gram49 box36647_3_gram52
private theorem box36647_3_gram48_checked : box36647_3_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram48_run box36647_3_gram48_left_eq box36647_3_gram48_right_eq box36647_3_gram49_checked box36647_3_gram52_checked

private def box36647_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram47_right.bind (run row36647Orientation.signs 8 0x65426451425142656154546261526542425142a621a66194))).map Grid.toRows)
private def box36647_3_gram57_run0 : Option (Grid 11) := box36647_3_gram57_run0Rows.map Grid.ofRows
private theorem box36647_3_gram57_run0_eq : (box36647_3_gram47_right.bind (run row36647Orientation.signs 8 0x65426451425142656154546261526542425142a621a66194)) = box36647_3_gram57_run0 := by decide +kernel

private def box36647_3_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram57_run0.bind (run row36647Orientation.signs 4 0x6542645142514265))).map Grid.toRows)
private def box36647_3_gram57_run8 : Option (Grid 11) := box36647_3_gram57_run8Rows.map Grid.ofRows
private theorem box36647_3_gram57_run8_eq : (box36647_3_gram57_run0.bind (run row36647Orientation.signs 4 0x6542645142514265)) = box36647_3_gram57_run8 := by decide +kernel

private theorem box36647_3_gram57_run : box36647_3_gram47_right.bind (run row36647Orientation.signs 12 0x65426451425142656154546261526542425142a621a66194) = box36647_3_gram57_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x65426451425142656154546261526542425142a621a66194 box36647_3_gram57_run0_eq (box36647_3_gram57_run8_eq)

def box36647_3_gram57 : Tree 11 := .close 12 0x65426451425142656154546261526542425142a621a66194
private theorem box36647_3_gram57_checked : box36647_3_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram57_run (by decide +kernel)

def box36647_3_gram47 : Tree 11 := .split 5 0x615221a6619491549564 4 6 (-170209619367750) box36647_3_gram48 box36647_3_gram57
private theorem box36647_3_gram47_checked : box36647_3_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram47_run box36647_3_gram47_left_eq box36647_3_gram47_right_eq box36647_3_gram48_checked box36647_3_gram57_checked

private theorem box36647_3_gram58_run : box36647_3_gram46_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram46_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram46_right

private def box36647_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram46_right 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram58_left : Option (Grid 11) := box36647_3_gram58_leftRows.map Grid.ofRows
private theorem box36647_3_gram58_left_eq : splitChild? row36647Orientation.signs box36647_3_gram46_right 0 0 4 6 (-170209619367750) false = box36647_3_gram58_left := by decide +kernel

private def box36647_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram46_right 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram58_right : Option (Grid 11) := box36647_3_gram58_rightRows.map Grid.ofRows
private theorem box36647_3_gram58_right_eq : splitChild? row36647Orientation.signs box36647_3_gram46_right 0 0 4 6 (-170209619367750) true = box36647_3_gram58_right := by decide +kernel

private def box36647_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram58_left.bind (run row36647Orientation.signs 8 0x42512154425121a6615221a66194a964915442a6a49686949564))).map Grid.toRows)
private def box36647_3_gram59_run0 : Option (Grid 11) := box36647_3_gram59_run0Rows.map Grid.ofRows
private theorem box36647_3_gram59_run0_eq : (box36647_3_gram58_left.bind (run row36647Orientation.signs 8 0x42512154425121a6615221a66194a964915442a6a49686949564)) = box36647_3_gram59_run0 := by decide +kernel

private def box36647_3_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram59_run0.bind (run row36647Orientation.signs 5 0x42512154425121a66152))).map Grid.toRows)
private def box36647_3_gram59_run8 : Option (Grid 11) := box36647_3_gram59_run8Rows.map Grid.ofRows
private theorem box36647_3_gram59_run8_eq : (box36647_3_gram59_run0.bind (run row36647Orientation.signs 5 0x42512154425121a66152)) = box36647_3_gram59_run8 := by decide +kernel

private theorem box36647_3_gram59_run : box36647_3_gram58_left.bind (run row36647Orientation.signs 13 0x42512154425121a6615221a66194a964915442a6a49686949564) = box36647_3_gram59_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42512154425121a6615221a66194a964915442a6a49686949564 box36647_3_gram59_run0_eq (box36647_3_gram59_run8_eq)

private def box36647_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram59_run8 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram59_left : Option (Grid 11) := box36647_3_gram59_leftRows.map Grid.ofRows
private theorem box36647_3_gram59_left_eq : splitChild? row36647Orientation.signs box36647_3_gram59_run8 0 0 5 6 (67299320061414) false = box36647_3_gram59_left := by decide +kernel

private def box36647_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram59_run8 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram59_right : Option (Grid 11) := box36647_3_gram59_rightRows.map Grid.ofRows
private theorem box36647_3_gram59_right_eq : splitChild? row36647Orientation.signs box36647_3_gram59_run8 0 0 5 6 (67299320061414) true = box36647_3_gram59_right := by decide +kernel

private def box36647_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram59_left.bind (run row36647Orientation.signs 8 0x321031203210312092a6a961a265216561546152))).map Grid.toRows)
private def box36647_3_gram60_run0 : Option (Grid 11) := box36647_3_gram60_run0Rows.map Grid.ofRows
private theorem box36647_3_gram60_run0_eq : (box36647_3_gram59_left.bind (run row36647Orientation.signs 8 0x321031203210312092a6a961a265216561546152)) = box36647_3_gram60_run0 := by decide +kernel

private def box36647_3_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram60_run0.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_3_gram60_run8 : Option (Grid 11) := box36647_3_gram60_run8Rows.map Grid.ofRows
private theorem box36647_3_gram60_run8_eq : (box36647_3_gram60_run0.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_3_gram60_run8 := by decide +kernel

private theorem box36647_3_gram60_run : box36647_3_gram59_left.bind (run row36647Orientation.signs 10 0x321031203210312092a6a961a265216561546152) = box36647_3_gram60_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x321031203210312092a6a961a265216561546152 box36647_3_gram60_run0_eq (box36647_3_gram60_run8_eq)

private def box36647_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram60_run8 0 0 4 5 (80163107474706) false).map Grid.toRows)
private def box36647_3_gram60_left : Option (Grid 11) := box36647_3_gram60_leftRows.map Grid.ofRows
private theorem box36647_3_gram60_left_eq : splitChild? row36647Orientation.signs box36647_3_gram60_run8 0 0 4 5 (80163107474706) false = box36647_3_gram60_left := by decide +kernel

private def box36647_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram60_run8 0 0 4 5 (80163107474706) true).map Grid.toRows)
private def box36647_3_gram60_right : Option (Grid 11) := box36647_3_gram60_rightRows.map Grid.ofRows
private theorem box36647_3_gram60_right_eq : splitChild? row36647Orientation.signs box36647_3_gram60_run8 0 0 4 5 (80163107474706) true = box36647_3_gram60_right := by decide +kernel

private def box36647_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram60_left.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a961854181a67495a4654265a165956461544251))).map Grid.toRows)
private def box36647_3_gram61_run0 : Option (Grid 11) := box36647_3_gram61_run0Rows.map Grid.ofRows
private theorem box36647_3_gram61_run0_eq : (box36647_3_gram60_left.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a961854181a67495a4654265a165956461544251)) = box36647_3_gram61_run0 := by decide +kernel

private def box36647_3_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram61_run0.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a9618541))).map Grid.toRows)
private def box36647_3_gram61_run8 : Option (Grid 11) := box36647_3_gram61_run8Rows.map Grid.ofRows
private theorem box36647_3_gram61_run8_eq : (box36647_3_gram61_run0.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a9618541)) = box36647_3_gram61_run8 := by decide +kernel

private def box36647_3_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram61_run8.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a4))).map Grid.toRows)
private def box36647_3_gram61_run16 : Option (Grid 11) := box36647_3_gram61_run16Rows.map Grid.ofRows
private theorem box36647_3_gram61_run16_eq : (box36647_3_gram61_run8.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a4)) = box36647_3_gram61_run16 := by decide +kernel

private def box36647_3_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram61_run16.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052))).map Grid.toRows)
private def box36647_3_gram61_run24 : Option (Grid 11) := box36647_3_gram61_run24Rows.map Grid.ofRows
private theorem box36647_3_gram61_run24_eq : (box36647_3_gram61_run16.bind (run row36647Orientation.signs 8 0x8073874280417041712040a8708382738073874280417021715482737492a052)) = box36647_3_gram61_run24 := by decide +kernel

private def box36647_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram61_run24.bind (run row36647Orientation.signs 8 0x8073874280417041712040a870838273))).map Grid.toRows)
private def box36647_3_gram61_run32 : Option (Grid 11) := box36647_3_gram61_run32Rows.map Grid.ofRows
private theorem box36647_3_gram61_run32_eq : (box36647_3_gram61_run24.bind (run row36647Orientation.signs 8 0x8073874280417041712040a870838273)) = box36647_3_gram61_run32 := by decide +kernel

private theorem box36647_3_gram61_run : box36647_3_gram60_left.bind (run row36647Orientation.signs 40 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a961854181a67495a4654265a165956461544251) = box36647_3_gram61_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a961854181a67495a4654265a165956461544251 box36647_3_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a9618541 box36647_3_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a4 box36647_3_gram61_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x8073874280417041712040a8708382738073874280417021715482737492a052 box36647_3_gram61_run24_eq (box36647_3_gram61_run32_eq))))

def box36647_3_gram61 : Tree 11 := .close 40 0x8073874280417041712040a8708382738073874280417021715482737492a052874250424051502192a682a681a686a48254725421547492a462a452a961854181a67495a4654265a165956461544251
private theorem box36647_3_gram61_checked : box36647_3_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram61_run (by decide +kernel)

private def box36647_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram60_right.bind (run row36647Orientation.signs 6 0x546242515462654242654251))).map Grid.toRows)
private def box36647_3_gram62_run0 : Option (Grid 11) := box36647_3_gram62_run0Rows.map Grid.ofRows
private theorem box36647_3_gram62_run0_eq : (box36647_3_gram60_right.bind (run row36647Orientation.signs 6 0x546242515462654242654251)) = box36647_3_gram62_run0 := by decide +kernel

private theorem box36647_3_gram62_run : box36647_3_gram60_right.bind (run row36647Orientation.signs 6 0x546242515462654242654251) = box36647_3_gram62_run0 :=
  box36647_3_gram62_run0_eq

def box36647_3_gram62 : Tree 11 := .close 6 0x546242515462654242654251
private theorem box36647_3_gram62_checked : box36647_3_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram62_run (by decide +kernel)

def box36647_3_gram60 : Tree 11 := .split 10 0x321031203210312092a6a961a265216561546152 4 5 (80163107474706) box36647_3_gram61 box36647_3_gram62
private theorem box36647_3_gram60_checked : box36647_3_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram59_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram60_run box36647_3_gram60_left_eq box36647_3_gram60_right_eq box36647_3_gram61_checked box36647_3_gram62_checked

private def box36647_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram59_right.bind (run row36647Orientation.signs 8 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6a45242a6a45242a6a45242a6a465a265))).map Grid.toRows)
private def box36647_3_gram63_run0 : Option (Grid 11) := box36647_3_gram63_run0Rows.map Grid.ofRows
private theorem box36647_3_gram63_run0_eq : (box36647_3_gram59_right.bind (run row36647Orientation.signs 8 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6a45242a6a45242a6a45242a6a465a265)) = box36647_3_gram63_run0 := by decide +kernel

private def box36647_3_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram63_run0.bind (run row36647Orientation.signs 8 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6))).map Grid.toRows)
private def box36647_3_gram63_run8 : Option (Grid 11) := box36647_3_gram63_run8Rows.map Grid.ofRows
private theorem box36647_3_gram63_run8_eq : (box36647_3_gram63_run0.bind (run row36647Orientation.signs 8 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6)) = box36647_3_gram63_run8 := by decide +kernel

private def box36647_3_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram63_run8.bind (run row36647Orientation.signs 8 0x6542425142a65462a452425142a65462a4524251))).map Grid.toRows)
private def box36647_3_gram63_run16 : Option (Grid 11) := box36647_3_gram63_run16Rows.map Grid.ofRows
private theorem box36647_3_gram63_run16_eq : (box36647_3_gram63_run8.bind (run row36647Orientation.signs 8 0x6542425142a65462a452425142a65462a4524251)) = box36647_3_gram63_run16 := by decide +kernel

private def box36647_3_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram63_run16.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram63_run24 : Option (Grid 11) := box36647_3_gram63_run24Rows.map Grid.ofRows
private theorem box36647_3_gram63_run24_eq : (box36647_3_gram63_run16.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram63_run24 := by decide +kernel

private theorem box36647_3_gram63_run : box36647_3_gram59_right.bind (run row36647Orientation.signs 26 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6a45242a6a45242a6a45242a6a465a265) = box36647_3_gram63_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6a45242a6a45242a6a45242a6a465a265 box36647_3_gram63_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6 box36647_3_gram63_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x6542425142a65462a452425142a65462a4524251 box36647_3_gram63_run16_eq (box36647_3_gram63_run24_eq)))

def box36647_3_gram63 : Tree 11 := .close 26 0x6542425142a65462a452425142a65462a452425142a65462a4524251546242a6a45242a6a45242a6a45242a6a45242a6a465a265
private theorem box36647_3_gram63_checked : box36647_3_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram63_run (by decide +kernel)

def box36647_3_gram59 : Tree 11 := .split 13 0x42512154425121a6615221a66194a964915442a6a49686949564 5 6 (67299320061414) box36647_3_gram60 box36647_3_gram63
private theorem box36647_3_gram59_checked : box36647_3_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram59_run box36647_3_gram59_left_eq box36647_3_gram59_right_eq box36647_3_gram60_checked box36647_3_gram63_checked

private def box36647_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram58_right.bind (run row36647Orientation.signs 8 0x54626542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_3_gram64_run0 : Option (Grid 11) := box36647_3_gram64_run0Rows.map Grid.ofRows
private theorem box36647_3_gram64_run0_eq : (box36647_3_gram58_right.bind (run row36647Orientation.signs 8 0x54626542425121a642656194915442a69564)) = box36647_3_gram64_run0 := by decide +kernel

private def box36647_3_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram64_run0.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_3_gram64_run8 : Option (Grid 11) := box36647_3_gram64_run8Rows.map Grid.ofRows
private theorem box36647_3_gram64_run8_eq : (box36647_3_gram64_run0.bind (run row36647Orientation.signs 1 0x5462)) = box36647_3_gram64_run8 := by decide +kernel

private theorem box36647_3_gram64_run : box36647_3_gram58_right.bind (run row36647Orientation.signs 9 0x54626542425121a642656194915442a69564) = box36647_3_gram64_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x54626542425121a642656194915442a69564 box36647_3_gram64_run0_eq (box36647_3_gram64_run8_eq)

def box36647_3_gram64 : Tree 11 := .close 9 0x54626542425121a642656194915442a69564
private theorem box36647_3_gram64_checked : box36647_3_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram64_run (by decide +kernel)

def box36647_3_gram58 : Tree 11 := .split 0 0x0 4 6 (-170209619367750) box36647_3_gram59 box36647_3_gram64
private theorem box36647_3_gram58_checked : box36647_3_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram46_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram58_run box36647_3_gram58_left_eq box36647_3_gram58_right_eq box36647_3_gram59_checked box36647_3_gram64_checked

def box36647_3_gram46 : Tree 11 := .split 0 0x0 4 5 (67299320061414) box36647_3_gram47 box36647_3_gram58
private theorem box36647_3_gram46_checked : box36647_3_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram46_run box36647_3_gram46_left_eq box36647_3_gram46_right_eq box36647_3_gram47_checked box36647_3_gram58_checked

def box36647_3_gram40 : Tree 11 := .split 1 0xa496 5 6 (41571745234831) box36647_3_gram41 box36647_3_gram46
private theorem box36647_3_gram40_checked : box36647_3_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram40_run box36647_3_gram40_left_eq box36647_3_gram40_right_eq box36647_3_gram41_checked box36647_3_gram46_checked

private def box36647_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram39_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_3_gram65_run0 : Option (Grid 11) := box36647_3_gram65_run0Rows.map Grid.ofRows
private theorem box36647_3_gram65_run0_eq : (box36647_3_gram39_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_3_gram65_run0 := by decide +kernel

private theorem box36647_3_gram65_run : box36647_3_gram39_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_3_gram65_run0 :=
  box36647_3_gram65_run0_eq

private def box36647_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram65_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram65_left : Option (Grid 11) := box36647_3_gram65_leftRows.map Grid.ofRows
private theorem box36647_3_gram65_left_eq : splitChild? row36647Orientation.signs box36647_3_gram65_run0 0 0 5 6 (41571745234831) false = box36647_3_gram65_left := by decide +kernel

private def box36647_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram65_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram65_right : Option (Grid 11) := box36647_3_gram65_rightRows.map Grid.ofRows
private theorem box36647_3_gram65_right_eq : splitChild? row36647Orientation.signs box36647_3_gram65_run0 0 0 5 6 (41571745234831) true = box36647_3_gram65_right := by decide +kernel

private def box36647_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram65_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564))).map Grid.toRows)
private def box36647_3_gram66_run0 : Option (Grid 11) := box36647_3_gram66_run0Rows.map Grid.ofRows
private theorem box36647_3_gram66_run0_eq : (box36647_3_gram65_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564)) = box36647_3_gram66_run0 := by decide +kernel

private theorem box36647_3_gram66_run : box36647_3_gram65_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564) = box36647_3_gram66_run0 :=
  box36647_3_gram66_run0_eq

def box36647_3_gram66 : Tree 11 := .close 7 0x65416194915465a261a5a2659564
private theorem box36647_3_gram66_checked : box36647_3_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram66_run (by decide +kernel)

private theorem box36647_3_gram67_run : box36647_3_gram65_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram65_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram65_right

private def box36647_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram65_right 0 0 4 5 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram67_left : Option (Grid 11) := box36647_3_gram67_leftRows.map Grid.ofRows
private theorem box36647_3_gram67_left_eq : splitChild? row36647Orientation.signs box36647_3_gram65_right 0 0 4 5 (67299320061414) false = box36647_3_gram67_left := by decide +kernel

private def box36647_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram65_right 0 0 4 5 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram67_right : Option (Grid 11) := box36647_3_gram67_rightRows.map Grid.ofRows
private theorem box36647_3_gram67_right_eq : splitChild? row36647Orientation.signs box36647_3_gram65_right 0 0 4 5 (67299320061414) true = box36647_3_gram67_right := by decide +kernel

private def box36647_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram67_left.bind (run row36647Orientation.signs 7 0x6542425121a64265619491546152))).map Grid.toRows)
private def box36647_3_gram68_run0 : Option (Grid 11) := box36647_3_gram68_run0Rows.map Grid.ofRows
private theorem box36647_3_gram68_run0_eq : (box36647_3_gram67_left.bind (run row36647Orientation.signs 7 0x6542425121a64265619491546152)) = box36647_3_gram68_run0 := by decide +kernel

private theorem box36647_3_gram68_run : box36647_3_gram67_left.bind (run row36647Orientation.signs 7 0x6542425121a64265619491546152) = box36647_3_gram68_run0 :=
  box36647_3_gram68_run0_eq

def box36647_3_gram68 : Tree 11 := .close 7 0x6542425121a64265619491546152
private theorem box36647_3_gram68_checked : box36647_3_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram67_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram68_run (by decide +kernel)

private def box36647_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram67_right.bind (run row36647Orientation.signs 7 0x64526542425121a6619491546152))).map Grid.toRows)
private def box36647_3_gram69_run0 : Option (Grid 11) := box36647_3_gram69_run0Rows.map Grid.ofRows
private theorem box36647_3_gram69_run0_eq : (box36647_3_gram67_right.bind (run row36647Orientation.signs 7 0x64526542425121a6619491546152)) = box36647_3_gram69_run0 := by decide +kernel

private theorem box36647_3_gram69_run : box36647_3_gram67_right.bind (run row36647Orientation.signs 7 0x64526542425121a6619491546152) = box36647_3_gram69_run0 :=
  box36647_3_gram69_run0_eq

def box36647_3_gram69 : Tree 11 := .close 7 0x64526542425121a6619491546152
private theorem box36647_3_gram69_checked : box36647_3_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram67_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram69_run (by decide +kernel)

def box36647_3_gram67 : Tree 11 := .split 0 0x0 4 5 (67299320061414) box36647_3_gram68 box36647_3_gram69
private theorem box36647_3_gram67_checked : box36647_3_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram65_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram67_run box36647_3_gram67_left_eq box36647_3_gram67_right_eq box36647_3_gram68_checked box36647_3_gram69_checked

def box36647_3_gram65 : Tree 11 := .split 2 0x42a69564 5 6 (41571745234831) box36647_3_gram66 box36647_3_gram67
private theorem box36647_3_gram65_checked : box36647_3_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram65_run box36647_3_gram65_left_eq box36647_3_gram65_right_eq box36647_3_gram66_checked box36647_3_gram67_checked

def box36647_3_gram39 : Tree 11 := .split 0 0x0 4 6 (-144482044541166) box36647_3_gram40 box36647_3_gram65
theorem box36647_3_gram39_checked : box36647_3_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram39_run box36647_3_gram39_left_eq box36647_3_gram39_right_eq box36647_3_gram40_checked box36647_3_gram65_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
