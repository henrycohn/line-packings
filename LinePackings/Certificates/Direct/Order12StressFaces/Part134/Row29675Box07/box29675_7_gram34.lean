module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.Bounds

/-! # Gram checks for row 29675 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram4_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_7_gram34_run0 : Option (Grid 12) := box29675_7_gram34_run0Rows.map Grid.ofRows
private theorem box29675_7_gram34_run0_eq : (box29675_7_gram4_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_7_gram34_run0 := by decide +kernel

private theorem box29675_7_gram34_run : box29675_7_gram4_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_7_gram34_run0 :=
  box29675_7_gram34_run0_eq

private def box29675_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram34_run0 0 0 1 8 (-67545793703079) false).map Grid.toRows)
private def box29675_7_gram34_left : Option (Grid 12) := box29675_7_gram34_leftRows.map Grid.ofRows
private theorem box29675_7_gram34_left_eq : splitChild? row29675Orientation.signs box29675_7_gram34_run0 0 0 1 8 (-67545793703079) false = box29675_7_gram34_left := by decide +kernel

private def box29675_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram34_run0 0 0 1 8 (-67545793703079) true).map Grid.toRows)
private def box29675_7_gram34_right : Option (Grid 12) := box29675_7_gram34_rightRows.map Grid.ofRows
private theorem box29675_7_gram34_right_eq : splitChild? row29675Orientation.signs box29675_7_gram34_run0 0 0 1 8 (-67545793703079) true = box29675_7_gram34_right := by decide +kernel

private def box29675_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081))).map Grid.toRows)
private def box29675_7_gram35_run0 : Option (Grid 12) := box29675_7_gram35_run0Rows.map Grid.ofRows
private theorem box29675_7_gram35_run0_eq : (box29675_7_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081)) = box29675_7_gram35_run0 := by decide +kernel

private theorem box29675_7_gram35_run : box29675_7_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081) = box29675_7_gram35_run0 :=
  box29675_7_gram35_run0_eq

private def box29675_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram35_run0 0 0 0 8 (160306529610061) false).map Grid.toRows)
private def box29675_7_gram35_left : Option (Grid 12) := box29675_7_gram35_leftRows.map Grid.ofRows
private theorem box29675_7_gram35_left_eq : splitChild? row29675Orientation.signs box29675_7_gram35_run0 0 0 0 8 (160306529610061) false = box29675_7_gram35_left := by decide +kernel

private def box29675_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram35_run0 0 0 0 8 (160306529610061) true).map Grid.toRows)
private def box29675_7_gram35_right : Option (Grid 12) := box29675_7_gram35_rightRows.map Grid.ofRows
private theorem box29675_7_gram35_right_eq : splitChild? row29675Orientation.signs box29675_7_gram35_run0 0 0 0 8 (160306529610061) true = box29675_7_gram35_right := by decide +kernel

private theorem box29675_7_gram36_run : box29675_7_gram35_left.bind (run row29675Orientation.signs 0 0x0) = box29675_7_gram35_left :=
  run_from_zero row29675Orientation.signs 0 box29675_7_gram35_left

private def box29675_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram35_left 0 0 1 8 (-90745389818229) false).map Grid.toRows)
private def box29675_7_gram36_left : Option (Grid 12) := box29675_7_gram36_leftRows.map Grid.ofRows
private theorem box29675_7_gram36_left_eq : splitChild? row29675Orientation.signs box29675_7_gram35_left 0 0 1 8 (-90745389818229) false = box29675_7_gram36_left := by decide +kernel

private def box29675_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram35_left 0 0 1 8 (-90745389818229) true).map Grid.toRows)
private def box29675_7_gram36_right : Option (Grid 12) := box29675_7_gram36_rightRows.map Grid.ofRows
private theorem box29675_7_gram36_right_eq : splitChild? row29675Orientation.signs box29675_7_gram35_left 0 0 1 8 (-90745389818229) true = box29675_7_gram36_right := by decide +kernel

private def box29675_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram36_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_7_gram37_run0 : Option (Grid 12) := box29675_7_gram37_run0Rows.map Grid.ofRows
private theorem box29675_7_gram37_run0_eq : (box29675_7_gram36_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_7_gram37_run0 := by decide +kernel

private theorem box29675_7_gram37_run : box29675_7_gram36_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_7_gram37_run0 :=
  box29675_7_gram37_run0_eq

def box29675_7_gram37 : Tree 12 := .close 1 0x8210
private theorem box29675_7_gram37_checked : box29675_7_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram37_run (by decide +kernel)

private def box29675_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram36_right.bind (run row29675Orientation.signs 2 0x95415481))).map Grid.toRows)
private def box29675_7_gram38_run0 : Option (Grid 12) := box29675_7_gram38_run0Rows.map Grid.ofRows
private theorem box29675_7_gram38_run0_eq : (box29675_7_gram36_right.bind (run row29675Orientation.signs 2 0x95415481)) = box29675_7_gram38_run0 := by decide +kernel

private theorem box29675_7_gram38_run : box29675_7_gram36_right.bind (run row29675Orientation.signs 2 0x95415481) = box29675_7_gram38_run0 :=
  box29675_7_gram38_run0_eq

private def box29675_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram38_run0 0 0 0 8 (137844810569053) false).map Grid.toRows)
private def box29675_7_gram38_left : Option (Grid 12) := box29675_7_gram38_leftRows.map Grid.ofRows
private theorem box29675_7_gram38_left_eq : splitChild? row29675Orientation.signs box29675_7_gram38_run0 0 0 0 8 (137844810569053) false = box29675_7_gram38_left := by decide +kernel

private def box29675_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram38_run0 0 0 0 8 (137844810569053) true).map Grid.toRows)
private def box29675_7_gram38_right : Option (Grid 12) := box29675_7_gram38_rightRows.map Grid.ofRows
private theorem box29675_7_gram38_right_eq : splitChild? row29675Orientation.signs box29675_7_gram38_run0 0 0 0 8 (137844810569053) true = box29675_7_gram38_right := by decide +kernel

private def box29675_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram38_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_7_gram39_run0 : Option (Grid 12) := box29675_7_gram39_run0Rows.map Grid.ofRows
private theorem box29675_7_gram39_run0_eq : (box29675_7_gram38_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_7_gram39_run0 := by decide +kernel

private theorem box29675_7_gram39_run : box29675_7_gram38_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_7_gram39_run0 :=
  box29675_7_gram39_run0_eq

private def box29675_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram39_run0 0 0 1 8 (-79145591760654) false).map Grid.toRows)
private def box29675_7_gram39_left : Option (Grid 12) := box29675_7_gram39_leftRows.map Grid.ofRows
private theorem box29675_7_gram39_left_eq : splitChild? row29675Orientation.signs box29675_7_gram39_run0 0 0 1 8 (-79145591760654) false = box29675_7_gram39_left := by decide +kernel

private def box29675_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram39_run0 0 0 1 8 (-79145591760654) true).map Grid.toRows)
private def box29675_7_gram39_right : Option (Grid 12) := box29675_7_gram39_rightRows.map Grid.ofRows
private theorem box29675_7_gram39_right_eq : splitChild? row29675Orientation.signs box29675_7_gram39_run0 0 0 1 8 (-79145591760654) true = box29675_7_gram39_right := by decide +kernel

private def box29675_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram39_left.bind (run row29675Orientation.signs 6 0x4350b485b891548190815081))).map Grid.toRows)
private def box29675_7_gram40_run0 : Option (Grid 12) := box29675_7_gram40_run0Rows.map Grid.ofRows
private theorem box29675_7_gram40_run0_eq : (box29675_7_gram39_left.bind (run row29675Orientation.signs 6 0x4350b485b891548190815081)) = box29675_7_gram40_run0 := by decide +kernel

private theorem box29675_7_gram40_run : box29675_7_gram39_left.bind (run row29675Orientation.signs 6 0x4350b485b891548190815081) = box29675_7_gram40_run0 :=
  box29675_7_gram40_run0_eq

private def box29675_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram40_run0 0 0 0 8 (126613951048549) false).map Grid.toRows)
private def box29675_7_gram40_left : Option (Grid 12) := box29675_7_gram40_leftRows.map Grid.ofRows
private theorem box29675_7_gram40_left_eq : splitChild? row29675Orientation.signs box29675_7_gram40_run0 0 0 0 8 (126613951048549) false = box29675_7_gram40_left := by decide +kernel

private def box29675_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram40_run0 0 0 0 8 (126613951048549) true).map Grid.toRows)
private def box29675_7_gram40_right : Option (Grid 12) := box29675_7_gram40_rightRows.map Grid.ofRows
private theorem box29675_7_gram40_right_eq : splitChild? row29675Orientation.signs box29675_7_gram40_run0 0 0 0 8 (126613951048549) true = box29675_7_gram40_right := by decide +kernel

private def box29675_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram40_left.bind (run row29675Orientation.signs 12 0xba407184a4708740b0944031618360826532438132808310))).map Grid.toRows)
private def box29675_7_gram41_run0 : Option (Grid 12) := box29675_7_gram41_run0Rows.map Grid.ofRows
private theorem box29675_7_gram41_run0_eq : (box29675_7_gram40_left.bind (run row29675Orientation.signs 12 0xba407184a4708740b0944031618360826532438132808310)) = box29675_7_gram41_run0 := by decide +kernel

private theorem box29675_7_gram41_run : box29675_7_gram40_left.bind (run row29675Orientation.signs 12 0xba407184a4708740b0944031618360826532438132808310) = box29675_7_gram41_run0 :=
  box29675_7_gram41_run0_eq

private def box29675_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram41_run0 0 0 1 8 (-84945490789442) false).map Grid.toRows)
private def box29675_7_gram41_left : Option (Grid 12) := box29675_7_gram41_leftRows.map Grid.ofRows
private theorem box29675_7_gram41_left_eq : splitChild? row29675Orientation.signs box29675_7_gram41_run0 0 0 1 8 (-84945490789442) false = box29675_7_gram41_left := by decide +kernel

private def box29675_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram41_run0 0 0 1 8 (-84945490789442) true).map Grid.toRows)
private def box29675_7_gram41_right : Option (Grid 12) := box29675_7_gram41_rightRows.map Grid.ofRows
private theorem box29675_7_gram41_right_eq : splitChild? row29675Orientation.signs box29675_7_gram41_run0 0 0 1 8 (-84945490789442) true = box29675_7_gram41_right := by decide +kernel

private def box29675_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram41_left.bind (run row29675Orientation.signs 25 0xb4a0a470b450ba40b075b094b78150414031b4a07540b7a6b485b185b0947584b89176819481548143819081508161808310))).map Grid.toRows)
private def box29675_7_gram42_run0 : Option (Grid 12) := box29675_7_gram42_run0Rows.map Grid.ofRows
private theorem box29675_7_gram42_run0_eq : (box29675_7_gram41_left.bind (run row29675Orientation.signs 25 0xb4a0a470b450ba40b075b094b78150414031b4a07540b7a6b485b185b0947584b89176819481548143819081508161808310)) = box29675_7_gram42_run0 := by decide +kernel

private theorem box29675_7_gram42_run : box29675_7_gram41_left.bind (run row29675Orientation.signs 25 0xb4a0a470b450ba40b075b094b78150414031b4a07540b7a6b485b185b0947584b89176819481548143819081508161808310) = box29675_7_gram42_run0 :=
  box29675_7_gram42_run0_eq

def box29675_7_gram42 : Tree 12 := .close 25 0xb4a0a470b450ba40b075b094b78150414031b4a07540b7a6b485b185b0947584b89176819481548143819081508161808310
private theorem box29675_7_gram42_checked : box29675_7_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram42_run (by decide +kernel)

private def box29675_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram41_right.bind (run row29675Orientation.signs 32 0x95b7b7a6ba6497a376a26481645175a065a764a7a5b673a5a2756184657275a0b4a0a450ba4064a7a5b66572768175a0a450a5b66184657264729781768175a0735075406187a5b67184a2536572643276814280a47097408740b09497a3a9535341403173504250a5406187a5b6b48575847681958194815481438150816180))).map Grid.toRows)
private def box29675_7_gram43_run0 : Option (Grid 12) := box29675_7_gram43_run0Rows.map Grid.ofRows
private theorem box29675_7_gram43_run0_eq : (box29675_7_gram41_right.bind (run row29675Orientation.signs 32 0x95b7b7a6ba6497a376a26481645175a065a764a7a5b673a5a2756184657275a0b4a0a450ba4064a7a5b66572768175a0a450a5b66184657264729781768175a0735075406187a5b67184a2536572643276814280a47097408740b09497a3a9535341403173504250a5406187a5b6b48575847681958194815481438150816180)) = box29675_7_gram43_run0 := by decide +kernel

private def box29675_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram43_run0.bind (run row29675Orientation.signs 32 0x95b7b7a6ba6497a376a26481645175a065a764a7a5b673a5a2756184657275a0b4a0a450ba4064a7a5b66572768175a0a450a5b66184657264729781768175a0))).map Grid.toRows)
private def box29675_7_gram43_run32 : Option (Grid 12) := box29675_7_gram43_run32Rows.map Grid.ofRows
private theorem box29675_7_gram43_run32_eq : (box29675_7_gram43_run0.bind (run row29675Orientation.signs 32 0x95b7b7a6ba6497a376a26481645175a065a764a7a5b673a5a2756184657275a0b4a0a450ba4064a7a5b66572768175a0a450a5b66184657264729781768175a0)) = box29675_7_gram43_run32 := by decide +kernel

private theorem box29675_7_gram43_run : box29675_7_gram41_right.bind (run row29675Orientation.signs 64 0x95b7b7a6ba6497a376a26481645175a065a764a7a5b673a5a2756184657275a0b4a0a450ba4064a7a5b66572768175a0a450a5b66184657264729781768175a0735075406187a5b67184a2536572643276814280a47097408740b09497a3a9535341403173504250a5406187a5b6b48575847681958194815481438150816180) = box29675_7_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 32 0x95b7b7a6ba6497a376a26481645175a065a764a7a5b673a5a2756184657275a0b4a0a450ba4064a7a5b66572768175a0a450a5b66184657264729781768175a0735075406187a5b67184a2536572643276814280a47097408740b09497a3a9535341403173504250a5406187a5b6b48575847681958194815481438150816180 box29675_7_gram43_run0_eq (box29675_7_gram43_run32_eq)

def box29675_7_gram43 : Tree 12 := .close 64 0x95b7b7a6ba6497a376a26481645175a065a764a7a5b673a5a2756184657275a0b4a0a450ba4064a7a5b66572768175a0a450a5b66184657264729781768175a0735075406187a5b67184a2536572643276814280a47097408740b09497a3a9535341403173504250a5406187a5b6b48575847681958194815481438150816180
private theorem box29675_7_gram43_checked : box29675_7_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram43_run (by decide +kernel)

def box29675_7_gram41 : Tree 12 := .split 12 0xba407184a4708740b0944031618360826532438132808310 1 8 (-84945490789442) box29675_7_gram42 box29675_7_gram43
private theorem box29675_7_gram41_checked : box29675_7_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram41_run box29675_7_gram41_left_eq box29675_7_gram41_right_eq box29675_7_gram42_checked box29675_7_gram43_checked

private def box29675_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram40_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_7_gram44_run0 : Option (Grid 12) := box29675_7_gram44_run0Rows.map Grid.ofRows
private theorem box29675_7_gram44_run0_eq : (box29675_7_gram40_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_7_gram44_run0 := by decide +kernel

private theorem box29675_7_gram44_run : box29675_7_gram40_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_7_gram44_run0 :=
  box29675_7_gram44_run0_eq

def box29675_7_gram44 : Tree 12 := .close 1 0x8210
private theorem box29675_7_gram44_checked : box29675_7_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram44_run (by decide +kernel)

def box29675_7_gram40 : Tree 12 := .split 6 0x4350b485b891548190815081 0 8 (126613951048549) box29675_7_gram41 box29675_7_gram44
private theorem box29675_7_gram40_checked : box29675_7_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram40_run box29675_7_gram40_left_eq box29675_7_gram40_right_eq box29675_7_gram41_checked box29675_7_gram44_checked

private def box29675_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram39_right.bind (run row29675Orientation.signs 4 0x4350b48554815081))).map Grid.toRows)
private def box29675_7_gram45_run0 : Option (Grid 12) := box29675_7_gram45_run0Rows.map Grid.ofRows
private theorem box29675_7_gram45_run0_eq : (box29675_7_gram39_right.bind (run row29675Orientation.signs 4 0x4350b48554815081)) = box29675_7_gram45_run0 := by decide +kernel

private theorem box29675_7_gram45_run : box29675_7_gram39_right.bind (run row29675Orientation.signs 4 0x4350b48554815081) = box29675_7_gram45_run0 :=
  box29675_7_gram45_run0_eq

private def box29675_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram45_run0 0 0 0 8 (126613951048549) false).map Grid.toRows)
private def box29675_7_gram45_left : Option (Grid 12) := box29675_7_gram45_leftRows.map Grid.ofRows
private theorem box29675_7_gram45_left_eq : splitChild? row29675Orientation.signs box29675_7_gram45_run0 0 0 0 8 (126613951048549) false = box29675_7_gram45_left := by decide +kernel

private def box29675_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram45_run0 0 0 0 8 (126613951048549) true).map Grid.toRows)
private def box29675_7_gram45_right : Option (Grid 12) := box29675_7_gram45_rightRows.map Grid.ofRows
private theorem box29675_7_gram45_right_eq : splitChild? row29675Orientation.signs box29675_7_gram45_run0 0 0 0 8 (126613951048549) true = box29675_7_gram45_right := by decide +kernel

private def box29675_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram45_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_7_gram46_run0 : Option (Grid 12) := box29675_7_gram46_run0Rows.map Grid.ofRows
private theorem box29675_7_gram46_run0_eq : (box29675_7_gram45_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_7_gram46_run0 := by decide +kernel

private theorem box29675_7_gram46_run : box29675_7_gram45_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_7_gram46_run0 :=
  box29675_7_gram46_run0_eq

private def box29675_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram46_run0 0 0 1 8 (-73345692731867) false).map Grid.toRows)
private def box29675_7_gram46_left : Option (Grid 12) := box29675_7_gram46_leftRows.map Grid.ofRows
private theorem box29675_7_gram46_left_eq : splitChild? row29675Orientation.signs box29675_7_gram46_run0 0 0 1 8 (-73345692731867) false = box29675_7_gram46_left := by decide +kernel

private def box29675_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram46_run0 0 0 1 8 (-73345692731867) true).map Grid.toRows)
private def box29675_7_gram46_right : Option (Grid 12) := box29675_7_gram46_rightRows.map Grid.ofRows
private theorem box29675_7_gram46_right_eq : splitChild? row29675Orientation.signs box29675_7_gram46_run0 0 0 1 8 (-73345692731867) true = box29675_7_gram46_right := by decide +kernel

private def box29675_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram46_left.bind (run row29675Orientation.signs 18 0xba40a940a4704250a8414031b485b185b0947584a143b891948154814381908150818310))).map Grid.toRows)
private def box29675_7_gram47_run0 : Option (Grid 12) := box29675_7_gram47_run0Rows.map Grid.ofRows
private theorem box29675_7_gram47_run0_eq : (box29675_7_gram46_left.bind (run row29675Orientation.signs 18 0xba40a940a4704250a8414031b485b185b0947584a143b891948154814381908150818310)) = box29675_7_gram47_run0 := by decide +kernel

private theorem box29675_7_gram47_run : box29675_7_gram46_left.bind (run row29675Orientation.signs 18 0xba40a940a4704250a8414031b485b185b0947584a143b891948154814381908150818310) = box29675_7_gram47_run0 :=
  box29675_7_gram47_run0_eq

private def box29675_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram47_run0 0 0 0 8 (120998521288297) false).map Grid.toRows)
private def box29675_7_gram47_left : Option (Grid 12) := box29675_7_gram47_leftRows.map Grid.ofRows
private theorem box29675_7_gram47_left_eq : splitChild? row29675Orientation.signs box29675_7_gram47_run0 0 0 0 8 (120998521288297) false = box29675_7_gram47_left := by decide +kernel

private def box29675_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram47_run0 0 0 0 8 (120998521288297) true).map Grid.toRows)
private def box29675_7_gram47_right : Option (Grid 12) := box29675_7_gram47_rightRows.map Grid.ofRows
private theorem box29675_7_gram47_right_eq : splitChild? row29675Orientation.signs box29675_7_gram47_run0 0 0 0 8 (120998521288297) true = box29675_7_gram47_right := by decide +kernel

private def box29675_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram47_left.bind (run row29675Orientation.signs 28 0xb075b0a4b0947584b781b7a087a075a0a470ba50b450a8408740a540a5b6b7a6b09471845084a893a0936583908365724081768087408310))).map Grid.toRows)
private def box29675_7_gram48_run0 : Option (Grid 12) := box29675_7_gram48_run0Rows.map Grid.ofRows
private theorem box29675_7_gram48_run0_eq : (box29675_7_gram47_left.bind (run row29675Orientation.signs 28 0xb075b0a4b0947584b781b7a087a075a0a470ba50b450a8408740a540a5b6b7a6b09471845084a893a0936583908365724081768087408310)) = box29675_7_gram48_run0 := by decide +kernel

private theorem box29675_7_gram48_run : box29675_7_gram47_left.bind (run row29675Orientation.signs 28 0xb075b0a4b0947584b781b7a087a075a0a470ba50b450a8408740a540a5b6b7a6b09471845084a893a0936583908365724081768087408310) = box29675_7_gram48_run0 :=
  box29675_7_gram48_run0_eq

def box29675_7_gram48 : Tree 12 := .close 28 0xb075b0a4b0947584b781b7a087a075a0a470ba50b450a8408740a540a5b6b7a6b09471845084a893a0936583908365724081768087408310
private theorem box29675_7_gram48_checked : box29675_7_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram48_run (by decide +kernel)

private def box29675_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram47_right.bind (run row29675Orientation.signs 32 0x8274875475a3735275a0a5b652b673a5b2a5a275a253657275a0ba40a540a5b6b094657275a076804280a4708740a5407540a5b6657253414031768087407584708265326032438190815081328087408310))).map Grid.toRows)
private def box29675_7_gram49_run0 : Option (Grid 12) := box29675_7_gram49_run0Rows.map Grid.ofRows
private theorem box29675_7_gram49_run0_eq : (box29675_7_gram47_right.bind (run row29675Orientation.signs 32 0x8274875475a3735275a0a5b652b673a5b2a5a275a253657275a0ba40a540a5b6b094657275a076804280a4708740a5407540a5b6657253414031768087407584708265326032438190815081328087408310)) = box29675_7_gram49_run0 := by decide +kernel

private def box29675_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram49_run0.bind (run row29675Orientation.signs 9 0x8274875475a3735275a0a5b652b673a5b2a5))).map Grid.toRows)
private def box29675_7_gram49_run32 : Option (Grid 12) := box29675_7_gram49_run32Rows.map Grid.ofRows
private theorem box29675_7_gram49_run32_eq : (box29675_7_gram49_run0.bind (run row29675Orientation.signs 9 0x8274875475a3735275a0a5b652b673a5b2a5)) = box29675_7_gram49_run32 := by decide +kernel

private theorem box29675_7_gram49_run : box29675_7_gram47_right.bind (run row29675Orientation.signs 41 0x8274875475a3735275a0a5b652b673a5b2a5a275a253657275a0ba40a540a5b6b094657275a076804280a4708740a5407540a5b6657253414031768087407584708265326032438190815081328087408310) = box29675_7_gram49_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0x8274875475a3735275a0a5b652b673a5b2a5a275a253657275a0ba40a540a5b6b094657275a076804280a4708740a5407540a5b6657253414031768087407584708265326032438190815081328087408310 box29675_7_gram49_run0_eq (box29675_7_gram49_run32_eq)

def box29675_7_gram49 : Tree 12 := .close 41 0x8274875475a3735275a0a5b652b673a5b2a5a275a253657275a0ba40a540a5b6b094657275a076804280a4708740a5407540a5b6657253414031768087407584708265326032438190815081328087408310
private theorem box29675_7_gram49_checked : box29675_7_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram49_run (by decide +kernel)

def box29675_7_gram47 : Tree 12 := .split 18 0xba40a940a4704250a8414031b485b185b0947584a143b891948154814381908150818310 0 8 (120998521288297) box29675_7_gram48 box29675_7_gram49
private theorem box29675_7_gram47_checked : box29675_7_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram47_run box29675_7_gram47_left_eq box29675_7_gram47_right_eq box29675_7_gram48_checked box29675_7_gram49_checked

private def box29675_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram46_right.bind (run row29675Orientation.signs 32 0x52b6b27575a0b750a5b6b7a66572b78175a0ba40a540a5b6b09475847184b754a09365727680ba40a9408740754040814031b895b485b094758490836532958154814381508132808310))).map Grid.toRows)
private def box29675_7_gram50_run0 : Option (Grid 12) := box29675_7_gram50_run0Rows.map Grid.ofRows
private theorem box29675_7_gram50_run0_eq : (box29675_7_gram46_right.bind (run row29675Orientation.signs 32 0x52b6b27575a0b750a5b6b7a66572b78175a0ba40a540a5b6b09475847184b754a09365727680ba40a9408740754040814031b895b485b094758490836532958154814381508132808310)) = box29675_7_gram50_run0 := by decide +kernel

private def box29675_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram50_run0.bind (run row29675Orientation.signs 5 0x52b6b27575a0b750a5b6))).map Grid.toRows)
private def box29675_7_gram50_run32 : Option (Grid 12) := box29675_7_gram50_run32Rows.map Grid.ofRows
private theorem box29675_7_gram50_run32_eq : (box29675_7_gram50_run0.bind (run row29675Orientation.signs 5 0x52b6b27575a0b750a5b6)) = box29675_7_gram50_run32 := by decide +kernel

private theorem box29675_7_gram50_run : box29675_7_gram46_right.bind (run row29675Orientation.signs 37 0x52b6b27575a0b750a5b6b7a66572b78175a0ba40a540a5b6b09475847184b754a09365727680ba40a9408740754040814031b895b485b094758490836532958154814381508132808310) = box29675_7_gram50_run32 :=
  run_from_eq row29675Orientation.signs 32 5 0x52b6b27575a0b750a5b6b7a66572b78175a0ba40a540a5b6b09475847184b754a09365727680ba40a9408740754040814031b895b485b094758490836532958154814381508132808310 box29675_7_gram50_run0_eq (box29675_7_gram50_run32_eq)

def box29675_7_gram50 : Tree 12 := .close 37 0x52b6b27575a0b750a5b6b7a66572b78175a0ba40a540a5b6b09475847184b754a09365727680ba40a9408740754040814031b895b485b094758490836532958154814381508132808310
private theorem box29675_7_gram50_checked : box29675_7_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram50_run (by decide +kernel)

def box29675_7_gram46 : Tree 12 := .split 1 0x6082 1 8 (-73345692731867) box29675_7_gram47 box29675_7_gram50
private theorem box29675_7_gram46_checked : box29675_7_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram46_run box29675_7_gram46_left_eq box29675_7_gram46_right_eq box29675_7_gram47_checked box29675_7_gram50_checked

private def box29675_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram45_right.bind (run row29675Orientation.signs 8 0x5341a470403170824381908187408310))).map Grid.toRows)
private def box29675_7_gram51_run0 : Option (Grid 12) := box29675_7_gram51_run0Rows.map Grid.ofRows
private theorem box29675_7_gram51_run0_eq : (box29675_7_gram45_right.bind (run row29675Orientation.signs 8 0x5341a470403170824381908187408310)) = box29675_7_gram51_run0 := by decide +kernel

private theorem box29675_7_gram51_run : box29675_7_gram45_right.bind (run row29675Orientation.signs 8 0x5341a470403170824381908187408310) = box29675_7_gram51_run0 :=
  box29675_7_gram51_run0_eq

private def box29675_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram51_run0 0 0 1 8 (-73345692731867) false).map Grid.toRows)
private def box29675_7_gram51_left : Option (Grid 12) := box29675_7_gram51_leftRows.map Grid.ofRows
private theorem box29675_7_gram51_left_eq : splitChild? row29675Orientation.signs box29675_7_gram51_run0 0 0 1 8 (-73345692731867) false = box29675_7_gram51_left := by decide +kernel

private def box29675_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram51_run0 0 0 1 8 (-73345692731867) true).map Grid.toRows)
private def box29675_7_gram51_right : Option (Grid 12) := box29675_7_gram51_rightRows.map Grid.ofRows
private theorem box29675_7_gram51_right_eq : splitChild? row29675Orientation.signs box29675_7_gram51_run0 0 0 1 8 (-73345692731867) true = box29675_7_gram51_right := by decide +kernel

private def box29675_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram51_left.bind (run row29675Orientation.signs 26 0xa0b5b075b094b470b740a540a5b6b7a6b094657276324031b4a07350ba407540b485b094b8919481548143819081508132808310))).map Grid.toRows)
private def box29675_7_gram52_run0 : Option (Grid 12) := box29675_7_gram52_run0Rows.map Grid.ofRows
private theorem box29675_7_gram52_run0_eq : (box29675_7_gram51_left.bind (run row29675Orientation.signs 26 0xa0b5b075b094b470b740a540a5b6b7a6b094657276324031b4a07350ba407540b485b094b8919481548143819081508132808310)) = box29675_7_gram52_run0 := by decide +kernel

private theorem box29675_7_gram52_run : box29675_7_gram51_left.bind (run row29675Orientation.signs 26 0xa0b5b075b094b470b740a540a5b6b7a6b094657276324031b4a07350ba407540b485b094b8919481548143819081508132808310) = box29675_7_gram52_run0 :=
  box29675_7_gram52_run0_eq

def box29675_7_gram52 : Tree 12 := .close 26 0xa0b5b075b094b470b740a540a5b6b7a6b094657276324031b4a07350ba407540b485b094b8919481548143819081508132808310
private theorem box29675_7_gram52_checked : box29675_7_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram52_run (by decide +kernel)

private def box29675_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram51_right.bind (run row29675Orientation.signs 15 0xa540a5b6b7547350ba4075404031b895b485b09475849581548143815081))).map Grid.toRows)
private def box29675_7_gram53_run0 : Option (Grid 12) := box29675_7_gram53_run0Rows.map Grid.ofRows
private theorem box29675_7_gram53_run0_eq : (box29675_7_gram51_right.bind (run row29675Orientation.signs 15 0xa540a5b6b7547350ba4075404031b895b485b09475849581548143815081)) = box29675_7_gram53_run0 := by decide +kernel

private theorem box29675_7_gram53_run : box29675_7_gram51_right.bind (run row29675Orientation.signs 15 0xa540a5b6b7547350ba4075404031b895b485b09475849581548143815081) = box29675_7_gram53_run0 :=
  box29675_7_gram53_run0_eq

private def box29675_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram53_run0 0 0 0 8 (132229380808801) false).map Grid.toRows)
private def box29675_7_gram53_left : Option (Grid 12) := box29675_7_gram53_leftRows.map Grid.ofRows
private theorem box29675_7_gram53_left_eq : splitChild? row29675Orientation.signs box29675_7_gram53_run0 0 0 0 8 (132229380808801) false = box29675_7_gram53_left := by decide +kernel

private def box29675_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram53_run0 0 0 0 8 (132229380808801) true).map Grid.toRows)
private def box29675_7_gram53_right : Option (Grid 12) := box29675_7_gram53_rightRows.map Grid.ofRows
private theorem box29675_7_gram53_right_eq : splitChild? row29675Orientation.signs box29675_7_gram53_run0 0 0 0 8 (132229380808801) true = box29675_7_gram53_right := by decide +kernel

private def box29675_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram53_left.bind (run row29675Orientation.signs 32 0x519895b7b7a676a576a2978175a0b7508740a5407540a5b6a27597a3a953a2536572b781403175a07680a450a5b6718465726532603243817680328087408310))).map Grid.toRows)
private def box29675_7_gram54_run0 : Option (Grid 12) := box29675_7_gram54_run0Rows.map Grid.ofRows
private theorem box29675_7_gram54_run0_eq : (box29675_7_gram53_left.bind (run row29675Orientation.signs 32 0x519895b7b7a676a576a2978175a0b7508740a5407540a5b6a27597a3a953a2536572b781403175a07680a450a5b6718465726532603243817680328087408310)) = box29675_7_gram54_run0 := by decide +kernel

private theorem box29675_7_gram54_run : box29675_7_gram53_left.bind (run row29675Orientation.signs 32 0x519895b7b7a676a576a2978175a0b7508740a5407540a5b6a27597a3a953a2536572b781403175a07680a450a5b6718465726532603243817680328087408310) = box29675_7_gram54_run0 :=
  box29675_7_gram54_run0_eq

def box29675_7_gram54 : Tree 12 := .close 32 0x519895b7b7a676a576a2978175a0b7508740a5407540a5b6a27597a3a953a2536572b781403175a07680a450a5b6718465726532603243817680328087408310
private theorem box29675_7_gram54_checked : box29675_7_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram54_run (by decide +kernel)

private def box29675_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram53_right.bind (run row29675Orientation.signs 21 0xa0b5b075b094403175a0a570b470b750a5b6b7a6b0947082657276326532438190815081328087408310))).map Grid.toRows)
private def box29675_7_gram55_run0 : Option (Grid 12) := box29675_7_gram55_run0Rows.map Grid.ofRows
private theorem box29675_7_gram55_run0_eq : (box29675_7_gram53_right.bind (run row29675Orientation.signs 21 0xa0b5b075b094403175a0a570b470b750a5b6b7a6b0947082657276326532438190815081328087408310)) = box29675_7_gram55_run0 := by decide +kernel

private theorem box29675_7_gram55_run : box29675_7_gram53_right.bind (run row29675Orientation.signs 21 0xa0b5b075b094403175a0a570b470b750a5b6b7a6b0947082657276326532438190815081328087408310) = box29675_7_gram55_run0 :=
  box29675_7_gram55_run0_eq

def box29675_7_gram55 : Tree 12 := .close 21 0xa0b5b075b094403175a0a570b470b750a5b6b7a6b0947082657276326532438190815081328087408310
private theorem box29675_7_gram55_checked : box29675_7_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram55_run (by decide +kernel)

def box29675_7_gram53 : Tree 12 := .split 15 0xa540a5b6b7547350ba4075404031b895b485b09475849581548143815081 0 8 (132229380808801) box29675_7_gram54 box29675_7_gram55
private theorem box29675_7_gram53_checked : box29675_7_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram53_run box29675_7_gram53_left_eq box29675_7_gram53_right_eq box29675_7_gram54_checked box29675_7_gram55_checked

def box29675_7_gram51 : Tree 12 := .split 8 0x5341a470403170824381908187408310 1 8 (-73345692731867) box29675_7_gram52 box29675_7_gram53
private theorem box29675_7_gram51_checked : box29675_7_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram51_run box29675_7_gram51_left_eq box29675_7_gram51_right_eq box29675_7_gram52_checked box29675_7_gram53_checked

def box29675_7_gram45 : Tree 12 := .split 4 0x4350b48554815081 0 8 (126613951048549) box29675_7_gram46 box29675_7_gram51
private theorem box29675_7_gram45_checked : box29675_7_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram45_run box29675_7_gram45_left_eq box29675_7_gram45_right_eq box29675_7_gram46_checked box29675_7_gram51_checked

def box29675_7_gram39 : Tree 12 := .split 1 0x6082 1 8 (-79145591760654) box29675_7_gram40 box29675_7_gram45
private theorem box29675_7_gram39_checked : box29675_7_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram39_run box29675_7_gram39_left_eq box29675_7_gram39_right_eq box29675_7_gram40_checked box29675_7_gram45_checked

private def box29675_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram38_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_7_gram56_run0 : Option (Grid 12) := box29675_7_gram56_run0Rows.map Grid.ofRows
private theorem box29675_7_gram56_run0_eq : (box29675_7_gram38_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_7_gram56_run0 := by decide +kernel

private theorem box29675_7_gram56_run : box29675_7_gram38_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_7_gram56_run0 :=
  box29675_7_gram56_run0_eq

def box29675_7_gram56 : Tree 12 := .close 1 0x8210
private theorem box29675_7_gram56_checked : box29675_7_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram56_run (by decide +kernel)

def box29675_7_gram38 : Tree 12 := .split 2 0x95415481 0 8 (137844810569053) box29675_7_gram39 box29675_7_gram56
private theorem box29675_7_gram38_checked : box29675_7_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram38_run box29675_7_gram38_left_eq box29675_7_gram38_right_eq box29675_7_gram39_checked box29675_7_gram56_checked

def box29675_7_gram36 : Tree 12 := .split 0 0x0 1 8 (-90745389818229) box29675_7_gram37 box29675_7_gram38
private theorem box29675_7_gram36_checked : box29675_7_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram36_run box29675_7_gram36_left_eq box29675_7_gram36_right_eq box29675_7_gram37_checked box29675_7_gram38_checked

private def box29675_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram35_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_7_gram57_run0 : Option (Grid 12) := box29675_7_gram57_run0Rows.map Grid.ofRows
private theorem box29675_7_gram57_run0_eq : (box29675_7_gram35_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_7_gram57_run0 := by decide +kernel

private theorem box29675_7_gram57_run : box29675_7_gram35_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_7_gram57_run0 :=
  box29675_7_gram57_run0_eq

def box29675_7_gram57 : Tree 12 := .close 1 0x8210
private theorem box29675_7_gram57_checked : box29675_7_gram57.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram57_run (by decide +kernel)

def box29675_7_gram35 : Tree 12 := .split 3 0xb185b8919081 0 8 (160306529610061) box29675_7_gram36 box29675_7_gram57
private theorem box29675_7_gram35_checked : box29675_7_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram35_run box29675_7_gram35_left_eq box29675_7_gram35_right_eq box29675_7_gram36_checked box29675_7_gram57_checked

private def box29675_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram34_right.bind (run row29675Orientation.signs 6 0x815454818154548181545481))).map Grid.toRows)
private def box29675_7_gram58_run0 : Option (Grid 12) := box29675_7_gram58_run0Rows.map Grid.ofRows
private theorem box29675_7_gram58_run0_eq : (box29675_7_gram34_right.bind (run row29675Orientation.signs 6 0x815454818154548181545481)) = box29675_7_gram58_run0 := by decide +kernel

private theorem box29675_7_gram58_run : box29675_7_gram34_right.bind (run row29675Orientation.signs 6 0x815454818154548181545481) = box29675_7_gram58_run0 :=
  box29675_7_gram58_run0_eq

private def box29675_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram58_run0 0 0 0 8 (141210515445879) false).map Grid.toRows)
private def box29675_7_gram58_left : Option (Grid 12) := box29675_7_gram58_leftRows.map Grid.ofRows
private theorem box29675_7_gram58_left_eq : splitChild? row29675Orientation.signs box29675_7_gram58_run0 0 0 0 8 (141210515445879) false = box29675_7_gram58_left := by decide +kernel

private def box29675_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram58_run0 0 0 0 8 (141210515445879) true).map Grid.toRows)
private def box29675_7_gram58_right : Option (Grid 12) := box29675_7_gram58_rightRows.map Grid.ofRows
private theorem box29675_7_gram58_right_eq : splitChild? row29675Orientation.signs box29675_7_gram58_run0 0 0 0 8 (141210515445879) true = box29675_7_gram58_right := by decide +kernel

private def box29675_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram58_left.bind (run row29675Orientation.signs 32 0xb485b0947584b75481545481908150814031a4704350754081549481548143815081534140314350815454815081b4858154548143818154b89154818154548181545481815460825481))).map Grid.toRows)
private def box29675_7_gram59_run0 : Option (Grid 12) := box29675_7_gram59_run0Rows.map Grid.ofRows
private theorem box29675_7_gram59_run0_eq : (box29675_7_gram58_left.bind (run row29675Orientation.signs 32 0xb485b0947584b75481545481908150814031a4704350754081549481548143815081534140314350815454815081b4858154548143818154b89154818154548181545481815460825481)) = box29675_7_gram59_run0 := by decide +kernel

private def box29675_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram59_run0.bind (run row29675Orientation.signs 5 0xb485b0947584b7548154))).map Grid.toRows)
private def box29675_7_gram59_run32 : Option (Grid 12) := box29675_7_gram59_run32Rows.map Grid.ofRows
private theorem box29675_7_gram59_run32_eq : (box29675_7_gram59_run0.bind (run row29675Orientation.signs 5 0xb485b0947584b7548154)) = box29675_7_gram59_run32 := by decide +kernel

private theorem box29675_7_gram59_run : box29675_7_gram58_left.bind (run row29675Orientation.signs 37 0xb485b0947584b75481545481908150814031a4704350754081549481548143815081534140314350815454815081b4858154548143818154b89154818154548181545481815460825481) = box29675_7_gram59_run32 :=
  run_from_eq row29675Orientation.signs 32 5 0xb485b0947584b75481545481908150814031a4704350754081549481548143815081534140314350815454815081b4858154548143818154b89154818154548181545481815460825481 box29675_7_gram59_run0_eq (box29675_7_gram59_run32_eq)

private def box29675_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram59_run32 0 0 0 8 (128296803486962) false).map Grid.toRows)
private def box29675_7_gram59_left : Option (Grid 12) := box29675_7_gram59_leftRows.map Grid.ofRows
private theorem box29675_7_gram59_left_eq : splitChild? row29675Orientation.signs box29675_7_gram59_run32 0 0 0 8 (128296803486962) false = box29675_7_gram59_left := by decide +kernel

private def box29675_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram59_run32 0 0 0 8 (128296803486962) true).map Grid.toRows)
private def box29675_7_gram59_right : Option (Grid 12) := box29675_7_gram59_rightRows.map Grid.ofRows
private theorem box29675_7_gram59_right_eq : splitChild? row29675Orientation.signs box29675_7_gram59_run32 0 0 0 8 (128296803486962) true = box29675_7_gram59_right := by decide +kernel

private def box29675_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram59_left.bind (run row29675Orientation.signs 28 0x50b7b7a6b0a4b094a09376815081b470a470b750b450ba40a94087407540b7a66185b0947184508461839083657240817680ba4087408310))).map Grid.toRows)
private def box29675_7_gram60_run0 : Option (Grid 12) := box29675_7_gram60_run0Rows.map Grid.ofRows
private theorem box29675_7_gram60_run0_eq : (box29675_7_gram59_left.bind (run row29675Orientation.signs 28 0x50b7b7a6b0a4b094a09376815081b470a470b750b450ba40a94087407540b7a66185b0947184508461839083657240817680ba4087408310)) = box29675_7_gram60_run0 := by decide +kernel

private theorem box29675_7_gram60_run : box29675_7_gram59_left.bind (run row29675Orientation.signs 28 0x50b7b7a6b0a4b094a09376815081b470a470b750b450ba40a94087407540b7a66185b0947184508461839083657240817680ba4087408310) = box29675_7_gram60_run0 :=
  box29675_7_gram60_run0_eq

def box29675_7_gram60 : Tree 12 := .close 28 0x50b7b7a6b0a4b094a09376815081b470a470b750b450ba40a94087407540b7a66185b0947184508461839083657240817680ba4087408310
private theorem box29675_7_gram60_checked : box29675_7_gram60.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram60_run (by decide +kernel)

private def box29675_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram59_right.bind (run row29675Orientation.signs 27 0xb075b0a4b09475a0b750b450b0a7a5b6b7a665727632a470b7507350ba407540b0945341403170826532438190815081328087408310))).map Grid.toRows)
private def box29675_7_gram61_run0 : Option (Grid 12) := box29675_7_gram61_run0Rows.map Grid.ofRows
private theorem box29675_7_gram61_run0_eq : (box29675_7_gram59_right.bind (run row29675Orientation.signs 27 0xb075b0a4b09475a0b750b450b0a7a5b6b7a665727632a470b7507350ba407540b0945341403170826532438190815081328087408310)) = box29675_7_gram61_run0 := by decide +kernel

private theorem box29675_7_gram61_run : box29675_7_gram59_right.bind (run row29675Orientation.signs 27 0xb075b0a4b09475a0b750b450b0a7a5b6b7a665727632a470b7507350ba407540b0945341403170826532438190815081328087408310) = box29675_7_gram61_run0 :=
  box29675_7_gram61_run0_eq

def box29675_7_gram61 : Tree 12 := .close 27 0xb075b0a4b09475a0b750b450b0a7a5b6b7a665727632a470b7507350ba407540b0945341403170826532438190815081328087408310
private theorem box29675_7_gram61_checked : box29675_7_gram61.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram61_run (by decide +kernel)

def box29675_7_gram59 : Tree 12 := .split 37 0xb485b0947584b75481545481908150814031a4704350754081549481548143815081534140314350815454815081b4858154548143818154b89154818154548181545481815460825481 0 8 (128296803486962) box29675_7_gram60 box29675_7_gram61
private theorem box29675_7_gram59_checked : box29675_7_gram59.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram59_run box29675_7_gram59_left_eq box29675_7_gram59_right_eq box29675_7_gram60_checked box29675_7_gram61_checked

private def box29675_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram58_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_7_gram62_run0 : Option (Grid 12) := box29675_7_gram62_run0Rows.map Grid.ofRows
private theorem box29675_7_gram62_run0_eq : (box29675_7_gram58_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_7_gram62_run0 := by decide +kernel

private theorem box29675_7_gram62_run : box29675_7_gram58_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_7_gram62_run0 :=
  box29675_7_gram62_run0_eq

def box29675_7_gram62 : Tree 12 := .close 1 0x8210
private theorem box29675_7_gram62_checked : box29675_7_gram62.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram62_run (by decide +kernel)

def box29675_7_gram58 : Tree 12 := .split 6 0x815454818154548181545481 0 8 (141210515445879) box29675_7_gram59 box29675_7_gram62
private theorem box29675_7_gram58_checked : box29675_7_gram58.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram58_run box29675_7_gram58_left_eq box29675_7_gram58_right_eq box29675_7_gram59_checked box29675_7_gram62_checked

def box29675_7_gram34 : Tree 12 := .split 1 0x8740 1 8 (-67545793703079) box29675_7_gram35 box29675_7_gram58
theorem box29675_7_gram34_checked : box29675_7_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram34_run box29675_7_gram34_left_eq box29675_7_gram34_right_eq box29675_7_gram35_checked box29675_7_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
