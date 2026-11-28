module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

/-! # Gram checks for row 13231 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram20_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_10_gram21_run0 : Option (Grid 12) := box13231_10_gram21_run0Rows.map Grid.ofRows
private theorem box13231_10_gram21_run0_eq : (box13231_10_gram20_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_10_gram21_run0 := by decide +kernel

private theorem box13231_10_gram21_run : box13231_10_gram20_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_10_gram21_run0 :=
  box13231_10_gram21_run0_eq

private def box13231_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram21_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box13231_10_gram21_left : Option (Grid 12) := box13231_10_gram21_leftRows.map Grid.ofRows
private theorem box13231_10_gram21_left_eq : splitChild? row13231Orientation.signs box13231_10_gram21_run0 0 0 4 7 (-93197953583197) false = box13231_10_gram21_left := by decide +kernel

private def box13231_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram21_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box13231_10_gram21_right : Option (Grid 12) := box13231_10_gram21_rightRows.map Grid.ofRows
private theorem box13231_10_gram21_right_eq : splitChild? row13231Orientation.signs box13231_10_gram21_run0 0 0 4 7 (-93197953583197) true = box13231_10_gram21_right := by decide +kernel

private def box13231_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram21_left.bind (run row13231Orientation.signs 3 0x6497ba749174))).map Grid.toRows)
private def box13231_10_gram22_run0 : Option (Grid 12) := box13231_10_gram22_run0Rows.map Grid.ofRows
private theorem box13231_10_gram22_run0_eq : (box13231_10_gram21_left.bind (run row13231Orientation.signs 3 0x6497ba749174)) = box13231_10_gram22_run0 := by decide +kernel

private theorem box13231_10_gram22_run : box13231_10_gram21_left.bind (run row13231Orientation.signs 3 0x6497ba749174) = box13231_10_gram22_run0 :=
  box13231_10_gram22_run0_eq

private def box13231_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram22_run0 0 0 3 4 (46685152228993) false).map Grid.toRows)
private def box13231_10_gram22_left : Option (Grid 12) := box13231_10_gram22_leftRows.map Grid.ofRows
private theorem box13231_10_gram22_left_eq : splitChild? row13231Orientation.signs box13231_10_gram22_run0 0 0 3 4 (46685152228993) false = box13231_10_gram22_left := by decide +kernel

private def box13231_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram22_run0 0 0 3 4 (46685152228993) true).map Grid.toRows)
private def box13231_10_gram22_right : Option (Grid 12) := box13231_10_gram22_rightRows.map Grid.ofRows
private theorem box13231_10_gram22_right_eq : splitChild? row13231Orientation.signs box13231_10_gram22_run0 0 0 3 4 (46685152228993) true = box13231_10_gram22_right := by decide +kernel

private def box13231_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram22_left.bind (run row13231Orientation.signs 18 0x70435043b3a7a374a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031))).map Grid.toRows)
private def box13231_10_gram23_run0 : Option (Grid 12) := box13231_10_gram23_run0Rows.map Grid.ofRows
private theorem box13231_10_gram23_run0_eq : (box13231_10_gram22_left.bind (run row13231Orientation.signs 18 0x70435043b3a7a374a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031)) = box13231_10_gram23_run0 := by decide +kernel

private theorem box13231_10_gram23_run : box13231_10_gram22_left.bind (run row13231Orientation.signs 18 0x70435043b3a7a374a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031) = box13231_10_gram23_run0 :=
  box13231_10_gram23_run0_eq

private def box13231_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram23_run0 0 0 4 7 (-104663326036355) false).map Grid.toRows)
private def box13231_10_gram23_left : Option (Grid 12) := box13231_10_gram23_leftRows.map Grid.ofRows
private theorem box13231_10_gram23_left_eq : splitChild? row13231Orientation.signs box13231_10_gram23_run0 0 0 4 7 (-104663326036355) false = box13231_10_gram23_left := by decide +kernel

private def box13231_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram23_run0 0 0 4 7 (-104663326036355) true).map Grid.toRows)
private def box13231_10_gram23_right : Option (Grid 12) := box13231_10_gram23_rightRows.map Grid.ofRows
private theorem box13231_10_gram23_right_eq : splitChild? row13231Orientation.signs box13231_10_gram23_run0 0 0 4 7 (-104663326036355) true = box13231_10_gram23_right := by decide +kernel

private def box13231_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram23_left.bind (run row13231Orientation.signs 32 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a454b3b04350436052a07163b9b3a763a7a3b4a1b4a0b4b9a4b6a476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b49384ba74a374917484737543))).map Grid.toRows)
private def box13231_10_gram24_run0 : Option (Grid 12) := box13231_10_gram24_run0Rows.map Grid.ofRows
private theorem box13231_10_gram24_run0_eq : (box13231_10_gram23_left.bind (run row13231Orientation.signs 32 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a454b3b04350436052a07163b9b3a763a7a3b4a1b4a0b4b9a4b6a476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b49384ba74a374917484737543)) = box13231_10_gram24_run0 := by decide +kernel

private def box13231_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram24_run0.bind (run row13231Orientation.signs 32 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a4))).map Grid.toRows)
private def box13231_10_gram24_run32 : Option (Grid 12) := box13231_10_gram24_run32Rows.map Grid.ofRows
private theorem box13231_10_gram24_run32_eq : (box13231_10_gram24_run0.bind (run row13231Orientation.signs 32 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a4)) = box13231_10_gram24_run32 := by decide +kernel

private def box13231_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram24_run32.bind (run row13231Orientation.signs 2 0x50435062))).map Grid.toRows)
private def box13231_10_gram24_run64 : Option (Grid 12) := box13231_10_gram24_run64Rows.map Grid.ofRows
private theorem box13231_10_gram24_run64_eq : (box13231_10_gram24_run32.bind (run row13231Orientation.signs 2 0x50435062)) = box13231_10_gram24_run64 := by decide +kernel

private theorem box13231_10_gram24_run : box13231_10_gram23_left.bind (run row13231Orientation.signs 66 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a454b3b04350436052a07163b9b3a763a7a3b4a1b4a0b4b9a4b6a476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b49384ba74a374917484737543) = box13231_10_gram24_run64 :=
  run_from_eq row13231Orientation.signs 32 34 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a454b3b04350436052a07163b9b3a763a7a3b4a1b4a0b4b9a4b6a476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b49384ba74a374917484737543 box13231_10_gram24_run0_eq (run_from_eq row13231Orientation.signs 32 2 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a4 box13231_10_gram24_run32_eq (box13231_10_gram24_run64_eq))

def box13231_10_gram24 : Tree 12 := .close 66 0x5043506265a16071a561617051406520512050984098a5b76197609791a670969076619495b375435143605276a190716470917061709340613060b9b0a790a6a0b465a454b3b04350436052a07163b9b3a763a7a3b4a1b4a0b4b9a4b6a476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b49384ba74a374917484737543
private theorem box13231_10_gram24_checked : box13231_10_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram24_run (by decide +kernel)

private def box13231_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram23_right.bind (run row13231Orientation.signs 32 0x70969084605276a18490619791a6907665a476a16470617076a161706120605276a1612065a4619454b3504360529170a5b7b3a790a6a3b4a0b465a4538454b37543b04350436052a071a5b7b3a7a3b4a1b4a0b465a45384a974b17454b375439071a9b7a5b7b3a7b1a7a3b476a45384ba74847375437043))).map Grid.toRows)
private def box13231_10_gram25_run0 : Option (Grid 12) := box13231_10_gram25_run0Rows.map Grid.ofRows
private theorem box13231_10_gram25_run0_eq : (box13231_10_gram23_right.bind (run row13231Orientation.signs 32 0x70969084605276a18490619791a6907665a476a16470617076a161706120605276a1612065a4619454b3504360529170a5b7b3a790a6a3b4a0b465a4538454b37543b04350436052a071a5b7b3a7a3b4a1b4a0b465a45384a974b17454b375439071a9b7a5b7b3a7b1a7a3b476a45384ba74847375437043)) = box13231_10_gram25_run0 := by decide +kernel

private def box13231_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram25_run0.bind (run row13231Orientation.signs 28 0x70969084605276a18490619791a6907665a476a16470617076a161706120605276a1612065a4619454b3504360529170a5b7b3a790a6a3b4))).map Grid.toRows)
private def box13231_10_gram25_run32 : Option (Grid 12) := box13231_10_gram25_run32Rows.map Grid.ofRows
private theorem box13231_10_gram25_run32_eq : (box13231_10_gram25_run0.bind (run row13231Orientation.signs 28 0x70969084605276a18490619791a6907665a476a16470617076a161706120605276a1612065a4619454b3504360529170a5b7b3a790a6a3b4)) = box13231_10_gram25_run32 := by decide +kernel

private theorem box13231_10_gram25_run : box13231_10_gram23_right.bind (run row13231Orientation.signs 60 0x70969084605276a18490619791a6907665a476a16470617076a161706120605276a1612065a4619454b3504360529170a5b7b3a790a6a3b4a0b465a4538454b37543b04350436052a071a5b7b3a7a3b4a1b4a0b465a45384a974b17454b375439071a9b7a5b7b3a7b1a7a3b476a45384ba74847375437043) = box13231_10_gram25_run32 :=
  run_from_eq row13231Orientation.signs 32 28 0x70969084605276a18490619791a6907665a476a16470617076a161706120605276a1612065a4619454b3504360529170a5b7b3a790a6a3b4a0b465a4538454b37543b04350436052a071a5b7b3a7a3b4a1b4a0b465a45384a974b17454b375439071a9b7a5b7b3a7b1a7a3b476a45384ba74847375437043 box13231_10_gram25_run0_eq (box13231_10_gram25_run32_eq)

def box13231_10_gram25 : Tree 12 := .close 60 0x70969084605276a18490619791a6907665a476a16470617076a161706120605276a1612065a4619454b3504360529170a5b7b3a790a6a3b4a0b465a4538454b37543b04350436052a071a5b7b3a7a3b4a1b4a0b465a45384a974b17454b375439071a9b7a5b7b3a7b1a7a3b476a45384ba74847375437043
private theorem box13231_10_gram25_checked : box13231_10_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram25_run (by decide +kernel)

def box13231_10_gram23 : Tree 12 := .split 18 0x70435043b3a7a374a35454b370b3b043a5b7b3a7a3b4b374b05454b37543504390414031 4 7 (-104663326036355) box13231_10_gram24 box13231_10_gram25
private theorem box13231_10_gram23_checked : box13231_10_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram23_run box13231_10_gram23_left_eq box13231_10_gram23_right_eq box13231_10_gram24_checked box13231_10_gram25_checked

private def box13231_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram22_right.bind (run row13231Orientation.signs 23 0xb3a7a3b454b3b3a7a3b4b3a7a3b4b3a7a3b49071b3a7a3b4b0437043b3a7a3b470838043b3a7a3b4847390414031))).map Grid.toRows)
private def box13231_10_gram26_run0 : Option (Grid 12) := box13231_10_gram26_run0Rows.map Grid.ofRows
private theorem box13231_10_gram26_run0_eq : (box13231_10_gram22_right.bind (run row13231Orientation.signs 23 0xb3a7a3b454b3b3a7a3b4b3a7a3b4b3a7a3b49071b3a7a3b4b0437043b3a7a3b470838043b3a7a3b4847390414031)) = box13231_10_gram26_run0 := by decide +kernel

private theorem box13231_10_gram26_run : box13231_10_gram22_right.bind (run row13231Orientation.signs 23 0xb3a7a3b454b3b3a7a3b4b3a7a3b4b3a7a3b49071b3a7a3b4b0437043b3a7a3b470838043b3a7a3b4847390414031) = box13231_10_gram26_run0 :=
  box13231_10_gram26_run0_eq

private def box13231_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram26_run0 0 0 4 7 (-104663326036355) false).map Grid.toRows)
private def box13231_10_gram26_left : Option (Grid 12) := box13231_10_gram26_leftRows.map Grid.ofRows
private theorem box13231_10_gram26_left_eq : splitChild? row13231Orientation.signs box13231_10_gram26_run0 0 0 4 7 (-104663326036355) false = box13231_10_gram26_left := by decide +kernel

private def box13231_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram26_run0 0 0 4 7 (-104663326036355) true).map Grid.toRows)
private def box13231_10_gram26_right : Option (Grid 12) := box13231_10_gram26_rightRows.map Grid.ofRows
private theorem box13231_10_gram26_right_eq : splitChild? row13231Orientation.signs box13231_10_gram26_run0 0 0 4 7 (-104663326036355) true = box13231_10_gram26_right := by decide +kernel

private def box13231_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram26_left.bind (run row13231Orientation.signs 32 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b0435043605260b9b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3b04380435043a9b7a5b7b3a7b1a76497a3b4ba74b374a3749174907454b3847375437043))).map Grid.toRows)
private def box13231_10_gram27_run0 : Option (Grid 12) := box13231_10_gram27_run0Rows.map Grid.ofRows
private theorem box13231_10_gram27_run0_eq : (box13231_10_gram26_left.bind (run row13231Orientation.signs 32 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b0435043605260b9b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3b04380435043a9b7a5b7b3a7b1a76497a3b4ba74b374a3749174907454b3847375437043)) = box13231_10_gram27_run0 := by decide +kernel

private def box13231_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram27_run0.bind (run row13231Orientation.signs 32 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b043))).map Grid.toRows)
private def box13231_10_gram27_run32 : Option (Grid 12) := box13231_10_gram27_run32Rows.map Grid.ofRows
private theorem box13231_10_gram27_run32_eq : (box13231_10_gram27_run0.bind (run row13231Orientation.signs 32 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b043)) = box13231_10_gram27_run32 := by decide +kernel

private def box13231_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram27_run32.bind (run row13231Orientation.signs 7 0x4098408770969076609470846052))).map Grid.toRows)
private def box13231_10_gram27_run64 : Option (Grid 12) := box13231_10_gram27_run64Rows.map Grid.ofRows
private theorem box13231_10_gram27_run64_eq : (box13231_10_gram27_run32.bind (run row13231Orientation.signs 7 0x4098408770969076609470846052)) = box13231_10_gram27_run64 := by decide +kernel

private theorem box13231_10_gram27_run : box13231_10_gram26_left.bind (run row13231Orientation.signs 71 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b0435043605260b9b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3b04380435043a9b7a5b7b3a7b1a76497a3b4ba74b374a3749174907454b3847375437043) = box13231_10_gram27_run64 :=
  run_from_eq row13231Orientation.signs 32 39 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b0435043605260b9b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3b04380435043a9b7a5b7b3a7b1a76497a3b4ba74b374a3749174907454b3847375437043 box13231_10_gram27_run0_eq (run_from_eq row13231Orientation.signs 32 7 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b043 box13231_10_gram27_run32_eq (box13231_10_gram27_run64_eq))

def box13231_10_gram27 : Tree 12 := .close 71 0x409840877096907660947084605276a184906470617060b990a6a1b4a0b465b37183b1438143b04380435043605276a163a08490612060b9b3a763a790a6a3b4a1b4a0b465a4a5b354b3b143b0435043605260b9b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3b04380435043a9b7a5b7b3a7b1a76497a3b4ba74b374a3749174907454b3847375437043
private theorem box13231_10_gram27_checked : box13231_10_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram27_run (by decide +kernel)

private def box13231_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram26_right.bind (run row13231Orientation.signs 17 0xa5b792a6b9a4a97454b37543a9b7b3a7a1b4b6a476a4ba74a374b1747143b1405140))).map Grid.toRows)
private def box13231_10_gram28_run0 : Option (Grid 12) := box13231_10_gram28_run0Rows.map Grid.ofRows
private theorem box13231_10_gram28_run0_eq : (box13231_10_gram26_right.bind (run row13231Orientation.signs 17 0xa5b792a6b9a4a97454b37543a9b7b3a7a1b4b6a476a4ba74a374b1747143b1405140)) = box13231_10_gram28_run0 := by decide +kernel

private theorem box13231_10_gram28_run : box13231_10_gram26_right.bind (run row13231Orientation.signs 17 0xa5b792a6b9a4a97454b37543a9b7b3a7a1b4b6a476a4ba74a374b1747143b1405140) = box13231_10_gram28_run0 :=
  box13231_10_gram28_run0_eq

private def box13231_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram28_run0 0 0 3 4 (57824868911364) false).map Grid.toRows)
private def box13231_10_gram28_left : Option (Grid 12) := box13231_10_gram28_leftRows.map Grid.ofRows
private theorem box13231_10_gram28_left_eq : splitChild? row13231Orientation.signs box13231_10_gram28_run0 0 0 3 4 (57824868911364) false = box13231_10_gram28_left := by decide +kernel

private def box13231_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram28_run0 0 0 3 4 (57824868911364) true).map Grid.toRows)
private def box13231_10_gram28_right : Option (Grid 12) := box13231_10_gram28_rightRows.map Grid.ofRows
private theorem box13231_10_gram28_right_eq : splitChild? row13231Orientation.signs box13231_10_gram28_run0 0 0 3 4 (57824868911364) true = box13231_10_gram28_right := by decide +kernel

private def box13231_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram28_left.bind (run row13231Orientation.signs 22 0x90a6a096a0b4609490439062605292b0b25060b965a4a584938490849074607454b38473b043704350434031))).map Grid.toRows)
private def box13231_10_gram29_run0 : Option (Grid 12) := box13231_10_gram29_run0Rows.map Grid.ofRows
private theorem box13231_10_gram29_run0_eq : (box13231_10_gram28_left.bind (run row13231Orientation.signs 22 0x90a6a096a0b4609490439062605292b0b25060b965a4a584938490849074607454b38473b043704350434031)) = box13231_10_gram29_run0 := by decide +kernel

private theorem box13231_10_gram29_run : box13231_10_gram28_left.bind (run row13231Orientation.signs 22 0x90a6a096a0b4609490439062605292b0b25060b965a4a584938490849074607454b38473b043704350434031) = box13231_10_gram29_run0 :=
  box13231_10_gram29_run0_eq

def box13231_10_gram29 : Tree 12 := .close 22 0x90a6a096a0b4609490439062605292b0b25060b965a4a584938490849074607454b38473b043704350434031
private theorem box13231_10_gram29_checked : box13231_10_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram29_run (by decide +kernel)

private def box13231_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram28_right.bind (run row13231Orientation.signs 22 0x21ba21b9b2a992a6a296a2b392b3b253b143914332b0b2502150b3a7a3b49384a37484735143b04350434031))).map Grid.toRows)
private def box13231_10_gram30_run0 : Option (Grid 12) := box13231_10_gram30_run0Rows.map Grid.ofRows
private theorem box13231_10_gram30_run0_eq : (box13231_10_gram28_right.bind (run row13231Orientation.signs 22 0x21ba21b9b2a992a6a296a2b392b3b253b143914332b0b2502150b3a7a3b49384a37484735143b04350434031)) = box13231_10_gram30_run0 := by decide +kernel

private theorem box13231_10_gram30_run : box13231_10_gram28_right.bind (run row13231Orientation.signs 22 0x21ba21b9b2a992a6a296a2b392b3b253b143914332b0b2502150b3a7a3b49384a37484735143b04350434031) = box13231_10_gram30_run0 :=
  box13231_10_gram30_run0_eq

def box13231_10_gram30 : Tree 12 := .close 22 0x21ba21b9b2a992a6a296a2b392b3b253b143914332b0b2502150b3a7a3b49384a37484735143b04350434031
private theorem box13231_10_gram30_checked : box13231_10_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram30_run (by decide +kernel)

def box13231_10_gram28 : Tree 12 := .split 17 0xa5b792a6b9a4a97454b37543a9b7b3a7a1b4b6a476a4ba74a374b1747143b1405140 3 4 (57824868911364) box13231_10_gram29 box13231_10_gram30
private theorem box13231_10_gram28_checked : box13231_10_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram28_run box13231_10_gram28_left_eq box13231_10_gram28_right_eq box13231_10_gram29_checked box13231_10_gram30_checked

def box13231_10_gram26 : Tree 12 := .split 23 0xb3a7a3b454b3b3a7a3b4b3a7a3b4b3a7a3b49071b3a7a3b4b0437043b3a7a3b470838043b3a7a3b4847390414031 4 7 (-104663326036355) box13231_10_gram27 box13231_10_gram28
private theorem box13231_10_gram26_checked : box13231_10_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram26_run box13231_10_gram26_left_eq box13231_10_gram26_right_eq box13231_10_gram27_checked box13231_10_gram28_checked

def box13231_10_gram22 : Tree 12 := .split 3 0x6497ba749174 3 4 (46685152228993) box13231_10_gram23 box13231_10_gram26
private theorem box13231_10_gram22_checked : box13231_10_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram22_run box13231_10_gram22_left_eq box13231_10_gram22_right_eq box13231_10_gram23_checked box13231_10_gram26_checked

private def box13231_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram21_right.bind (run row13231Orientation.signs 4 0xa9b7a3b4ba749174))).map Grid.toRows)
private def box13231_10_gram31_run0 : Option (Grid 12) := box13231_10_gram31_run0Rows.map Grid.ofRows
private theorem box13231_10_gram31_run0_eq : (box13231_10_gram21_right.bind (run row13231Orientation.signs 4 0xa9b7a3b4ba749174)) = box13231_10_gram31_run0 := by decide +kernel

private theorem box13231_10_gram31_run : box13231_10_gram21_right.bind (run row13231Orientation.signs 4 0xa9b7a3b4ba749174) = box13231_10_gram31_run0 :=
  box13231_10_gram31_run0_eq

private def box13231_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram31_run0 0 0 3 4 (46685152228993) false).map Grid.toRows)
private def box13231_10_gram31_left : Option (Grid 12) := box13231_10_gram31_leftRows.map Grid.ofRows
private theorem box13231_10_gram31_left_eq : splitChild? row13231Orientation.signs box13231_10_gram31_run0 0 0 3 4 (46685152228993) false = box13231_10_gram31_left := by decide +kernel

private def box13231_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram31_run0 0 0 3 4 (46685152228993) true).map Grid.toRows)
private def box13231_10_gram31_right : Option (Grid 12) := box13231_10_gram31_rightRows.map Grid.ofRows
private theorem box13231_10_gram31_right_eq : splitChild? row13231Orientation.signs box13231_10_gram31_run0 0 0 3 4 (46685152228993) true = box13231_10_gram31_right := by decide +kernel

private def box13231_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram31_left.bind (run row13231Orientation.signs 32 0x538454b38453b3a75384a35454b3a5b7b3a7b1a75384a35454b384537543a5b7b3a75384a35454b384537543a5b7b3a75384a35454b38453754370434071a5b7b3a75384a35454b3754370434071b3a75384a35454b38453914370435120a5b7b3a79374705471837543814364a893845384a37454b384738453504390414031))).map Grid.toRows)
private def box13231_10_gram32_run0 : Option (Grid 12) := box13231_10_gram32_run0Rows.map Grid.ofRows
private theorem box13231_10_gram32_run0_eq : (box13231_10_gram31_left.bind (run row13231Orientation.signs 32 0x538454b38453b3a75384a35454b3a5b7b3a7b1a75384a35454b384537543a5b7b3a75384a35454b384537543a5b7b3a75384a35454b38453754370434071a5b7b3a75384a35454b3754370434071b3a75384a35454b38453914370435120a5b7b3a79374705471837543814364a893845384a37454b384738453504390414031)) = box13231_10_gram32_run0 := by decide +kernel

private def box13231_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram32_run0.bind (run row13231Orientation.signs 32 0x538454b38453b3a75384a35454b3a5b7b3a7b1a75384a35454b384537543a5b7b3a75384a35454b384537543a5b7b3a75384a35454b38453754370434071a5b7))).map Grid.toRows)
private def box13231_10_gram32_run32 : Option (Grid 12) := box13231_10_gram32_run32Rows.map Grid.ofRows
private theorem box13231_10_gram32_run32_eq : (box13231_10_gram32_run0.bind (run row13231Orientation.signs 32 0x538454b38453b3a75384a35454b3a5b7b3a7b1a75384a35454b384537543a5b7b3a75384a35454b384537543a5b7b3a75384a35454b38453754370434071a5b7)) = box13231_10_gram32_run32 := by decide +kernel

private theorem box13231_10_gram32_run : box13231_10_gram31_left.bind (run row13231Orientation.signs 64 0x538454b38453b3a75384a35454b3a5b7b3a7b1a75384a35454b384537543a5b7b3a75384a35454b384537543a5b7b3a75384a35454b38453754370434071a5b7b3a75384a35454b3754370434071b3a75384a35454b38453914370435120a5b7b3a79374705471837543814364a893845384a37454b384738453504390414031) = box13231_10_gram32_run32 :=
  run_from_eq row13231Orientation.signs 32 32 0x538454b38453b3a75384a35454b3a5b7b3a7b1a75384a35454b384537543a5b7b3a75384a35454b384537543a5b7b3a75384a35454b38453754370434071a5b7b3a75384a35454b3754370434071b3a75384a35454b38453914370435120a5b7b3a79374705471837543814364a893845384a37454b384738453504390414031 box13231_10_gram32_run0_eq (box13231_10_gram32_run32_eq)

private def box13231_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram32_run32 0 0 4 7 (-81732581130039) false).map Grid.toRows)
private def box13231_10_gram32_left : Option (Grid 12) := box13231_10_gram32_leftRows.map Grid.ofRows
private theorem box13231_10_gram32_left_eq : splitChild? row13231Orientation.signs box13231_10_gram32_run32 0 0 4 7 (-81732581130039) false = box13231_10_gram32_left := by decide +kernel

private def box13231_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram32_run32 0 0 4 7 (-81732581130039) true).map Grid.toRows)
private def box13231_10_gram32_right : Option (Grid 12) := box13231_10_gram32_rightRows.map Grid.ofRows
private theorem box13231_10_gram32_right_eq : splitChild? row13231Orientation.signs box13231_10_gram32_run32 0 0 4 7 (-81732581130039) true = box13231_10_gram32_right := by decide +kernel

private def box13231_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram32_left.bind (run row13231Orientation.signs 8 0x54b3b3a776a4ba74a974a374b1745174))).map Grid.toRows)
private def box13231_10_gram33_run0 : Option (Grid 12) := box13231_10_gram33_run0Rows.map Grid.ofRows
private theorem box13231_10_gram33_run0_eq : (box13231_10_gram32_left.bind (run row13231Orientation.signs 8 0x54b3b3a776a4ba74a974a374b1745174)) = box13231_10_gram33_run0 := by decide +kernel

private theorem box13231_10_gram33_run : box13231_10_gram32_left.bind (run row13231Orientation.signs 8 0x54b3b3a776a4ba74a974a374b1745174) = box13231_10_gram33_run0 :=
  box13231_10_gram33_run0_eq

private def box13231_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram33_run0 0 0 3 4 (35545435546621) false).map Grid.toRows)
private def box13231_10_gram33_left : Option (Grid 12) := box13231_10_gram33_leftRows.map Grid.ofRows
private theorem box13231_10_gram33_left_eq : splitChild? row13231Orientation.signs box13231_10_gram33_run0 0 0 3 4 (35545435546621) false = box13231_10_gram33_left := by decide +kernel

private def box13231_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram33_run0 0 0 3 4 (35545435546621) true).map Grid.toRows)
private def box13231_10_gram33_right : Option (Grid 12) := box13231_10_gram33_rightRows.map Grid.ofRows
private theorem box13231_10_gram33_right_eq : splitChild? row13231Orientation.signs box13231_10_gram33_run0 0 0 3 4 (35545435546621) true = box13231_10_gram33_right := by decide +kernel

private def box13231_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram33_left.bind (run row13231Orientation.signs 32 0x9076607490439052605276a165a1617060b95198a5b7b6a4619493849084a15454b351838453b9439543754391438143b04390435043605276a1407164a861a8a5b7b3a7a1b4619493845384a3745483847384537543b143914381437143704350434031))).map Grid.toRows)
private def box13231_10_gram34_run0 : Option (Grid 12) := box13231_10_gram34_run0Rows.map Grid.ofRows
private theorem box13231_10_gram34_run0_eq : (box13231_10_gram33_left.bind (run row13231Orientation.signs 32 0x9076607490439052605276a165a1617060b95198a5b7b6a4619493849084a15454b351838453b9439543754391438143b04390435043605276a1407164a861a8a5b7b3a7a1b4619493845384a3745483847384537543b143914381437143704350434031)) = box13231_10_gram34_run0 := by decide +kernel

private def box13231_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram34_run0.bind (run row13231Orientation.signs 18 0x9076607490439052605276a165a1617060b95198a5b7b6a4619493849084a15454b35183))).map Grid.toRows)
private def box13231_10_gram34_run32 : Option (Grid 12) := box13231_10_gram34_run32Rows.map Grid.ofRows
private theorem box13231_10_gram34_run32_eq : (box13231_10_gram34_run0.bind (run row13231Orientation.signs 18 0x9076607490439052605276a165a1617060b95198a5b7b6a4619493849084a15454b35183)) = box13231_10_gram34_run32 := by decide +kernel

private theorem box13231_10_gram34_run : box13231_10_gram33_left.bind (run row13231Orientation.signs 50 0x9076607490439052605276a165a1617060b95198a5b7b6a4619493849084a15454b351838453b9439543754391438143b04390435043605276a1407164a861a8a5b7b3a7a1b4619493845384a3745483847384537543b143914381437143704350434031) = box13231_10_gram34_run32 :=
  run_from_eq row13231Orientation.signs 32 18 0x9076607490439052605276a165a1617060b95198a5b7b6a4619493849084a15454b351838453b9439543754391438143b04390435043605276a1407164a861a8a5b7b3a7a1b4619493845384a3745483847384537543b143914381437143704350434031 box13231_10_gram34_run0_eq (box13231_10_gram34_run32_eq)

def box13231_10_gram34 : Tree 12 := .close 50 0x9076607490439052605276a165a1617060b95198a5b7b6a4619493849084a15454b351838453b9439543754391438143b04390435043605276a1407164a861a8a5b7b3a7a1b4619493845384a3745483847384537543b143914381437143704350434031
private theorem box13231_10_gram34_checked : box13231_10_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram34_run (by decide +kernel)

private def box13231_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram33_right.bind (run row13231Orientation.signs 25 0x321032b9219792a6b943914372a1a2517251b25021505198a5b7a1b49384847395437543b143814371435143b04350434031))).map Grid.toRows)
private def box13231_10_gram35_run0 : Option (Grid 12) := box13231_10_gram35_run0Rows.map Grid.ofRows
private theorem box13231_10_gram35_run0_eq : (box13231_10_gram33_right.bind (run row13231Orientation.signs 25 0x321032b9219792a6b943914372a1a2517251b25021505198a5b7a1b49384847395437543b143814371435143b04350434031)) = box13231_10_gram35_run0 := by decide +kernel

private theorem box13231_10_gram35_run : box13231_10_gram33_right.bind (run row13231Orientation.signs 25 0x321032b9219792a6b943914372a1a2517251b25021505198a5b7a1b49384847395437543b143814371435143b04350434031) = box13231_10_gram35_run0 :=
  box13231_10_gram35_run0_eq

def box13231_10_gram35 : Tree 12 := .close 25 0x321032b9219792a6b943914372a1a2517251b25021505198a5b7a1b49384847395437543b143814371435143b04350434031
private theorem box13231_10_gram35_checked : box13231_10_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram35_run (by decide +kernel)

def box13231_10_gram33 : Tree 12 := .split 8 0x54b3b3a776a4ba74a974a374b1745174 3 4 (35545435546621) box13231_10_gram34 box13231_10_gram35
private theorem box13231_10_gram33_checked : box13231_10_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram33_run box13231_10_gram33_left_eq box13231_10_gram33_right_eq box13231_10_gram34_checked box13231_10_gram35_checked

private def box13231_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram32_right.bind (run row13231Orientation.signs 32 0x321032b9219792a672859174b2548254a251425142502150a5b7a1b4b9a4b17451745483718351838153754381435043407142512150519895a4a5845384a974937453749174517454838473704350434071))).map Grid.toRows)
private def box13231_10_gram36_run0 : Option (Grid 12) := box13231_10_gram36_run0Rows.map Grid.ofRows
private theorem box13231_10_gram36_run0_eq : (box13231_10_gram32_right.bind (run row13231Orientation.signs 32 0x321032b9219792a672859174b2548254a251425142502150a5b7a1b4b9a4b17451745483718351838153754381435043407142512150519895a4a5845384a974937453749174517454838473704350434071)) = box13231_10_gram36_run0 := by decide +kernel

private def box13231_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram36_run0.bind (run row13231Orientation.signs 9 0x321032b9219792a672859174b2548254a251))).map Grid.toRows)
private def box13231_10_gram36_run32 : Option (Grid 12) := box13231_10_gram36_run32Rows.map Grid.ofRows
private theorem box13231_10_gram36_run32_eq : (box13231_10_gram36_run0.bind (run row13231Orientation.signs 9 0x321032b9219792a672859174b2548254a251)) = box13231_10_gram36_run32 := by decide +kernel

private theorem box13231_10_gram36_run : box13231_10_gram32_right.bind (run row13231Orientation.signs 41 0x321032b9219792a672859174b2548254a251425142502150a5b7a1b4b9a4b17451745483718351838153754381435043407142512150519895a4a5845384a974937453749174517454838473704350434071) = box13231_10_gram36_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0x321032b9219792a672859174b2548254a251425142502150a5b7a1b4b9a4b17451745483718351838153754381435043407142512150519895a4a5845384a974937453749174517454838473704350434071 box13231_10_gram36_run0_eq (box13231_10_gram36_run32_eq)

def box13231_10_gram36 : Tree 12 := .close 41 0x321032b9219792a672859174b2548254a251425142502150a5b7a1b4b9a4b17451745483718351838153754381435043407142512150519895a4a5845384a974937453749174517454838473704350434071
private theorem box13231_10_gram36_checked : box13231_10_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram36_run (by decide +kernel)

def box13231_10_gram32 : Tree 12 := .split 64 0x538454b38453b3a75384a35454b3a5b7b3a7b1a75384a35454b384537543a5b7b3a75384a35454b384537543a5b7b3a75384a35454b38453754370434071a5b7b3a75384a35454b3754370434071b3a75384a35454b38453914370435120a5b7b3a79374705471837543814364a893845384a37454b384738453504390414031 4 7 (-81732581130039) box13231_10_gram33 box13231_10_gram36
private theorem box13231_10_gram32_checked : box13231_10_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram32_run box13231_10_gram32_left_eq box13231_10_gram32_right_eq box13231_10_gram33_checked box13231_10_gram36_checked

private def box13231_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram31_right.bind (run row13231Orientation.signs 6 0x5140b1a75043a04190414031))).map Grid.toRows)
private def box13231_10_gram37_run0 : Option (Grid 12) := box13231_10_gram37_run0Rows.map Grid.ofRows
private theorem box13231_10_gram37_run0_eq : (box13231_10_gram31_right.bind (run row13231Orientation.signs 6 0x5140b1a75043a04190414031)) = box13231_10_gram37_run0 := by decide +kernel

private theorem box13231_10_gram37_run : box13231_10_gram31_right.bind (run row13231Orientation.signs 6 0x5140b1a75043a04190414031) = box13231_10_gram37_run0 :=
  box13231_10_gram37_run0_eq

private def box13231_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram37_run0 0 0 4 7 (-81732581130039) false).map Grid.toRows)
private def box13231_10_gram37_left : Option (Grid 12) := box13231_10_gram37_leftRows.map Grid.ofRows
private theorem box13231_10_gram37_left_eq : splitChild? row13231Orientation.signs box13231_10_gram37_run0 0 0 4 7 (-81732581130039) false = box13231_10_gram37_left := by decide +kernel

private def box13231_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram37_run0 0 0 4 7 (-81732581130039) true).map Grid.toRows)
private def box13231_10_gram37_right : Option (Grid 12) := box13231_10_gram37_rightRows.map Grid.ofRows
private theorem box13231_10_gram37_right_eq : splitChild? row13231Orientation.signs box13231_10_gram37_run0 0 0 4 7 (-81732581130039) true = box13231_10_gram37_right := by decide +kernel

private def box13231_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram37_left.bind (run row13231Orientation.signs 16 0x6052a5b77543504354b3b3a792a6a1b4b9a4b6a4ba74a974a374b17484737143))).map Grid.toRows)
private def box13231_10_gram38_run0 : Option (Grid 12) := box13231_10_gram38_run0Rows.map Grid.ofRows
private theorem box13231_10_gram38_run0_eq : (box13231_10_gram37_left.bind (run row13231Orientation.signs 16 0x6052a5b77543504354b3b3a792a6a1b4b9a4b6a4ba74a974a374b17484737143)) = box13231_10_gram38_run0 := by decide +kernel

private theorem box13231_10_gram38_run : box13231_10_gram37_left.bind (run row13231Orientation.signs 16 0x6052a5b77543504354b3b3a792a6a1b4b9a4b6a4ba74a974a374b17484737143) = box13231_10_gram38_run0 :=
  box13231_10_gram38_run0_eq

private def box13231_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram38_run0 0 0 3 4 (57824868911364) false).map Grid.toRows)
private def box13231_10_gram38_left : Option (Grid 12) := box13231_10_gram38_leftRows.map Grid.ofRows
private theorem box13231_10_gram38_left_eq : splitChild? row13231Orientation.signs box13231_10_gram38_run0 0 0 3 4 (57824868911364) false = box13231_10_gram38_left := by decide +kernel

private def box13231_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram38_run0 0 0 3 4 (57824868911364) true).map Grid.toRows)
private def box13231_10_gram38_right : Option (Grid 12) := box13231_10_gram38_rightRows.map Grid.ofRows
private theorem box13231_10_gram38_right_eq : splitChild? row13231Orientation.signs box13231_10_gram38_run0 0 0 3 4 (57824868911364) true = box13231_10_gram38_right := by decide +kernel

private def box13231_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram38_left.bind (run row13231Orientation.signs 32 0x904292b04290b2504250409892a642a690a6a296609490438043504390526052a25192b042b0b250215060b964a85198a5b790a6a1b495a4a5849384538490849174a07454b384737543b143814371435143b0438043704350434031))).map Grid.toRows)
private def box13231_10_gram39_run0 : Option (Grid 12) := box13231_10_gram39_run0Rows.map Grid.ofRows
private theorem box13231_10_gram39_run0_eq : (box13231_10_gram38_left.bind (run row13231Orientation.signs 32 0x904292b04290b2504250409892a642a690a6a296609490438043504390526052a25192b042b0b250215060b964a85198a5b790a6a1b495a4a5849384538490849174a07454b384737543b143814371435143b0438043704350434031)) = box13231_10_gram39_run0 := by decide +kernel

private def box13231_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram39_run0.bind (run row13231Orientation.signs 14 0x904292b04290b2504250409892a642a690a6a2966094904380435043))).map Grid.toRows)
private def box13231_10_gram39_run32 : Option (Grid 12) := box13231_10_gram39_run32Rows.map Grid.ofRows
private theorem box13231_10_gram39_run32_eq : (box13231_10_gram39_run0.bind (run row13231Orientation.signs 14 0x904292b04290b2504250409892a642a690a6a2966094904380435043)) = box13231_10_gram39_run32 := by decide +kernel

private theorem box13231_10_gram39_run : box13231_10_gram38_left.bind (run row13231Orientation.signs 46 0x904292b04290b2504250409892a642a690a6a296609490438043504390526052a25192b042b0b250215060b964a85198a5b790a6a1b495a4a5849384538490849174a07454b384737543b143814371435143b0438043704350434031) = box13231_10_gram39_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x904292b04290b2504250409892a642a690a6a296609490438043504390526052a25192b042b0b250215060b964a85198a5b790a6a1b495a4a5849384538490849174a07454b384737543b143814371435143b0438043704350434031 box13231_10_gram39_run0_eq (box13231_10_gram39_run32_eq)

def box13231_10_gram39 : Tree 12 := .close 46 0x904292b04290b2504250409892a642a690a6a296609490438043504390526052a25192b042b0b250215060b964a85198a5b790a6a1b495a4a5849384538490849174a07454b384737543b143814371435143b0438043704350434031
private theorem box13231_10_gram39_checked : box13231_10_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram39_run (by decide +kernel)

private def box13231_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram38_right.bind (run row13231Orientation.signs 32 0xa052a0425042a532a251a52142a042503240213042ba5198a5b742a6a296a0b495b354b392b3b2537543914381435143b043504342b032b0b250b3a79384a3749374b074a07454b38473b043704350434031))).map Grid.toRows)
private def box13231_10_gram40_run0 : Option (Grid 12) := box13231_10_gram40_run0Rows.map Grid.ofRows
private theorem box13231_10_gram40_run0_eq : (box13231_10_gram38_right.bind (run row13231Orientation.signs 32 0xa052a0425042a532a251a52142a042503240213042ba5198a5b742a6a296a0b495b354b392b3b2537543914381435143b043504342b032b0b250b3a79384a3749374b074a07454b38473b043704350434031)) = box13231_10_gram40_run0 := by decide +kernel

private def box13231_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram40_run0.bind (run row13231Orientation.signs 9 0xa052a0425042a532a251a52142a042503240))).map Grid.toRows)
private def box13231_10_gram40_run32 : Option (Grid 12) := box13231_10_gram40_run32Rows.map Grid.ofRows
private theorem box13231_10_gram40_run32_eq : (box13231_10_gram40_run0.bind (run row13231Orientation.signs 9 0xa052a0425042a532a251a52142a042503240)) = box13231_10_gram40_run32 := by decide +kernel

private theorem box13231_10_gram40_run : box13231_10_gram38_right.bind (run row13231Orientation.signs 41 0xa052a0425042a532a251a52142a042503240213042ba5198a5b742a6a296a0b495b354b392b3b2537543914381435143b043504342b032b0b250b3a79384a3749374b074a07454b38473b043704350434031) = box13231_10_gram40_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0xa052a0425042a532a251a52142a042503240213042ba5198a5b742a6a296a0b495b354b392b3b2537543914381435143b043504342b032b0b250b3a79384a3749374b074a07454b38473b043704350434031 box13231_10_gram40_run0_eq (box13231_10_gram40_run32_eq)

def box13231_10_gram40 : Tree 12 := .close 41 0xa052a0425042a532a251a52142a042503240213042ba5198a5b742a6a296a0b495b354b392b3b2537543914381435143b043504342b032b0b250b3a79384a3749374b074a07454b38473b043704350434031
private theorem box13231_10_gram40_checked : box13231_10_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram40_run (by decide +kernel)

def box13231_10_gram38 : Tree 12 := .split 16 0x6052a5b77543504354b3b3a792a6a1b4b9a4b6a4ba74a974a374b17484737143 3 4 (57824868911364) box13231_10_gram39 box13231_10_gram40
private theorem box13231_10_gram38_checked : box13231_10_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram38_run box13231_10_gram38_left_eq box13231_10_gram38_right_eq box13231_10_gram39_checked box13231_10_gram40_checked

private def box13231_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram37_right.bind (run row13231Orientation.signs 32 0x90a660948043849090a660948043849090a66094804390a6609490a660b990a660b99052605260745043b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4ba74a974a374a0749074847375437043))).map Grid.toRows)
private def box13231_10_gram41_run0 : Option (Grid 12) := box13231_10_gram41_run0Rows.map Grid.ofRows
private theorem box13231_10_gram41_run0_eq : (box13231_10_gram37_right.bind (run row13231Orientation.signs 32 0x90a660948043849090a660948043849090a66094804390a6609490a660b990a660b99052605260745043b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4ba74a974a374a0749074847375437043)) = box13231_10_gram41_run0 := by decide +kernel

private def box13231_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram41_run0.bind (run row13231Orientation.signs 8 0x90a660948043849090a6609480438490))).map Grid.toRows)
private def box13231_10_gram41_run32 : Option (Grid 12) := box13231_10_gram41_run32Rows.map Grid.ofRows
private theorem box13231_10_gram41_run32_eq : (box13231_10_gram41_run0.bind (run row13231Orientation.signs 8 0x90a660948043849090a6609480438490)) = box13231_10_gram41_run32 := by decide +kernel

private theorem box13231_10_gram41_run : box13231_10_gram37_right.bind (run row13231Orientation.signs 40 0x90a660948043849090a660948043849090a66094804390a6609490a660b990a660b99052605260745043b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4ba74a974a374a0749074847375437043) = box13231_10_gram41_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x90a660948043849090a660948043849090a66094804390a6609490a660b990a660b99052605260745043b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4ba74a974a374a0749074847375437043 box13231_10_gram41_run0_eq (box13231_10_gram41_run32_eq)

private def box13231_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram41_run32 0 0 3 4 (57824868911364) false).map Grid.toRows)
private def box13231_10_gram41_left : Option (Grid 12) := box13231_10_gram41_leftRows.map Grid.ofRows
private theorem box13231_10_gram41_left_eq : splitChild? row13231Orientation.signs box13231_10_gram41_run32 0 0 3 4 (57824868911364) false = box13231_10_gram41_left := by decide +kernel

private def box13231_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram41_run32 0 0 3 4 (57824868911364) true).map Grid.toRows)
private def box13231_10_gram41_right : Option (Grid 12) := box13231_10_gram41_rightRows.map Grid.ofRows
private theorem box13231_10_gram41_right_eq : splitChild? row13231Orientation.signs box13231_10_gram41_run32 0 0 3 4 (57824868911364) true = box13231_10_gram41_right := by decide +kernel

private def box13231_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram41_left.bind (run row13231Orientation.signs 10 0x409890a6809460949084a0748473804340318490))).map Grid.toRows)
private def box13231_10_gram42_run0 : Option (Grid 12) := box13231_10_gram42_run0Rows.map Grid.ofRows
private theorem box13231_10_gram42_run0_eq : (box13231_10_gram41_left.bind (run row13231Orientation.signs 10 0x409890a6809460949084a0748473804340318490)) = box13231_10_gram42_run0 := by decide +kernel

private theorem box13231_10_gram42_run : box13231_10_gram41_left.bind (run row13231Orientation.signs 10 0x409890a6809460949084a0748473804340318490) = box13231_10_gram42_run0 :=
  box13231_10_gram42_run0_eq

def box13231_10_gram42 : Tree 12 := .close 10 0x409890a6809460949084a0748473804340318490
private theorem box13231_10_gram42_checked : box13231_10_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram42_run (by decide +kernel)

private def box13231_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram41_right.bind (run row13231Orientation.signs 9 0xa09660949084a07484738043704340318490))).map Grid.toRows)
private def box13231_10_gram43_run0 : Option (Grid 12) := box13231_10_gram43_run0Rows.map Grid.ofRows
private theorem box13231_10_gram43_run0_eq : (box13231_10_gram41_right.bind (run row13231Orientation.signs 9 0xa09660949084a07484738043704340318490)) = box13231_10_gram43_run0 := by decide +kernel

private theorem box13231_10_gram43_run : box13231_10_gram41_right.bind (run row13231Orientation.signs 9 0xa09660949084a07484738043704340318490) = box13231_10_gram43_run0 :=
  box13231_10_gram43_run0_eq

def box13231_10_gram43 : Tree 12 := .close 9 0xa09660949084a07484738043704340318490
private theorem box13231_10_gram43_checked : box13231_10_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram43_run (by decide +kernel)

def box13231_10_gram41 : Tree 12 := .split 40 0x90a660948043849090a660948043849090a66094804390a6609490a660b990a660b99052605260745043b6a476a495a454b3b04364a964a8a5b7b3a792a6b9a4ba74a974a374a0749074847375437043 3 4 (57824868911364) box13231_10_gram42 box13231_10_gram43
private theorem box13231_10_gram41_checked : box13231_10_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram41_run box13231_10_gram41_left_eq box13231_10_gram41_right_eq box13231_10_gram42_checked box13231_10_gram43_checked

def box13231_10_gram37 : Tree 12 := .split 6 0x5140b1a75043a04190414031 4 7 (-81732581130039) box13231_10_gram38 box13231_10_gram41
private theorem box13231_10_gram37_checked : box13231_10_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram37_run box13231_10_gram37_left_eq box13231_10_gram37_right_eq box13231_10_gram38_checked box13231_10_gram41_checked

def box13231_10_gram31 : Tree 12 := .split 4 0xa9b7a3b4ba749174 3 4 (46685152228993) box13231_10_gram32 box13231_10_gram37
private theorem box13231_10_gram31_checked : box13231_10_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram31_run box13231_10_gram31_left_eq box13231_10_gram31_right_eq box13231_10_gram32_checked box13231_10_gram37_checked

def box13231_10_gram21 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-93197953583197) box13231_10_gram22 box13231_10_gram31
theorem box13231_10_gram21_checked : box13231_10_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram21_run box13231_10_gram21_left_eq box13231_10_gram21_right_eq box13231_10_gram22_checked box13231_10_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
