module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

/-! # Gram checks for row 13231 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram23_left.bind (run row13231Orientation.signs 2 0x6497ba74))).map Grid.toRows)
private def box13231_15_gram24_run0 : Option (Grid 12) := box13231_15_gram24_run0Rows.map Grid.ofRows
private theorem box13231_15_gram24_run0_eq : (box13231_15_gram23_left.bind (run row13231Orientation.signs 2 0x6497ba74)) = box13231_15_gram24_run0 := by decide +kernel

private theorem box13231_15_gram24_run : box13231_15_gram23_left.bind (run row13231Orientation.signs 2 0x6497ba74) = box13231_15_gram24_run0 :=
  box13231_15_gram24_run0_eq

private def box13231_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram24_run0 0 0 3 4 (50899150641365) false).map Grid.toRows)
private def box13231_15_gram24_left : Option (Grid 12) := box13231_15_gram24_leftRows.map Grid.ofRows
private theorem box13231_15_gram24_left_eq : splitChild? row13231Orientation.signs box13231_15_gram24_run0 0 0 3 4 (50899150641365) false = box13231_15_gram24_left := by decide +kernel

private def box13231_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram24_run0 0 0 3 4 (50899150641365) true).map Grid.toRows)
private def box13231_15_gram24_right : Option (Grid 12) := box13231_15_gram24_rightRows.map Grid.ofRows
private theorem box13231_15_gram24_right_eq : splitChild? row13231Orientation.signs box13231_15_gram24_run0 0 0 3 4 (50899150641365) true = box13231_15_gram24_right := by decide +kernel

private def box13231_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram24_left.bind (run row13231Orientation.signs 11 0x70b3b043b05454b3b3a7a3b4b374a374504390414031))).map Grid.toRows)
private def box13231_15_gram25_run0 : Option (Grid 12) := box13231_15_gram25_run0Rows.map Grid.ofRows
private theorem box13231_15_gram25_run0_eq : (box13231_15_gram24_left.bind (run row13231Orientation.signs 11 0x70b3b043b05454b3b3a7a3b4b374a374504390414031)) = box13231_15_gram25_run0 := by decide +kernel

private theorem box13231_15_gram25_run : box13231_15_gram24_left.bind (run row13231Orientation.signs 11 0x70b3b043b05454b3b3a7a3b4b374a374504390414031) = box13231_15_gram25_run0 :=
  box13231_15_gram25_run0_eq

private def box13231_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram25_run0 0 0 4 7 (-103826710374963) false).map Grid.toRows)
private def box13231_15_gram25_left : Option (Grid 12) := box13231_15_gram25_leftRows.map Grid.ofRows
private theorem box13231_15_gram25_left_eq : splitChild? row13231Orientation.signs box13231_15_gram25_run0 0 0 4 7 (-103826710374963) false = box13231_15_gram25_left := by decide +kernel

private def box13231_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram25_run0 0 0 4 7 (-103826710374963) true).map Grid.toRows)
private def box13231_15_gram25_right : Option (Grid 12) := box13231_15_gram25_rightRows.map Grid.ofRows
private theorem box13231_15_gram25_right_eq : splitChild? row13231Orientation.signs box13231_15_gram25_run0 0 0 4 7 (-103826710374963) true = box13231_15_gram25_right := by decide +kernel

private def box13231_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram25_left.bind (run row13231Orientation.signs 27 0x6052a5b765a454b3754350439071b3a7a3b4a0b4b6a476a4619454b370b3b043a9b7a5b7b3a76497ba74b974a974a374917484737543))).map Grid.toRows)
private def box13231_15_gram26_run0 : Option (Grid 12) := box13231_15_gram26_run0Rows.map Grid.ofRows
private theorem box13231_15_gram26_run0_eq : (box13231_15_gram25_left.bind (run row13231Orientation.signs 27 0x6052a5b765a454b3754350439071b3a7a3b4a0b4b6a476a4619454b370b3b043a9b7a5b7b3a76497ba74b974a974a374917484737543)) = box13231_15_gram26_run0 := by decide +kernel

private theorem box13231_15_gram26_run : box13231_15_gram25_left.bind (run row13231Orientation.signs 27 0x6052a5b765a454b3754350439071b3a7a3b4a0b4b6a476a4619454b370b3b043a9b7a5b7b3a76497ba74b974a974a374917484737543) = box13231_15_gram26_run0 :=
  box13231_15_gram26_run0_eq

private def box13231_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram26_run0 0 0 3 4 (40387761297483) false).map Grid.toRows)
private def box13231_15_gram26_left : Option (Grid 12) := box13231_15_gram26_leftRows.map Grid.ofRows
private theorem box13231_15_gram26_left_eq : splitChild? row13231Orientation.signs box13231_15_gram26_run0 0 0 3 4 (40387761297483) false = box13231_15_gram26_left := by decide +kernel

private def box13231_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram26_run0 0 0 3 4 (40387761297483) true).map Grid.toRows)
private def box13231_15_gram26_right : Option (Grid 12) := box13231_15_gram26_rightRows.map Grid.ofRows
private theorem box13231_15_gram26_right_eq : splitChild? row13231Orientation.signs box13231_15_gram26_run0 0 0 3 4 (40387761297483) true = box13231_15_gram26_right := by decide +kernel

private def box13231_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram26_left.bind (run row13231Orientation.signs 32 0x9076908480437043605276a1769084909780617040986197609791a690a665a4a984a9745043605276a164706170a9b7a5b7a1b4a0b465a4b17454b37183a873b9437543b1438143b043904380435043605276a16170a5b7b3a7a3b4a1b465a4a58493845384a07454b384737543b143704350434031))).map Grid.toRows)
private def box13231_15_gram27_run0 : Option (Grid 12) := box13231_15_gram27_run0Rows.map Grid.ofRows
private theorem box13231_15_gram27_run0_eq : (box13231_15_gram26_left.bind (run row13231Orientation.signs 32 0x9076908480437043605276a1769084909780617040986197609791a690a665a4a984a9745043605276a164706170a9b7a5b7a1b4a0b465a4b17454b37183a873b9437543b1438143b043904380435043605276a16170a5b7b3a7a3b4a1b465a4a58493845384a07454b384737543b143704350434031)) = box13231_15_gram27_run0 := by decide +kernel

private def box13231_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram27_run0.bind (run row13231Orientation.signs 27 0x9076908480437043605276a1769084909780617040986197609791a690a665a4a984a9745043605276a164706170a9b7a5b7a1b4a0b4))).map Grid.toRows)
private def box13231_15_gram27_run32 : Option (Grid 12) := box13231_15_gram27_run32Rows.map Grid.ofRows
private theorem box13231_15_gram27_run32_eq : (box13231_15_gram27_run0.bind (run row13231Orientation.signs 27 0x9076908480437043605276a1769084909780617040986197609791a690a665a4a984a9745043605276a164706170a9b7a5b7a1b4a0b4)) = box13231_15_gram27_run32 := by decide +kernel

private theorem box13231_15_gram27_run : box13231_15_gram26_left.bind (run row13231Orientation.signs 59 0x9076908480437043605276a1769084909780617040986197609791a690a665a4a984a9745043605276a164706170a9b7a5b7a1b4a0b465a4b17454b37183a873b9437543b1438143b043904380435043605276a16170a5b7b3a7a3b4a1b465a4a58493845384a07454b384737543b143704350434031) = box13231_15_gram27_run32 :=
  run_from_eq row13231Orientation.signs 32 27 0x9076908480437043605276a1769084909780617040986197609791a690a665a4a984a9745043605276a164706170a9b7a5b7a1b4a0b465a4b17454b37183a873b9437543b1438143b043904380435043605276a16170a5b7b3a7a3b4a1b465a4a58493845384a07454b384737543b143704350434031 box13231_15_gram27_run0_eq (box13231_15_gram27_run32_eq)

def box13231_15_gram27 : Tree 12 := .close 59 0x9076908480437043605276a1769084909780617040986197609791a690a665a4a984a9745043605276a164706170a9b7a5b7a1b4a0b465a4b17454b37183a873b9437543b1438143b043904380435043605276a16170a5b7b3a7a3b4a1b465a4a58493845384a07454b384737543b143704350434031
private theorem box13231_15_gram27_checked : box13231_15_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram27_run (by decide +kernel)

private def box13231_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram26_right.bind (run row13231Orientation.signs 29 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a49084b174907454b3b18371838473b843b1438143b0438043704350434031))).map Grid.toRows)
private def box13231_15_gram28_run0 : Option (Grid 12) := box13231_15_gram28_run0Rows.map Grid.ofRows
private theorem box13231_15_gram28_run0_eq : (box13231_15_gram26_right.bind (run row13231Orientation.signs 29 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a49084b174907454b3b18371838473b843b1438143b0438043704350434031)) = box13231_15_gram28_run0 := by decide +kernel

private theorem box13231_15_gram28_run : box13231_15_gram26_right.bind (run row13231Orientation.signs 29 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a49084b174907454b3b18371838473b843b1438143b0438043704350434031) = box13231_15_gram28_run0 :=
  box13231_15_gram28_run0_eq

def box13231_15_gram28 : Tree 12 := .close 29 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a49084b174907454b3b18371838473b843b1438143b0438043704350434031
private theorem box13231_15_gram28_checked : box13231_15_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram28_run (by decide +kernel)

def box13231_15_gram26 : Tree 12 := .split 27 0x6052a5b765a454b3754350439071b3a7a3b4a0b4b6a476a4619454b370b3b043a9b7a5b7b3a76497ba74b974a974a374917484737543 3 4 (40387761297483) box13231_15_gram27 box13231_15_gram28
private theorem box13231_15_gram26_checked : box13231_15_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram26_run box13231_15_gram26_left_eq box13231_15_gram26_right_eq box13231_15_gram27_checked box13231_15_gram28_checked

private def box13231_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram25_right.bind (run row13231Orientation.signs 19 0xa5b75174754351b4a0b4b9a4a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a374a1748473))).map Grid.toRows)
private def box13231_15_gram29_run0 : Option (Grid 12) := box13231_15_gram29_run0Rows.map Grid.ofRows
private theorem box13231_15_gram29_run0_eq : (box13231_15_gram25_right.bind (run row13231Orientation.signs 19 0xa5b75174754351b4a0b4b9a4a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a374a1748473)) = box13231_15_gram29_run0 := by decide +kernel

private theorem box13231_15_gram29_run : box13231_15_gram25_right.bind (run row13231Orientation.signs 19 0xa5b75174754351b4a0b4b9a4a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a374a1748473) = box13231_15_gram29_run0 :=
  box13231_15_gram29_run0_eq

private def box13231_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram29_run0 0 0 3 4 (40387761297483) false).map Grid.toRows)
private def box13231_15_gram29_left : Option (Grid 12) := box13231_15_gram29_leftRows.map Grid.ofRows
private theorem box13231_15_gram29_left_eq : splitChild? row13231Orientation.signs box13231_15_gram29_run0 0 0 3 4 (40387761297483) false = box13231_15_gram29_left := by decide +kernel

private def box13231_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram29_run0 0 0 3 4 (40387761297483) true).map Grid.toRows)
private def box13231_15_gram29_right : Option (Grid 12) := box13231_15_gram29_rightRows.map Grid.ofRows
private theorem box13231_15_gram29_right_eq : splitChild? row13231Orientation.signs box13231_15_gram29_run0 0 0 3 4 (40387761297483) true = box13231_15_gram29_right := by decide +kernel

private def box13231_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram29_left.bind (run row13231Orientation.signs 32 0x83748490409890a6a974605265a197806170a5b7609790a66194607475435143605276a165a16470617060b9a5b790a65384754351435043605276a165a1617061a8a5b7a1b4a0b454b371837543b14381435143b043904380435043605265a46194938453849174a07454b38473704350434031))).map Grid.toRows)
private def box13231_15_gram30_run0 : Option (Grid 12) := box13231_15_gram30_run0Rows.map Grid.ofRows
private theorem box13231_15_gram30_run0_eq : (box13231_15_gram29_left.bind (run row13231Orientation.signs 32 0x83748490409890a6a974605265a197806170a5b7609790a66194607475435143605276a165a16470617060b9a5b790a65384754351435043605276a165a1617061a8a5b7a1b4a0b454b371837543b14381435143b043904380435043605265a46194938453849174a07454b38473704350434031)) = box13231_15_gram30_run0 := by decide +kernel

private def box13231_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram30_run0.bind (run row13231Orientation.signs 26 0x83748490409890a6a974605265a197806170a5b7609790a66194607475435143605276a165a16470617060b9a5b790a653847543))).map Grid.toRows)
private def box13231_15_gram30_run32 : Option (Grid 12) := box13231_15_gram30_run32Rows.map Grid.ofRows
private theorem box13231_15_gram30_run32_eq : (box13231_15_gram30_run0.bind (run row13231Orientation.signs 26 0x83748490409890a6a974605265a197806170a5b7609790a66194607475435143605276a165a16470617060b9a5b790a653847543)) = box13231_15_gram30_run32 := by decide +kernel

private theorem box13231_15_gram30_run : box13231_15_gram29_left.bind (run row13231Orientation.signs 58 0x83748490409890a6a974605265a197806170a5b7609790a66194607475435143605276a165a16470617060b9a5b790a65384754351435043605276a165a1617061a8a5b7a1b4a0b454b371837543b14381435143b043904380435043605265a46194938453849174a07454b38473704350434031) = box13231_15_gram30_run32 :=
  run_from_eq row13231Orientation.signs 32 26 0x83748490409890a6a974605265a197806170a5b7609790a66194607475435143605276a165a16470617060b9a5b790a65384754351435043605276a165a1617061a8a5b7a1b4a0b454b371837543b14381435143b043904380435043605265a46194938453849174a07454b38473704350434031 box13231_15_gram30_run0_eq (box13231_15_gram30_run32_eq)

def box13231_15_gram30 : Tree 12 := .close 58 0x83748490409890a6a974605265a197806170a5b7609790a66194607475435143605276a165a16470617060b9a5b790a65384754351435043605276a165a1617061a8a5b7a1b4a0b454b371837543b14381435143b043904380435043605265a46194938453849174a07454b38473704350434031
private theorem box13231_15_gram30_checked : box13231_15_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram30_run (by decide +kernel)

private def box13231_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram29_right.bind (run row13231Orientation.signs 32 0x7096605276a165a1617060b9a5b790a6a1b4a0b4619471837543b143914381435143b0439043605276a161a8b3a7a1b465a4619493845384a3749174517454b38473b14381437143704350434031))).map Grid.toRows)
private def box13231_15_gram31_run0 : Option (Grid 12) := box13231_15_gram31_run0Rows.map Grid.ofRows
private theorem box13231_15_gram31_run0_eq : (box13231_15_gram29_right.bind (run row13231Orientation.signs 32 0x7096605276a165a1617060b9a5b790a6a1b4a0b4619471837543b143914381435143b0439043605276a161a8b3a7a1b465a4619493845384a3749174517454b38473b14381437143704350434031)) = box13231_15_gram31_run0 := by decide +kernel

private def box13231_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram31_run0.bind (run row13231Orientation.signs 7 0x7096605276a165a1617060b9a5b7))).map Grid.toRows)
private def box13231_15_gram31_run32 : Option (Grid 12) := box13231_15_gram31_run32Rows.map Grid.ofRows
private theorem box13231_15_gram31_run32_eq : (box13231_15_gram31_run0.bind (run row13231Orientation.signs 7 0x7096605276a165a1617060b9a5b7)) = box13231_15_gram31_run32 := by decide +kernel

private theorem box13231_15_gram31_run : box13231_15_gram29_right.bind (run row13231Orientation.signs 39 0x7096605276a165a1617060b9a5b790a6a1b4a0b4619471837543b143914381435143b0439043605276a161a8b3a7a1b465a4619493845384a3749174517454b38473b14381437143704350434031) = box13231_15_gram31_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0x7096605276a165a1617060b9a5b790a6a1b4a0b4619471837543b143914381435143b0439043605276a161a8b3a7a1b465a4619493845384a3749174517454b38473b14381437143704350434031 box13231_15_gram31_run0_eq (box13231_15_gram31_run32_eq)

def box13231_15_gram31 : Tree 12 := .close 39 0x7096605276a165a1617060b9a5b790a6a1b4a0b4619471837543b143914381435143b0439043605276a161a8b3a7a1b465a4619493845384a3749174517454b38473b14381437143704350434031
private theorem box13231_15_gram31_checked : box13231_15_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram31_run (by decide +kernel)

def box13231_15_gram29 : Tree 12 := .split 19 0xa5b75174754351b4a0b4b9a4a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a374a1748473 3 4 (40387761297483) box13231_15_gram30 box13231_15_gram31
private theorem box13231_15_gram29_checked : box13231_15_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram29_run box13231_15_gram29_left_eq box13231_15_gram29_right_eq box13231_15_gram30_checked box13231_15_gram31_checked

def box13231_15_gram25 : Tree 12 := .split 11 0x70b3b043b05454b3b3a7a3b4b374a374504390414031 4 7 (-103826710374963) box13231_15_gram26 box13231_15_gram29
private theorem box13231_15_gram25_checked : box13231_15_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram25_run box13231_15_gram25_left_eq box13231_15_gram25_right_eq box13231_15_gram26_checked box13231_15_gram29_checked

private def box13231_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram24_right.bind (run row13231Orientation.signs 8 0x70838043a3b4b0548473504390414031))).map Grid.toRows)
private def box13231_15_gram32_run0 : Option (Grid 12) := box13231_15_gram32_run0Rows.map Grid.ofRows
private theorem box13231_15_gram32_run0_eq : (box13231_15_gram24_right.bind (run row13231Orientation.signs 8 0x70838043a3b4b0548473504390414031)) = box13231_15_gram32_run0 := by decide +kernel

private theorem box13231_15_gram32_run : box13231_15_gram24_right.bind (run row13231Orientation.signs 8 0x70838043a3b4b0548473504390414031) = box13231_15_gram32_run0 :=
  box13231_15_gram32_run0_eq

private def box13231_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram32_run0 0 0 4 7 (-103826710374963) false).map Grid.toRows)
private def box13231_15_gram32_left : Option (Grid 12) := box13231_15_gram32_leftRows.map Grid.ofRows
private theorem box13231_15_gram32_left_eq : splitChild? row13231Orientation.signs box13231_15_gram32_run0 0 0 4 7 (-103826710374963) false = box13231_15_gram32_left := by decide +kernel

private def box13231_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram32_run0 0 0 4 7 (-103826710374963) true).map Grid.toRows)
private def box13231_15_gram32_right : Option (Grid 12) := box13231_15_gram32_rightRows.map Grid.ofRows
private theorem box13231_15_gram32_right_eq : splitChild? row13231Orientation.signs box13231_15_gram32_run0 0 0 4 7 (-103826710374963) true = box13231_15_gram32_right := by decide +kernel

private def box13231_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram32_left.bind (run row13231Orientation.signs 19 0xb174a5b354b3b140b3a7a3b4b043b3a7b6a476a46194a374a9b7a5b76497a3b4ba74a9749174))).map Grid.toRows)
private def box13231_15_gram33_run0 : Option (Grid 12) := box13231_15_gram33_run0Rows.map Grid.ofRows
private theorem box13231_15_gram33_run0_eq : (box13231_15_gram32_left.bind (run row13231Orientation.signs 19 0xb174a5b354b3b140b3a7a3b4b043b3a7b6a476a46194a374a9b7a5b76497a3b4ba74a9749174)) = box13231_15_gram33_run0 := by decide +kernel

private theorem box13231_15_gram33_run : box13231_15_gram32_left.bind (run row13231Orientation.signs 19 0xb174a5b354b3b140b3a7a3b4b043b3a7b6a476a46194a374a9b7a5b76497a3b4ba74a9749174) = box13231_15_gram33_run0 :=
  box13231_15_gram33_run0_eq

private def box13231_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram33_run0 0 0 3 4 (61410539985247) false).map Grid.toRows)
private def box13231_15_gram33_left : Option (Grid 12) := box13231_15_gram33_leftRows.map Grid.ofRows
private theorem box13231_15_gram33_left_eq : splitChild? row13231Orientation.signs box13231_15_gram33_run0 0 0 3 4 (61410539985247) false = box13231_15_gram33_left := by decide +kernel

private def box13231_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram33_run0 0 0 3 4 (61410539985247) true).map Grid.toRows)
private def box13231_15_gram33_right : Option (Grid 12) := box13231_15_gram33_rightRows.map Grid.ofRows
private theorem box13231_15_gram33_right_eq : splitChild? row13231Orientation.signs box13231_15_gram33_run0 0 0 3 4 (61410539985247) true = box13231_15_gram33_right := by decide +kernel

private def box13231_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram33_left.bind (run row13231Orientation.signs 32 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a4609490846074a5b354b3b1437143b0439043804350436052a5b7b3a7a3b465a4a5849384a37454b37183847375438143704350434031))).map Grid.toRows)
private def box13231_15_gram34_run0 : Option (Grid 12) := box13231_15_gram34_run0Rows.map Grid.ofRows
private theorem box13231_15_gram34_run0_eq : (box13231_15_gram33_left.bind (run row13231Orientation.signs 32 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a4609490846074a5b354b3b1437143b0439043804350436052a5b7b3a7a3b465a4a5849384a37454b37183847375438143704350434031)) = box13231_15_gram34_run0 := by decide +kernel

private def box13231_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram34_run0.bind (run row13231Orientation.signs 9 0x9076609490848043605276a1849097806170))).map Grid.toRows)
private def box13231_15_gram34_run32 : Option (Grid 12) := box13231_15_gram34_run32Rows.map Grid.ofRows
private theorem box13231_15_gram34_run32_eq : (box13231_15_gram34_run0.bind (run row13231Orientation.signs 9 0x9076609490848043605276a1849097806170)) = box13231_15_gram34_run32 := by decide +kernel

private theorem box13231_15_gram34_run : box13231_15_gram33_left.bind (run row13231Orientation.signs 41 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a4609490846074a5b354b3b1437143b0439043804350436052a5b7b3a7a3b465a4a5849384a37454b37183847375438143704350434031) = box13231_15_gram34_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a4609490846074a5b354b3b1437143b0439043804350436052a5b7b3a7a3b465a4a5849384a37454b37183847375438143704350434031 box13231_15_gram34_run0_eq (box13231_15_gram34_run32_eq)

def box13231_15_gram34 : Tree 12 := .close 41 0x9076609490848043605276a184909780617060b990a6a1b4a0b465a4609490846074a5b354b3b1437143b0439043804350436052a5b7b3a7a3b465a4a5849384a37454b37183847375438143704350434031
private theorem box13231_15_gram34_checked : box13231_15_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram34_run (by decide +kernel)

private def box13231_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram33_right.bind (run row13231Orientation.signs 32 0x8054804350626071849061706197907665b390438043605276a163a061706197b6a49384607465b376a163a0647061706052a0b465a46074a5b354b37143504376a1b3a763a7a3b4a1b4a374937471838473b1438143b043704390414031))).map Grid.toRows)
private def box13231_15_gram35_run0 : Option (Grid 12) := box13231_15_gram35_run0Rows.map Grid.ofRows
private theorem box13231_15_gram35_run0_eq : (box13231_15_gram33_right.bind (run row13231Orientation.signs 32 0x8054804350626071849061706197907665b390438043605276a163a061706197b6a49384607465b376a163a0647061706052a0b465a46074a5b354b37143504376a1b3a763a7a3b4a1b4a374937471838473b1438143b043704390414031)) = box13231_15_gram35_run0 := by decide +kernel

private def box13231_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram35_run0.bind (run row13231Orientation.signs 15 0x8054804350626071849061706197907665b390438043605276a163a06170))).map Grid.toRows)
private def box13231_15_gram35_run32 : Option (Grid 12) := box13231_15_gram35_run32Rows.map Grid.ofRows
private theorem box13231_15_gram35_run32_eq : (box13231_15_gram35_run0.bind (run row13231Orientation.signs 15 0x8054804350626071849061706197907665b390438043605276a163a06170)) = box13231_15_gram35_run32 := by decide +kernel

private theorem box13231_15_gram35_run : box13231_15_gram33_right.bind (run row13231Orientation.signs 47 0x8054804350626071849061706197907665b390438043605276a163a061706197b6a49384607465b376a163a0647061706052a0b465a46074a5b354b37143504376a1b3a763a7a3b4a1b4a374937471838473b1438143b043704390414031) = box13231_15_gram35_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0x8054804350626071849061706197907665b390438043605276a163a061706197b6a49384607465b376a163a0647061706052a0b465a46074a5b354b37143504376a1b3a763a7a3b4a1b4a374937471838473b1438143b043704390414031 box13231_15_gram35_run0_eq (box13231_15_gram35_run32_eq)

def box13231_15_gram35 : Tree 12 := .close 47 0x8054804350626071849061706197907665b390438043605276a163a061706197b6a49384607465b376a163a0647061706052a0b465a46074a5b354b37143504376a1b3a763a7a3b4a1b4a374937471838473b1438143b043704390414031
private theorem box13231_15_gram35_checked : box13231_15_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram35_run (by decide +kernel)

def box13231_15_gram33 : Tree 12 := .split 19 0xb174a5b354b3b140b3a7a3b4b043b3a7b6a476a46194a374a9b7a5b76497a3b4ba74a9749174 3 4 (61410539985247) box13231_15_gram34 box13231_15_gram35
private theorem box13231_15_gram33_checked : box13231_15_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram33_run box13231_15_gram33_left_eq box13231_15_gram33_right_eq box13231_15_gram34_checked box13231_15_gram35_checked

private def box13231_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram32_right.bind (run row13231Orientation.signs 13 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473))).map Grid.toRows)
private def box13231_15_gram36_run0 : Option (Grid 12) := box13231_15_gram36_run0Rows.map Grid.ofRows
private theorem box13231_15_gram36_run0_eq : (box13231_15_gram32_right.bind (run row13231Orientation.signs 13 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473)) = box13231_15_gram36_run0 := by decide +kernel

private theorem box13231_15_gram36_run : box13231_15_gram32_right.bind (run row13231Orientation.signs 13 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473) = box13231_15_gram36_run0 :=
  box13231_15_gram36_run0_eq

private def box13231_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram36_run0 0 0 3 4 (61410539985247) false).map Grid.toRows)
private def box13231_15_gram36_left : Option (Grid 12) := box13231_15_gram36_leftRows.map Grid.ofRows
private theorem box13231_15_gram36_left_eq : splitChild? row13231Orientation.signs box13231_15_gram36_run0 0 0 3 4 (61410539985247) false = box13231_15_gram36_left := by decide +kernel

private def box13231_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram36_run0 0 0 3 4 (61410539985247) true).map Grid.toRows)
private def box13231_15_gram36_right : Option (Grid 12) := box13231_15_gram36_rightRows.map Grid.ofRows
private theorem box13231_15_gram36_right_eq : splitChild? row13231Orientation.signs box13231_15_gram36_run0 0 0 3 4 (61410539985247) true = box13231_15_gram36_right := by decide +kernel

private def box13231_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram36_left.bind (run row13231Orientation.signs 32 0x90a6a0966074605276a165a1617076a1617060b951a8a5b7a1b4a0b461949084a8737543b143914381435143b04380435043605276a1b3a7a1b461949384a374b1749174907454b384737143704350434031))).map Grid.toRows)
private def box13231_15_gram37_run0 : Option (Grid 12) := box13231_15_gram37_run0Rows.map Grid.ofRows
private theorem box13231_15_gram37_run0_eq : (box13231_15_gram36_left.bind (run row13231Orientation.signs 32 0x90a6a0966074605276a165a1617076a1617060b951a8a5b7a1b4a0b461949084a8737543b143914381435143b04380435043605276a1b3a7a1b461949384a374b1749174907454b384737143704350434031)) = box13231_15_gram37_run0 := by decide +kernel

private def box13231_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram37_run0.bind (run row13231Orientation.signs 9 0x90a6a0966074605276a165a1617076a16170))).map Grid.toRows)
private def box13231_15_gram37_run32 : Option (Grid 12) := box13231_15_gram37_run32Rows.map Grid.ofRows
private theorem box13231_15_gram37_run32_eq : (box13231_15_gram37_run0.bind (run row13231Orientation.signs 9 0x90a6a0966074605276a165a1617076a16170)) = box13231_15_gram37_run32 := by decide +kernel

private theorem box13231_15_gram37_run : box13231_15_gram36_left.bind (run row13231Orientation.signs 41 0x90a6a0966074605276a165a1617076a1617060b951a8a5b7a1b4a0b461949084a8737543b143914381435143b04380435043605276a1b3a7a1b461949384a374b1749174907454b384737143704350434031) = box13231_15_gram37_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0x90a6a0966074605276a165a1617076a1617060b951a8a5b7a1b4a0b461949084a8737543b143914381435143b04380435043605276a1b3a7a1b461949384a374b1749174907454b384737143704350434031 box13231_15_gram37_run0_eq (box13231_15_gram37_run32_eq)

def box13231_15_gram37 : Tree 12 := .close 41 0x90a6a0966074605276a165a1617076a1617060b951a8a5b7a1b4a0b461949084a8737543b143914381435143b04380435043605276a1b3a7a1b461949384a374b1749174907454b384737143704350434031
private theorem box13231_15_gram37_checked : box13231_15_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram37_run (by decide +kernel)

private def box13231_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram36_right.bind (run row13231Orientation.signs 32 0xa0525042a532a2713240213072b932b9429792a642a6a296a285b25382437243a53272a142a1a52192b082a072a032a042502130a29692b3b2535043a87132a0a296a1b4a0b49084a5b354b381435143b043804392b042b0b250b3a793849084a374b174b074907484737143b0438043704350434031))).map Grid.toRows)
private def box13231_15_gram38_run0 : Option (Grid 12) := box13231_15_gram38_run0Rows.map Grid.ofRows
private theorem box13231_15_gram38_run0_eq : (box13231_15_gram36_right.bind (run row13231Orientation.signs 32 0xa0525042a532a2713240213072b932b9429792a642a6a296a285b25382437243a53272a142a1a52192b082a072a032a042502130a29692b3b2535043a87132a0a296a1b4a0b49084a5b354b381435143b043804392b042b0b250b3a793849084a374b174b074907484737143b0438043704350434031)) = box13231_15_gram38_run0 := by decide +kernel

private def box13231_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram38_run0.bind (run row13231Orientation.signs 27 0xa0525042a532a2713240213072b932b9429792a642a6a296a285b25382437243a53272a142a1a52192b082a072a032a042502130a296))).map Grid.toRows)
private def box13231_15_gram38_run32 : Option (Grid 12) := box13231_15_gram38_run32Rows.map Grid.ofRows
private theorem box13231_15_gram38_run32_eq : (box13231_15_gram38_run0.bind (run row13231Orientation.signs 27 0xa0525042a532a2713240213072b932b9429792a642a6a296a285b25382437243a53272a142a1a52192b082a072a032a042502130a296)) = box13231_15_gram38_run32 := by decide +kernel

private theorem box13231_15_gram38_run : box13231_15_gram36_right.bind (run row13231Orientation.signs 59 0xa0525042a532a2713240213072b932b9429792a642a6a296a285b25382437243a53272a142a1a52192b082a072a032a042502130a29692b3b2535043a87132a0a296a1b4a0b49084a5b354b381435143b043804392b042b0b250b3a793849084a374b174b074907484737143b0438043704350434031) = box13231_15_gram38_run32 :=
  run_from_eq row13231Orientation.signs 32 27 0xa0525042a532a2713240213072b932b9429792a642a6a296a285b25382437243a53272a142a1a52192b082a072a032a042502130a29692b3b2535043a87132a0a296a1b4a0b49084a5b354b381435143b043804392b042b0b250b3a793849084a374b174b074907484737143b0438043704350434031 box13231_15_gram38_run0_eq (box13231_15_gram38_run32_eq)

def box13231_15_gram38 : Tree 12 := .close 59 0xa0525042a532a2713240213072b932b9429792a642a6a296a285b25382437243a53272a142a1a52192b082a072a032a042502130a29692b3b2535043a87132a0a296a1b4a0b49084a5b354b381435143b043804392b042b0b250b3a793849084a374b174b074907484737143b0438043704350434031
private theorem box13231_15_gram38_checked : box13231_15_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram38_run (by decide +kernel)

def box13231_15_gram36 : Tree 12 := .split 13 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473 3 4 (61410539985247) box13231_15_gram37 box13231_15_gram38
private theorem box13231_15_gram36_checked : box13231_15_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram36_run box13231_15_gram36_left_eq box13231_15_gram36_right_eq box13231_15_gram37_checked box13231_15_gram38_checked

def box13231_15_gram32 : Tree 12 := .split 8 0x70838043a3b4b0548473504390414031 4 7 (-103826710374963) box13231_15_gram33 box13231_15_gram36
private theorem box13231_15_gram32_checked : box13231_15_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram32_run box13231_15_gram32_left_eq box13231_15_gram32_right_eq box13231_15_gram33_checked box13231_15_gram36_checked

def box13231_15_gram24 : Tree 12 := .split 2 0x6497ba74 3 4 (50899150641365) box13231_15_gram25 box13231_15_gram32
theorem box13231_15_gram24_checked : box13231_15_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram24_run box13231_15_gram24_left_eq box13231_15_gram24_right_eq box13231_15_gram25_checked box13231_15_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
