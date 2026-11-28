module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2218_run : box27686_30_gram2217_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2217_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2217_left

private def box27686_30_gram2218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2217_left 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2218_left : Option (Grid 12) := box27686_30_gram2218_leftRows.map Grid.ofRows
private theorem box27686_30_gram2218_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2217_left 0 0 1 7 (-84639442869885) false = box27686_30_gram2218_left := by decide +kernel

private def box27686_30_gram2218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2217_left 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2218_right : Option (Grid 12) := box27686_30_gram2218_rightRows.map Grid.ofRows
private theorem box27686_30_gram2218_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2217_left 0 0 1 7 (-84639442869885) true = box27686_30_gram2218_right := by decide +kernel

private def box27686_30_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2218_left.bind (run row27686Orientation.signs 32 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a9409140b398b794917498a390a38493a98397839873a073a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram2219_run0 : Option (Grid 12) := box27686_30_gram2219_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2219_run0_eq : (box27686_30_gram2218_left.bind (run row27686Orientation.signs 32 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a9409140b398b794917498a390a38493a98397839873a073a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031)) = box27686_30_gram2219_run0 := by decide +kernel

private def box27686_30_gram2219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2219_run0.bind (run row27686Orientation.signs 32 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a940))).map Grid.toRows)
private def box27686_30_gram2219_run32 : Option (Grid 12) := box27686_30_gram2219_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2219_run32_eq : (box27686_30_gram2219_run0.bind (run row27686Orientation.signs 32 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a940)) = box27686_30_gram2219_run32 := by decide +kernel

private def box27686_30_gram2219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2219_run32.bind (run row27686Orientation.signs 13 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba32))).map Grid.toRows)
private def box27686_30_gram2219_run64 : Option (Grid 12) := box27686_30_gram2219_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2219_run64_eq : (box27686_30_gram2219_run32.bind (run row27686Orientation.signs 13 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba32)) = box27686_30_gram2219_run64 := by decide +kernel

private theorem box27686_30_gram2219_run : box27686_30_gram2218_left.bind (run row27686Orientation.signs 77 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a9409140b398b794917498a390a38493a98397839873a073a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031) = box27686_30_gram2219_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a9409140b398b794917498a390a38493a98397839873a073a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031 box27686_30_gram2219_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a940 box27686_30_gram2219_run32_eq (box27686_30_gram2219_run64_eq))

private def box27686_30_gram2219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2219_run64 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2219_left : Option (Grid 12) := box27686_30_gram2219_leftRows.map Grid.ofRows
private theorem box27686_30_gram2219_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2219_run64 0 0 3 7 (27674355206101) false = box27686_30_gram2219_left := by decide +kernel

private def box27686_30_gram2219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2219_run64 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2219_right : Option (Grid 12) := box27686_30_gram2219_rightRows.map Grid.ofRows
private theorem box27686_30_gram2219_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2219_run64 0 0 3 7 (27674355206101) true = box27686_30_gram2219_right := by decide +kernel

private def box27686_30_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2219_left.bind (run row27686Orientation.signs 27 0xb562b28182b9b2a8b19852b6b175b265b184917498a397a392a382a3a983ba73b573b273a2738273527381732173b732a37153713270))).map Grid.toRows)
private def box27686_30_gram2220_run0 : Option (Grid 12) := box27686_30_gram2220_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2220_run0_eq : (box27686_30_gram2219_left.bind (run row27686Orientation.signs 27 0xb562b28182b9b2a8b19852b6b175b265b184917498a397a392a382a3a983ba73b573b273a2738273527381732173b732a37153713270)) = box27686_30_gram2220_run0 := by decide +kernel

private theorem box27686_30_gram2220_run : box27686_30_gram2219_left.bind (run row27686Orientation.signs 27 0xb562b28182b9b2a8b19852b6b175b265b184917498a397a392a382a3a983ba73b573b273a2738273527381732173b732a37153713270) = box27686_30_gram2220_run0 :=
  box27686_30_gram2220_run0_eq

def box27686_30_gram2220 : Tree 12 := .close 27 0xb562b28182b9b2a8b19852b6b175b265b184917498a397a392a382a3a983ba73b573b273a2738273527381732173b732a37153713270
private theorem box27686_30_gram2220_checked : box27686_30_gram2220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2219_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2220_run (by decide +kernel)

private def box27686_30_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2219_right.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b7323270b7a8b39898a387a3a3717031))).map Grid.toRows)
private def box27686_30_gram2221_run0 : Option (Grid 12) := box27686_30_gram2221_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2221_run0_eq : (box27686_30_gram2219_right.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b7323270b7a8b39898a387a3a3717031)) = box27686_30_gram2221_run0 := by decide +kernel

private theorem box27686_30_gram2221_run : box27686_30_gram2219_right.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b7323270b7a8b39898a387a3a3717031) = box27686_30_gram2221_run0 :=
  box27686_30_gram2221_run0_eq

def box27686_30_gram2221 : Tree 12 := .close 12 0x52b6b573b2735273b7323270b7a8b39898a387a3a3717031
private theorem box27686_30_gram2221_checked : box27686_30_gram2221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2219_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2221_run (by decide +kernel)

def box27686_30_gram2219 : Tree 12 := .split 77 0xb7a8b265b573b792ba32b265b573b792b7a8b265b573b792ba328741b398b26598a38193b573b792a9409140b26590a3b573b79292a0a9409740b265b573b7818741b398b19898a392a390a3b1938193a273527384713270a9409140b398b794917498a390a38493a98397839873a073a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031 3 7 (27674355206101) box27686_30_gram2220 box27686_30_gram2221
private theorem box27686_30_gram2219_checked : box27686_30_gram2219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2218_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2219_run box27686_30_gram2219_left_eq box27686_30_gram2219_right_eq box27686_30_gram2220_checked box27686_30_gram2221_checked

private def box27686_30_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2218_right.bind (run row27686Orientation.signs 25 0x84938173847170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram2222_run0 : Option (Grid 12) := box27686_30_gram2222_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2222_run0_eq : (box27686_30_gram2218_right.bind (run row27686Orientation.signs 25 0x84938173847170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031)) = box27686_30_gram2222_run0 := by decide +kernel

private theorem box27686_30_gram2222_run : box27686_30_gram2218_right.bind (run row27686Orientation.signs 25 0x84938173847170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031) = box27686_30_gram2222_run0 :=
  box27686_30_gram2222_run0_eq

private def box27686_30_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2222_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2222_left : Option (Grid 12) := box27686_30_gram2222_leftRows.map Grid.ofRows
private theorem box27686_30_gram2222_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2222_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2222_left := by decide +kernel

private def box27686_30_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2222_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2222_right : Option (Grid 12) := box27686_30_gram2222_rightRows.map Grid.ofRows
private theorem box27686_30_gram2222_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2222_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2222_right := by decide +kernel

private def box27686_30_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2222_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a2738273527381732173a073a65376536352847170518741a341503140313270a940974097a387a390a38493a98352738173a0735073914363728471a37153714371874170313270))).map Grid.toRows)
private def box27686_30_gram2223_run0 : Option (Grid 12) := box27686_30_gram2223_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2223_run0_eq : (box27686_30_gram2222_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a2738273527381732173a073a65376536352847170518741a341503140313270a940974097a387a390a38493a98352738173a0735073914363728471a37153714371874170313270)) = box27686_30_gram2223_run0 := by decide +kernel

private def box27686_30_gram2223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2223_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a273827352738173))).map Grid.toRows)
private def box27686_30_gram2223_run32 : Option (Grid 12) := box27686_30_gram2223_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2223_run32_eq : (box27686_30_gram2223_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a273827352738173)) = box27686_30_gram2223_run32 := by decide +kernel

private def box27686_30_gram2223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2223_run32.bind (run row27686Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box27686_30_gram2223_run64 : Option (Grid 12) := box27686_30_gram2223_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2223_run64_eq : (box27686_30_gram2223_run32.bind (run row27686Orientation.signs 1 0x63b8)) = box27686_30_gram2223_run64 := by decide +kernel

private theorem box27686_30_gram2223_run : box27686_30_gram2222_left.bind (run row27686Orientation.signs 65 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a2738273527381732173a073a65376536352847170518741a341503140313270a940974097a387a390a38493a98352738173a0735073914363728471a37153714371874170313270) = box27686_30_gram2223_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a2738273527381732173a073a65376536352847170518741a341503140313270a940974097a387a390a38493a98352738173a0735073914363728471a37153714371874170313270 box27686_30_gram2223_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a273827352738173 box27686_30_gram2223_run32_eq (box27686_30_gram2223_run64_eq))

def box27686_30_gram2223 : Tree 12 := .close 65 0x63b8b39898b696836352862186b963b996b8b39861a598a396a38273527381732173635296718741a62186213270a94061a587a390a3a9839873a2738273527381732173a073a65376536352847170518741a341503140313270a940974097a387a390a38493a98352738173a0735073914363728471a37153714371874170313270
private theorem box27686_30_gram2223_checked : box27686_30_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2222_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2223_run (by decide +kernel)

private def box27686_30_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2222_right.bind (run row27686Orientation.signs 32 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a2738273527381732173a6537692635284718741403192a03270a940974097a387a392a390a38493a983a27352738173a073914363728471a371637153714371874170313270))).map Grid.toRows)
private def box27686_30_gram2224_run0 : Option (Grid 12) := box27686_30_gram2224_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2224_run0_eq : (box27686_30_gram2222_right.bind (run row27686Orientation.signs 32 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a2738273527381732173a6537692635284718741403192a03270a940974097a387a392a390a38493a983a27352738173a073914363728471a371637153714371874170313270)) = box27686_30_gram2224_run0 := by decide +kernel

private def box27686_30_gram2224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2224_run0.bind (run row27686Orientation.signs 32 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a27382735273))).map Grid.toRows)
private def box27686_30_gram2224_run32 : Option (Grid 12) := box27686_30_gram2224_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2224_run32_eq : (box27686_30_gram2224_run0.bind (run row27686Orientation.signs 32 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a27382735273)) = box27686_30_gram2224_run32 := by decide +kernel

private def box27686_30_gram2224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2224_run32.bind (run row27686Orientation.signs 10 0x7632769163a961a996b8a685617598a396a38573))).map Grid.toRows)
private def box27686_30_gram2224_run64 : Option (Grid 12) := box27686_30_gram2224_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2224_run64_eq : (box27686_30_gram2224_run32.bind (run row27686Orientation.signs 10 0x7632769163a961a996b8a685617598a396a38573)) = box27686_30_gram2224_run64 := by decide +kernel

private theorem box27686_30_gram2224_run : box27686_30_gram2222_right.bind (run row27686Orientation.signs 74 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a2738273527381732173a6537692635284718741403192a03270a940974097a387a392a390a38493a983a27352738173a073914363728471a371637153714371874170313270) = box27686_30_gram2224_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a2738273527381732173a6537692635284718741403192a03270a940974097a387a392a390a38493a983a27352738173a073914363728471a371637153714371874170313270 box27686_30_gram2224_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a27382735273 box27686_30_gram2224_run32_eq (box27686_30_gram2224_run64_eq))

def box27686_30_gram2224 : Tree 12 := .close 74 0x7632769163a961a996b8a685617598a396a3857376928741862192a0a9409740914086b963b996b8b39861a598a396a390a3827381736352967185718741a6218621a94061a592a390a397839873a2738273527381732173a6537692635284718741403192a03270a940974097a387a392a390a38493a983a27352738173a073914363728471a371637153714371874170313270
private theorem box27686_30_gram2224_checked : box27686_30_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2222_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2224_run (by decide +kernel)

def box27686_30_gram2222 : Tree 12 := .split 25 0x84938173847170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031 3 7 (27674355206101) box27686_30_gram2223 box27686_30_gram2224
private theorem box27686_30_gram2222_checked : box27686_30_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2218_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2222_run box27686_30_gram2222_left_eq box27686_30_gram2222_right_eq box27686_30_gram2223_checked box27686_30_gram2224_checked

def box27686_30_gram2218 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram2219 box27686_30_gram2222
theorem box27686_30_gram2218_checked : box27686_30_gram2218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2217_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2218_run box27686_30_gram2218_left_eq box27686_30_gram2218_right_eq box27686_30_gram2219_checked box27686_30_gram2222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
