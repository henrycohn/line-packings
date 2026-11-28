module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram578_left.bind (run row27686Orientation.signs 3 0x507343717031))).map Grid.toRows)
private def box27686_22_gram579_run0 : Option (Grid 12) := box27686_22_gram579_run0Rows.map Grid.ofRows
private theorem box27686_22_gram579_run0_eq : (box27686_22_gram578_left.bind (run row27686Orientation.signs 3 0x507343717031)) = box27686_22_gram579_run0 := by decide +kernel

private theorem box27686_22_gram579_run : box27686_22_gram578_left.bind (run row27686Orientation.signs 3 0x507343717031) = box27686_22_gram579_run0 :=
  box27686_22_gram579_run0_eq

private def box27686_22_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram579_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram579_left : Option (Grid 12) := box27686_22_gram579_leftRows.map Grid.ofRows
private theorem box27686_22_gram579_left_eq : splitChild? row27686Orientation.signs box27686_22_gram579_run0 0 0 1 10 (150992513048507) false = box27686_22_gram579_left := by decide +kernel

private def box27686_22_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram579_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram579_right : Option (Grid 12) := box27686_22_gram579_rightRows.map Grid.ofRows
private theorem box27686_22_gram579_right_eq : splitChild? row27686Orientation.signs box27686_22_gram579_run0 0 0 1 10 (150992513048507) true = box27686_22_gram579_right := by decide +kernel

private def box27686_22_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram579_left.bind (run row27686Orientation.signs 8 0x98a397a3a940a051a341a04187a1a471))).map Grid.toRows)
private def box27686_22_gram580_run0 : Option (Grid 12) := box27686_22_gram580_run0Rows.map Grid.ofRows
private theorem box27686_22_gram580_run0_eq : (box27686_22_gram579_left.bind (run row27686Orientation.signs 8 0x98a397a3a940a051a341a04187a1a471)) = box27686_22_gram580_run0 := by decide +kernel

private theorem box27686_22_gram580_run : box27686_22_gram579_left.bind (run row27686Orientation.signs 8 0x98a397a3a940a051a341a04187a1a471) = box27686_22_gram580_run0 :=
  box27686_22_gram580_run0_eq

private def box27686_22_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram580_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram580_left : Option (Grid 12) := box27686_22_gram580_leftRows.map Grid.ofRows
private theorem box27686_22_gram580_left_eq : splitChild? row27686Orientation.signs box27686_22_gram580_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram580_left := by decide +kernel

private def box27686_22_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram580_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram580_right : Option (Grid 12) := box27686_22_gram580_rightRows.map Grid.ofRows
private theorem box27686_22_gram580_right_eq : splitChild? row27686Orientation.signs box27686_22_gram580_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram580_right := by decide +kernel

private def box27686_22_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram580_left.bind (run row27686Orientation.signs 14 0x87939840974080738471a341403184a787a3849375a1a47143717031))).map Grid.toRows)
private def box27686_22_gram581_run0 : Option (Grid 12) := box27686_22_gram581_run0Rows.map Grid.ofRows
private theorem box27686_22_gram581_run0_eq : (box27686_22_gram580_left.bind (run row27686Orientation.signs 14 0x87939840974080738471a341403184a787a3849375a1a47143717031)) = box27686_22_gram581_run0 := by decide +kernel

private theorem box27686_22_gram581_run : box27686_22_gram580_left.bind (run row27686Orientation.signs 14 0x87939840974080738471a341403184a787a3849375a1a47143717031) = box27686_22_gram581_run0 :=
  box27686_22_gram581_run0_eq

private def box27686_22_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram581_run0 0 0 3 7 (646575840793) false).map Grid.toRows)
private def box27686_22_gram581_left : Option (Grid 12) := box27686_22_gram581_leftRows.map Grid.ofRows
private theorem box27686_22_gram581_left_eq : splitChild? row27686Orientation.signs box27686_22_gram581_run0 0 0 3 7 (646575840793) false = box27686_22_gram581_left := by decide +kernel

private def box27686_22_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram581_run0 0 0 3 7 (646575840793) true).map Grid.toRows)
private def box27686_22_gram581_right : Option (Grid 12) := box27686_22_gram581_rightRows.map Grid.ofRows
private theorem box27686_22_gram581_right_eq : splitChild? row27686Orientation.signs box27686_22_gram581_run0 0 0 3 7 (646575840793) true = box27686_22_gram581_right := by decide +kernel

private def box27686_22_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram581_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b2a8b265b5738273ba81b781b398b198b193987391738173a9409740b398b79487a3879397839873a2735273a0739073a341327087a3a371537143717031))).map Grid.toRows)
private def box27686_22_gram582_run0 : Option (Grid 12) := box27686_22_gram582_run0Rows.map Grid.ofRows
private theorem box27686_22_gram582_run0_eq : (box27686_22_gram581_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b7a8b2a8b265b5738273ba81b781b398b198b193987391738173a9409740b398b79487a3879397839873a2735273a0739073a341327087a3a371537143717031)) = box27686_22_gram582_run0 := by decide +kernel

private def box27686_22_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram582_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b3a9a9b8))).map Grid.toRows)
private def box27686_22_gram582_run32 : Option (Grid 12) := box27686_22_gram582_run32Rows.map Grid.ofRows
private theorem box27686_22_gram582_run32_eq : (box27686_22_gram582_run0.bind (run row27686Orientation.signs 6 0x52b6b573b273b732b3a9a9b8)) = box27686_22_gram582_run32 := by decide +kernel

private theorem box27686_22_gram582_run : box27686_22_gram581_left.bind (run row27686Orientation.signs 38 0x52b6b573b273b732b3a9a9b8b7a8b2a8b265b5738273ba81b781b398b198b193987391738173a9409740b398b79487a3879397839873a2735273a0739073a341327087a3a371537143717031) = box27686_22_gram582_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b573b273b732b3a9a9b8b7a8b2a8b265b5738273ba81b781b398b198b193987391738173a9409740b398b79487a3879397839873a2735273a0739073a341327087a3a371537143717031 box27686_22_gram582_run0_eq (box27686_22_gram582_run32_eq)

def box27686_22_gram582 : Tree 12 := .close 38 0x52b6b573b273b732b3a9a9b8b7a8b2a8b265b5738273ba81b781b398b198b193987391738173a9409740b398b79487a3879397839873a2735273a0739073a341327087a3a371537143717031
private theorem box27686_22_gram582_checked : box27686_22_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram582_run (by decide +kernel)

private def box27686_22_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram581_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781a940b3a9b398b1988793b1939873917381739073a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a98398739073a371537143717031))).map Grid.toRows)
private def box27686_22_gram583_run0 : Option (Grid 12) := box27686_22_gram583_run0Rows.map Grid.ofRows
private theorem box27686_22_gram583_run0_eq : (box27686_22_gram581_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781a940b3a9b398b1988793b1939873917381739073a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a98398739073a371537143717031)) = box27686_22_gram583_run0 := by decide +kernel

private def box27686_22_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram583_run0.bind (run row27686Orientation.signs 16 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781a940b3a9b398b198))).map Grid.toRows)
private def box27686_22_gram583_run32 : Option (Grid 12) := box27686_22_gram583_run32Rows.map Grid.ofRows
private theorem box27686_22_gram583_run32_eq : (box27686_22_gram583_run0.bind (run row27686Orientation.signs 16 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781a940b3a9b398b198)) = box27686_22_gram583_run32 := by decide +kernel

private theorem box27686_22_gram583_run : box27686_22_gram581_right.bind (run row27686Orientation.signs 48 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781a940b3a9b398b1988793b1939873917381739073a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a98398739073a371537143717031) = box27686_22_gram583_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781a940b3a9b398b1988793b1939873917381739073a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a98398739073a371537143717031 box27686_22_gram583_run0_eq (box27686_22_gram583_run32_eq)

def box27686_22_gram583 : Tree 12 := .close 48 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781a940b3a9b398b1988793b1939873917381739073a9409740b398b79497a387a38793a9839873a2735273a0739073a34140313270974097a387a3a98398739073a371537143717031
private theorem box27686_22_gram583_checked : box27686_22_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram581_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram583_run (by decide +kernel)

def box27686_22_gram581 : Tree 12 := .split 14 0x87939840974080738471a341403184a787a3849375a1a47143717031 3 7 (646575840793) box27686_22_gram582 box27686_22_gram583
private theorem box27686_22_gram581_checked : box27686_22_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram580_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram581_run box27686_22_gram581_left_eq box27686_22_gram581_right_eq box27686_22_gram582_checked box27686_22_gram583_checked

private def box27686_22_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram580_right.bind (run row27686Orientation.signs 14 0x9840849380738471403184a798a397a387a375a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram584_run0 : Option (Grid 12) := box27686_22_gram584_run0Rows.map Grid.ofRows
private theorem box27686_22_gram584_run0_eq : (box27686_22_gram580_right.bind (run row27686Orientation.signs 14 0x9840849380738471403184a798a397a387a375a1a471a37143717031)) = box27686_22_gram584_run0 := by decide +kernel

private theorem box27686_22_gram584_run : box27686_22_gram580_right.bind (run row27686Orientation.signs 14 0x9840849380738471403184a798a397a387a375a1a471a37143717031) = box27686_22_gram584_run0 :=
  box27686_22_gram584_run0_eq

private def box27686_22_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram584_run0 0 0 3 7 (646575840793) false).map Grid.toRows)
private def box27686_22_gram584_left : Option (Grid 12) := box27686_22_gram584_leftRows.map Grid.ofRows
private theorem box27686_22_gram584_left_eq : splitChild? row27686Orientation.signs box27686_22_gram584_run0 0 0 3 7 (646575840793) false = box27686_22_gram584_left := by decide +kernel

private def box27686_22_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram584_run0 0 0 3 7 (646575840793) true).map Grid.toRows)
private def box27686_22_gram584_right : Option (Grid 12) := box27686_22_gram584_rightRows.map Grid.ofRows
private theorem box27686_22_gram584_right_eq : splitChild? row27686Orientation.signs box27686_22_gram584_run0 0 0 3 7 (646575840793) true = box27686_22_gram584_right := by decide +kernel

private def box27686_22_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram584_left.bind (run row27686Orientation.signs 32 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a587939873917390737653a0515031a621974061a5879390735073a6536352632087a3a27352732173637260525371a341503140313270974075a3527376535371437170313270))).map Grid.toRows)
private def box27686_22_gram585_run0 : Option (Grid 12) := box27686_22_gram585_run0Rows.map Grid.ofRows
private theorem box27686_22_gram585_run0_eq : (box27686_22_gram584_left.bind (run row27686Orientation.signs 32 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a587939873917390737653a0515031a621974061a5879390735073a6536352632087a3a27352732173637260525371a341503140313270974075a3527376535371437170313270)) = box27686_22_gram585_run0 := by decide +kernel

private def box27686_22_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram585_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a5879398739173))).map Grid.toRows)
private def box27686_22_gram585_run32 : Option (Grid 12) := box27686_22_gram585_run32Rows.map Grid.ofRows
private theorem box27686_22_gram585_run32_eq : (box27686_22_gram585_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a5879398739173)) = box27686_22_gram585_run32 := by decide +kernel

private def box27686_22_gram585_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram585_run32.bind (run row27686Orientation.signs 16 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a940))).map Grid.toRows)
private def box27686_22_gram585_run64 : Option (Grid 12) := box27686_22_gram585_run64Rows.map Grid.ofRows
private theorem box27686_22_gram585_run64_eq : (box27686_22_gram585_run32.bind (run row27686Orientation.signs 16 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a940)) = box27686_22_gram585_run64 := by decide +kernel

private theorem box27686_22_gram585_run : box27686_22_gram584_left.bind (run row27686Orientation.signs 80 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a587939873917390737653a0515031a621974061a5879390735073a6536352632087a3a27352732173637260525371a341503140313270974075a3527376535371437170313270) = box27686_22_gram585_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a587939873917390737653a0515031a621974061a5879390735073a6536352632087a3a27352732173637260525371a341503140313270974075a3527376535371437170313270 box27686_22_gram585_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a5879398739173 box27686_22_gram585_run32_eq (box27686_22_gram585_run64_eq))

def box27686_22_gram585 : Tree 12 := .close 80 0x76a3a6937693967397537692637295627691968186b996b88621632192a0a9409740914086b996b861a592a398739173817390739671a6218621a940974086b961a587939873827391738173907376a29671a6219740914061a587939873917390737653a0515031a621974061a5879390735073a6536352632087a3a27352732173637260525371a341503140313270974075a3527376535371437170313270
private theorem box27686_22_gram585_checked : box27686_22_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram585_run (by decide +kernel)

private def box27686_22_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram584_right.bind (run row27686Orientation.signs 32 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a587938273917381739073a621974061a5879398739073a6537653635297406320605287a392a390a3a983a27352732173a051a341503140313270a940a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram586_run0 : Option (Grid 12) := box27686_22_gram586_run0Rows.map Grid.ofRows
private theorem box27686_22_gram586_run0_eq : (box27686_22_gram584_right.bind (run row27686Orientation.signs 32 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a587938273917381739073a621974061a5879398739073a6537653635297406320605287a392a390a3a983a27352732173a051a341503140313270a940a3716371537143717031)) = box27686_22_gram586_run0 := by decide +kernel

private def box27686_22_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram586_run0.bind (run row27686Orientation.signs 32 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a5879382739173))).map Grid.toRows)
private def box27686_22_gram586_run32 : Option (Grid 12) := box27686_22_gram586_run32Rows.map Grid.ofRows
private theorem box27686_22_gram586_run32_eq : (box27686_22_gram586_run0.bind (run row27686Orientation.signs 32 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a5879382739173)) = box27686_22_gram586_run32 := by decide +kernel

private def box27686_22_gram586_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram586_run32.bind (run row27686Orientation.signs 1 0x9673))).map Grid.toRows)
private def box27686_22_gram586_run64 : Option (Grid 12) := box27686_22_gram586_run64Rows.map Grid.ofRows
private theorem box27686_22_gram586_run64_eq : (box27686_22_gram586_run32.bind (run row27686Orientation.signs 1 0x9673)) = box27686_22_gram586_run64 := by decide +kernel

private theorem box27686_22_gram586_run : box27686_22_gram584_right.bind (run row27686Orientation.signs 65 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a587938273917381739073a621974061a5879398739073a6537653635297406320605287a392a390a3a983a27352732173a051a341503140313270a940a3716371537143717031) = box27686_22_gram586_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a587938273917381739073a621974061a5879398739073a6537653635297406320605287a392a390a3a983a27352732173a051a341503140313270a940a3716371537143717031 box27686_22_gram586_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a5879382739173 box27686_22_gram586_run32_eq (box27686_22_gram586_run64_eq))

def box27686_22_gram586 : Tree 12 := .close 65 0x96737692637297627691968192619621862186b996b861a59671a621862192a0a94086b996b861a598739173817376a29671a62186219740914061a587938273917381739073a621974061a5879398739073a6537653635297406320605287a392a390a3a983a27352732173a051a341503140313270a940a3716371537143717031
private theorem box27686_22_gram586_checked : box27686_22_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram584_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram586_run (by decide +kernel)

def box27686_22_gram584 : Tree 12 := .split 14 0x9840849380738471403184a798a397a387a375a1a471a37143717031 3 7 (646575840793) box27686_22_gram585 box27686_22_gram586
private theorem box27686_22_gram584_checked : box27686_22_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram580_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram584_run box27686_22_gram584_left_eq box27686_22_gram584_right_eq box27686_22_gram585_checked box27686_22_gram586_checked

def box27686_22_gram580 : Tree 12 := .split 8 0x98a397a3a940a051a341a04187a1a471 1 7 (-105357406632723) box27686_22_gram581 box27686_22_gram584
private theorem box27686_22_gram580_checked : box27686_22_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram579_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram580_run box27686_22_gram580_left_eq box27686_22_gram580_right_eq box27686_22_gram581_checked box27686_22_gram584_checked

private def box27686_22_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram579_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram587_run0 : Option (Grid 12) := box27686_22_gram587_run0Rows.map Grid.ofRows
private theorem box27686_22_gram587_run0_eq : (box27686_22_gram579_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341)) = box27686_22_gram587_run0 := by decide +kernel

private theorem box27686_22_gram587_run : box27686_22_gram579_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341) = box27686_22_gram587_run0 :=
  box27686_22_gram587_run0_eq

private def box27686_22_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram587_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram587_left : Option (Grid 12) := box27686_22_gram587_leftRows.map Grid.ofRows
private theorem box27686_22_gram587_left_eq : splitChild? row27686Orientation.signs box27686_22_gram587_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram587_left := by decide +kernel

private def box27686_22_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram587_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram587_right : Option (Grid 12) := box27686_22_gram587_rightRows.map Grid.ofRows
private theorem box27686_22_gram587_right_eq : splitChild? row27686Orientation.signs box27686_22_gram587_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram587_right := by decide +kernel

private def box27686_22_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram587_left.bind (run row27686Orientation.signs 24 0x974090a397839873a0515031a940974087a3a9835371a051a341a0414031984084938073507375a1a471847143717031))).map Grid.toRows)
private def box27686_22_gram588_run0 : Option (Grid 12) := box27686_22_gram588_run0Rows.map Grid.ofRows
private theorem box27686_22_gram588_run0_eq : (box27686_22_gram587_left.bind (run row27686Orientation.signs 24 0x974090a397839873a0515031a940974087a3a9835371a051a341a0414031984084938073507375a1a471847143717031)) = box27686_22_gram588_run0 := by decide +kernel

private theorem box27686_22_gram588_run : box27686_22_gram587_left.bind (run row27686Orientation.signs 24 0x974090a397839873a0515031a940974087a3a9835371a051a341a0414031984084938073507375a1a471847143717031) = box27686_22_gram588_run0 :=
  box27686_22_gram588_run0_eq

private def box27686_22_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram588_run0 0 0 3 7 (646575840793) false).map Grid.toRows)
private def box27686_22_gram588_left : Option (Grid 12) := box27686_22_gram588_leftRows.map Grid.ofRows
private theorem box27686_22_gram588_left_eq : splitChild? row27686Orientation.signs box27686_22_gram588_run0 0 0 3 7 (646575840793) false = box27686_22_gram588_left := by decide +kernel

private def box27686_22_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram588_run0 0 0 3 7 (646575840793) true).map Grid.toRows)
private def box27686_22_gram588_right : Option (Grid 12) := box27686_22_gram588_rightRows.map Grid.ofRows
private theorem box27686_22_gram588_right_eq : splitChild? row27686Orientation.signs box27686_22_gram588_run0 0 0 3 7 (646575840793) true = box27686_22_gram588_right := by decide +kernel

private def box27686_22_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram588_left.bind (run row27686Orientation.signs 32 0xb562b2a852b6b265b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57382739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a38793907343717031))).map Grid.toRows)
private def box27686_22_gram589_run0 : Option (Grid 12) := box27686_22_gram589_run0Rows.map Grid.ofRows
private theorem box27686_22_gram589_run0_eq : (box27686_22_gram588_left.bind (run row27686Orientation.signs 32 0xb562b2a852b6b265b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57382739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a38793907343717031)) = box27686_22_gram589_run0 := by decide +kernel

private def box27686_22_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram589_run0.bind (run row27686Orientation.signs 7 0xb562b2a852b6b265b2a3b573ba32))).map Grid.toRows)
private def box27686_22_gram589_run32 : Option (Grid 12) := box27686_22_gram589_run32Rows.map Grid.ofRows
private theorem box27686_22_gram589_run32_eq : (box27686_22_gram589_run0.bind (run row27686Orientation.signs 7 0xb562b2a852b6b265b2a3b573ba32)) = box27686_22_gram589_run32 := by decide +kernel

private theorem box27686_22_gram589_run : box27686_22_gram588_left.bind (run row27686Orientation.signs 39 0xb562b2a852b6b265b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57382739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a38793907343717031) = box27686_22_gram589_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb562b2a852b6b265b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57382739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a38793907343717031 box27686_22_gram589_run0_eq (box27686_22_gram589_run32_eq)

def box27686_22_gram589 : Tree 12 := .close 39 0xb562b2a852b6b265b2a3b573ba32b732b7a8b398b375b265ba83b7839873b57382739740b398b79487a38793b78397839873a27352735371a341403132709740b39887a375a38793907343717031
private theorem box27686_22_gram589_checked : box27686_22_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram588_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram589_run (by decide +kernel)

private def box27686_22_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram588_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b7a8b39887a375a38793ba83b7839873a2739073a341403132709740b39887a3879397839873217390735371437170313270))).map Grid.toRows)
private def box27686_22_gram590_run0 : Option (Grid 12) := box27686_22_gram590_run0Rows.map Grid.ofRows
private theorem box27686_22_gram590_run0_eq : (box27686_22_gram588_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b7a8b39887a375a38793ba83b7839873a2739073a341403132709740b39887a3879397839873217390735371437170313270)) = box27686_22_gram590_run0 := by decide +kernel

private def box27686_22_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram590_run0.bind (run row27686Orientation.signs 13 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193))).map Grid.toRows)
private def box27686_22_gram590_run32 : Option (Grid 12) := box27686_22_gram590_run32Rows.map Grid.ofRows
private theorem box27686_22_gram590_run32_eq : (box27686_22_gram590_run0.bind (run row27686Orientation.signs 13 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193)) = box27686_22_gram590_run32 := by decide +kernel

private theorem box27686_22_gram590_run : box27686_22_gram588_right.bind (run row27686Orientation.signs 45 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b7a8b39887a375a38793ba83b7839873a2739073a341403132709740b39887a3879397839873217390735371437170313270) = box27686_22_gram590_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b7a8b39887a375a38793ba83b7839873a2739073a341403132709740b39887a3879397839873217390735371437170313270 box27686_22_gram590_run0_eq (box27686_22_gram590_run32_eq)

def box27686_22_gram590 : Tree 12 := .close 45 0xa15252b6b2a3b573b732ba81b781b7a8b398b198b2658793b193ba839873b5735273917381739740b7a8b39887a375a38793ba83b7839873a2739073a341403132709740b39887a3879397839873217390735371437170313270
private theorem box27686_22_gram590_checked : box27686_22_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram588_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram590_run (by decide +kernel)

def box27686_22_gram588 : Tree 12 := .split 24 0x974090a397839873a0515031a940974087a3a9835371a051a341a0414031984084938073507375a1a471847143717031 3 7 (646575840793) box27686_22_gram589 box27686_22_gram590
private theorem box27686_22_gram588_checked : box27686_22_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram587_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram588_run box27686_22_gram588_left_eq box27686_22_gram588_right_eq box27686_22_gram589_checked box27686_22_gram590_checked

private def box27686_22_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram587_right.bind (run row27686Orientation.signs 31 0x60525031a94075a390a352735371a0515031a94087a375a390a3a9835371a051a34140313270a94098408493a0738073507387a175a1a471847143717031))).map Grid.toRows)
private def box27686_22_gram591_run0 : Option (Grid 12) := box27686_22_gram591_run0Rows.map Grid.ofRows
private theorem box27686_22_gram591_run0_eq : (box27686_22_gram587_right.bind (run row27686Orientation.signs 31 0x60525031a94075a390a352735371a0515031a94087a375a390a3a9835371a051a34140313270a94098408493a0738073507387a175a1a471847143717031)) = box27686_22_gram591_run0 := by decide +kernel

private theorem box27686_22_gram591_run : box27686_22_gram587_right.bind (run row27686Orientation.signs 31 0x60525031a94075a390a352735371a0515031a94087a375a390a3a9835371a051a34140313270a94098408493a0738073507387a175a1a471847143717031) = box27686_22_gram591_run0 :=
  box27686_22_gram591_run0_eq

private def box27686_22_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram591_run0 0 0 3 7 (646575840793) false).map Grid.toRows)
private def box27686_22_gram591_left : Option (Grid 12) := box27686_22_gram591_leftRows.map Grid.ofRows
private theorem box27686_22_gram591_left_eq : splitChild? row27686Orientation.signs box27686_22_gram591_run0 0 0 3 7 (646575840793) false = box27686_22_gram591_left := by decide +kernel

private def box27686_22_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram591_run0 0 0 3 7 (646575840793) true).map Grid.toRows)
private def box27686_22_gram591_right : Option (Grid 12) := box27686_22_gram591_rightRows.map Grid.ofRows
private theorem box27686_22_gram591_right_eq : splitChild? row27686Orientation.signs box27686_22_gram591_run0 0 0 3 7 (646575840793) true = box27686_22_gram591_right := by decide +kernel

private def box27686_22_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram591_left.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740914061a587a392a390a387939873a2738273917381732173a073a6537653635287a15371a3414031327097406320a67587a375a3527381735371437170313270))).map Grid.toRows)
private def box27686_22_gram592_run0 : Option (Grid 12) := box27686_22_gram592_run0Rows.map Grid.ofRows
private theorem box27686_22_gram592_run0_eq : (box27686_22_gram591_left.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740914061a587a392a390a387939873a2738273917381732173a073a6537653635287a15371a3414031327097406320a67587a375a3527381735371437170313270)) = box27686_22_gram592_run0 := by decide +kernel

private def box27686_22_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram592_run0.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740))).map Grid.toRows)
private def box27686_22_gram592_run32 : Option (Grid 12) := box27686_22_gram592_run32Rows.map Grid.ofRows
private theorem box27686_22_gram592_run32_eq : (box27686_22_gram592_run0.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740)) = box27686_22_gram592_run32 := by decide +kernel

private def box27686_22_gram592_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram592_run32.bind (run row27686Orientation.signs 1 0x8691))).map Grid.toRows)
private def box27686_22_gram592_run64 : Option (Grid 12) := box27686_22_gram592_run64Rows.map Grid.ofRows
private theorem box27686_22_gram592_run64_eq : (box27686_22_gram592_run32.bind (run row27686Orientation.signs 1 0x8691)) = box27686_22_gram592_run64 := by decide +kernel

private theorem box27686_22_gram592_run : box27686_22_gram591_left.bind (run row27686Orientation.signs 65 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740914061a587a392a390a387939873a2738273917381732173a073a6537653635287a15371a3414031327097406320a67587a375a3527381735371437170313270) = box27686_22_gram592_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740914061a587a392a390a387939873a2738273917381732173a073a6537653635287a15371a3414031327097406320a67587a375a3527381735371437170313270 box27686_22_gram592_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740 box27686_22_gram592_run32_eq (box27686_22_gram592_run64_eq))

def box27686_22_gram592 : Tree 12 := .close 65 0x86918621914086b996b898b661a59673769276329671a6218621632192a0a940974086b996b861a592a390a3987382739173817376929671a621862192a0a9409740914061a587a392a390a387939873a2738273917381732173a073a6537653635287a15371a3414031327097406320a67587a375a3527381735371437170313270
private theorem box27686_22_gram592_checked : box27686_22_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram591_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram592_run (by decide +kernel)

private def box27686_22_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram591_right.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a390a387939873a273827381732173a6537653635287a15371a051a341503140313270a9409740632087a375a390a352738173a073914363715371437170313270))).map Grid.toRows)
private def box27686_22_gram593_run0 : Option (Grid 12) := box27686_22_gram593_run0Rows.map Grid.ofRows
private theorem box27686_22_gram593_run0_eq : (box27686_22_gram591_right.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a390a387939873a273827381732173a6537653635287a15371a051a341503140313270a9409740632087a375a390a352738173a073914363715371437170313270)) = box27686_22_gram593_run0 := by decide +kernel

private def box27686_22_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram593_run0.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a3))).map Grid.toRows)
private def box27686_22_gram593_run32 : Option (Grid 12) := box27686_22_gram593_run32Rows.map Grid.ofRows
private theorem box27686_22_gram593_run32_eq : (box27686_22_gram593_run0.bind (run row27686Orientation.signs 32 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a3)) = box27686_22_gram593_run32 := by decide +kernel

private def box27686_22_gram593_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram593_run32.bind (run row27686Orientation.signs 6 0x86918621914086b996b898b6))).map Grid.toRows)
private def box27686_22_gram593_run64 : Option (Grid 12) := box27686_22_gram593_run64Rows.map Grid.ofRows
private theorem box27686_22_gram593_run64_eq : (box27686_22_gram593_run32.bind (run row27686Orientation.signs 6 0x86918621914086b996b898b6)) = box27686_22_gram593_run64 := by decide +kernel

private theorem box27686_22_gram593_run : box27686_22_gram591_right.bind (run row27686Orientation.signs 70 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a390a387939873a273827381732173a6537653635287a15371a051a341503140313270a9409740632087a375a390a352738173a073914363715371437170313270) = box27686_22_gram593_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a390a387939873a273827381732173a6537653635287a15371a051a341503140313270a9409740632087a375a390a352738173a073914363715371437170313270 box27686_22_gram593_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a3 box27686_22_gram593_run32_eq (box27686_22_gram593_run64_eq))

def box27686_22_gram593 : Tree 12 := .close 70 0x86918621914086b996b898b661a59673817376929671a6218621632192a0a940974086b996b861a5a67575a392a390a3879398738273917381739671a6218621a9409740914061a5a67587a390a387939873a273827381732173a6537653635287a15371a051a341503140313270a9409740632087a375a390a352738173a073914363715371437170313270
private theorem box27686_22_gram593_checked : box27686_22_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram591_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram593_run (by decide +kernel)

def box27686_22_gram591 : Tree 12 := .split 31 0x60525031a94075a390a352735371a0515031a94087a375a390a3a9835371a051a34140313270a94098408493a0738073507387a175a1a471847143717031 3 7 (646575840793) box27686_22_gram592 box27686_22_gram593
private theorem box27686_22_gram591_checked : box27686_22_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram587_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram591_run box27686_22_gram591_left_eq box27686_22_gram591_right_eq box27686_22_gram592_checked box27686_22_gram593_checked

def box27686_22_gram587 : Tree 12 := .split 11 0x98a397a387a3a341a94084a787a387a1a471a051a341 1 7 (-105357406632723) box27686_22_gram588 box27686_22_gram591
private theorem box27686_22_gram587_checked : box27686_22_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram587_run box27686_22_gram587_left_eq box27686_22_gram587_right_eq box27686_22_gram588_checked box27686_22_gram591_checked

def box27686_22_gram579 : Tree 12 := .split 3 0x507343717031 1 10 (150992513048507) box27686_22_gram580 box27686_22_gram587
theorem box27686_22_gram579_checked : box27686_22_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram578_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram579_run box27686_22_gram579_left_eq box27686_22_gram579_right_eq box27686_22_gram580_checked box27686_22_gram587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
