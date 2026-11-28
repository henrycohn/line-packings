module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram644_left.bind (run row27686Orientation.signs 3 0x507343717031))).map Grid.toRows)
private def box27686_24_gram645_run0 : Option (Grid 12) := box27686_24_gram645_run0Rows.map Grid.ofRows
private theorem box27686_24_gram645_run0_eq : (box27686_24_gram644_left.bind (run row27686Orientation.signs 3 0x507343717031)) = box27686_24_gram645_run0 := by decide +kernel

private theorem box27686_24_gram645_run : box27686_24_gram644_left.bind (run row27686Orientation.signs 3 0x507343717031) = box27686_24_gram645_run0 :=
  box27686_24_gram645_run0_eq

private def box27686_24_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram645_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram645_left : Option (Grid 12) := box27686_24_gram645_leftRows.map Grid.ofRows
private theorem box27686_24_gram645_left_eq : splitChild? row27686Orientation.signs box27686_24_gram645_run0 0 0 1 10 (151587809946824) false = box27686_24_gram645_left := by decide +kernel

private def box27686_24_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram645_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram645_right : Option (Grid 12) := box27686_24_gram645_rightRows.map Grid.ofRows
private theorem box27686_24_gram645_right_eq : splitChild? row27686Orientation.signs box27686_24_gram645_run0 0 0 1 10 (151587809946824) true = box27686_24_gram645_right := by decide +kernel

private def box27686_24_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram645_left.bind (run row27686Orientation.signs 8 0x97a3a940a051a34187a387a1a471a341))).map Grid.toRows)
private def box27686_24_gram646_run0 : Option (Grid 12) := box27686_24_gram646_run0Rows.map Grid.ofRows
private theorem box27686_24_gram646_run0_eq : (box27686_24_gram645_left.bind (run row27686Orientation.signs 8 0x97a3a940a051a34187a387a1a471a341)) = box27686_24_gram646_run0 := by decide +kernel

private theorem box27686_24_gram646_run : box27686_24_gram645_left.bind (run row27686Orientation.signs 8 0x97a3a940a051a34187a387a1a471a341) = box27686_24_gram646_run0 :=
  box27686_24_gram646_run0_eq

private def box27686_24_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram646_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram646_left : Option (Grid 12) := box27686_24_gram646_leftRows.map Grid.ofRows
private theorem box27686_24_gram646_left_eq : splitChild? row27686Orientation.signs box27686_24_gram646_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram646_left := by decide +kernel

private def box27686_24_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram646_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram646_right : Option (Grid 12) := box27686_24_gram646_rightRows.map Grid.ofRows
private theorem box27686_24_gram646_right_eq : splitChild? row27686Orientation.signs box27686_24_gram646_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram646_right := by decide +kernel

private def box27686_24_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram646_left.bind (run row27686Orientation.signs 13 0x98409740849384714031981084a78073914375a1a47143717031))).map Grid.toRows)
private def box27686_24_gram647_run0 : Option (Grid 12) := box27686_24_gram647_run0Rows.map Grid.ofRows
private theorem box27686_24_gram647_run0_eq : (box27686_24_gram646_left.bind (run row27686Orientation.signs 13 0x98409740849384714031981084a78073914375a1a47143717031)) = box27686_24_gram647_run0 := by decide +kernel

private theorem box27686_24_gram647_run : box27686_24_gram646_left.bind (run row27686Orientation.signs 13 0x98409740849384714031981084a78073914375a1a47143717031) = box27686_24_gram647_run0 :=
  box27686_24_gram647_run0_eq

private def box27686_24_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram647_run0 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram647_left : Option (Grid 12) := box27686_24_gram647_leftRows.map Grid.ofRows
private theorem box27686_24_gram647_left_eq : splitChild? row27686Orientation.signs box27686_24_gram647_run0 0 0 3 7 (1530655426605) false = box27686_24_gram647_left := by decide +kernel

private def box27686_24_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram647_run0 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram647_right : Option (Grid 12) := box27686_24_gram647_rightRows.map Grid.ofRows
private theorem box27686_24_gram647_right_eq : splitChild? row27686Orientation.signs box27686_24_gram647_run0 0 0 3 7 (1530655426605) true = box27686_24_gram647_right := by decide +kernel

private def box27686_24_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram647_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b397b265b573b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735273a0739073a34140313270974087a3a37143717031))).map Grid.toRows)
private def box27686_24_gram648_run0 : Option (Grid 12) := box27686_24_gram648_run0Rows.map Grid.ofRows
private theorem box27686_24_gram648_run0_eq : (box27686_24_gram647_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9a9b8b397b265b573b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735273a0739073a34140313270974087a3a37143717031)) = box27686_24_gram648_run0 := by decide +kernel

private def box27686_24_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram648_run0.bind (run row27686Orientation.signs 4 0x52b6b573b273b732))).map Grid.toRows)
private def box27686_24_gram648_run32 : Option (Grid 12) := box27686_24_gram648_run32Rows.map Grid.ofRows
private theorem box27686_24_gram648_run32_eq : (box27686_24_gram648_run0.bind (run row27686Orientation.signs 4 0x52b6b573b273b732)) = box27686_24_gram648_run32 := by decide +kernel

private theorem box27686_24_gram648_run : box27686_24_gram647_left.bind (run row27686Orientation.signs 36 0x52b6b573b273b732b3a9a9b8b397b265b573b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735273a0739073a34140313270974087a3a37143717031) = box27686_24_gram648_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b573b273b732b3a9a9b8b397b265b573b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735273a0739073a34140313270974087a3a37143717031 box27686_24_gram648_run0_eq (box27686_24_gram648_run32_eq)

def box27686_24_gram648 : Tree 12 := .close 36 0x52b6b573b273b732b3a9a9b8b397b265b573b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735273a0739073a34140313270974087a3a37143717031
private theorem box27686_24_gram648_checked : box27686_24_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram648_run (by decide +kernel)

private def box27686_24_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram647_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b398b1988793b193987391738173a94097409140b39887a398735273a073a34140313270974087a387939073a37143717031))).map Grid.toRows)
private def box27686_24_gram649_run0 : Option (Grid 12) := box27686_24_gram649_run0Rows.map Grid.ofRows
private theorem box27686_24_gram649_run0_eq : (box27686_24_gram647_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b398b1988793b193987391738173a94097409140b39887a398735273a073a34140313270974087a387939073a37143717031)) = box27686_24_gram649_run0 := by decide +kernel

private def box27686_24_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram649_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_24_gram649_run32 : Option (Grid 12) := box27686_24_gram649_run32Rows.map Grid.ofRows
private theorem box27686_24_gram649_run32_eq : (box27686_24_gram649_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_24_gram649_run32 := by decide +kernel

private theorem box27686_24_gram649_run : box27686_24_gram647_right.bind (run row27686Orientation.signs 34 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b398b1988793b193987391738173a94097409140b39887a398735273a073a34140313270974087a387939073a37143717031) = box27686_24_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b398b1988793b193987391738173a94097409140b39887a398735273a073a34140313270974087a387939073a37143717031 box27686_24_gram649_run0_eq (box27686_24_gram649_run32_eq)

def box27686_24_gram649 : Tree 12 := .close 34 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b398b1988793b193987391738173a94097409140b39887a398735273a073a34140313270974087a387939073a37143717031
private theorem box27686_24_gram649_checked : box27686_24_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram649_run (by decide +kernel)

def box27686_24_gram647 : Tree 12 := .split 13 0x98409740849384714031981084a78073914375a1a47143717031 3 7 (1530655426605) box27686_24_gram648 box27686_24_gram649
private theorem box27686_24_gram647_checked : box27686_24_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram646_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram647_run box27686_24_gram647_left_eq box27686_24_gram647_right_eq box27686_24_gram648_checked box27686_24_gram649_checked

private def box27686_24_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram646_right.bind (run row27686Orientation.signs 16 0x984084938073847197314031981084a787a38073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram650_run0 : Option (Grid 12) := box27686_24_gram650_run0Rows.map Grid.ofRows
private theorem box27686_24_gram650_run0_eq : (box27686_24_gram646_right.bind (run row27686Orientation.signs 16 0x984084938073847197314031981084a787a38073914375a1a471a37143717031)) = box27686_24_gram650_run0 := by decide +kernel

private theorem box27686_24_gram650_run : box27686_24_gram646_right.bind (run row27686Orientation.signs 16 0x984084938073847197314031981084a787a38073914375a1a471a37143717031) = box27686_24_gram650_run0 :=
  box27686_24_gram650_run0_eq

private def box27686_24_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram650_run0 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram650_left : Option (Grid 12) := box27686_24_gram650_leftRows.map Grid.ofRows
private theorem box27686_24_gram650_left_eq : splitChild? row27686Orientation.signs box27686_24_gram650_run0 0 0 3 7 (1530655426605) false = box27686_24_gram650_left := by decide +kernel

private def box27686_24_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram650_run0 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram650_right : Option (Grid 12) := box27686_24_gram650_rightRows.map Grid.ofRows
private theorem box27686_24_gram650_right_eq : splitChild? row27686Orientation.signs box27686_24_gram650_run0 0 0 3 7 (1530655426605) true = box27686_24_gram650_right := by decide +kernel

private def box27686_24_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram650_left.bind (run row27686Orientation.signs 32 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a62161a5879390735073a653635253719740632087a375a3a27352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270))).map Grid.toRows)
private def box27686_24_gram651_run0 : Option (Grid 12) := box27686_24_gram651_run0Rows.map Grid.ofRows
private theorem box27686_24_gram651_run0_eq : (box27686_24_gram650_left.bind (run row27686Orientation.signs 32 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a62161a5879390735073a653635253719740632087a375a3a27352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270)) = box27686_24_gram651_run0 := by decide +kernel

private def box27686_24_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram651_run0.bind (run row27686Orientation.signs 32 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a621))).map Grid.toRows)
private def box27686_24_gram651_run32 : Option (Grid 12) := box27686_24_gram651_run32Rows.map Grid.ofRows
private theorem box27686_24_gram651_run32_eq : (box27686_24_gram651_run0.bind (run row27686Orientation.signs 32 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a621)) = box27686_24_gram651_run32 := by decide +kernel

private def box27686_24_gram651_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram651_run32.bind (run row27686Orientation.signs 30 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b8))).map Grid.toRows)
private def box27686_24_gram651_run64 : Option (Grid 12) := box27686_24_gram651_run64Rows.map Grid.ofRows
private theorem box27686_24_gram651_run64_eq : (box27686_24_gram651_run32.bind (run row27686Orientation.signs 30 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b8)) = box27686_24_gram651_run64 := by decide +kernel

private theorem box27686_24_gram651_run : box27686_24_gram650_left.bind (run row27686Orientation.signs 94 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a62161a5879390735073a653635253719740632087a375a3a27352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270) = box27686_24_gram651_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a62161a5879390735073a653635253719740632087a375a3a27352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270 box27686_24_gram651_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a621 box27686_24_gram651_run32_eq (box27686_24_gram651_run64_eq))

def box27686_24_gram651 : Tree 12 := .close 94 0x52969673769295627691967163716321974096b861a590737692a621862192a0974086b996b861a592a390739671a621862186b996b861a586b996b876a29671a6218621a9409740914086b961a598739573827391738173907376539671a62163219740914061a587939873917390737653a621974061a5a051a62161a5879390735073a653635253719740632087a375a3a27352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270
private theorem box27686_24_gram651_checked : box27686_24_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram650_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram651_run (by decide +kernel)

private def box27686_24_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram650_right.bind (run row27686Orientation.signs 22 0xb398b794b7839873a9409740b39898739073632087936052974087a35273a341503140313270537143717031))).map Grid.toRows)
private def box27686_24_gram652_run0 : Option (Grid 12) := box27686_24_gram652_run0Rows.map Grid.ofRows
private theorem box27686_24_gram652_run0_eq : (box27686_24_gram650_right.bind (run row27686Orientation.signs 22 0xb398b794b7839873a9409740b39898739073632087936052974087a35273a341503140313270537143717031)) = box27686_24_gram652_run0 := by decide +kernel

private theorem box27686_24_gram652_run : box27686_24_gram650_right.bind (run row27686Orientation.signs 22 0xb398b794b7839873a9409740b39898739073632087936052974087a35273a341503140313270537143717031) = box27686_24_gram652_run0 :=
  box27686_24_gram652_run0_eq

private def box27686_24_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram652_run0 0 0 1 7 (-100451590121312) false).map Grid.toRows)
private def box27686_24_gram652_left : Option (Grid 12) := box27686_24_gram652_leftRows.map Grid.ofRows
private theorem box27686_24_gram652_left_eq : splitChild? row27686Orientation.signs box27686_24_gram652_run0 0 0 1 7 (-100451590121312) false = box27686_24_gram652_left := by decide +kernel

private def box27686_24_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram652_run0 0 0 1 7 (-100451590121312) true).map Grid.toRows)
private def box27686_24_gram652_right : Option (Grid 12) := box27686_24_gram652_rightRows.map Grid.ofRows
private theorem box27686_24_gram652_right_eq : splitChild? row27686Orientation.signs box27686_24_gram652_run0 0 0 1 7 (-100451590121312) true = box27686_24_gram652_right := by decide +kernel

private def box27686_24_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram652_left.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a3ba73b5739573b7637692956296526352b732967197409140b3a9b39861a5b26592a390a3a9839873b57395735273a653b7927692967263525371a341403192a03270a9409740b265b79497a392a390a3a983b573a2735273a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram653_run0 : Option (Grid 12) := box27686_24_gram653_run0Rows.map Grid.ofRows
private theorem box27686_24_gram653_run0_eq : (box27686_24_gram652_left.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a3ba73b5739573b7637692956296526352b732967197409140b3a9b39861a5b26592a390a3a9839873b57395735273a653b7927692967263525371a341403192a03270a9409740b265b79497a392a390a3a983b573a2735273a07375a1a471a3716371537143717031)) = box27686_24_gram653_run0 := by decide +kernel

private def box27686_24_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram653_run0.bind (run row27686Orientation.signs 24 0x73b5b79575b3b7a3ba73b5739573b7637692956296526352b732967197409140b3a9b39861a5b26592a390a3a9839873))).map Grid.toRows)
private def box27686_24_gram653_run32 : Option (Grid 12) := box27686_24_gram653_run32Rows.map Grid.ofRows
private theorem box27686_24_gram653_run32_eq : (box27686_24_gram653_run0.bind (run row27686Orientation.signs 24 0x73b5b79575b3b7a3ba73b5739573b7637692956296526352b732967197409140b3a9b39861a5b26592a390a3a9839873)) = box27686_24_gram653_run32 := by decide +kernel

private theorem box27686_24_gram653_run : box27686_24_gram652_left.bind (run row27686Orientation.signs 56 0x73b5b79575b3b7a3ba73b5739573b7637692956296526352b732967197409140b3a9b39861a5b26592a390a3a9839873b57395735273a653b7927692967263525371a341403192a03270a9409740b265b79497a392a390a3a983b573a2735273a07375a1a471a3716371537143717031) = box27686_24_gram653_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x73b5b79575b3b7a3ba73b5739573b7637692956296526352b732967197409140b3a9b39861a5b26592a390a3a9839873b57395735273a653b7927692967263525371a341403192a03270a9409740b265b79497a392a390a3a983b573a2735273a07375a1a471a3716371537143717031 box27686_24_gram653_run0_eq (box27686_24_gram653_run32_eq)

def box27686_24_gram653 : Tree 12 := .close 56 0x73b5b79575b3b7a3ba73b5739573b7637692956296526352b732967197409140b3a9b39861a5b26592a390a3a9839873b57395735273a653b7927692967263525371a341403192a03270a9409740b265b79497a392a390a3a983b573a2735273a07375a1a471a3716371537143717031
private theorem box27686_24_gram653_checked : box27686_24_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram653_run (by decide +kernel)

private def box27686_24_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram652_right.bind (run row27686Orientation.signs 32 0x926596739573527395626352967153717621632192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a94075a392a3a983a2735273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram654_run0 : Option (Grid 12) := box27686_24_gram654_run0Rows.map Grid.ofRows
private theorem box27686_24_gram654_run0_eq : (box27686_24_gram652_right.bind (run row27686Orientation.signs 32 0x926596739573527395626352967153717621632192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a94075a392a3a983a2735273a073914375a1a471a371537143717031)) = box27686_24_gram654_run0 := by decide +kernel

private def box27686_24_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram654_run0.bind (run row27686Orientation.signs 13 0x926596739573527395626352967153717621632192a0a9409740))).map Grid.toRows)
private def box27686_24_gram654_run32 : Option (Grid 12) := box27686_24_gram654_run32Rows.map Grid.ofRows
private theorem box27686_24_gram654_run32_eq : (box27686_24_gram654_run0.bind (run row27686Orientation.signs 13 0x926596739573527395626352967153717621632192a0a9409740)) = box27686_24_gram654_run32 := by decide +kernel

private theorem box27686_24_gram654_run : box27686_24_gram652_right.bind (run row27686Orientation.signs 45 0x926596739573527395626352967153717621632192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a94075a392a3a983a2735273a073914375a1a471a371537143717031) = box27686_24_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x926596739573527395626352967153717621632192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a94075a392a3a983a2735273a073914375a1a471a371537143717031 box27686_24_gram654_run0_eq (box27686_24_gram654_run32_eq)

def box27686_24_gram654 : Tree 12 := .close 45 0x926596739573527395626352967153717621632192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a94075a392a3a983a2735273a073914375a1a471a371537143717031
private theorem box27686_24_gram654_checked : box27686_24_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram654_run (by decide +kernel)

def box27686_24_gram652 : Tree 12 := .split 22 0xb398b794b7839873a9409740b39898739073632087936052974087a35273a341503140313270537143717031 1 7 (-100451590121312) box27686_24_gram653 box27686_24_gram654
private theorem box27686_24_gram652_checked : box27686_24_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram652_run box27686_24_gram652_left_eq box27686_24_gram652_right_eq box27686_24_gram653_checked box27686_24_gram654_checked

def box27686_24_gram650 : Tree 12 := .split 16 0x984084938073847197314031981084a787a38073914375a1a471a37143717031 3 7 (1530655426605) box27686_24_gram651 box27686_24_gram652
private theorem box27686_24_gram650_checked : box27686_24_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram646_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram650_run box27686_24_gram650_left_eq box27686_24_gram650_right_eq box27686_24_gram651_checked box27686_24_gram652_checked

def box27686_24_gram646 : Tree 12 := .split 8 0x97a3a940a051a34187a387a1a471a341 1 7 (-106133392324147) box27686_24_gram647 box27686_24_gram650
private theorem box27686_24_gram646_checked : box27686_24_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram645_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram646_run box27686_24_gram646_left_eq box27686_24_gram646_right_eq box27686_24_gram647_checked box27686_24_gram650_checked

private def box27686_24_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram645_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram655_run0 : Option (Grid 12) := box27686_24_gram655_run0Rows.map Grid.ofRows
private theorem box27686_24_gram655_run0_eq : (box27686_24_gram645_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341)) = box27686_24_gram655_run0 := by decide +kernel

private theorem box27686_24_gram655_run : box27686_24_gram645_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341) = box27686_24_gram655_run0 :=
  box27686_24_gram655_run0_eq

private def box27686_24_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram655_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram655_left : Option (Grid 12) := box27686_24_gram655_leftRows.map Grid.ofRows
private theorem box27686_24_gram655_left_eq : splitChild? row27686Orientation.signs box27686_24_gram655_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram655_left := by decide +kernel

private def box27686_24_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram655_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram655_right : Option (Grid 12) := box27686_24_gram655_rightRows.map Grid.ofRows
private theorem box27686_24_gram655_right_eq : splitChild? row27686Orientation.signs box27686_24_gram655_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram655_right := by decide +kernel

private def box27686_24_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram655_left.bind (run row27686Orientation.signs 12 0x974087a3a341403198408493807375a1a471847143717031))).map Grid.toRows)
private def box27686_24_gram656_run0 : Option (Grid 12) := box27686_24_gram656_run0Rows.map Grid.ofRows
private theorem box27686_24_gram656_run0_eq : (box27686_24_gram655_left.bind (run row27686Orientation.signs 12 0x974087a3a341403198408493807375a1a471847143717031)) = box27686_24_gram656_run0 := by decide +kernel

private theorem box27686_24_gram656_run : box27686_24_gram655_left.bind (run row27686Orientation.signs 12 0x974087a3a341403198408493807375a1a471847143717031) = box27686_24_gram656_run0 :=
  box27686_24_gram656_run0_eq

private def box27686_24_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram656_run0 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram656_left : Option (Grid 12) := box27686_24_gram656_leftRows.map Grid.ofRows
private theorem box27686_24_gram656_left_eq : splitChild? row27686Orientation.signs box27686_24_gram656_run0 0 0 3 7 (1530655426605) false = box27686_24_gram656_left := by decide +kernel

private def box27686_24_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram656_run0 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram656_right : Option (Grid 12) := box27686_24_gram656_rightRows.map Grid.ofRows
private theorem box27686_24_gram656_right_eq : splitChild? row27686Orientation.signs box27686_24_gram656_run0 0 0 3 7 (1530655426605) true = box27686_24_gram656_right := by decide +kernel

private def box27686_24_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram656_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273b732ba815371a940b7a8b398b198b375b2658793b193ba83b7839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a07390735371a341403132709740b39887a387939873907343717031))).map Grid.toRows)
private def box27686_24_gram657_run0 : Option (Grid 12) := box27686_24_gram657_run0Rows.map Grid.ofRows
private theorem box27686_24_gram657_run0_eq : (box27686_24_gram656_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273b732ba815371a940b7a8b398b198b375b2658793b193ba83b7839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a07390735371a341403132709740b39887a387939873907343717031)) = box27686_24_gram657_run0 := by decide +kernel

private def box27686_24_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram657_run0.bind (run row27686Orientation.signs 24 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273b732ba815371a940b7a8b398b198b375b2658793b193ba83))).map Grid.toRows)
private def box27686_24_gram657_run32 : Option (Grid 12) := box27686_24_gram657_run32Rows.map Grid.ofRows
private theorem box27686_24_gram657_run32_eq : (box27686_24_gram657_run0.bind (run row27686Orientation.signs 24 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273b732ba815371a940b7a8b398b198b375b2658793b193ba83)) = box27686_24_gram657_run32 := by decide +kernel

private theorem box27686_24_gram657_run : box27686_24_gram656_left.bind (run row27686Orientation.signs 56 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273b732ba815371a940b7a8b398b198b375b2658793b193ba83b7839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a07390735371a341403132709740b39887a387939873907343717031) = box27686_24_gram657_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273b732ba815371a940b7a8b398b198b375b2658793b193ba83b7839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a07390735371a341403132709740b39887a387939873907343717031 box27686_24_gram657_run0_eq (box27686_24_gram657_run32_eq)

def box27686_24_gram657 : Tree 12 := .close 56 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273b732ba815371a940b7a8b398b198b375b2658793b193ba83b7839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a07390735371a341403132709740b39887a387939873907343717031
private theorem box27686_24_gram657_checked : box27686_24_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram656_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram657_run (by decide +kernel)

private def box27686_24_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram656_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b7839873a273a0739073a341403132709740b39887a38793978398739073537143717031))).map Grid.toRows)
private def box27686_24_gram658_run0 : Option (Grid 12) := box27686_24_gram658_run0Rows.map Grid.ofRows
private theorem box27686_24_gram658_run0_eq : (box27686_24_gram656_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b7839873a273a0739073a341403132709740b39887a38793978398739073537143717031)) = box27686_24_gram658_run0 := by decide +kernel

private def box27686_24_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram658_run0.bind (run row27686Orientation.signs 21 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b2658793b193))).map Grid.toRows)
private def box27686_24_gram658_run32 : Option (Grid 12) := box27686_24_gram658_run32Rows.map Grid.ofRows
private theorem box27686_24_gram658_run32_eq : (box27686_24_gram658_run0.bind (run row27686Orientation.signs 21 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b2658793b193)) = box27686_24_gram658_run32 := by decide +kernel

private theorem box27686_24_gram658_run : box27686_24_gram656_right.bind (run row27686Orientation.signs 53 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b7839873a273a0739073a341403132709740b39887a38793978398739073537143717031) = box27686_24_gram658_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b7839873a273a0739073a341403132709740b39887a38793978398739073537143717031 box27686_24_gram658_run0_eq (box27686_24_gram658_run32_eq)

def box27686_24_gram658 : Tree 12 := .close 53 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b7839873a273a0739073a341403132709740b39887a38793978398739073537143717031
private theorem box27686_24_gram658_checked : box27686_24_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram656_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram658_run (by decide +kernel)

def box27686_24_gram656 : Tree 12 := .split 12 0x974087a3a341403198408493807375a1a471847143717031 3 7 (1530655426605) box27686_24_gram657 box27686_24_gram658
private theorem box27686_24_gram656_checked : box27686_24_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram655_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram656_run box27686_24_gram656_left_eq box27686_24_gram656_right_eq box27686_24_gram657_checked box27686_24_gram658_checked

private def box27686_24_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram655_right.bind (run row27686Orientation.signs 20 0xa0515031a9405371a051a34150314031984075a384938073507375a1a47184716371537143717031))).map Grid.toRows)
private def box27686_24_gram659_run0 : Option (Grid 12) := box27686_24_gram659_run0Rows.map Grid.ofRows
private theorem box27686_24_gram659_run0_eq : (box27686_24_gram655_right.bind (run row27686Orientation.signs 20 0xa0515031a9405371a051a34150314031984075a384938073507375a1a47184716371537143717031)) = box27686_24_gram659_run0 := by decide +kernel

private theorem box27686_24_gram659_run : box27686_24_gram655_right.bind (run row27686Orientation.signs 20 0xa0515031a9405371a051a34150314031984075a384938073507375a1a47184716371537143717031) = box27686_24_gram659_run0 :=
  box27686_24_gram659_run0_eq

private def box27686_24_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram659_run0 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram659_left : Option (Grid 12) := box27686_24_gram659_leftRows.map Grid.ofRows
private theorem box27686_24_gram659_left_eq : splitChild? row27686Orientation.signs box27686_24_gram659_run0 0 0 3 7 (1530655426605) false = box27686_24_gram659_left := by decide +kernel

private def box27686_24_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram659_run0 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram659_right : Option (Grid 12) := box27686_24_gram659_rightRows.map Grid.ofRows
private theorem box27686_24_gram659_right_eq : splitChild? row27686Orientation.signs box27686_24_gram659_run0 0 0 3 7 (1530655426605) true = box27686_24_gram659_right := by decide +kernel

private def box27686_24_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram659_left.bind (run row27686Orientation.signs 32 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0a940974091406320b398b79487a375a392a390a38793b7839873a2735273605287a15371a34140313270a940974087a375a390a35273a0735371437170313270))).map Grid.toRows)
private def box27686_24_gram660_run0 : Option (Grid 12) := box27686_24_gram660_run0Rows.map Grid.ofRows
private theorem box27686_24_gram660_run0_eq : (box27686_24_gram659_left.bind (run row27686Orientation.signs 32 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0a940974091406320b398b79487a375a392a390a38793b7839873a2735273605287a15371a34140313270a940974087a375a390a35273a0735371437170313270)) = box27686_24_gram660_run0 := by decide +kernel

private def box27686_24_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram660_run0.bind (run row27686Orientation.signs 32 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0))).map Grid.toRows)
private def box27686_24_gram660_run32 : Option (Grid 12) := box27686_24_gram660_run32Rows.map Grid.ofRows
private theorem box27686_24_gram660_run32_eq : (box27686_24_gram660_run0.bind (run row27686Orientation.signs 32 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0)) = box27686_24_gram660_run32 := by decide +kernel

private def box27686_24_gram660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram660_run32.bind (run row27686Orientation.signs 30 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3))).map Grid.toRows)
private def box27686_24_gram660_run64 : Option (Grid 12) := box27686_24_gram660_run64Rows.map Grid.ofRows
private theorem box27686_24_gram660_run64_eq : (box27686_24_gram660_run32.bind (run row27686Orientation.signs 30 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3)) = box27686_24_gram660_run64 := by decide +kernel

private theorem box27686_24_gram660_run : box27686_24_gram659_left.bind (run row27686Orientation.signs 94 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0a940974091406320b398b79487a375a392a390a38793b7839873a2735273605287a15371a34140313270a940974087a375a390a35273a0735371437170313270) = box27686_24_gram660_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0a940974091406320b398b79487a375a392a390a38793b7839873a2735273605287a15371a34140313270a940974087a375a390a35273a0735371437170313270 box27686_24_gram660_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0 box27686_24_gram660_run32_eq (box27686_24_gram660_run64_eq))

def box27686_24_gram660 : Tree 12 := .close 94 0x76317690762063a960a9a9b896b863b8b39898b69673ba9276926052ba3296715031a6218621632192a032a0a940974086b996b861a5b26592a390a3b573a27382735273b79296715371a621862192a032a0a940b39861a5a675b265b79492a390a39873b573a27382735273917381732173a6537692635292a032a0a940974091406320b398b79487a375a392a390a38793b7839873a2735273605287a15371a34140313270a940974087a375a390a35273a0735371437170313270
private theorem box27686_24_gram660_checked : box27686_24_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram659_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram660_run (by decide +kernel)

private def box27686_24_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram659_right.bind (run row27686Orientation.signs 32 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692635287a1537192a0a94097406320b39887a392a390a39873a273527381732173a0736052a34140313270a940974087a375a390a35273a0735371437170313270))).map Grid.toRows)
private def box27686_24_gram661_run0 : Option (Grid 12) := box27686_24_gram661_run0Rows.map Grid.ofRows
private theorem box27686_24_gram661_run0_eq : (box27686_24_gram659_right.bind (run row27686Orientation.signs 32 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692635287a1537192a0a94097406320b39887a392a390a39873a273527381732173a0736052a34140313270a940974087a375a390a35273a0735371437170313270)) = box27686_24_gram661_run0 := by decide +kernel

private def box27686_24_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram661_run0.bind (run row27686Orientation.signs 32 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692))).map Grid.toRows)
private def box27686_24_gram661_run32 : Option (Grid 12) := box27686_24_gram661_run32Rows.map Grid.ofRows
private theorem box27686_24_gram661_run32_eq : (box27686_24_gram661_run0.bind (run row27686Orientation.signs 32 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692)) = box27686_24_gram661_run32 := by decide +kernel

private def box27686_24_gram661_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram661_run32.bind (run row27686Orientation.signs 18 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671))).map Grid.toRows)
private def box27686_24_gram661_run64 : Option (Grid 12) := box27686_24_gram661_run64Rows.map Grid.ofRows
private theorem box27686_24_gram661_run64_eq : (box27686_24_gram661_run32.bind (run row27686Orientation.signs 18 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671)) = box27686_24_gram661_run64 := by decide +kernel

private theorem box27686_24_gram661_run : box27686_24_gram659_right.bind (run row27686Orientation.signs 82 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692635287a1537192a0a94097406320b39887a392a390a39873a273527381732173a0736052a34140313270a940974087a375a390a35273a0735371437170313270) = box27686_24_gram661_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692635287a1537192a0a94097406320b39887a392a390a39873a273527381732173a0736052a34140313270a940974087a375a390a35273a0735371437170313270 box27686_24_gram661_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692 box27686_24_gram661_run32_eq (box27686_24_gram661_run64_eq))

def box27686_24_gram661 : Tree 12 := .close 82 0x76939673637297627632769196818621974086b963b996b861a5b37592a390a3b7929671a621862186b996b861a5b265b57352738173769296715371a6218621a94097409140b39861a5a675b79475a392a390a38793b7839873827391738173a6537692635287a1537192a0a94097406320b39887a392a390a39873a273527381732173a0736052a34140313270a940974087a375a390a35273a0735371437170313270
private theorem box27686_24_gram661_checked : box27686_24_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram661_run (by decide +kernel)

def box27686_24_gram659 : Tree 12 := .split 20 0xa0515031a9405371a051a34150314031984075a384938073507375a1a47184716371537143717031 3 7 (1530655426605) box27686_24_gram660 box27686_24_gram661
private theorem box27686_24_gram659_checked : box27686_24_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram659_run box27686_24_gram659_left_eq box27686_24_gram659_right_eq box27686_24_gram660_checked box27686_24_gram661_checked

def box27686_24_gram655 : Tree 12 := .split 11 0x98a397a387a3a341a94084a787a387a1a471a051a341 1 7 (-106133392324147) box27686_24_gram656 box27686_24_gram659
private theorem box27686_24_gram655_checked : box27686_24_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram645_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram655_run box27686_24_gram655_left_eq box27686_24_gram655_right_eq box27686_24_gram656_checked box27686_24_gram659_checked

def box27686_24_gram645 : Tree 12 := .split 3 0x507343717031 1 10 (151587809946824) box27686_24_gram646 box27686_24_gram655
theorem box27686_24_gram645_checked : box27686_24_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram644_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram645_run box27686_24_gram645_left_eq box27686_24_gram645_right_eq box27686_24_gram646_checked box27686_24_gram655_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
