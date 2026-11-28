module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram642_run : box27686_28_gram624_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram624_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram624_right

private def box27686_28_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram624_right 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram642_left : Option (Grid 12) := box27686_28_gram642_leftRows.map Grid.ofRows
private theorem box27686_28_gram642_left_eq : splitChild? row27686Orientation.signs box27686_28_gram624_right 0 0 1 7 (-107688636678230) false = box27686_28_gram642_left := by decide +kernel

private def box27686_28_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram624_right 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram642_right : Option (Grid 12) := box27686_28_gram642_rightRows.map Grid.ofRows
private theorem box27686_28_gram642_right_eq : splitChild? row27686Orientation.signs box27686_28_gram624_right 0 0 1 7 (-107688636678230) true = box27686_28_gram642_right := by decide +kernel

private def box27686_28_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram642_left.bind (run row27686Orientation.signs 18 0x90738091847184a7879384939173807398714031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram643_run0 : Option (Grid 12) := box27686_28_gram643_run0Rows.map Grid.ofRows
private theorem box27686_28_gram643_run0_eq : (box27686_28_gram642_left.bind (run row27686Orientation.signs 18 0x90738091847184a7879384939173807398714031974087a39143a471a371437197417031)) = box27686_28_gram643_run0 := by decide +kernel

private theorem box27686_28_gram643_run : box27686_28_gram642_left.bind (run row27686Orientation.signs 18 0x90738091847184a7879384939173807398714031974087a39143a471a371437197417031) = box27686_28_gram643_run0 :=
  box27686_28_gram643_run0_eq

private def box27686_28_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram643_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram643_left : Option (Grid 12) := box27686_28_gram643_leftRows.map Grid.ofRows
private theorem box27686_28_gram643_left_eq : splitChild? row27686Orientation.signs box27686_28_gram643_run0 0 0 1 10 (129970111187522) false = box27686_28_gram643_left := by decide +kernel

private def box27686_28_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram643_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram643_right : Option (Grid 12) := box27686_28_gram643_rightRows.map Grid.ofRows
private theorem box27686_28_gram643_right_eq : splitChild? row27686Orientation.signs box27686_28_gram643_run0 0 0 1 10 (129970111187522) true = box27686_28_gram643_right := by decide +kernel

private def box27686_28_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram643_left.bind (run row27686Orientation.signs 32 0x85b985a995b8b5a8ba9898a38573ba8195718571a34197a0a490a940b19891a4a09498a387a390a38793b193a983a341a490a9409740b398a09490a3a983987381735371a341a041a94087a38793a07375a1a471a3719840))).map Grid.toRows)
private def box27686_28_gram644_run0 : Option (Grid 12) := box27686_28_gram644_run0Rows.map Grid.ofRows
private theorem box27686_28_gram644_run0_eq : (box27686_28_gram643_left.bind (run row27686Orientation.signs 32 0x85b985a995b8b5a8ba9898a38573ba8195718571a34197a0a490a940b19891a4a09498a387a390a38793b193a983a341a490a9409740b398a09490a3a983987381735371a341a041a94087a38793a07375a1a471a3719840)) = box27686_28_gram644_run0 := by decide +kernel

private def box27686_28_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram644_run0.bind (run row27686Orientation.signs 12 0x85b985a995b8b5a8ba9898a38573ba8195718571a34197a0))).map Grid.toRows)
private def box27686_28_gram644_run32 : Option (Grid 12) := box27686_28_gram644_run32Rows.map Grid.ofRows
private theorem box27686_28_gram644_run32_eq : (box27686_28_gram644_run0.bind (run row27686Orientation.signs 12 0x85b985a995b8b5a8ba9898a38573ba8195718571a34197a0)) = box27686_28_gram644_run32 := by decide +kernel

private theorem box27686_28_gram644_run : box27686_28_gram643_left.bind (run row27686Orientation.signs 44 0x85b985a995b8b5a8ba9898a38573ba8195718571a34197a0a490a940b19891a4a09498a387a390a38793b193a983a341a490a9409740b398a09490a3a983987381735371a341a041a94087a38793a07375a1a471a3719840) = box27686_28_gram644_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x85b985a995b8b5a8ba9898a38573ba8195718571a34197a0a490a940b19891a4a09498a387a390a38793b193a983a341a490a9409740b398a09490a3a983987381735371a341a041a94087a38793a07375a1a471a3719840 box27686_28_gram644_run0_eq (box27686_28_gram644_run32_eq)

def box27686_28_gram644 : Tree 12 := .close 44 0x85b985a995b8b5a8ba9898a38573ba8195718571a34197a0a490a940b19891a4a09498a387a390a38793b193a983a341a490a9409740b398a09490a3a983987381735371a341a041a94087a38793a07375a1a471a3719840
private theorem box27686_28_gram644_checked : box27686_28_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram644_run (by decide +kernel)

private def box27686_28_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram643_right.bind (run row27686Orientation.signs 12 0xa9408793a051974087a3a341a0419840849375a1a4719840))).map Grid.toRows)
private def box27686_28_gram645_run0 : Option (Grid 12) := box27686_28_gram645_run0Rows.map Grid.ofRows
private theorem box27686_28_gram645_run0_eq : (box27686_28_gram643_right.bind (run row27686Orientation.signs 12 0xa9408793a051974087a3a341a0419840849375a1a4719840)) = box27686_28_gram645_run0 := by decide +kernel

private theorem box27686_28_gram645_run : box27686_28_gram643_right.bind (run row27686Orientation.signs 12 0xa9408793a051974087a3a341a0419840849375a1a4719840) = box27686_28_gram645_run0 :=
  box27686_28_gram645_run0_eq

private def box27686_28_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram645_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram645_left : Option (Grid 12) := box27686_28_gram645_leftRows.map Grid.ofRows
private theorem box27686_28_gram645_left_eq : splitChild? row27686Orientation.signs box27686_28_gram645_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram645_left := by decide +kernel

private def box27686_28_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram645_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram645_right : Option (Grid 12) := box27686_28_gram645_rightRows.map Grid.ofRows
private theorem box27686_28_gram645_right_eq : splitChild? row27686Orientation.signs box27686_28_gram645_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram645_right := by decide +kernel

private def box27686_28_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram645_left.bind (run row27686Orientation.signs 32 0xb375b732b265b573b732b265b573b732b375b265b573b792b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39887939873974092a3a273527391739073a04140313270974097a387a3a9839873a0739073a371537143717031))).map Grid.toRows)
private def box27686_28_gram646_run0 : Option (Grid 12) := box27686_28_gram646_run0Rows.map Grid.ofRows
private theorem box27686_28_gram646_run0_eq : (box27686_28_gram645_left.bind (run row27686Orientation.signs 32 0xb375b732b265b573b732b265b573b732b375b265b573b792b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39887939873974092a3a273527391739073a04140313270974097a387a3a9839873a0739073a371537143717031)) = box27686_28_gram646_run0 := by decide +kernel

private def box27686_28_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram646_run0.bind (run row27686Orientation.signs 19 0xb375b732b265b573b732b265b573b732b375b265b573b792b265b573b792b265b573b792b265))).map Grid.toRows)
private def box27686_28_gram646_run32 : Option (Grid 12) := box27686_28_gram646_run32Rows.map Grid.ofRows
private theorem box27686_28_gram646_run32_eq : (box27686_28_gram646_run0.bind (run row27686Orientation.signs 19 0xb375b732b265b573b732b265b573b732b375b265b573b792b265b573b792b265b573b792b265)) = box27686_28_gram646_run32 := by decide +kernel

private theorem box27686_28_gram646_run : box27686_28_gram645_left.bind (run row27686Orientation.signs 51 0xb375b732b265b573b732b265b573b732b375b265b573b792b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39887939873974092a3a273527391739073a04140313270974097a387a3a9839873a0739073a371537143717031) = box27686_28_gram646_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb375b732b265b573b732b265b573b732b375b265b573b792b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39887939873974092a3a273527391739073a04140313270974097a387a3a9839873a0739073a371537143717031 box27686_28_gram646_run0_eq (box27686_28_gram646_run32_eq)

private def box27686_28_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram646_run32 0 0 1 7 (-113325084851053) false).map Grid.toRows)
private def box27686_28_gram646_left : Option (Grid 12) := box27686_28_gram646_leftRows.map Grid.ofRows
private theorem box27686_28_gram646_left_eq : splitChild? row27686Orientation.signs box27686_28_gram646_run32 0 0 1 7 (-113325084851053) false = box27686_28_gram646_left := by decide +kernel

private def box27686_28_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram646_run32 0 0 1 7 (-113325084851053) true).map Grid.toRows)
private def box27686_28_gram646_right : Option (Grid 12) := box27686_28_gram646_rightRows.map Grid.ofRows
private theorem box27686_28_gram646_right_eq : splitChild? row27686Orientation.signs box27686_28_gram646_run32 0 0 1 7 (-113325084851053) true = box27686_28_gram646_right := by decide +kernel

private def box27686_28_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram646_left.bind (run row27686Orientation.signs 8 0x40a8a09480a38493a983a471a3714371))).map Grid.toRows)
private def box27686_28_gram647_run0 : Option (Grid 12) := box27686_28_gram647_run0Rows.map Grid.ofRows
private theorem box27686_28_gram647_run0_eq : (box27686_28_gram646_left.bind (run row27686Orientation.signs 8 0x40a8a09480a38493a983a471a3714371)) = box27686_28_gram647_run0 := by decide +kernel

private theorem box27686_28_gram647_run : box27686_28_gram646_left.bind (run row27686Orientation.signs 8 0x40a8a09480a38493a983a471a3714371) = box27686_28_gram647_run0 :=
  box27686_28_gram647_run0_eq

def box27686_28_gram647 : Tree 12 := .close 8 0x40a8a09480a38493a983a471a3714371
private theorem box27686_28_gram647_checked : box27686_28_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram646_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram647_run (by decide +kernel)

private def box27686_28_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram646_right.bind (run row27686Orientation.signs 16 0xb265b573b273b753b73253713270b3a9b7a887a3ba93a983b57375a1a3717031))).map Grid.toRows)
private def box27686_28_gram648_run0 : Option (Grid 12) := box27686_28_gram648_run0Rows.map Grid.ofRows
private theorem box27686_28_gram648_run0_eq : (box27686_28_gram646_right.bind (run row27686Orientation.signs 16 0xb265b573b273b753b73253713270b3a9b7a887a3ba93a983b57375a1a3717031)) = box27686_28_gram648_run0 := by decide +kernel

private theorem box27686_28_gram648_run : box27686_28_gram646_right.bind (run row27686Orientation.signs 16 0xb265b573b273b753b73253713270b3a9b7a887a3ba93a983b57375a1a3717031) = box27686_28_gram648_run0 :=
  box27686_28_gram648_run0_eq

def box27686_28_gram648 : Tree 12 := .close 16 0xb265b573b273b753b73253713270b3a9b7a887a3ba93a983b57375a1a3717031
private theorem box27686_28_gram648_checked : box27686_28_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram646_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram648_run (by decide +kernel)

def box27686_28_gram646 : Tree 12 := .split 51 0xb375b732b265b573b732b265b573b732b375b265b573b792b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39887939873974092a3a273527391739073a04140313270974097a387a3a9839873a0739073a371537143717031 1 7 (-113325084851053) box27686_28_gram647 box27686_28_gram648
private theorem box27686_28_gram646_checked : box27686_28_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram645_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram646_run box27686_28_gram646_left_eq box27686_28_gram646_right_eq box27686_28_gram647_checked box27686_28_gram648_checked

private def box27686_28_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram645_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a8b375b265b573ba32b732b3a9b265b783b573a940b3a9b3988793b78398739073a9409740b398b79497a387a38793a9839873a2735273a0739073a3414031327097409073a371537143717031))).map Grid.toRows)
private def box27686_28_gram649_run0 : Option (Grid 12) := box27686_28_gram649_run0Rows.map Grid.ofRows
private theorem box27686_28_gram649_run0_eq : (box27686_28_gram645_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a8b375b265b573ba32b732b3a9b265b783b573a940b3a9b3988793b78398739073a9409740b398b79497a387a38793a9839873a2735273a0739073a3414031327097409073a371537143717031)) = box27686_28_gram649_run0 := by decide +kernel

private def box27686_28_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram649_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a8b375b265b573ba32b732b3a9))).map Grid.toRows)
private def box27686_28_gram649_run32 : Option (Grid 12) := box27686_28_gram649_run32Rows.map Grid.ofRows
private theorem box27686_28_gram649_run32_eq : (box27686_28_gram649_run0.bind (run row27686Orientation.signs 21 0x52b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a8b375b265b573ba32b732b3a9)) = box27686_28_gram649_run32 := by decide +kernel

private theorem box27686_28_gram649_run : box27686_28_gram645_right.bind (run row27686Orientation.signs 53 0x52b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a8b375b265b573ba32b732b3a9b265b783b573a940b3a9b3988793b78398739073a9409740b398b79497a387a38793a9839873a2735273a0739073a3414031327097409073a371537143717031) = box27686_28_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a8b375b265b573ba32b732b3a9b265b783b573a940b3a9b3988793b78398739073a9409740b398b79497a387a38793a9839873a2735273a0739073a3414031327097409073a371537143717031 box27686_28_gram649_run0_eq (box27686_28_gram649_run32_eq)

def box27686_28_gram649 : Tree 12 := .close 53 0x52b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a8b375b265b573ba32b732b3a9b265b783b573a940b3a9b3988793b78398739073a9409740b398b79497a387a38793a9839873a2735273a0739073a3414031327097409073a371537143717031
private theorem box27686_28_gram649_checked : box27686_28_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram645_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram649_run (by decide +kernel)

def box27686_28_gram645 : Tree 12 := .split 12 0xa9408793a051974087a3a341a0419840849375a1a4719840 3 7 (-8448877442674) box27686_28_gram646 box27686_28_gram649
private theorem box27686_28_gram645_checked : box27686_28_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram645_run box27686_28_gram645_left_eq box27686_28_gram645_right_eq box27686_28_gram646_checked box27686_28_gram649_checked

def box27686_28_gram643 : Tree 12 := .split 18 0x90738091847184a7879384939173807398714031974087a39143a471a371437197417031 1 10 (129970111187522) box27686_28_gram644 box27686_28_gram645
private theorem box27686_28_gram643_checked : box27686_28_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram643_run box27686_28_gram643_left_eq box27686_28_gram643_right_eq box27686_28_gram644_checked box27686_28_gram645_checked

private def box27686_28_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram642_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031))).map Grid.toRows)
private def box27686_28_gram650_run0 : Option (Grid 12) := box27686_28_gram650_run0Rows.map Grid.ofRows
private theorem box27686_28_gram650_run0_eq : (box27686_28_gram642_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031)) = box27686_28_gram650_run0 := by decide +kernel

private theorem box27686_28_gram650_run : box27686_28_gram642_right.bind (run row27686Orientation.signs 6 0x983197314031914343717031) = box27686_28_gram650_run0 :=
  box27686_28_gram650_run0_eq

private def box27686_28_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram650_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram650_left : Option (Grid 12) := box27686_28_gram650_leftRows.map Grid.ofRows
private theorem box27686_28_gram650_left_eq : splitChild? row27686Orientation.signs box27686_28_gram650_run0 0 0 1 10 (129970111187522) false = box27686_28_gram650_left := by decide +kernel

private def box27686_28_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram650_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram650_right : Option (Grid 12) := box27686_28_gram650_rightRows.map Grid.ofRows
private theorem box27686_28_gram650_right_eq : splitChild? row27686Orientation.signs box27686_28_gram650_run0 0 0 1 10 (129970111187522) true = box27686_28_gram650_right := by decide +kernel

private def box27686_28_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram650_left.bind (run row27686Orientation.signs 23 0xb39887939873974070515031a94097a387a390a3a983507398715371a341a041a940974087a3a07375a1a471a371))).map Grid.toRows)
private def box27686_28_gram651_run0 : Option (Grid 12) := box27686_28_gram651_run0Rows.map Grid.ofRows
private theorem box27686_28_gram651_run0_eq : (box27686_28_gram650_left.bind (run row27686Orientation.signs 23 0xb39887939873974070515031a94097a387a390a3a983507398715371a341a041a940974087a3a07375a1a471a371)) = box27686_28_gram651_run0 := by decide +kernel

private theorem box27686_28_gram651_run : box27686_28_gram650_left.bind (run row27686Orientation.signs 23 0xb39887939873974070515031a94097a387a390a3a983507398715371a341a041a940974087a3a07375a1a471a371) = box27686_28_gram651_run0 :=
  box27686_28_gram651_run0_eq

private def box27686_28_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram651_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram651_left : Option (Grid 12) := box27686_28_gram651_leftRows.map Grid.ofRows
private theorem box27686_28_gram651_left_eq : splitChild? row27686Orientation.signs box27686_28_gram651_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram651_left := by decide +kernel

private def box27686_28_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram651_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram651_right : Option (Grid 12) := box27686_28_gram651_rightRows.map Grid.ofRows
private theorem box27686_28_gram651_right_eq : splitChild? row27686Orientation.signs box27686_28_gram651_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram651_right := by decide +kernel

private def box27686_28_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram651_left.bind (run row27686Orientation.signs 32 0x105353b2b382b56282b1b281508185b995b8b1a5b2659873b5738573827381738091ba81b7819571857187419740b398b198b7949174978398735273917381732173847140313270974087a387938493b193a371537143717031))).map Grid.toRows)
private def box27686_28_gram652_run0 : Option (Grid 12) := box27686_28_gram652_run0Rows.map Grid.ofRows
private theorem box27686_28_gram652_run0_eq : (box27686_28_gram651_left.bind (run row27686Orientation.signs 32 0x105353b2b382b56282b1b281508185b995b8b1a5b2659873b5738573827381738091ba81b7819571857187419740b398b198b7949174978398735273917381732173847140313270974087a387938493b193a371537143717031)) = box27686_28_gram652_run0 := by decide +kernel

private def box27686_28_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram652_run0.bind (run row27686Orientation.signs 13 0x105353b2b382b56282b1b281508185b995b8b1a5b2659873b573))).map Grid.toRows)
private def box27686_28_gram652_run32 : Option (Grid 12) := box27686_28_gram652_run32Rows.map Grid.ofRows
private theorem box27686_28_gram652_run32_eq : (box27686_28_gram652_run0.bind (run row27686Orientation.signs 13 0x105353b2b382b56282b1b281508185b995b8b1a5b2659873b573)) = box27686_28_gram652_run32 := by decide +kernel

private theorem box27686_28_gram652_run : box27686_28_gram651_left.bind (run row27686Orientation.signs 45 0x105353b2b382b56282b1b281508185b995b8b1a5b2659873b5738573827381738091ba81b7819571857187419740b398b198b7949174978398735273917381732173847140313270974087a387938493b193a371537143717031) = box27686_28_gram652_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x105353b2b382b56282b1b281508185b995b8b1a5b2659873b5738573827381738091ba81b7819571857187419740b398b198b7949174978398735273917381732173847140313270974087a387938493b193a371537143717031 box27686_28_gram652_run0_eq (box27686_28_gram652_run32_eq)

def box27686_28_gram652 : Tree 12 := .close 45 0x105353b2b382b56282b1b281508185b995b8b1a5b2659873b5738573827381738091ba81b7819571857187419740b398b198b7949174978398735273917381732173847140313270974087a387938493b193a371537143717031
private theorem box27686_28_gram652_checked : box27686_28_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram651_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram652_run (by decide +kernel)

private def box27686_28_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram651_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b281b7a8b398b198b1a5b265917497839873b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493b193a98398738173a37143717031))).map Grid.toRows)
private def box27686_28_gram653_run0 : Option (Grid 12) := box27686_28_gram653_run0Rows.map Grid.ofRows
private theorem box27686_28_gram653_run0_eq : (box27686_28_gram651_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b281b7a8b398b198b1a5b265917497839873b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493b193a98398738173a37143717031)) = box27686_28_gram653_run0 := by decide +kernel

private def box27686_28_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram653_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b732b281))).map Grid.toRows)
private def box27686_28_gram653_run32 : Option (Grid 12) := box27686_28_gram653_run32Rows.map Grid.ofRows
private theorem box27686_28_gram653_run32_eq : (box27686_28_gram653_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b732b281)) = box27686_28_gram653_run32 := by decide +kernel

private theorem box27686_28_gram653_run : box27686_28_gram651_right.bind (run row27686Orientation.signs 37 0x52b6b265b573b732b281b7a8b398b198b1a5b265917497839873b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493b193a98398738173a37143717031) = box27686_28_gram653_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b732b281b7a8b398b198b1a5b265917497839873b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493b193a98398738173a37143717031 box27686_28_gram653_run0_eq (box27686_28_gram653_run32_eq)

def box27686_28_gram653 : Tree 12 := .close 37 0x52b6b265b573b732b281b7a8b398b198b1a5b265917497839873b5738273527381732173ba81b78187413270b398b198b794917498a397a387a38493b193a98398738173a37143717031
private theorem box27686_28_gram653_checked : box27686_28_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram653_run (by decide +kernel)

def box27686_28_gram651 : Tree 12 := .split 23 0xb39887939873974070515031a94097a387a390a3a983507398715371a341a041a940974087a3a07375a1a471a371 3 7 (-8448877442674) box27686_28_gram652 box27686_28_gram653
private theorem box27686_28_gram651_checked : box27686_28_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram651_run box27686_28_gram651_left_eq box27686_28_gram651_right_eq box27686_28_gram652_checked box27686_28_gram653_checked

private def box27686_28_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram650_right.bind (run row27686Orientation.signs 13 0x849350319840849380738471537184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram654_run0 : Option (Grid 12) := box27686_28_gram654_run0Rows.map Grid.ofRows
private theorem box27686_28_gram654_run0_eq : (box27686_28_gram650_right.bind (run row27686Orientation.signs 13 0x849350319840849380738471537184a787a387a175a1a471a371)) = box27686_28_gram654_run0 := by decide +kernel

private theorem box27686_28_gram654_run : box27686_28_gram650_right.bind (run row27686Orientation.signs 13 0x849350319840849380738471537184a787a387a175a1a471a371) = box27686_28_gram654_run0 :=
  box27686_28_gram654_run0_eq

private def box27686_28_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram654_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram654_left : Option (Grid 12) := box27686_28_gram654_leftRows.map Grid.ofRows
private theorem box27686_28_gram654_left_eq : splitChild? row27686Orientation.signs box27686_28_gram654_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram654_left := by decide +kernel

private def box27686_28_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram654_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram654_right : Option (Grid 12) := box27686_28_gram654_rightRows.map Grid.ofRows
private theorem box27686_28_gram654_right_eq : splitChild? row27686Orientation.signs box27686_28_gram654_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram654_right := by decide +kernel

private def box27686_28_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram654_left.bind (run row27686Orientation.signs 18 0xa9406320879352736052a051a04150314031327082735273537143717031327098409740))).map Grid.toRows)
private def box27686_28_gram655_run0 : Option (Grid 12) := box27686_28_gram655_run0Rows.map Grid.ofRows
private theorem box27686_28_gram655_run0_eq : (box27686_28_gram654_left.bind (run row27686Orientation.signs 18 0xa9406320879352736052a051a04150314031327082735273537143717031327098409740)) = box27686_28_gram655_run0 := by decide +kernel

private theorem box27686_28_gram655_run : box27686_28_gram654_left.bind (run row27686Orientation.signs 18 0xa9406320879352736052a051a04150314031327082735273537143717031327098409740) = box27686_28_gram655_run0 :=
  box27686_28_gram655_run0_eq

private def box27686_28_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram655_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram655_left : Option (Grid 12) := box27686_28_gram655_leftRows.map Grid.ofRows
private theorem box27686_28_gram655_left_eq : splitChild? row27686Orientation.signs box27686_28_gram655_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram655_left := by decide +kernel

private def box27686_28_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram655_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram655_right : Option (Grid 12) := box27686_28_gram655_rightRows.map Grid.ofRows
private theorem box27686_28_gram655_right_eq : splitChild? row27686Orientation.signs box27686_28_gram655_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram655_right := by decide +kernel

private def box27686_28_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram655_left.bind (run row27686Orientation.signs 32 0x81626152826186b996b8529661a592a39873967395738273527381732173a65376926352763296a195718741862192a082703270a940974061a5a675917497a387a392a390a380a38493a983a27352732173a0738073a653635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram656_run0 : Option (Grid 12) := box27686_28_gram656_run0Rows.map Grid.ofRows
private theorem box27686_28_gram656_run0_eq : (box27686_28_gram655_left.bind (run row27686Orientation.signs 32 0x81626152826186b996b8529661a592a39873967395738273527381732173a65376926352763296a195718741862192a082703270a940974061a5a675917497a387a392a390a380a38493a983a27352732173a0738073a653635275a1a3716371537143717031)) = box27686_28_gram656_run0 := by decide +kernel

private def box27686_28_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram656_run0.bind (run row27686Orientation.signs 19 0x81626152826186b996b8529661a592a39873967395738273527381732173a653769263527632))).map Grid.toRows)
private def box27686_28_gram656_run32 : Option (Grid 12) := box27686_28_gram656_run32Rows.map Grid.ofRows
private theorem box27686_28_gram656_run32_eq : (box27686_28_gram656_run0.bind (run row27686Orientation.signs 19 0x81626152826186b996b8529661a592a39873967395738273527381732173a653769263527632)) = box27686_28_gram656_run32 := by decide +kernel

private theorem box27686_28_gram656_run : box27686_28_gram655_left.bind (run row27686Orientation.signs 51 0x81626152826186b996b8529661a592a39873967395738273527381732173a65376926352763296a195718741862192a082703270a940974061a5a675917497a387a392a390a380a38493a983a27352732173a0738073a653635275a1a3716371537143717031) = box27686_28_gram656_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81626152826186b996b8529661a592a39873967395738273527381732173a65376926352763296a195718741862192a082703270a940974061a5a675917497a387a392a390a380a38493a983a27352732173a0738073a653635275a1a3716371537143717031 box27686_28_gram656_run0_eq (box27686_28_gram656_run32_eq)

def box27686_28_gram656 : Tree 12 := .close 51 0x81626152826186b996b8529661a592a39873967395738273527381732173a65376926352763296a195718741862192a082703270a940974061a5a675917497a387a392a390a380a38493a983a27352732173a0738073a653635275a1a3716371537143717031
private theorem box27686_28_gram656_checked : box27686_28_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram655_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram656_run (by decide +kernel)

private def box27686_28_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram655_right.bind (run row27686Orientation.signs 32 0x52b6b596b586b265b2a3ba839683b57395738573b792956296526352968195718621632192a0a9409740914086b9b39861a596a392a398739573a2738273527381732173a653635296a15371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram657_run0 : Option (Grid 12) := box27686_28_gram657_run0Rows.map Grid.ofRows
private theorem box27686_28_gram657_run0_eq : (box27686_28_gram655_right.bind (run row27686Orientation.signs 32 0x52b6b596b586b265b2a3ba839683b57395738573b792956296526352968195718621632192a0a9409740914086b9b39861a596a392a398739573a2738273527381732173a653635296a15371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a6539143635275a1a471a3716371537143717031)) = box27686_28_gram657_run0 := by decide +kernel

private def box27686_28_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram657_run0.bind (run row27686Orientation.signs 31 0x52b6b596b586b265b2a3ba839683b57395738573b792956296526352968195718621632192a0a9409740914086b9b39861a596a392a398739573a2738273))).map Grid.toRows)
private def box27686_28_gram657_run32 : Option (Grid 12) := box27686_28_gram657_run32Rows.map Grid.ofRows
private theorem box27686_28_gram657_run32_eq : (box27686_28_gram657_run0.bind (run row27686Orientation.signs 31 0x52b6b596b586b265b2a3ba839683b57395738573b792956296526352968195718621632192a0a9409740914086b9b39861a596a392a398739573a2738273)) = box27686_28_gram657_run32 := by decide +kernel

private theorem box27686_28_gram657_run : box27686_28_gram655_right.bind (run row27686Orientation.signs 63 0x52b6b596b586b265b2a3ba839683b57395738573b792956296526352968195718621632192a0a9409740914086b9b39861a596a392a398739573a2738273527381732173a653635296a15371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a6539143635275a1a471a3716371537143717031) = box27686_28_gram657_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x52b6b596b586b265b2a3ba839683b57395738573b792956296526352968195718621632192a0a9409740914086b9b39861a596a392a398739573a2738273527381732173a653635296a15371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a6539143635275a1a471a3716371537143717031 box27686_28_gram657_run0_eq (box27686_28_gram657_run32_eq)

def box27686_28_gram657 : Tree 12 := .close 63 0x52b6b596b586b265b2a3ba839683b57395738573b792956296526352968195718621632192a0a9409740914086b9b39861a596a392a398739573a2738273527381732173a653635296a15371874140313270a940974061a5a675b79497a387a390a38493a9835273a073a6539143635275a1a471a3716371537143717031
private theorem box27686_28_gram657_checked : box27686_28_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram655_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram657_run (by decide +kernel)

def box27686_28_gram655 : Tree 12 := .split 18 0xa9406320879352736052a051a04150314031327082735273537143717031327098409740 1 7 (-102052188505407) box27686_28_gram656 box27686_28_gram657
private theorem box27686_28_gram655_checked : box27686_28_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram654_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram655_run box27686_28_gram655_left_eq box27686_28_gram655_right_eq box27686_28_gram656_checked box27686_28_gram657_checked

private def box27686_28_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram654_right.bind (run row27686Orientation.signs 23 0xb7836320b3988793987382736052974087a390a38793a983527340313270a9409740a073a3715371437170319840))).map Grid.toRows)
private def box27686_28_gram658_run0 : Option (Grid 12) := box27686_28_gram658_run0Rows.map Grid.ofRows
private theorem box27686_28_gram658_run0_eq : (box27686_28_gram654_right.bind (run row27686Orientation.signs 23 0xb7836320b3988793987382736052974087a390a38793a983527340313270a9409740a073a3715371437170319840)) = box27686_28_gram658_run0 := by decide +kernel

private theorem box27686_28_gram658_run : box27686_28_gram654_right.bind (run row27686Orientation.signs 23 0xb7836320b3988793987382736052974087a390a38793a983527340313270a9409740a073a3715371437170319840) = box27686_28_gram658_run0 :=
  box27686_28_gram658_run0_eq

private def box27686_28_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram658_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram658_left : Option (Grid 12) := box27686_28_gram658_leftRows.map Grid.ofRows
private theorem box27686_28_gram658_left_eq : splitChild? row27686Orientation.signs box27686_28_gram658_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram658_left := by decide +kernel

private def box27686_28_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram658_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram658_right : Option (Grid 12) := box27686_28_gram658_rightRows.map Grid.ofRows
private theorem box27686_28_gram658_right_eq : splitChild? row27686Orientation.signs box27686_28_gram658_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram658_right := by decide +kernel

private def box27686_28_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram658_left.bind (run row27686Orientation.signs 22 0x85b995b8b59885a49873b57395738573974084a7b79497a387a38493a9838571a4715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram659_run0 : Option (Grid 12) := box27686_28_gram659_run0Rows.map Grid.ofRows
private theorem box27686_28_gram659_run0_eq : (box27686_28_gram658_left.bind (run row27686Orientation.signs 22 0x85b995b8b59885a49873b57395738573974084a7b79497a387a38493a9838571a4715471a371537143717031)) = box27686_28_gram659_run0 := by decide +kernel

private theorem box27686_28_gram659_run : box27686_28_gram658_left.bind (run row27686Orientation.signs 22 0x85b995b8b59885a49873b57395738573974084a7b79497a387a38493a9838571a4715471a371537143717031) = box27686_28_gram659_run0 :=
  box27686_28_gram659_run0_eq

def box27686_28_gram659 : Tree 12 := .close 22 0x85b995b8b59885a49873b57395738573974084a7b79497a387a38493a9838571a4715471a371537143717031
private theorem box27686_28_gram659_checked : box27686_28_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram658_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram659_run (by decide +kernel)

private def box27686_28_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram658_right.bind (run row27686Orientation.signs 32 0x8261825186b985b996b895b8b59895b661a598a398739673b5738573527381732173a6537692635296719571857153718741862192a082703270a940974061a5b79497a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram660_run0 : Option (Grid 12) := box27686_28_gram660_run0Rows.map Grid.ofRows
private theorem box27686_28_gram660_run0_eq : (box27686_28_gram658_right.bind (run row27686Orientation.signs 32 0x8261825186b985b996b895b8b59895b661a598a398739673b5738573527381732173a6537692635296719571857153718741862192a082703270a940974061a5b79497a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram660_run0 := by decide +kernel

private def box27686_28_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram660_run0.bind (run row27686Orientation.signs 24 0x8261825186b985b996b895b8b59895b661a598a398739673b5738573527381732173a653769263529671957185715371))).map Grid.toRows)
private def box27686_28_gram660_run32 : Option (Grid 12) := box27686_28_gram660_run32Rows.map Grid.ofRows
private theorem box27686_28_gram660_run32_eq : (box27686_28_gram660_run0.bind (run row27686Orientation.signs 24 0x8261825186b985b996b895b8b59895b661a598a398739673b5738573527381732173a653769263529671957185715371)) = box27686_28_gram660_run32 := by decide +kernel

private theorem box27686_28_gram660_run : box27686_28_gram658_right.bind (run row27686Orientation.signs 56 0x8261825186b985b996b895b8b59895b661a598a398739673b5738573527381732173a6537692635296719571857153718741862192a082703270a940974061a5b79497a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram660_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8261825186b985b996b895b8b59895b661a598a398739673b5738573527381732173a6537692635296719571857153718741862192a082703270a940974061a5b79497a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031 box27686_28_gram660_run0_eq (box27686_28_gram660_run32_eq)

def box27686_28_gram660 : Tree 12 := .close 56 0x8261825186b985b996b895b8b59895b661a598a398739673b5738573527381732173a6537692635296719571857153718741862192a082703270a940974061a5b79497a387a390a380a38493a983a273527381732173a0738073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram660_checked : box27686_28_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram658_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram660_run (by decide +kernel)

def box27686_28_gram658 : Tree 12 := .split 23 0xb7836320b3988793987382736052974087a390a38793a983527340313270a9409740a073a3715371437170319840 1 7 (-102052188505407) box27686_28_gram659 box27686_28_gram660
private theorem box27686_28_gram658_checked : box27686_28_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram654_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram658_run box27686_28_gram658_left_eq box27686_28_gram658_right_eq box27686_28_gram659_checked box27686_28_gram660_checked

def box27686_28_gram654 : Tree 12 := .split 13 0x849350319840849380738471537184a787a387a175a1a471a371 3 7 (-8448877442674) box27686_28_gram655 box27686_28_gram658
private theorem box27686_28_gram654_checked : box27686_28_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram654_run box27686_28_gram654_left_eq box27686_28_gram654_right_eq box27686_28_gram655_checked box27686_28_gram658_checked

def box27686_28_gram650 : Tree 12 := .split 6 0x983197314031914343717031 1 10 (129970111187522) box27686_28_gram651 box27686_28_gram654
private theorem box27686_28_gram650_checked : box27686_28_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram642_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram650_run box27686_28_gram650_left_eq box27686_28_gram650_right_eq box27686_28_gram651_checked box27686_28_gram654_checked

def box27686_28_gram642 : Tree 12 := .split 0 0x0 1 7 (-107688636678230) box27686_28_gram643 box27686_28_gram650
theorem box27686_28_gram642_checked : box27686_28_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram624_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram642_run box27686_28_gram642_left_eq box27686_28_gram642_right_eq box27686_28_gram643_checked box27686_28_gram650_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
