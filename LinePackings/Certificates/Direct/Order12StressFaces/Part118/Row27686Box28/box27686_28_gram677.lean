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
private def box27686_28_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram661_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_28_gram677_run0 : Option (Grid 12) := box27686_28_gram677_run0Rows.map Grid.ofRows
private theorem box27686_28_gram677_run0_eq : (box27686_28_gram661_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_28_gram677_run0 := by decide +kernel

private theorem box27686_28_gram677_run : box27686_28_gram661_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_28_gram677_run0 :=
  box27686_28_gram677_run0_eq

private def box27686_28_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram677_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram677_left : Option (Grid 12) := box27686_28_gram677_leftRows.map Grid.ofRows
private theorem box27686_28_gram677_left_eq : splitChild? row27686Orientation.signs box27686_28_gram677_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram677_left := by decide +kernel

private def box27686_28_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram677_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram677_right : Option (Grid 12) := box27686_28_gram677_rightRows.map Grid.ofRows
private theorem box27686_28_gram677_right_eq : splitChild? row27686Orientation.signs box27686_28_gram677_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram677_right := by decide +kernel

private def box27686_28_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram677_left.bind (run row27686Orientation.signs 10 0x9840849380739871847197408473437197417031))).map Grid.toRows)
private def box27686_28_gram678_run0 : Option (Grid 12) := box27686_28_gram678_run0Rows.map Grid.ofRows
private theorem box27686_28_gram678_run0_eq : (box27686_28_gram677_left.bind (run row27686Orientation.signs 10 0x9840849380739871847197408473437197417031)) = box27686_28_gram678_run0 := by decide +kernel

private theorem box27686_28_gram678_run : box27686_28_gram677_left.bind (run row27686Orientation.signs 10 0x9840849380739871847197408473437197417031) = box27686_28_gram678_run0 :=
  box27686_28_gram678_run0_eq

private def box27686_28_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram678_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram678_left : Option (Grid 12) := box27686_28_gram678_leftRows.map Grid.ofRows
private theorem box27686_28_gram678_left_eq : splitChild? row27686Orientation.signs box27686_28_gram678_run0 0 0 1 10 (151987267514819) false = box27686_28_gram678_left := by decide +kernel

private def box27686_28_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram678_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram678_right : Option (Grid 12) := box27686_28_gram678_rightRows.map Grid.ofRows
private theorem box27686_28_gram678_right_eq : splitChild? row27686Orientation.signs box27686_28_gram678_run0 0 0 1 10 (151987267514819) true = box27686_28_gram678_right := by decide +kernel

private def box27686_28_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram678_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_28_gram679_run0 : Option (Grid 12) := box27686_28_gram679_run0Rows.map Grid.ofRows
private theorem box27686_28_gram679_run0_eq : (box27686_28_gram678_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_28_gram679_run0 := by decide +kernel

private theorem box27686_28_gram679_run : box27686_28_gram678_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_28_gram679_run0 :=
  box27686_28_gram679_run0_eq

private def box27686_28_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram679_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram679_left : Option (Grid 12) := box27686_28_gram679_leftRows.map Grid.ofRows
private theorem box27686_28_gram679_left_eq : splitChild? row27686Orientation.signs box27686_28_gram679_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram679_left := by decide +kernel

private def box27686_28_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram679_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram679_right : Option (Grid 12) := box27686_28_gram679_rightRows.map Grid.ofRows
private theorem box27686_28_gram679_right_eq : splitChild? row27686Orientation.signs box27686_28_gram679_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram679_right := by decide +kernel

private def box27686_28_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram679_left.bind (run row27686Orientation.signs 13 0xa940b3988793987397408793403187a3a0739073a37143717031))).map Grid.toRows)
private def box27686_28_gram680_run0 : Option (Grid 12) := box27686_28_gram680_run0Rows.map Grid.ofRows
private theorem box27686_28_gram680_run0_eq : (box27686_28_gram679_left.bind (run row27686Orientation.signs 13 0xa940b3988793987397408793403187a3a0739073a37143717031)) = box27686_28_gram680_run0 := by decide +kernel

private theorem box27686_28_gram680_run : box27686_28_gram679_left.bind (run row27686Orientation.signs 13 0xa940b3988793987397408793403187a3a0739073a37143717031) = box27686_28_gram680_run0 :=
  box27686_28_gram680_run0_eq

private def box27686_28_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram680_run0 0 0 1 7 (-113325084851053) false).map Grid.toRows)
private def box27686_28_gram680_left : Option (Grid 12) := box27686_28_gram680_leftRows.map Grid.ofRows
private theorem box27686_28_gram680_left_eq : splitChild? row27686Orientation.signs box27686_28_gram680_run0 0 0 1 7 (-113325084851053) false = box27686_28_gram680_left := by decide +kernel

private def box27686_28_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram680_run0 0 0 1 7 (-113325084851053) true).map Grid.toRows)
private def box27686_28_gram680_right : Option (Grid 12) := box27686_28_gram680_rightRows.map Grid.ofRows
private theorem box27686_28_gram680_right_eq : splitChild? row27686Orientation.signs box27686_28_gram680_run0 0 0 1 7 (-113325084851053) true = box27686_28_gram680_right := by decide +kernel

private def box27686_28_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram680_left.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b19887a390a3b193a9838173a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram681_run0 : Option (Grid 12) := box27686_28_gram681_run0Rows.map Grid.ofRows
private theorem box27686_28_gram681_run0_eq : (box27686_28_gram680_left.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b19887a390a3b193a9838173a073914375a1a471a37143717031)) = box27686_28_gram681_run0 := by decide +kernel

private theorem box27686_28_gram681_run : box27686_28_gram680_left.bind (run row27686Orientation.signs 30 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b19887a390a3b193a9838173a073914375a1a471a37143717031) = box27686_28_gram681_run0 :=
  box27686_28_gram681_run0_eq

def box27686_28_gram681 : Tree 12 := .close 30 0xb265b573b2735273b753b3a9a9b8b7a887939873b573ba81b78153713270a9409740b19887a390a3b193a9838173a073914375a1a471a37143717031
private theorem box27686_28_gram681_checked : box27686_28_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram681_run (by decide +kernel)

private def box27686_28_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram680_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b173a6536352ba32b732b3a9a9b8b7a8b398b2659873b573a273527321736372ba81b78153713270a9409740b7a8b19887a3b193ba838173a0739073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram682_run0 : Option (Grid 12) := box27686_28_gram682_run0Rows.map Grid.ofRows
private theorem box27686_28_gram682_run0_eq : (box27686_28_gram680_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3b573b173a6536352ba32b732b3a9a9b8b7a8b398b2659873b573a273527321736372ba81b78153713270a9409740b7a8b19887a3b193ba838173a0739073914375a1a471a37143717031)) = box27686_28_gram682_run0 := by decide +kernel

private def box27686_28_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram682_run0.bind (run row27686Orientation.signs 9 0x21b6b1a561a5b2a3b573b173a6536352ba32))).map Grid.toRows)
private def box27686_28_gram682_run32 : Option (Grid 12) := box27686_28_gram682_run32Rows.map Grid.ofRows
private theorem box27686_28_gram682_run32_eq : (box27686_28_gram682_run0.bind (run row27686Orientation.signs 9 0x21b6b1a561a5b2a3b573b173a6536352ba32)) = box27686_28_gram682_run32 := by decide +kernel

private theorem box27686_28_gram682_run : box27686_28_gram680_right.bind (run row27686Orientation.signs 41 0x21b6b1a561a5b2a3b573b173a6536352ba32b732b3a9a9b8b7a8b398b2659873b573a273527321736372ba81b78153713270a9409740b7a8b19887a3b193ba838173a0739073914375a1a471a37143717031) = box27686_28_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21b6b1a561a5b2a3b573b173a6536352ba32b732b3a9a9b8b7a8b398b2659873b573a273527321736372ba81b78153713270a9409740b7a8b19887a3b193ba838173a0739073914375a1a471a37143717031 box27686_28_gram682_run0_eq (box27686_28_gram682_run32_eq)

def box27686_28_gram682 : Tree 12 := .close 41 0x21b6b1a561a5b2a3b573b173a6536352ba32b732b3a9a9b8b7a8b398b2659873b573a273527321736372ba81b78153713270a9409740b7a8b19887a3b193ba838173a0739073914375a1a471a37143717031
private theorem box27686_28_gram682_checked : box27686_28_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram680_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram682_run (by decide +kernel)

def box27686_28_gram680 : Tree 12 := .split 13 0xa940b3988793987397408793403187a3a0739073a37143717031 1 7 (-113325084851053) box27686_28_gram681 box27686_28_gram682
private theorem box27686_28_gram680_checked : box27686_28_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram679_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram680_run box27686_28_gram680_left_eq box27686_28_gram680_right_eq box27686_28_gram681_checked box27686_28_gram682_checked

private def box27686_28_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram679_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba93b573b3a9a3b8b39752b6b375ba93b793a9b8b7a8b2a8b375ba93b793b375b732a940b265b5739073b79292a0b26597a392a3b573a940a9b8b7a8ba81b781b198b193827381739140b39887939873917397409073974087a3a2735273a051a34140313270a07390735073537143717031))).map Grid.toRows)
private def box27686_28_gram683_run0 : Option (Grid 12) := box27686_28_gram683_run0Rows.map Grid.ofRows
private theorem box27686_28_gram683_run0_eq : (box27686_28_gram679_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba93b573b3a9a3b8b39752b6b375ba93b793a9b8b7a8b2a8b375ba93b793b375b732a940b265b5739073b79292a0b26597a392a3b573a940a9b8b7a8ba81b781b198b193827381739140b39887939873917397409073974087a3a2735273a051a34140313270a07390735073537143717031)) = box27686_28_gram683_run0 := by decide +kernel

private def box27686_28_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram683_run0.bind (run row27686Orientation.signs 28 0x52b6b265b2a3ba93b573b3a9a3b8b39752b6b375ba93b793a9b8b7a8b2a8b375ba93b793b375b732a940b265b5739073b79292a0b26597a3))).map Grid.toRows)
private def box27686_28_gram683_run32 : Option (Grid 12) := box27686_28_gram683_run32Rows.map Grid.ofRows
private theorem box27686_28_gram683_run32_eq : (box27686_28_gram683_run0.bind (run row27686Orientation.signs 28 0x52b6b265b2a3ba93b573b3a9a3b8b39752b6b375ba93b793a9b8b7a8b2a8b375ba93b793b375b732a940b265b5739073b79292a0b26597a3)) = box27686_28_gram683_run32 := by decide +kernel

private theorem box27686_28_gram683_run : box27686_28_gram679_right.bind (run row27686Orientation.signs 60 0x52b6b265b2a3ba93b573b3a9a3b8b39752b6b375ba93b793a9b8b7a8b2a8b375ba93b793b375b732a940b265b5739073b79292a0b26597a392a3b573a940a9b8b7a8ba81b781b198b193827381739140b39887939873917397409073974087a3a2735273a051a34140313270a07390735073537143717031) = box27686_28_gram683_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b265b2a3ba93b573b3a9a3b8b39752b6b375ba93b793a9b8b7a8b2a8b375ba93b793b375b732a940b265b5739073b79292a0b26597a392a3b573a940a9b8b7a8ba81b781b198b193827381739140b39887939873917397409073974087a3a2735273a051a34140313270a07390735073537143717031 box27686_28_gram683_run0_eq (box27686_28_gram683_run32_eq)

def box27686_28_gram683 : Tree 12 := .close 60 0x52b6b265b2a3ba93b573b3a9a3b8b39752b6b375ba93b793a9b8b7a8b2a8b375ba93b793b375b732a940b265b5739073b79292a0b26597a392a3b573a940a9b8b7a8ba81b781b198b193827381739140b39887939873917397409073974087a3a2735273a051a34140313270a07390735073537143717031
private theorem box27686_28_gram683_checked : box27686_28_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram679_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram683_run (by decide +kernel)

def box27686_28_gram679 : Tree 12 := .split 2 0x75a1a471 3 7 (-8448877442674) box27686_28_gram680 box27686_28_gram683
private theorem box27686_28_gram679_checked : box27686_28_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram678_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram679_run box27686_28_gram679_left_eq box27686_28_gram679_right_eq box27686_28_gram680_checked box27686_28_gram683_checked

private def box27686_28_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram678_right.bind (run row27686Orientation.signs 7 0xa983a341a94075a1a471a041a031))).map Grid.toRows)
private def box27686_28_gram684_run0 : Option (Grid 12) := box27686_28_gram684_run0Rows.map Grid.ofRows
private theorem box27686_28_gram684_run0_eq : (box27686_28_gram678_right.bind (run row27686Orientation.signs 7 0xa983a341a94075a1a471a041a031)) = box27686_28_gram684_run0 := by decide +kernel

private theorem box27686_28_gram684_run : box27686_28_gram678_right.bind (run row27686Orientation.signs 7 0xa983a341a94075a1a471a041a031) = box27686_28_gram684_run0 :=
  box27686_28_gram684_run0_eq

private def box27686_28_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram684_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram684_left : Option (Grid 12) := box27686_28_gram684_leftRows.map Grid.ofRows
private theorem box27686_28_gram684_left_eq : splitChild? row27686Orientation.signs box27686_28_gram684_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram684_left := by decide +kernel

private def box27686_28_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram684_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram684_right : Option (Grid 12) := box27686_28_gram684_rightRows.map Grid.ofRows
private theorem box27686_28_gram684_right_eq : splitChild? row27686Orientation.signs box27686_28_gram684_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram684_right := by decide +kernel

private def box27686_28_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram684_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b781b7a8b2a8b265b573a2738273527381732173ba81b781b7a8b398b1988793b193ba8398739740b39898739173537140313270974087a375a381a3a37153717031))).map Grid.toRows)
private def box27686_28_gram685_run0 : Option (Grid 12) := box27686_28_gram685_run0Rows.map Grid.ofRows
private theorem box27686_28_gram685_run0_eq : (box27686_28_gram684_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b781b7a8b2a8b265b573a2738273527381732173ba81b781b7a8b398b1988793b193ba8398739740b39898739173537140313270974087a375a381a3a37153717031)) = box27686_28_gram685_run0 := by decide +kernel

private def box27686_28_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram685_run0.bind (run row27686Orientation.signs 5 0xa15252b6b573b732b781))).map Grid.toRows)
private def box27686_28_gram685_run32 : Option (Grid 12) := box27686_28_gram685_run32Rows.map Grid.ofRows
private theorem box27686_28_gram685_run32_eq : (box27686_28_gram685_run0.bind (run row27686Orientation.signs 5 0xa15252b6b573b732b781)) = box27686_28_gram685_run32 := by decide +kernel

private theorem box27686_28_gram685_run : box27686_28_gram684_left.bind (run row27686Orientation.signs 37 0xa15252b6b573b732b781b7a8b2a8b265b573a2738273527381732173ba81b781b7a8b398b1988793b193ba8398739740b39898739173537140313270974087a375a381a3a37153717031) = box27686_28_gram685_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa15252b6b573b732b781b7a8b2a8b265b573a2738273527381732173ba81b781b7a8b398b1988793b193ba8398739740b39898739173537140313270974087a375a381a3a37153717031 box27686_28_gram685_run0_eq (box27686_28_gram685_run32_eq)

def box27686_28_gram685 : Tree 12 := .close 37 0xa15252b6b573b732b781b7a8b2a8b265b573a2738273527381732173ba81b781b7a8b398b1988793b193ba8398739740b39898739173537140313270974087a375a381a3a37153717031
private theorem box27686_28_gram685_checked : box27686_28_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram685_run (by decide +kernel)

private def box27686_28_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram684_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a3879398735371a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_28_gram686_run0 : Option (Grid 12) := box27686_28_gram686_run0Rows.map Grid.ofRows
private theorem box27686_28_gram686_run0_eq : (box27686_28_gram684_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a3879398735371a34140313270a940974087a375a390a3a073537143717031)) = box27686_28_gram686_run0 := by decide +kernel

private def box27686_28_gram686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram686_run0.bind (run row27686Orientation.signs 9 0x52b6b573b732b7a8b2a8b265b573a2738273))).map Grid.toRows)
private def box27686_28_gram686_run32 : Option (Grid 12) := box27686_28_gram686_run32Rows.map Grid.ofRows
private theorem box27686_28_gram686_run32_eq : (box27686_28_gram686_run0.bind (run row27686Orientation.signs 9 0x52b6b573b732b7a8b2a8b265b573a2738273)) = box27686_28_gram686_run32 := by decide +kernel

private theorem box27686_28_gram686_run : box27686_28_gram684_right.bind (run row27686Orientation.signs 41 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a3879398735371a34140313270a940974087a375a390a3a073537143717031) = box27686_28_gram686_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a3879398735371a34140313270a940974087a375a390a3a073537143717031 box27686_28_gram686_run0_eq (box27686_28_gram686_run32_eq)

def box27686_28_gram686 : Tree 12 := .close 41 0x52b6b573b732b7a8b2a8b265b573a27382735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a3879398735371a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_28_gram686_checked : box27686_28_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram684_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram686_run (by decide +kernel)

def box27686_28_gram684 : Tree 12 := .split 7 0xa983a341a94075a1a471a041a031 3 7 (-8448877442674) box27686_28_gram685 box27686_28_gram686
private theorem box27686_28_gram684_checked : box27686_28_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram684_run box27686_28_gram684_left_eq box27686_28_gram684_right_eq box27686_28_gram685_checked box27686_28_gram686_checked

def box27686_28_gram678 : Tree 12 := .split 10 0x9840849380739871847197408473437197417031 1 10 (151987267514819) box27686_28_gram679 box27686_28_gram684
private theorem box27686_28_gram678_checked : box27686_28_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram677_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram678_run box27686_28_gram678_left_eq box27686_28_gram678_right_eq box27686_28_gram679_checked box27686_28_gram684_checked

private def box27686_28_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram677_right.bind (run row27686Orientation.signs 19 0x9840849398408493984098a3847140313270a94084a7a073807387a1a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram687_run0 : Option (Grid 12) := box27686_28_gram687_run0Rows.map Grid.ofRows
private theorem box27686_28_gram687_run0_eq : (box27686_28_gram677_right.bind (run row27686Orientation.signs 19 0x9840849398408493984098a3847140313270a94084a7a073807387a1a471a371437197417031)) = box27686_28_gram687_run0 := by decide +kernel

private theorem box27686_28_gram687_run : box27686_28_gram677_right.bind (run row27686Orientation.signs 19 0x9840849398408493984098a3847140313270a94084a7a073807387a1a471a371437197417031) = box27686_28_gram687_run0 :=
  box27686_28_gram687_run0_eq

private def box27686_28_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram687_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram687_left : Option (Grid 12) := box27686_28_gram687_leftRows.map Grid.ofRows
private theorem box27686_28_gram687_left_eq : splitChild? row27686Orientation.signs box27686_28_gram687_run0 0 0 1 10 (151987267514819) false = box27686_28_gram687_left := by decide +kernel

private def box27686_28_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram687_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram687_right : Option (Grid 12) := box27686_28_gram687_rightRows.map Grid.ofRows
private theorem box27686_28_gram687_right_eq : splitChild? row27686Orientation.signs box27686_28_gram687_run0 0 0 1 10 (151987267514819) true = box27686_28_gram687_right := by decide +kernel

private def box27686_28_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram687_left.bind (run row27686Orientation.signs 4 0x5031537175a1a471))).map Grid.toRows)
private def box27686_28_gram688_run0 : Option (Grid 12) := box27686_28_gram688_run0Rows.map Grid.ofRows
private theorem box27686_28_gram688_run0_eq : (box27686_28_gram687_left.bind (run row27686Orientation.signs 4 0x5031537175a1a471)) = box27686_28_gram688_run0 := by decide +kernel

private theorem box27686_28_gram688_run : box27686_28_gram687_left.bind (run row27686Orientation.signs 4 0x5031537175a1a471) = box27686_28_gram688_run0 :=
  box27686_28_gram688_run0_eq

private def box27686_28_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram688_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram688_left : Option (Grid 12) := box27686_28_gram688_leftRows.map Grid.ofRows
private theorem box27686_28_gram688_left_eq : splitChild? row27686Orientation.signs box27686_28_gram688_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram688_left := by decide +kernel

private def box27686_28_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram688_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram688_right : Option (Grid 12) := box27686_28_gram688_rightRows.map Grid.ofRows
private theorem box27686_28_gram688_right_eq : splitChild? row27686Orientation.signs box27686_28_gram688_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram688_right := by decide +kernel

private def box27686_28_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram688_left.bind (run row27686Orientation.signs 9 0x6320527360525371327075a3527370313270))).map Grid.toRows)
private def box27686_28_gram689_run0 : Option (Grid 12) := box27686_28_gram689_run0Rows.map Grid.ofRows
private theorem box27686_28_gram689_run0_eq : (box27686_28_gram688_left.bind (run row27686Orientation.signs 9 0x6320527360525371327075a3527370313270)) = box27686_28_gram689_run0 := by decide +kernel

private theorem box27686_28_gram689_run : box27686_28_gram688_left.bind (run row27686Orientation.signs 9 0x6320527360525371327075a3527370313270) = box27686_28_gram689_run0 :=
  box27686_28_gram689_run0_eq

private def box27686_28_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram689_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram689_left : Option (Grid 12) := box27686_28_gram689_leftRows.map Grid.ofRows
private theorem box27686_28_gram689_left_eq : splitChild? row27686Orientation.signs box27686_28_gram689_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram689_left := by decide +kernel

private def box27686_28_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram689_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram689_right : Option (Grid 12) := box27686_28_gram689_rightRows.map Grid.ofRows
private theorem box27686_28_gram689_right_eq : splitChild? row27686Orientation.signs box27686_28_gram689_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram689_right := by decide +kernel

private def box27686_28_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram689_left.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b895b6529692a398739673b57395735273a0518621632192a09670a940974086b9b39861a590a3b7839873a273827381732173a6537653635260527632967140313270a9409740914061a587a375a390a35273a0735073a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram690_run0 : Option (Grid 12) := box27686_28_gram690_run0Rows.map Grid.ofRows
private theorem box27686_28_gram690_run0_eq : (box27686_28_gram689_left.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b895b6529692a398739673b57395735273a0518621632192a09670a940974086b9b39861a590a3b7839873a273827381732173a6537653635260527632967140313270a9409740914061a587a375a390a35273a0735073a65376539143635275a1a3716371537143717031)) = box27686_28_gram690_run0 := by decide +kernel

private def box27686_28_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram690_run0.bind (run row27686Orientation.signs 26 0x9562965292a0a94096b895b6529692a398739673b57395735273a0518621632192a09670a940974086b9b39861a590a3b7839873))).map Grid.toRows)
private def box27686_28_gram690_run32 : Option (Grid 12) := box27686_28_gram690_run32Rows.map Grid.ofRows
private theorem box27686_28_gram690_run32_eq : (box27686_28_gram690_run0.bind (run row27686Orientation.signs 26 0x9562965292a0a94096b895b6529692a398739673b57395735273a0518621632192a09670a940974086b9b39861a590a3b7839873)) = box27686_28_gram690_run32 := by decide +kernel

private theorem box27686_28_gram690_run : box27686_28_gram689_left.bind (run row27686Orientation.signs 58 0x9562965292a0a94096b895b6529692a398739673b57395735273a0518621632192a09670a940974086b9b39861a590a3b7839873a273827381732173a6537653635260527632967140313270a9409740914061a587a375a390a35273a0735073a65376539143635275a1a3716371537143717031) = box27686_28_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x9562965292a0a94096b895b6529692a398739673b57395735273a0518621632192a09670a940974086b9b39861a590a3b7839873a273827381732173a6537653635260527632967140313270a9409740914061a587a375a390a35273a0735073a65376539143635275a1a3716371537143717031 box27686_28_gram690_run0_eq (box27686_28_gram690_run32_eq)

def box27686_28_gram690 : Tree 12 := .close 58 0x9562965292a0a94096b895b6529692a398739673b57395735273a0518621632192a09670a940974086b9b39861a590a3b7839873a273827381732173a6537653635260527632967140313270a9409740914061a587a375a390a35273a0735073a65376539143635275a1a3716371537143717031
private theorem box27686_28_gram690_checked : box27686_28_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram690_run (by decide +kernel)

private def box27686_28_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram689_right.bind (run row27686Orientation.signs 32 0x7631769063a960a996b898b661a5a67590a39873967376926352605276325031a6218621632192a0a940974086b961a592a39873a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram691_run0 : Option (Grid 12) := box27686_28_gram691_run0Rows.map Grid.ofRows
private theorem box27686_28_gram691_run0_eq : (box27686_28_gram689_right.bind (run row27686Orientation.signs 32 0x7631769063a960a996b898b661a5a67590a39873967376926352605276325031a6218621632192a0a940974086b961a592a39873a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram691_run0 := by decide +kernel

private def box27686_28_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram691_run0.bind (run row27686Orientation.signs 25 0x7631769063a960a996b898b661a5a67590a39873967376926352605276325031a6218621632192a0a940974086b961a592a3))).map Grid.toRows)
private def box27686_28_gram691_run32 : Option (Grid 12) := box27686_28_gram691_run32Rows.map Grid.ofRows
private theorem box27686_28_gram691_run32_eq : (box27686_28_gram691_run0.bind (run row27686Orientation.signs 25 0x7631769063a960a996b898b661a5a67590a39873967376926352605276325031a6218621632192a0a940974086b961a592a3)) = box27686_28_gram691_run32 := by decide +kernel

private theorem box27686_28_gram691_run : box27686_28_gram689_right.bind (run row27686Orientation.signs 57 0x7631769063a960a996b898b661a5a67590a39873967376926352605276325031a6218621632192a0a940974086b961a592a39873a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x7631769063a960a996b898b661a5a67590a39873967376926352605276325031a6218621632192a0a940974086b961a592a39873a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram691_run0_eq (box27686_28_gram691_run32_eq)

def box27686_28_gram691 : Tree 12 := .close 57 0x7631769063a960a996b898b661a5a67590a39873967376926352605276325031a6218621632192a0a940974086b961a592a39873a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram691_checked : box27686_28_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram691_run (by decide +kernel)

def box27686_28_gram689 : Tree 12 := .split 9 0x6320527360525371327075a3527370313270 1 7 (-102052188505407) box27686_28_gram690 box27686_28_gram691
private theorem box27686_28_gram689_checked : box27686_28_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram689_run box27686_28_gram689_left_eq box27686_28_gram689_right_eq box27686_28_gram690_checked box27686_28_gram691_checked

private def box27686_28_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram688_right.bind (run row27686Orientation.signs 23 0x9873974090a38793a9409740632087a390a352736052a051a34140313270a94075a35273a0735073537143717031))).map Grid.toRows)
private def box27686_28_gram692_run0 : Option (Grid 12) := box27686_28_gram692_run0Rows.map Grid.ofRows
private theorem box27686_28_gram692_run0_eq : (box27686_28_gram688_right.bind (run row27686Orientation.signs 23 0x9873974090a38793a9409740632087a390a352736052a051a34140313270a94075a35273a0735073537143717031)) = box27686_28_gram692_run0 := by decide +kernel

private theorem box27686_28_gram692_run : box27686_28_gram688_right.bind (run row27686Orientation.signs 23 0x9873974090a38793a9409740632087a390a352736052a051a34140313270a94075a35273a0735073537143717031) = box27686_28_gram692_run0 :=
  box27686_28_gram692_run0_eq

private def box27686_28_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram692_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram692_left : Option (Grid 12) := box27686_28_gram692_leftRows.map Grid.ofRows
private theorem box27686_28_gram692_left_eq : splitChild? row27686Orientation.signs box27686_28_gram692_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram692_left := by decide +kernel

private def box27686_28_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram692_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram692_right : Option (Grid 12) := box27686_28_gram692_rightRows.map Grid.ofRows
private theorem box27686_28_gram692_right_eq : splitChild? row27686Orientation.signs box27686_28_gram692_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram692_right := by decide +kernel

private def box27686_28_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram692_left.bind (run row27686Orientation.signs 32 0x9562965296b895b6529698739673b57395739273527376928621632192a0a940974086b9b39861a592a3b78390839873a27382738173217396715371a0518741804150314031a6213270a940974061a587a38493a27381732173a0738073a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram693_run0 : Option (Grid 12) := box27686_28_gram693_run0Rows.map Grid.ofRows
private theorem box27686_28_gram693_run0_eq : (box27686_28_gram692_left.bind (run row27686Orientation.signs 32 0x9562965296b895b6529698739673b57395739273527376928621632192a0a940974086b9b39861a592a3b78390839873a27382738173217396715371a0518741804150314031a6213270a940974061a587a38493a27381732173a0738073a65376539143635275a1a3716371537143717031)) = box27686_28_gram693_run0 := by decide +kernel

private def box27686_28_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram693_run0.bind (run row27686Orientation.signs 25 0x9562965296b895b6529698739673b57395739273527376928621632192a0a940974086b9b39861a592a3b78390839873a273))).map Grid.toRows)
private def box27686_28_gram693_run32 : Option (Grid 12) := box27686_28_gram693_run32Rows.map Grid.ofRows
private theorem box27686_28_gram693_run32_eq : (box27686_28_gram693_run0.bind (run row27686Orientation.signs 25 0x9562965296b895b6529698739673b57395739273527376928621632192a0a940974086b9b39861a592a3b78390839873a273)) = box27686_28_gram693_run32 := by decide +kernel

private theorem box27686_28_gram693_run : box27686_28_gram692_left.bind (run row27686Orientation.signs 57 0x9562965296b895b6529698739673b57395739273527376928621632192a0a940974086b9b39861a592a3b78390839873a27382738173217396715371a0518741804150314031a6213270a940974061a587a38493a27381732173a0738073a65376539143635275a1a3716371537143717031) = box27686_28_gram693_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x9562965296b895b6529698739673b57395739273527376928621632192a0a940974086b9b39861a592a3b78390839873a27382738173217396715371a0518741804150314031a6213270a940974061a587a38493a27381732173a0738073a65376539143635275a1a3716371537143717031 box27686_28_gram693_run0_eq (box27686_28_gram693_run32_eq)

def box27686_28_gram693 : Tree 12 := .close 57 0x9562965296b895b6529698739673b57395739273527376928621632192a0a940974086b9b39861a592a3b78390839873a27382738173217396715371a0518741804150314031a6213270a940974061a587a38493a27381732173a0738073a65376539143635275a1a3716371537143717031
private theorem box27686_28_gram693_checked : box27686_28_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram693_run (by decide +kernel)

private def box27686_28_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram692_right.bind (run row27686Orientation.signs 32 0x97617690974060a996b898b690a39873967376926352605276325371a0515031a6218621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371874140313270a940974061a587a375a390a3849352738173a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram694_run0 : Option (Grid 12) := box27686_28_gram694_run0Rows.map Grid.ofRows
private theorem box27686_28_gram694_run0_eq : (box27686_28_gram692_right.bind (run row27686Orientation.signs 32 0x97617690974060a996b898b690a39873967376926352605276325371a0515031a6218621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371874140313270a940974061a587a375a390a3849352738173a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram694_run0 := by decide +kernel

private def box27686_28_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram694_run0.bind (run row27686Orientation.signs 29 0x97617690974060a996b898b690a39873967376926352605276325371a0515031a6218621632192a0a940974086b961a575a392a390a39873a273))).map Grid.toRows)
private def box27686_28_gram694_run32 : Option (Grid 12) := box27686_28_gram694_run32Rows.map Grid.ofRows
private theorem box27686_28_gram694_run32_eq : (box27686_28_gram694_run0.bind (run row27686Orientation.signs 29 0x97617690974060a996b898b690a39873967376926352605276325371a0515031a6218621632192a0a940974086b961a575a392a390a39873a273)) = box27686_28_gram694_run32 := by decide +kernel

private theorem box27686_28_gram694_run : box27686_28_gram692_right.bind (run row27686Orientation.signs 61 0x97617690974060a996b898b690a39873967376926352605276325371a0515031a6218621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371874140313270a940974061a587a375a390a3849352738173a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x97617690974060a996b898b690a39873967376926352605276325371a0515031a6218621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371874140313270a940974061a587a375a390a3849352738173a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram694_run0_eq (box27686_28_gram694_run32_eq)

def box27686_28_gram694 : Tree 12 := .close 61 0x97617690974060a996b898b690a39873967376926352605276325371a0515031a6218621632192a0a940974086b961a575a392a390a39873a2738273527381732173a653635296715371874140313270a940974061a587a375a390a3849352738173a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram694_checked : box27686_28_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram694_run (by decide +kernel)

def box27686_28_gram692 : Tree 12 := .split 23 0x9873974090a38793a9409740632087a390a352736052a051a34140313270a94075a35273a0735073537143717031 1 7 (-102052188505407) box27686_28_gram693 box27686_28_gram694
private theorem box27686_28_gram692_checked : box27686_28_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram692_run box27686_28_gram692_left_eq box27686_28_gram692_right_eq box27686_28_gram693_checked box27686_28_gram694_checked

def box27686_28_gram688 : Tree 12 := .split 4 0x5031537175a1a471 3 7 (-8448877442674) box27686_28_gram689 box27686_28_gram692
private theorem box27686_28_gram688_checked : box27686_28_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram687_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram688_run box27686_28_gram688_left_eq box27686_28_gram688_right_eq box27686_28_gram689_checked box27686_28_gram692_checked

private def box27686_28_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram687_right.bind (run row27686Orientation.signs 22 0xa27332a0a940632090a3a27332a0a940a2736052a031503132a075a3a27352735371a341a03175a1a471a371))).map Grid.toRows)
private def box27686_28_gram695_run0 : Option (Grid 12) := box27686_28_gram695_run0Rows.map Grid.ofRows
private theorem box27686_28_gram695_run0_eq : (box27686_28_gram687_right.bind (run row27686Orientation.signs 22 0xa27332a0a940632090a3a27332a0a940a2736052a031503132a075a3a27352735371a341a03175a1a471a371)) = box27686_28_gram695_run0 := by decide +kernel

private theorem box27686_28_gram695_run : box27686_28_gram687_right.bind (run row27686Orientation.signs 22 0xa27332a0a940632090a3a27332a0a940a2736052a031503132a075a3a27352735371a341a03175a1a471a371) = box27686_28_gram695_run0 :=
  box27686_28_gram695_run0_eq

private def box27686_28_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram695_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram695_left : Option (Grid 12) := box27686_28_gram695_leftRows.map Grid.ofRows
private theorem box27686_28_gram695_left_eq : splitChild? row27686Orientation.signs box27686_28_gram695_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram695_left := by decide +kernel

private def box27686_28_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram695_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram695_right : Option (Grid 12) := box27686_28_gram695_rightRows.map Grid.ofRows
private theorem box27686_28_gram695_right_eq : splitChild? row27686Orientation.signs box27686_28_gram695_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram695_right := by decide +kernel

private def box27686_28_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram695_left.bind (run row27686Orientation.signs 32 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740b398b79490a3b7839873a27352738173a6536352605287a15371a0315031403132a0a9409740a67587a375a381a390a3a2735273a073a37153714371703132a0))).map Grid.toRows)
private def box27686_28_gram696_run0 : Option (Grid 12) := box27686_28_gram696_run0Rows.map Grid.ofRows
private theorem box27686_28_gram696_run0_eq : (box27686_28_gram695_left.bind (run row27686Orientation.signs 32 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740b398b79490a3b7839873a27352738173a6536352605287a15371a0315031403132a0a9409740a67587a375a381a390a3a2735273a073a37153714371703132a0)) = box27686_28_gram696_run0 := by decide +kernel

private def box27686_28_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram696_run0.bind (run row27686Orientation.signs 32 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740))).map Grid.toRows)
private def box27686_28_gram696_run32 : Option (Grid 12) := box27686_28_gram696_run32Rows.map Grid.ofRows
private theorem box27686_28_gram696_run32_eq : (box27686_28_gram696_run0.bind (run row27686Orientation.signs 32 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740)) = box27686_28_gram696_run32 := by decide +kernel

private def box27686_28_gram696_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram696_run32.bind (run row27686Orientation.signs 17 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352))).map Grid.toRows)
private def box27686_28_gram696_run64 : Option (Grid 12) := box27686_28_gram696_run64Rows.map Grid.ofRows
private theorem box27686_28_gram696_run64_eq : (box27686_28_gram696_run32.bind (run row27686Orientation.signs 17 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352)) = box27686_28_gram696_run64 := by decide +kernel

private theorem box27686_28_gram696_run : box27686_28_gram695_left.bind (run row27686Orientation.signs 81 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740b398b79490a3b7839873a27352738173a6536352605287a15371a0315031403132a0a9409740a67587a375a381a390a3a2735273a073a37153714371703132a0) = box27686_28_gram696_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740b398b79490a3b7839873a27352738173a6536352605287a15371a0315031403132a0a9409740a67587a375a381a390a3a2735273a073a37153714371703132a0 box27686_28_gram696_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740 box27686_28_gram696_run32_eq (box27686_28_gram696_run64_eq))

def box27686_28_gram696 : Tree 12 := .close 81 0x529692a35273a9539562965232a096b895b692a39673b573a2735273b79276926352763296218621632196a092a032a0a94086b9b39861a5b265b79492a390a39873b5739573a27382735273917381732173a6536352605287a196a032a0a9409740b398b79490a3b7839873a27352738173a6536352605287a15371a0315031403132a0a9409740a67587a375a381a390a3a2735273a073a37153714371703132a0
private theorem box27686_28_gram696_checked : box27686_28_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram696_run (by decide +kernel)

private def box27686_28_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram695_right.bind (run row27686Orientation.signs 32 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a94097409140b3a861a587a392a390a3a27352738173a6537653635287a15371a341403132a0a940a67587a375a390a3a2735273a0739143637153714371703132a0))).map Grid.toRows)
private def box27686_28_gram697_run0 : Option (Grid 12) := box27686_28_gram697_run0Rows.map Grid.ofRows
private theorem box27686_28_gram697_run0_eq : (box27686_28_gram695_right.bind (run row27686Orientation.signs 32 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a94097409140b3a861a587a392a390a3a27352738173a6537653635287a15371a341403132a0a940a67587a375a390a3a2735273a0739143637153714371703132a0)) = box27686_28_gram697_run0 := by decide +kernel

private def box27686_28_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram697_run0.bind (run row27686Orientation.signs 32 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a940))).map Grid.toRows)
private def box27686_28_gram697_run32 : Option (Grid 12) := box27686_28_gram697_run32Rows.map Grid.ofRows
private theorem box27686_28_gram697_run32_eq : (box27686_28_gram697_run0.bind (run row27686Orientation.signs 32 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a940)) = box27686_28_gram697_run32 := by decide +kernel

private def box27686_28_gram697_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram697_run32.bind (run row27686Orientation.signs 25 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a5))).map Grid.toRows)
private def box27686_28_gram697_run64 : Option (Grid 12) := box27686_28_gram697_run64Rows.map Grid.ofRows
private theorem box27686_28_gram697_run64_eq : (box27686_28_gram697_run32.bind (run row27686Orientation.signs 25 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a5)) = box27686_28_gram697_run64 := by decide +kernel

private theorem box27686_28_gram697_run : box27686_28_gram695_right.bind (run row27686Orientation.signs 89 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a94097409140b3a861a587a392a390a3a27352738173a6537653635287a15371a341403132a0a940a67587a375a390a3a2735273a0739143637153714371703132a0) = box27686_28_gram697_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a94097409140b3a861a587a392a390a3a27352738173a6537653635287a15371a341403132a0a940a67587a375a390a3a2735273a0739143637153714371703132a0 box27686_28_gram697_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a940 box27686_28_gram697_run32_eq (box27686_28_gram697_run64_eq))

def box27686_28_gram697 : Tree 12 := .close 89 0x8162613286918261914086b963a996b863b8b39898b661a5a67596737692a6218621632192a032a0a940974086b996b861a596a392a390a3a2738273817321736352763287a19671a621862132a086b961a59873a27382735273917381732173a6537692635287a19671a03192a032a0a94097409140b3a861a587a392a390a3a27352738173a6537653635287a15371a341403132a0a940a67587a375a390a3a2735273a0739143637153714371703132a0
private theorem box27686_28_gram697_checked : box27686_28_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram695_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram697_run (by decide +kernel)

def box27686_28_gram695 : Tree 12 := .split 22 0xa27332a0a940632090a3a27332a0a940a2736052a031503132a075a3a27352735371a341a03175a1a471a371 3 7 (-8448877442674) box27686_28_gram696 box27686_28_gram697
private theorem box27686_28_gram695_checked : box27686_28_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram687_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram695_run box27686_28_gram695_left_eq box27686_28_gram695_right_eq box27686_28_gram696_checked box27686_28_gram697_checked

def box27686_28_gram687 : Tree 12 := .split 19 0x9840849398408493984098a3847140313270a94084a7a073807387a1a471a371437197417031 1 10 (151987267514819) box27686_28_gram688 box27686_28_gram695
private theorem box27686_28_gram687_checked : box27686_28_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram677_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram687_run box27686_28_gram687_left_eq box27686_28_gram687_right_eq box27686_28_gram688_checked box27686_28_gram695_checked

def box27686_28_gram677 : Tree 12 := .split 1 0x87a3 1 7 (-107688636678230) box27686_28_gram678 box27686_28_gram687
theorem box27686_28_gram677_checked : box27686_28_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram677_run box27686_28_gram677_left_eq box27686_28_gram677_right_eq box27686_28_gram678_checked box27686_28_gram687_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
