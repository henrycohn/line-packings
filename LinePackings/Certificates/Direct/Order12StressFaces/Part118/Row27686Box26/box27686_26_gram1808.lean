module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1808_run : box27686_26_gram1807_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1807_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1807_left

private def box27686_26_gram1808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1807_left 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram1808_left : Option (Grid 12) := box27686_26_gram1808_leftRows.map Grid.ofRows
private theorem box27686_26_gram1808_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1807_left 0 0 1 10 (152183712950925) false = box27686_26_gram1808_left := by decide +kernel

private def box27686_26_gram1808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1807_left 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram1808_right : Option (Grid 12) := box27686_26_gram1808_rightRows.map Grid.ofRows
private theorem box27686_26_gram1808_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1807_left 0 0 1 10 (152183712950925) true = box27686_26_gram1808_right := by decide +kernel

private def box27686_26_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1808_left.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471))).map Grid.toRows)
private def box27686_26_gram1809_run0 : Option (Grid 12) := box27686_26_gram1809_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1809_run0_eq : (box27686_26_gram1808_left.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471)) = box27686_26_gram1809_run0 := by decide +kernel

private theorem box27686_26_gram1809_run : box27686_26_gram1808_left.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471) = box27686_26_gram1809_run0 :=
  box27686_26_gram1809_run0_eq

private def box27686_26_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1809_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1809_left : Option (Grid 12) := box27686_26_gram1809_leftRows.map Grid.ofRows
private theorem box27686_26_gram1809_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1809_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1809_left := by decide +kernel

private def box27686_26_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1809_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1809_right : Option (Grid 12) := box27686_26_gram1809_rightRows.map Grid.ofRows
private theorem box27686_26_gram1809_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1809_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1809_right := by decide +kernel

private def box27686_26_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1809_left.bind (run row27686Orientation.signs 16 0x9840849380738471984087a3a3419731403184a78073914375a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1810_run0 : Option (Grid 12) := box27686_26_gram1810_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1810_run0_eq : (box27686_26_gram1809_left.bind (run row27686Orientation.signs 16 0x9840849380738471984087a3a3419731403184a78073914375a1a47143717031)) = box27686_26_gram1810_run0 := by decide +kernel

private theorem box27686_26_gram1810_run : box27686_26_gram1809_left.bind (run row27686Orientation.signs 16 0x9840849380738471984087a3a3419731403184a78073914375a1a47143717031) = box27686_26_gram1810_run0 :=
  box27686_26_gram1810_run0_eq

private def box27686_26_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1810_run0 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1810_left : Option (Grid 12) := box27686_26_gram1810_leftRows.map Grid.ofRows
private theorem box27686_26_gram1810_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1810_run0 0 0 3 7 (26002963141404) false = box27686_26_gram1810_left := by decide +kernel

private def box27686_26_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1810_run0 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1810_right : Option (Grid 12) := box27686_26_gram1810_rightRows.map Grid.ofRows
private theorem box27686_26_gram1810_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1810_run0 0 0 3 7 (26002963141404) true = box27686_26_gram1810_right := by decide +kernel

private def box27686_26_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1810_left.bind (run row27686Orientation.signs 32 0x9681986186b996b898b661a59671a6218621762186b961a58193987382739671a62176219740914061a590a376a2a621a94061a590a3a62161a5a6536352a94087a3a27352732173a0736372a341403132709143537143717031))).map Grid.toRows)
private def box27686_26_gram1811_run0 : Option (Grid 12) := box27686_26_gram1811_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1811_run0_eq : (box27686_26_gram1810_left.bind (run row27686Orientation.signs 32 0x9681986186b996b898b661a59671a6218621762186b961a58193987382739671a62176219740914061a590a376a2a621a94061a590a3a62161a5a6536352a94087a3a27352732173a0736372a341403132709143537143717031)) = box27686_26_gram1811_run0 := by decide +kernel

private def box27686_26_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1811_run0.bind (run row27686Orientation.signs 13 0x9681986186b996b898b661a59671a6218621762186b961a58193))).map Grid.toRows)
private def box27686_26_gram1811_run32 : Option (Grid 12) := box27686_26_gram1811_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1811_run32_eq : (box27686_26_gram1811_run0.bind (run row27686Orientation.signs 13 0x9681986186b996b898b661a59671a6218621762186b961a58193)) = box27686_26_gram1811_run32 := by decide +kernel

private theorem box27686_26_gram1811_run : box27686_26_gram1810_left.bind (run row27686Orientation.signs 45 0x9681986186b996b898b661a59671a6218621762186b961a58193987382739671a62176219740914061a590a376a2a621a94061a590a3a62161a5a6536352a94087a3a27352732173a0736372a341403132709143537143717031) = box27686_26_gram1811_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9681986186b996b898b661a59671a6218621762186b961a58193987382739671a62176219740914061a590a376a2a621a94061a590a3a62161a5a6536352a94087a3a27352732173a0736372a341403132709143537143717031 box27686_26_gram1811_run0_eq (box27686_26_gram1811_run32_eq)

def box27686_26_gram1811 : Tree 12 := .close 45 0x9681986186b996b898b661a59671a6218621762186b961a58193987382739671a62176219740914061a590a376a2a621a94061a590a3a62161a5a6536352a94087a3a27352732173a0736372a341403132709143537143717031
private theorem box27686_26_gram1811_checked : box27686_26_gram1811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1810_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1811_run (by decide +kernel)

private def box27686_26_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1810_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a621a94061a5a62161a5a6536352a27352732173637240313270a0739143537143717031))).map Grid.toRows)
private def box27686_26_gram1812_run0 : Option (Grid 12) := box27686_26_gram1812_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1812_run0_eq : (box27686_26_gram1810_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a621a94061a5a62161a5a6536352a27352732173637240313270a0739143537143717031)) = box27686_26_gram1812_run0 := by decide +kernel

private def box27686_26_gram1812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1812_run0.bind (run row27686Orientation.signs 10 0x869186b996b898b661a59671a6218621974086b9))).map Grid.toRows)
private def box27686_26_gram1812_run32 : Option (Grid 12) := box27686_26_gram1812_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1812_run32_eq : (box27686_26_gram1812_run0.bind (run row27686Orientation.signs 10 0x869186b996b898b661a59671a6218621974086b9)) = box27686_26_gram1812_run32 := by decide +kernel

private theorem box27686_26_gram1812_run : box27686_26_gram1810_right.bind (run row27686Orientation.signs 42 0x869186b996b898b661a59671a6218621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a621a94061a5a62161a5a6536352a27352732173637240313270a0739143537143717031) = box27686_26_gram1812_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x869186b996b898b661a59671a6218621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a621a94061a5a62161a5a6536352a27352732173637240313270a0739143537143717031 box27686_26_gram1812_run0_eq (box27686_26_gram1812_run32_eq)

def box27686_26_gram1812 : Tree 12 := .close 42 0x869186b996b898b661a59671a6218621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a621a94061a5a62161a5a6536352a27352732173637240313270a0739143537143717031
private theorem box27686_26_gram1812_checked : box27686_26_gram1812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1810_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1812_run (by decide +kernel)

def box27686_26_gram1810 : Tree 12 := .split 16 0x9840849380738471984087a3a3419731403184a78073914375a1a47143717031 3 7 (26002963141404) box27686_26_gram1811 box27686_26_gram1812
private theorem box27686_26_gram1810_checked : box27686_26_gram1810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1809_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1810_run box27686_26_gram1810_left_eq box27686_26_gram1810_right_eq box27686_26_gram1811_checked box27686_26_gram1812_checked

private def box27686_26_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1809_right.bind (run row27686Orientation.signs 15 0x8471a940984087a3a0738073a341403184a787a375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1813_run0 : Option (Grid 12) := box27686_26_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1813_run0_eq : (box27686_26_gram1809_right.bind (run row27686Orientation.signs 15 0x8471a940984087a3a0738073a341403184a787a375a1a471a37143717031)) = box27686_26_gram1813_run0 := by decide +kernel

private theorem box27686_26_gram1813_run : box27686_26_gram1809_right.bind (run row27686Orientation.signs 15 0x8471a940984087a3a0738073a341403184a787a375a1a471a37143717031) = box27686_26_gram1813_run0 :=
  box27686_26_gram1813_run0_eq

private def box27686_26_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1813_run0 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1813_left : Option (Grid 12) := box27686_26_gram1813_leftRows.map Grid.ofRows
private theorem box27686_26_gram1813_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1813_run0 0 0 3 7 (26002963141404) false = box27686_26_gram1813_left := by decide +kernel

private def box27686_26_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1813_run0 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1813_right : Option (Grid 12) := box27686_26_gram1813_rightRows.map Grid.ofRows
private theorem box27686_26_gram1813_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1813_run0 0 0 3 7 (26002963141404) true = box27686_26_gram1813_right := by decide +kernel

private def box27686_26_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1813_left.bind (run row27686Orientation.signs 32 0x8691967186b996b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a3827391437692a62192a043a761a587a392a3a2732173a653635282a1a341973140313270a9409840974090a3849352732173a0738073914363725371437170313270))).map Grid.toRows)
private def box27686_26_gram1814_run0 : Option (Grid 12) := box27686_26_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1814_run0_eq : (box27686_26_gram1813_left.bind (run row27686Orientation.signs 32 0x8691967186b996b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a3827391437692a62192a043a761a587a392a3a2732173a653635282a1a341973140313270a9409840974090a3849352732173a0738073914363725371437170313270)) = box27686_26_gram1814_run0 := by decide +kernel

private def box27686_26_gram1814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1814_run0.bind (run row27686Orientation.signs 23 0x8691967186b996b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a38273))).map Grid.toRows)
private def box27686_26_gram1814_run32 : Option (Grid 12) := box27686_26_gram1814_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1814_run32_eq : (box27686_26_gram1814_run0.bind (run row27686Orientation.signs 23 0x8691967186b996b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a38273)) = box27686_26_gram1814_run32 := by decide +kernel

private theorem box27686_26_gram1814_run : box27686_26_gram1813_left.bind (run row27686Orientation.signs 55 0x8691967186b996b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a3827391437692a62192a043a761a587a392a3a2732173a653635282a1a341973140313270a9409840974090a3849352732173a0738073914363725371437170313270) = box27686_26_gram1814_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8691967186b996b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a3827391437692a62192a043a761a587a392a3a2732173a653635282a1a341973140313270a9409840974090a3849352732173a0738073914363725371437170313270 box27686_26_gram1814_run0_eq (box27686_26_gram1814_run32_eq)

def box27686_26_gram1814 : Tree 12 := .close 55 0x8691967186b996b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a3827391437692a62192a043a761a587a392a3a2732173a653635282a1a341973140313270a9409840974090a3849352732173a0738073914363725371437170313270
private theorem box27686_26_gram1814_checked : box27686_26_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1813_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1814_run (by decide +kernel)

private def box27686_26_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1813_right.bind (run row27686Orientation.signs 32 0x869186b996b898b69671862186b961a598739671a6217621974061a5769282a19731a62192a0a940914061a592a390a3a27382732173a653635240313270984043a7849352738073914363725371437170313270))).map Grid.toRows)
private def box27686_26_gram1815_run0 : Option (Grid 12) := box27686_26_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1815_run0_eq : (box27686_26_gram1813_right.bind (run row27686Orientation.signs 32 0x869186b996b898b69671862186b961a598739671a6217621974061a5769282a19731a62192a0a940914061a592a390a3a27382732173a653635240313270984043a7849352738073914363725371437170313270)) = box27686_26_gram1815_run0 := by decide +kernel

private def box27686_26_gram1815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1815_run0.bind (run row27686Orientation.signs 10 0x869186b996b898b69671862186b961a598739671))).map Grid.toRows)
private def box27686_26_gram1815_run32 : Option (Grid 12) := box27686_26_gram1815_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1815_run32_eq : (box27686_26_gram1815_run0.bind (run row27686Orientation.signs 10 0x869186b996b898b69671862186b961a598739671)) = box27686_26_gram1815_run32 := by decide +kernel

private theorem box27686_26_gram1815_run : box27686_26_gram1813_right.bind (run row27686Orientation.signs 42 0x869186b996b898b69671862186b961a598739671a6217621974061a5769282a19731a62192a0a940914061a592a390a3a27382732173a653635240313270984043a7849352738073914363725371437170313270) = box27686_26_gram1815_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x869186b996b898b69671862186b961a598739671a6217621974061a5769282a19731a62192a0a940914061a592a390a3a27382732173a653635240313270984043a7849352738073914363725371437170313270 box27686_26_gram1815_run0_eq (box27686_26_gram1815_run32_eq)

def box27686_26_gram1815 : Tree 12 := .close 42 0x869186b996b898b69671862186b961a598739671a6217621974061a5769282a19731a62192a0a940914061a592a390a3a27382732173a653635240313270984043a7849352738073914363725371437170313270
private theorem box27686_26_gram1815_checked : box27686_26_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1813_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1815_run (by decide +kernel)

def box27686_26_gram1813 : Tree 12 := .split 15 0x8471a940984087a3a0738073a341403184a787a375a1a471a37143717031 3 7 (26002963141404) box27686_26_gram1814 box27686_26_gram1815
private theorem box27686_26_gram1813_checked : box27686_26_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1809_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1813_run box27686_26_gram1813_left_eq box27686_26_gram1813_right_eq box27686_26_gram1814_checked box27686_26_gram1815_checked

def box27686_26_gram1809 : Tree 12 := .split 4 0x87a3a34187a1a471 1 7 (-84002507784966) box27686_26_gram1810 box27686_26_gram1813
private theorem box27686_26_gram1809_checked : box27686_26_gram1809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1808_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1809_run box27686_26_gram1809_left_eq box27686_26_gram1809_right_eq box27686_26_gram1810_checked box27686_26_gram1813_checked

private def box27686_26_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1808_right.bind (run row27686Orientation.signs 13 0x87a381a3a341403143a7a34143a7a34184a787a387a1a471a341))).map Grid.toRows)
private def box27686_26_gram1816_run0 : Option (Grid 12) := box27686_26_gram1816_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1816_run0_eq : (box27686_26_gram1808_right.bind (run row27686Orientation.signs 13 0x87a381a3a341403143a7a34143a7a34184a787a387a1a471a341)) = box27686_26_gram1816_run0 := by decide +kernel

private theorem box27686_26_gram1816_run : box27686_26_gram1808_right.bind (run row27686Orientation.signs 13 0x87a381a3a341403143a7a34143a7a34184a787a387a1a471a341) = box27686_26_gram1816_run0 :=
  box27686_26_gram1816_run0_eq

private def box27686_26_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1816_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1816_left : Option (Grid 12) := box27686_26_gram1816_leftRows.map Grid.ofRows
private theorem box27686_26_gram1816_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1816_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1816_left := by decide +kernel

private def box27686_26_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1816_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1816_right : Option (Grid 12) := box27686_26_gram1816_rightRows.map Grid.ofRows
private theorem box27686_26_gram1816_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1816_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1816_right := by decide +kernel

private def box27686_26_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1816_left.bind (run row27686Orientation.signs 12 0xa34197a3a940984043a7a675a073807375a1a47184717031))).map Grid.toRows)
private def box27686_26_gram1817_run0 : Option (Grid 12) := box27686_26_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1817_run0_eq : (box27686_26_gram1816_left.bind (run row27686Orientation.signs 12 0xa34197a3a940984043a7a675a073807375a1a47184717031)) = box27686_26_gram1817_run0 := by decide +kernel

private theorem box27686_26_gram1817_run : box27686_26_gram1816_left.bind (run row27686Orientation.signs 12 0xa34197a3a940984043a7a675a073807375a1a47184717031) = box27686_26_gram1817_run0 :=
  box27686_26_gram1817_run0_eq

private def box27686_26_gram1817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1817_run0 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1817_left : Option (Grid 12) := box27686_26_gram1817_leftRows.map Grid.ofRows
private theorem box27686_26_gram1817_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1817_run0 0 0 3 7 (26002963141404) false = box27686_26_gram1817_left := by decide +kernel

private def box27686_26_gram1817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1817_run0 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1817_right : Option (Grid 12) := box27686_26_gram1817_rightRows.map Grid.ofRows
private theorem box27686_26_gram1817_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1817_run0 0 0 3 7 (26002963141404) true = box27686_26_gram1817_right := by decide +kernel

private def box27686_26_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1817_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a5a67581939873827321739671a62132a09740914061a590a3a2732173a073a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a27352735371a34140313270a94043a775a390a3a0736372537170313270))).map Grid.toRows)
private def box27686_26_gram1818_run0 : Option (Grid 12) := box27686_26_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1818_run0_eq : (box27686_26_gram1817_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a5a67581939873827321739671a62132a09740914061a590a3a2732173a073a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a27352735371a34140313270a94043a775a390a3a0736372537170313270)) = box27686_26_gram1818_run0 := by decide +kernel

private def box27686_26_gram1818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1818_run0.bind (run row27686Orientation.signs 21 0x96b898b696718621762186b961a5a67581939873827321739671a62132a09740914061a590a3a2732173))).map Grid.toRows)
private def box27686_26_gram1818_run32 : Option (Grid 12) := box27686_26_gram1818_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1818_run32_eq : (box27686_26_gram1818_run0.bind (run row27686Orientation.signs 21 0x96b898b696718621762186b961a5a67581939873827321739671a62132a09740914061a590a3a2732173)) = box27686_26_gram1818_run32 := by decide +kernel

private theorem box27686_26_gram1818_run : box27686_26_gram1817_left.bind (run row27686Orientation.signs 53 0x96b898b696718621762186b961a5a67581939873827321739671a62132a09740914061a590a3a2732173a073a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a27352735371a34140313270a94043a775a390a3a0736372537170313270) = box27686_26_gram1818_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x96b898b696718621762186b961a5a67581939873827321739671a62132a09740914061a590a3a2732173a073a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a27352735371a34140313270a94043a775a390a3a0736372537170313270 box27686_26_gram1818_run0_eq (box27686_26_gram1818_run32_eq)

def box27686_26_gram1818 : Tree 12 := .close 53 0x96b898b696718621762186b961a5a67581939873827321739671a62132a09740914061a590a3a2732173a073a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a27352735371a34140313270a94043a775a390a3a0736372537170313270
private theorem box27686_26_gram1818_checked : box27686_26_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1817_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1818_run (by decide +kernel)

private def box27686_26_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1817_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a591439671a621862176219740914086b961a596a390a381939873a27382739671a3414031a6219740914043a761a5a653914376926352a341403192a032a0a940974043a787a392a390a3a27352732173a073637240313270637153717031))).map Grid.toRows)
private def box27686_26_gram1819_run0 : Option (Grid 12) := box27686_26_gram1819_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1819_run0_eq : (box27686_26_gram1817_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a591439671a621862176219740914086b961a596a390a381939873a27382739671a3414031a6219740914043a761a5a653914376926352a341403192a032a0a940974043a787a392a390a3a27352732173a073637240313270637153717031)) = box27686_26_gram1819_run0 := by decide +kernel

private def box27686_26_gram1819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1819_run0.bind (run row27686Orientation.signs 21 0x8691862186b996b898b661a591439671a621862176219740914086b961a596a390a381939873a2738273))).map Grid.toRows)
private def box27686_26_gram1819_run32 : Option (Grid 12) := box27686_26_gram1819_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1819_run32_eq : (box27686_26_gram1819_run0.bind (run row27686Orientation.signs 21 0x8691862186b996b898b661a591439671a621862176219740914086b961a596a390a381939873a2738273)) = box27686_26_gram1819_run32 := by decide +kernel

private theorem box27686_26_gram1819_run : box27686_26_gram1817_right.bind (run row27686Orientation.signs 53 0x8691862186b996b898b661a591439671a621862176219740914086b961a596a390a381939873a27382739671a3414031a6219740914043a761a5a653914376926352a341403192a032a0a940974043a787a392a390a3a27352732173a073637240313270637153717031) = box27686_26_gram1819_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8691862186b996b898b661a591439671a621862176219740914086b961a596a390a381939873a27382739671a3414031a6219740914043a761a5a653914376926352a341403192a032a0a940974043a787a392a390a3a27352732173a073637240313270637153717031 box27686_26_gram1819_run0_eq (box27686_26_gram1819_run32_eq)

def box27686_26_gram1819 : Tree 12 := .close 53 0x8691862186b996b898b661a591439671a621862176219740914086b961a596a390a381939873a27382739671a3414031a6219740914043a761a5a653914376926352a341403192a032a0a940974043a787a392a390a3a27352732173a073637240313270637153717031
private theorem box27686_26_gram1819_checked : box27686_26_gram1819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1817_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1819_run (by decide +kernel)

def box27686_26_gram1817 : Tree 12 := .split 12 0xa34197a3a940984043a7a675a073807375a1a47184717031 3 7 (26002963141404) box27686_26_gram1818 box27686_26_gram1819
private theorem box27686_26_gram1817_checked : box27686_26_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1816_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1817_run box27686_26_gram1817_left_eq box27686_26_gram1817_right_eq box27686_26_gram1818_checked box27686_26_gram1819_checked

private def box27686_26_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1816_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5a67597a387a390a380a3a2732173a073a65363528471a051a3415031403132a0a94043a7a2735273a07363725371a34150414031327087a175a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1820_run0 : Option (Grid 12) := box27686_26_gram1820_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1820_run0_eq : (box27686_26_gram1816_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5a67597a387a390a380a3a2732173a073a65363528471a051a3415031403132a0a94043a7a2735273a07363725371a34150414031327087a175a1a47143717031)) = box27686_26_gram1820_run0 := by decide +kernel

private def box27686_26_gram1820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1820_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5))).map Grid.toRows)
private def box27686_26_gram1820_run32 : Option (Grid 12) := box27686_26_gram1820_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1820_run32_eq : (box27686_26_gram1820_run0.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5)) = box27686_26_gram1820_run32 := by decide +kernel

private def box27686_26_gram1820_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1820_run32.bind (run row27686Orientation.signs 8 0x869186b996b898b661a59671a6218621))).map Grid.toRows)
private def box27686_26_gram1820_run64 : Option (Grid 12) := box27686_26_gram1820_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1820_run64_eq : (box27686_26_gram1820_run32.bind (run row27686Orientation.signs 8 0x869186b996b898b661a59671a6218621)) = box27686_26_gram1820_run64 := by decide +kernel

private theorem box27686_26_gram1820_run : box27686_26_gram1816_right.bind (run row27686Orientation.signs 72 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5a67597a387a390a380a3a2732173a073a65363528471a051a3415031403132a0a94043a7a2735273a07363725371a34150414031327087a175a1a47143717031) = box27686_26_gram1820_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5a67597a387a390a380a3a2732173a073a65363528471a051a3415031403132a0a94043a7a2735273a07363725371a34150414031327087a175a1a47143717031 box27686_26_gram1820_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5 box27686_26_gram1820_run32_eq (box27686_26_gram1820_run64_eq))

def box27686_26_gram1820 : Tree 12 := .close 72 0x869186b996b898b661a59671a621862176219740914086b961a581a390a39873a273827321739671a341a621762132a0974061a597a3a2732173914376924031a62192a032a0a9409840914043a761a5a67597a387a390a380a3a2732173a073a65363528471a051a3415031403132a0a94043a7a2735273a07363725371a34150414031327087a175a1a47143717031
private theorem box27686_26_gram1820_checked : box27686_26_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1816_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1820_run (by decide +kernel)

def box27686_26_gram1816 : Tree 12 := .split 13 0x87a381a3a341403143a7a34143a7a34184a787a387a1a471a341 1 7 (-84002507784966) box27686_26_gram1817 box27686_26_gram1820
private theorem box27686_26_gram1816_checked : box27686_26_gram1816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1808_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1816_run box27686_26_gram1816_left_eq box27686_26_gram1816_right_eq box27686_26_gram1817_checked box27686_26_gram1820_checked

def box27686_26_gram1808 : Tree 12 := .split 0 0x0 1 10 (152183712950925) box27686_26_gram1809 box27686_26_gram1816
theorem box27686_26_gram1808_checked : box27686_26_gram1808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1807_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1808_run box27686_26_gram1808_left_eq box27686_26_gram1808_right_eq box27686_26_gram1809_checked box27686_26_gram1816_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
