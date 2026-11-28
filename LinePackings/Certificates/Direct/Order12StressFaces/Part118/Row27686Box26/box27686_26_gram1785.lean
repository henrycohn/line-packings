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
private def box27686_26_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1784_left.bind (run row27686Orientation.signs 4 0x5073437170319240))).map Grid.toRows)
private def box27686_26_gram1785_run0 : Option (Grid 12) := box27686_26_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1785_run0_eq : (box27686_26_gram1784_left.bind (run row27686Orientation.signs 4 0x5073437170319240)) = box27686_26_gram1785_run0 := by decide +kernel

private theorem box27686_26_gram1785_run : box27686_26_gram1784_left.bind (run row27686Orientation.signs 4 0x5073437170319240) = box27686_26_gram1785_run0 :=
  box27686_26_gram1785_run0_eq

private def box27686_26_gram1785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1785_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram1785_left : Option (Grid 12) := box27686_26_gram1785_leftRows.map Grid.ofRows
private theorem box27686_26_gram1785_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1785_run0 0 0 1 10 (152183712950925) false = box27686_26_gram1785_left := by decide +kernel

private def box27686_26_gram1785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1785_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram1785_right : Option (Grid 12) := box27686_26_gram1785_rightRows.map Grid.ofRows
private theorem box27686_26_gram1785_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1785_run0 0 0 1 10 (152183712950925) true = box27686_26_gram1785_right := by decide +kernel

private def box27686_26_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1785_left.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_26_gram1786_run0 : Option (Grid 12) := box27686_26_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1786_run0_eq : (box27686_26_gram1785_left.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_26_gram1786_run0 := by decide +kernel

private theorem box27686_26_gram1786_run : box27686_26_gram1785_left.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_26_gram1786_run0 :=
  box27686_26_gram1786_run0_eq

private def box27686_26_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1786_run0 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1786_left : Option (Grid 12) := box27686_26_gram1786_leftRows.map Grid.ofRows
private theorem box27686_26_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1786_run0 0 0 1 7 (-106530594058021) false = box27686_26_gram1786_left := by decide +kernel

private def box27686_26_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1786_run0 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1786_right : Option (Grid 12) := box27686_26_gram1786_rightRows.map Grid.ofRows
private theorem box27686_26_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1786_run0 0 0 1 7 (-106530594058021) true = box27686_26_gram1786_right := by decide +kernel

private def box27686_26_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1786_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b78132a0b3a9b1989174b7a397a3b7938793b1938193ba83a273a34132a0a490b3a9b398917497a3a9839873a9409740914087a390a3a983a0735371a34140313270a9409810a0738073914375a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1787_run0 : Option (Grid 12) := box27686_26_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1787_run0_eq : (box27686_26_gram1786_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b78132a0b3a9b1989174b7a397a3b7938793b1938193ba83a273a34132a0a490b3a9b398917497a3a9839873a9409740914087a390a3a983a0735371a34140313270a9409810a0738073914375a1a47143717031)) = box27686_26_gram1787_run0 := by decide +kernel

private def box27686_26_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1787_run0.bind (run row27686Orientation.signs 15 0x52b6b265b573b2735273b78132a0b3a9b1989174b7a397a3b7938793b193))).map Grid.toRows)
private def box27686_26_gram1787_run32 : Option (Grid 12) := box27686_26_gram1787_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1787_run32_eq : (box27686_26_gram1787_run0.bind (run row27686Orientation.signs 15 0x52b6b265b573b2735273b78132a0b3a9b1989174b7a397a3b7938793b193)) = box27686_26_gram1787_run32 := by decide +kernel

private theorem box27686_26_gram1787_run : box27686_26_gram1786_left.bind (run row27686Orientation.signs 47 0x52b6b265b573b2735273b78132a0b3a9b1989174b7a397a3b7938793b1938193ba83a273a34132a0a490b3a9b398917497a3a9839873a9409740914087a390a3a983a0735371a34140313270a9409810a0738073914375a1a47143717031) = box27686_26_gram1787_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b6b265b573b2735273b78132a0b3a9b1989174b7a397a3b7938793b1938193ba83a273a34132a0a490b3a9b398917497a3a9839873a9409740914087a390a3a983a0735371a34140313270a9409810a0738073914375a1a47143717031 box27686_26_gram1787_run0_eq (box27686_26_gram1787_run32_eq)

def box27686_26_gram1787 : Tree 12 := .close 47 0x52b6b265b573b2735273b78132a0b3a9b1989174b7a397a3b7938793b1938193ba83a273a34132a0a490b3a9b398917497a3a9839873a9409740914087a390a3a983a0735371a34140313270a9409810a0738073914375a1a47143717031
private theorem box27686_26_gram1787_checked : box27686_26_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1786_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1787_run (by decide +kernel)

private def box27686_26_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1786_right.bind (run row27686Orientation.signs 14 0x984090a3a9838471a3414031a94084a7a073807375a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1788_run0 : Option (Grid 12) := box27686_26_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1788_run0_eq : (box27686_26_gram1786_right.bind (run row27686Orientation.signs 14 0x984090a3a9838471a3414031a94084a7a073807375a1a47143717031)) = box27686_26_gram1788_run0 := by decide +kernel

private theorem box27686_26_gram1788_run : box27686_26_gram1786_right.bind (run row27686Orientation.signs 14 0x984090a3a9838471a3414031a94084a7a073807375a1a47143717031) = box27686_26_gram1788_run0 :=
  box27686_26_gram1788_run0_eq

private def box27686_26_gram1788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1788_run0 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1788_left : Option (Grid 12) := box27686_26_gram1788_leftRows.map Grid.ofRows
private theorem box27686_26_gram1788_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1788_run0 0 0 3 7 (26002963141404) false = box27686_26_gram1788_left := by decide +kernel

private def box27686_26_gram1788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1788_run0 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1788_right : Option (Grid 12) := box27686_26_gram1788_rightRows.map Grid.ofRows
private theorem box27686_26_gram1788_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1788_run0 0 0 3 7 (26002963141404) true = box27686_26_gram1788_right := by decide +kernel

private def box27686_26_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1788_left.bind (run row27686Orientation.signs 17 0xb783b39887939873974090a38793a940974087a390a3a9834031a073437170313270))).map Grid.toRows)
private def box27686_26_gram1789_run0 : Option (Grid 12) := box27686_26_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1789_run0_eq : (box27686_26_gram1788_left.bind (run row27686Orientation.signs 17 0xb783b39887939873974090a38793a940974087a390a3a9834031a073437170313270)) = box27686_26_gram1789_run0 := by decide +kernel

private theorem box27686_26_gram1789_run : box27686_26_gram1788_left.bind (run row27686Orientation.signs 17 0xb783b39887939873974090a38793a940974087a390a3a9834031a073437170313270) = box27686_26_gram1789_run0 :=
  box27686_26_gram1789_run0_eq

private def box27686_26_gram1789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1789_run0 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram1789_left : Option (Grid 12) := box27686_26_gram1789_leftRows.map Grid.ofRows
private theorem box27686_26_gram1789_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1789_run0 0 0 1 10 (146524557457807) false = box27686_26_gram1789_left := by decide +kernel

private def box27686_26_gram1789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1789_run0 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram1789_right : Option (Grid 12) := box27686_26_gram1789_rightRows.map Grid.ofRows
private theorem box27686_26_gram1789_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1789_run0 0 0 1 10 (146524557457807) true = box27686_26_gram1789_right := by decide +kernel

private def box27686_26_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1789_left.bind (run row27686Orientation.signs 26 0xa58185b995b8b598957498a397a395a3a9839873b573857354a185715371a341a490a94087a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1790_run0 : Option (Grid 12) := box27686_26_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1790_run0_eq : (box27686_26_gram1789_left.bind (run row27686Orientation.signs 26 0xa58185b995b8b598957498a397a395a3a9839873b573857354a185715371a341a490a94087a390a3a983a07375a1a471a051a341)) = box27686_26_gram1790_run0 := by decide +kernel

private theorem box27686_26_gram1790_run : box27686_26_gram1789_left.bind (run row27686Orientation.signs 26 0xa58185b995b8b598957498a397a395a3a9839873b573857354a185715371a341a490a94087a390a3a983a07375a1a471a051a341) = box27686_26_gram1790_run0 :=
  box27686_26_gram1790_run0_eq

def box27686_26_gram1790 : Tree 12 := .close 26 0xa58185b995b8b598957498a397a395a3a9839873b573857354a185715371a341a490a94087a390a3a983a07375a1a471a051a341
private theorem box27686_26_gram1790_checked : box27686_26_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1789_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1790_run (by decide +kernel)

private def box27686_26_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1789_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573a273ba92b79292a0b3a9b398b265b79497a3a9839873b573a34132a0a940b79497a387a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1791_run0 : Option (Grid 12) := box27686_26_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1791_run0_eq : (box27686_26_gram1789_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573a273ba92b79292a0b3a9b398b265b79497a3a9839873b573a34132a0a940b79497a387a390a3a983a2735273a07375a1a471a051a341)) = box27686_26_gram1791_run0 := by decide +kernel

private theorem box27686_26_gram1791_run : box27686_26_gram1789_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573a273ba92b79292a0b3a9b398b265b79497a3a9839873b573a34132a0a940b79497a387a390a3a983a2735273a07375a1a471a051a341) = box27686_26_gram1791_run0 :=
  box27686_26_gram1791_run0_eq

def box27686_26_gram1791 : Tree 12 := .close 30 0x52b6b2a3b573a273ba92b79292a0b3a9b398b265b79497a3a9839873b573a34132a0a940b79497a387a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_26_gram1791_checked : box27686_26_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1789_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1791_run (by decide +kernel)

def box27686_26_gram1789 : Tree 12 := .split 17 0xb783b39887939873974090a38793a940974087a390a3a9834031a073437170313270 1 10 (146524557457807) box27686_26_gram1790 box27686_26_gram1791
private theorem box27686_26_gram1789_checked : box27686_26_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1788_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1789_run box27686_26_gram1789_left_eq box27686_26_gram1789_right_eq box27686_26_gram1790_checked box27686_26_gram1791_checked

private def box27686_26_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1788_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9b7a8b265b573ba81b781a940b7a8b19890a38793b1938193ba839140b3a9b398987352739173a940974087a390a3a983a34140313270a940a073537143717031))).map Grid.toRows)
private def box27686_26_gram1792_run0 : Option (Grid 12) := box27686_26_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1792_run0_eq : (box27686_26_gram1788_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9b7a8b265b573ba81b781a940b7a8b19890a38793b1938193ba839140b3a9b398987352739173a940974087a390a3a983a34140313270a940a073537143717031)) = box27686_26_gram1792_run0 := by decide +kernel

private def box27686_26_gram1792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1792_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b732b3a9))).map Grid.toRows)
private def box27686_26_gram1792_run32 : Option (Grid 12) := box27686_26_gram1792_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1792_run32_eq : (box27686_26_gram1792_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b732b3a9)) = box27686_26_gram1792_run32 := by decide +kernel

private theorem box27686_26_gram1792_run : box27686_26_gram1788_right.bind (run row27686Orientation.signs 37 0x52b6b573b273b732b3a9b7a8b265b573ba81b781a940b7a8b19890a38793b1938193ba839140b3a9b398987352739173a940974087a390a3a983a34140313270a940a073537143717031) = box27686_26_gram1792_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b573b273b732b3a9b7a8b265b573ba81b781a940b7a8b19890a38793b1938193ba839140b3a9b398987352739173a940974087a390a3a983a34140313270a940a073537143717031 box27686_26_gram1792_run0_eq (box27686_26_gram1792_run32_eq)

def box27686_26_gram1792 : Tree 12 := .close 37 0x52b6b573b273b732b3a9b7a8b265b573ba81b781a940b7a8b19890a38793b1938193ba839140b3a9b398987352739173a940974087a390a3a983a34140313270a940a073537143717031
private theorem box27686_26_gram1792_checked : box27686_26_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1788_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1792_run (by decide +kernel)

def box27686_26_gram1788 : Tree 12 := .split 14 0x984090a3a9838471a3414031a94084a7a073807375a1a47143717031 3 7 (26002963141404) box27686_26_gram1789 box27686_26_gram1792
private theorem box27686_26_gram1788_checked : box27686_26_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1786_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1788_run box27686_26_gram1788_left_eq box27686_26_gram1788_right_eq box27686_26_gram1789_checked box27686_26_gram1792_checked

def box27686_26_gram1786 : Tree 12 := .split 3 0x87a3a051a341 1 7 (-106530594058021) box27686_26_gram1787 box27686_26_gram1788
private theorem box27686_26_gram1786_checked : box27686_26_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1785_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1786_run box27686_26_gram1786_left_eq box27686_26_gram1786_right_eq box27686_26_gram1787_checked box27686_26_gram1788_checked

private def box27686_26_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1785_right.bind (run row27686Orientation.signs 5 0x403184a787a3a051a341))).map Grid.toRows)
private def box27686_26_gram1793_run0 : Option (Grid 12) := box27686_26_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1793_run0_eq : (box27686_26_gram1785_right.bind (run row27686Orientation.signs 5 0x403184a787a3a051a341)) = box27686_26_gram1793_run0 := by decide +kernel

private theorem box27686_26_gram1793_run : box27686_26_gram1785_right.bind (run row27686Orientation.signs 5 0x403184a787a3a051a341) = box27686_26_gram1793_run0 :=
  box27686_26_gram1793_run0_eq

private def box27686_26_gram1793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1793_run0 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1793_left : Option (Grid 12) := box27686_26_gram1793_leftRows.map Grid.ofRows
private theorem box27686_26_gram1793_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1793_run0 0 0 1 7 (-106530594058021) false = box27686_26_gram1793_left := by decide +kernel

private def box27686_26_gram1793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1793_run0 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1793_right : Option (Grid 12) := box27686_26_gram1793_rightRows.map Grid.ofRows
private theorem box27686_26_gram1793_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1793_run0 0 0 1 7 (-106530594058021) true = box27686_26_gram1793_right := by decide +kernel

private def box27686_26_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1793_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0ba83a27332a0b39887939873a27332a097409073974061a5a67587a375a3a273a07390735371a341403132a098409740a273807375a1a471847143717031))).map Grid.toRows)
private def box27686_26_gram1794_run0 : Option (Grid 12) := box27686_26_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1794_run0_eq : (box27686_26_gram1793_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0ba83a27332a0b39887939873a27332a097409073974061a5a67587a375a3a273a07390735371a341403132a098409740a273807375a1a471847143717031)) = box27686_26_gram1794_run0 := by decide +kernel

private def box27686_26_gram1794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1794_run0.bind (run row27686Orientation.signs 7 0xa27332a0a27332a0a27332a0a273))).map Grid.toRows)
private def box27686_26_gram1794_run32 : Option (Grid 12) := box27686_26_gram1794_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1794_run32_eq : (box27686_26_gram1794_run0.bind (run row27686Orientation.signs 7 0xa27332a0a27332a0a27332a0a273)) = box27686_26_gram1794_run32 := by decide +kernel

private theorem box27686_26_gram1794_run : box27686_26_gram1793_left.bind (run row27686Orientation.signs 39 0xa27332a0a27332a0a27332a0a27332a0ba83a27332a0b39887939873a27332a097409073974061a5a67587a375a3a273a07390735371a341403132a098409740a273807375a1a471847143717031) = box27686_26_gram1794_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa27332a0a27332a0a27332a0a27332a0ba83a27332a0b39887939873a27332a097409073974061a5a67587a375a3a273a07390735371a341403132a098409740a273807375a1a471847143717031 box27686_26_gram1794_run0_eq (box27686_26_gram1794_run32_eq)

private def box27686_26_gram1794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1794_run32 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1794_left : Option (Grid 12) := box27686_26_gram1794_leftRows.map Grid.ofRows
private theorem box27686_26_gram1794_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1794_run32 0 0 3 7 (26002963141404) false = box27686_26_gram1794_left := by decide +kernel

private def box27686_26_gram1794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1794_run32 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1794_right : Option (Grid 12) := box27686_26_gram1794_rightRows.map Grid.ofRows
private theorem box27686_26_gram1794_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1794_run32 0 0 3 7 (26002963141404) true = box27686_26_gram1794_right := by decide +kernel

private def box27686_26_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1794_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b375b265b573a2738273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a273527391739073403132a097409140b39887a39873a27390734371703132a0))).map Grid.toRows)
private def box27686_26_gram1795_run0 : Option (Grid 12) := box27686_26_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1795_run0_eq : (box27686_26_gram1794_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b375b265b573a2738273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a273527391739073403132a097409140b39887a39873a27390734371703132a0)) = box27686_26_gram1795_run0 := by decide +kernel

private def box27686_26_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1795_run0.bind (run row27686Orientation.signs 13 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b375b265))).map Grid.toRows)
private def box27686_26_gram1795_run32 : Option (Grid 12) := box27686_26_gram1795_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1795_run32_eq : (box27686_26_gram1795_run0.bind (run row27686Orientation.signs 13 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b375b265)) = box27686_26_gram1795_run32 := by decide +kernel

private theorem box27686_26_gram1795_run : box27686_26_gram1794_left.bind (run row27686Orientation.signs 45 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b375b265b573a2738273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a273527391739073403132a097409140b39887a39873a27390734371703132a0) = box27686_26_gram1795_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b375b265b573a2738273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a273527391739073403132a097409140b39887a39873a27390734371703132a0 box27686_26_gram1795_run0_eq (box27686_26_gram1795_run32_eq)

def box27686_26_gram1795 : Tree 12 := .close 45 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b375b265b573a2738273ba81b781827132a0a940b7a8b398b1988793b1938193ba839873a273527391739073403132a097409140b39887a39873a27390734371703132a0
private theorem box27686_26_gram1795_checked : box27686_26_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1794_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1795_run (by decide +kernel)

private def box27686_26_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1794_right.bind (run row27686Orientation.signs 32 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a27352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a38493b7839873a2732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_26_gram1796_run0 : Option (Grid 12) := box27686_26_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1796_run0_eq : (box27686_26_gram1794_right.bind (run row27686Orientation.signs 32 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a27352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a38493b7839873a2732173a07390735371437132717531703132a0)) = box27686_26_gram1796_run0 := by decide +kernel

private def box27686_26_gram1796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1796_run0.bind (run row27686Orientation.signs 32 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793))).map Grid.toRows)
private def box27686_26_gram1796_run32 : Option (Grid 12) := box27686_26_gram1796_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1796_run32_eq : (box27686_26_gram1796_run0.bind (run row27686Orientation.signs 32 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793)) = box27686_26_gram1796_run32 := by decide +kernel

private def box27686_26_gram1796_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1796_run32.bind (run row27686Orientation.signs 12 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5))).map Grid.toRows)
private def box27686_26_gram1796_run64 : Option (Grid 12) := box27686_26_gram1796_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1796_run64_eq : (box27686_26_gram1796_run32.bind (run row27686Orientation.signs 12 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5)) = box27686_26_gram1796_run64 := by decide +kernel

private theorem box27686_26_gram1796_run : box27686_26_gram1794_right.bind (run row27686Orientation.signs 76 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a27352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a38493b7839873a2732173a07390735371437132717531703132a0) = box27686_26_gram1796_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a27352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a38493b7839873a2732173a07390735371437132717531703132a0 box27686_26_gram1796_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793 box27686_26_gram1796_run32_eq (box27686_26_gram1796_run64_eq))

def box27686_26_gram1796 : Tree 12 := .close 76 0xb753b3a2b562b732b261b3a9a9b8b7a8b2a8b198b1a561a5a675b175ba65b184b7a3879381939873b573a2738273527391732173ba92b79253718271a62192a032a0a94097409140b7a8b39861a5b26587a375a392a38793ba839873b573a27352732173a07390735371a3414031a62132a0a9409740b7a8b39887a375a38493b7839873a2732173a07390735371437132717531703132a0
private theorem box27686_26_gram1796_checked : box27686_26_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1794_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1796_run (by decide +kernel)

def box27686_26_gram1794 : Tree 12 := .split 39 0xa27332a0a27332a0a27332a0a27332a0ba83a27332a0b39887939873a27332a097409073974061a5a67587a375a3a273a07390735371a341403132a098409740a273807375a1a471847143717031 3 7 (26002963141404) box27686_26_gram1795 box27686_26_gram1796
private theorem box27686_26_gram1794_checked : box27686_26_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1793_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1794_run box27686_26_gram1794_left_eq box27686_26_gram1794_right_eq box27686_26_gram1795_checked box27686_26_gram1796_checked

private def box27686_26_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1793_right.bind (run row27686Orientation.signs 10 0xa3414031984061a5a675807375a1a47184714371))).map Grid.toRows)
private def box27686_26_gram1797_run0 : Option (Grid 12) := box27686_26_gram1797_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1797_run0_eq : (box27686_26_gram1793_right.bind (run row27686Orientation.signs 10 0xa3414031984061a5a675807375a1a47184714371)) = box27686_26_gram1797_run0 := by decide +kernel

private theorem box27686_26_gram1797_run : box27686_26_gram1793_right.bind (run row27686Orientation.signs 10 0xa3414031984061a5a675807375a1a47184714371) = box27686_26_gram1797_run0 :=
  box27686_26_gram1797_run0_eq

private def box27686_26_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1797_run0 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1797_left : Option (Grid 12) := box27686_26_gram1797_leftRows.map Grid.ofRows
private theorem box27686_26_gram1797_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1797_run0 0 0 3 7 (26002963141404) false = box27686_26_gram1797_left := by decide +kernel

private def box27686_26_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1797_run0 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1797_right : Option (Grid 12) := box27686_26_gram1797_rightRows.map Grid.ofRows
private theorem box27686_26_gram1797_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1797_run0 0 0 3 7 (26002963141404) true = box27686_26_gram1797_right := by decide +kernel

private def box27686_26_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1797_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8ba81b198b1a5b265b5738273ba92b792b7a8b265b573ba92b79292a0a9409740b7a8b26592a390a387938193ba83b573527391739140b7a8b39875a3ba83b783987321735371a9409740b3a8b39890a387939873a273403132a03270a940974087a3a07343717031))).map Grid.toRows)
private def box27686_26_gram1798_run0 : Option (Grid 12) := box27686_26_gram1798_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1798_run0_eq : (box27686_26_gram1797_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8ba81b198b1a5b265b5738273ba92b792b7a8b265b573ba92b79292a0a9409740b7a8b26592a390a387938193ba83b573527391739140b7a8b39875a3ba83b783987321735371a9409740b3a8b39890a387939873a273403132a03270a940974087a3a07343717031)) = box27686_26_gram1798_run0 := by decide +kernel

private def box27686_26_gram1798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1798_run0.bind (run row27686Orientation.signs 26 0xa15252b6b573b732b7a8b2a8ba81b198b1a5b265b5738273ba92b792b7a8b265b573ba92b79292a0a9409740b7a8b26592a390a3))).map Grid.toRows)
private def box27686_26_gram1798_run32 : Option (Grid 12) := box27686_26_gram1798_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1798_run32_eq : (box27686_26_gram1798_run0.bind (run row27686Orientation.signs 26 0xa15252b6b573b732b7a8b2a8ba81b198b1a5b265b5738273ba92b792b7a8b265b573ba92b79292a0a9409740b7a8b26592a390a3)) = box27686_26_gram1798_run32 := by decide +kernel

private theorem box27686_26_gram1798_run : box27686_26_gram1797_left.bind (run row27686Orientation.signs 58 0xa15252b6b573b732b7a8b2a8ba81b198b1a5b265b5738273ba92b792b7a8b265b573ba92b79292a0a9409740b7a8b26592a390a387938193ba83b573527391739140b7a8b39875a3ba83b783987321735371a9409740b3a8b39890a387939873a273403132a03270a940974087a3a07343717031) = box27686_26_gram1798_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa15252b6b573b732b7a8b2a8ba81b198b1a5b265b5738273ba92b792b7a8b265b573ba92b79292a0a9409740b7a8b26592a390a387938193ba83b573527391739140b7a8b39875a3ba83b783987321735371a9409740b3a8b39890a387939873a273403132a03270a940974087a3a07343717031 box27686_26_gram1798_run0_eq (box27686_26_gram1798_run32_eq)

def box27686_26_gram1798 : Tree 12 := .close 58 0xa15252b6b573b732b7a8b2a8ba81b198b1a5b265b5738273ba92b792b7a8b265b573ba92b79292a0a9409740b7a8b26592a390a387938193ba83b573527391739140b7a8b39875a3ba83b783987321735371a9409740b3a8b39890a387939873a273403132a03270a940974087a3a07343717031
private theorem box27686_26_gram1798_checked : box27686_26_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1797_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1798_run (by decide +kernel)

private def box27686_26_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1797_right.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a94097409140b39861a575a392a390a3879398735371a62132a0a940974087a375a390a3a2732173a07363725371a341403132a03270a940a0739143637143717031))).map Grid.toRows)
private def box27686_26_gram1799_run0 : Option (Grid 12) := box27686_26_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1799_run0_eq : (box27686_26_gram1797_right.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a94097409140b39861a575a392a390a3879398735371a62132a0a940974087a375a390a3a2732173a07363725371a341403132a03270a940a0739143637143717031)) = box27686_26_gram1799_run0 := by decide +kernel

private def box27686_26_gram1799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1799_run0.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a940))).map Grid.toRows)
private def box27686_26_gram1799_run32 : Option (Grid 12) := box27686_26_gram1799_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1799_run32_eq : (box27686_26_gram1799_run0.bind (run row27686Orientation.signs 32 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a940)) = box27686_26_gram1799_run32 := by decide +kernel

private def box27686_26_gram1799_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1799_run32.bind (run row27686Orientation.signs 5 0x95b6b5869683b5739573))).map Grid.toRows)
private def box27686_26_gram1799_run64 : Option (Grid 12) := box27686_26_gram1799_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1799_run64_eq : (box27686_26_gram1799_run32.bind (run row27686Orientation.signs 5 0x95b6b5869683b5739573)) = box27686_26_gram1799_run64 := by decide +kernel

private theorem box27686_26_gram1799_run : box27686_26_gram1797_right.bind (run row27686Orientation.signs 69 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a94097409140b39861a575a392a390a3879398735371a62132a0a940974087a375a390a3a2732173a07363725371a341403132a03270a940a0739143637143717031) = box27686_26_gram1799_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a94097409140b39861a575a392a390a3879398735371a62132a0a940974087a375a390a3a2732173a07363725371a341403132a03270a940a0739143637143717031 box27686_26_gram1799_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a940 box27686_26_gram1799_run32_eq (box27686_26_gram1799_run64_eq))

def box27686_26_gram1799 : Tree 12 := .close 69 0x95b6b5869683b5739573b7928621632192a086b996b8b39895b661a5b26581939873b57396718571a62186217621b7a861a5917376a2a62161a5a6758193ba83b78382735273a621a94097409140b39861a575a392a390a3879398735371a62132a0a940974087a375a390a3a2732173a07363725371a341403132a03270a940a0739143637143717031
private theorem box27686_26_gram1799_checked : box27686_26_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1797_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1799_run (by decide +kernel)

def box27686_26_gram1797 : Tree 12 := .split 10 0xa3414031984061a5a675807375a1a47184714371 3 7 (26002963141404) box27686_26_gram1798 box27686_26_gram1799
private theorem box27686_26_gram1797_checked : box27686_26_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1793_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1797_run box27686_26_gram1797_left_eq box27686_26_gram1797_right_eq box27686_26_gram1798_checked box27686_26_gram1799_checked

def box27686_26_gram1793 : Tree 12 := .split 5 0x403184a787a3a051a341 1 7 (-106530594058021) box27686_26_gram1794 box27686_26_gram1797
private theorem box27686_26_gram1793_checked : box27686_26_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1785_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1793_run box27686_26_gram1793_left_eq box27686_26_gram1793_right_eq box27686_26_gram1794_checked box27686_26_gram1797_checked

def box27686_26_gram1785 : Tree 12 := .split 4 0x5073437170319240 1 10 (152183712950925) box27686_26_gram1786 box27686_26_gram1793
theorem box27686_26_gram1785_checked : box27686_26_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1784_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1785_run box27686_26_gram1785_left_eq box27686_26_gram1785_right_eq box27686_26_gram1786_checked box27686_26_gram1793_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
