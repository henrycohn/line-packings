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
private def box27686_26_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1756_left.bind (run row27686Orientation.signs 3 0x923043713270))).map Grid.toRows)
private def box27686_26_gram1757_run0 : Option (Grid 12) := box27686_26_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1757_run0_eq : (box27686_26_gram1756_left.bind (run row27686Orientation.signs 3 0x923043713270)) = box27686_26_gram1757_run0 := by decide +kernel

private theorem box27686_26_gram1757_run : box27686_26_gram1756_left.bind (run row27686Orientation.signs 3 0x923043713270) = box27686_26_gram1757_run0 :=
  box27686_26_gram1757_run0_eq

private def box27686_26_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1757_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1757_left : Option (Grid 12) := box27686_26_gram1757_leftRows.map Grid.ofRows
private theorem box27686_26_gram1757_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1757_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1757_left := by decide +kernel

private def box27686_26_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1757_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1757_right : Option (Grid 12) := box27686_26_gram1757_rightRows.map Grid.ofRows
private theorem box27686_26_gram1757_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1757_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1757_right := by decide +kernel

private theorem box27686_26_gram1758_run : box27686_26_gram1757_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1757_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1757_left

private def box27686_26_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1757_left 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1758_left : Option (Grid 12) := box27686_26_gram1758_leftRows.map Grid.ofRows
private theorem box27686_26_gram1758_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1757_left 0 0 1 7 (-84002507784966) false = box27686_26_gram1758_left := by decide +kernel

private def box27686_26_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1757_left 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1758_right : Option (Grid 12) := box27686_26_gram1758_rightRows.map Grid.ofRows
private theorem box27686_26_gram1758_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1757_left 0 0 1 7 (-84002507784966) true = box27686_26_gram1758_right := by decide +kernel

private def box27686_26_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1758_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a09184713270a940b398b794917498a390a38493a98397839873a0515031a94097409140981087a3a073807350735371a3419731403187a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1759_run0 : Option (Grid 12) := box27686_26_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1759_run0_eq : (box27686_26_gram1758_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a09184713270a940b398b794917498a390a38493a98397839873a0515031a94097409140981087a3a073807350735371a3419731403187a3914375a1a471a37143717031)) = box27686_26_gram1759_run0 := by decide +kernel

private def box27686_26_gram1759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1759_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a0918471))).map Grid.toRows)
private def box27686_26_gram1759_run32 : Option (Grid 12) := box27686_26_gram1759_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1759_run32_eq : (box27686_26_gram1759_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a0918471)) = box27686_26_gram1759_run32 := by decide +kernel

private def box27686_26_gram1759_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1759_run32.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_26_gram1759_run64 : Option (Grid 12) := box27686_26_gram1759_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1759_run64_eq : (box27686_26_gram1759_run32.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_26_gram1759_run64 := by decide +kernel

private theorem box27686_26_gram1759_run : box27686_26_gram1758_left.bind (run row27686Orientation.signs 66 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a09184713270a940b398b794917498a390a38493a98397839873a0515031a94097409140981087a3a073807350735371a3419731403187a3914375a1a471a37143717031) = box27686_26_gram1759_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a09184713270a940b398b794917498a390a38493a98397839873a0515031a94097409140981087a3a073807350735371a3419731403187a3914375a1a471a37143717031 box27686_26_gram1759_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a0918471 box27686_26_gram1759_run32_eq (box27686_26_gram1759_run64_eq))

def box27686_26_gram1759 : Tree 12 := .close 66 0xb753b562b732b281b398b19852b6b1a5b265917498a3b2a381939783b573a273827387a1ba81b7818741a341a490a940b398b19898a3b1938193527391732173a09184713270a940b398b794917498a390a38493a98397839873a0515031a94097409140981087a3a073807350735371a3419731403187a3914375a1a471a37143717031
private theorem box27686_26_gram1759_checked : box27686_26_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1758_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1759_run (by decide +kernel)

private def box27686_26_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1758_right.bind (run row27686Orientation.signs 32 0xb3988741a940984090a35273817380736372847187413270a94090a38493a98381738471a05170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_26_gram1760_run0 : Option (Grid 12) := box27686_26_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1760_run0_eq : (box27686_26_gram1758_right.bind (run row27686Orientation.signs 32 0xb3988741a940984090a35273817380736372847187413270a94090a38493a98381738471a05170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031)) = box27686_26_gram1760_run0 := by decide +kernel

private def box27686_26_gram1760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1760_run0.bind (run row27686Orientation.signs 9 0xb3988741a940984090a35273817380736372))).map Grid.toRows)
private def box27686_26_gram1760_run32 : Option (Grid 12) := box27686_26_gram1760_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1760_run32_eq : (box27686_26_gram1760_run0.bind (run row27686Orientation.signs 9 0xb3988741a940984090a35273817380736372)) = box27686_26_gram1760_run32 := by decide +kernel

private theorem box27686_26_gram1760_run : box27686_26_gram1758_right.bind (run row27686Orientation.signs 41 0xb3988741a940984090a35273817380736372847187413270a94090a38493a98381738471a05170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031) = box27686_26_gram1760_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb3988741a940984090a35273817380736372847187413270a94090a38493a98381738471a05170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031 box27686_26_gram1760_run0_eq (box27686_26_gram1760_run32_eq)

private def box27686_26_gram1760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1760_run32 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1760_left : Option (Grid 12) := box27686_26_gram1760_leftRows.map Grid.ofRows
private theorem box27686_26_gram1760_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1760_run32 0 0 3 7 (26002963141404) false = box27686_26_gram1760_left := by decide +kernel

private def box27686_26_gram1760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1760_run32 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1760_right : Option (Grid 12) := box27686_26_gram1760_rightRows.map Grid.ofRows
private theorem box27686_26_gram1760_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1760_run32 0 0 3 7 (26002963141404) true = box27686_26_gram1760_right := by decide +kernel

private def box27686_26_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1760_left.bind (run row27686Orientation.signs 32 0x2165527321736182826186b996b861a598a396a3a98382738173a6536352967186213270a9409740914061a597a387a38273527381732173a073a653765391436352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1761_run0 : Option (Grid 12) := box27686_26_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1761_run0_eq : (box27686_26_gram1760_left.bind (run row27686Orientation.signs 32 0x2165527321736182826186b996b861a598a396a3a98382738173a6536352967186213270a9409740914061a597a387a38273527381732173a073a653765391436352a3715371437170313270)) = box27686_26_gram1761_run0 := by decide +kernel

private def box27686_26_gram1761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1761_run0.bind (run row27686Orientation.signs 6 0x2165527321736182826186b9))).map Grid.toRows)
private def box27686_26_gram1761_run32 : Option (Grid 12) := box27686_26_gram1761_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1761_run32_eq : (box27686_26_gram1761_run0.bind (run row27686Orientation.signs 6 0x2165527321736182826186b9)) = box27686_26_gram1761_run32 := by decide +kernel

private theorem box27686_26_gram1761_run : box27686_26_gram1760_left.bind (run row27686Orientation.signs 38 0x2165527321736182826186b996b861a598a396a3a98382738173a6536352967186213270a9409740914061a597a387a38273527381732173a073a653765391436352a3715371437170313270) = box27686_26_gram1761_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x2165527321736182826186b996b861a598a396a3a98382738173a6536352967186213270a9409740914061a597a387a38273527381732173a073a653765391436352a3715371437170313270 box27686_26_gram1761_run0_eq (box27686_26_gram1761_run32_eq)

def box27686_26_gram1761 : Tree 12 := .close 38 0x2165527321736182826186b996b861a598a396a3a98382738173a6536352967186213270a9409740914061a597a387a38273527381732173a073a653765391436352a3715371437170313270
private theorem box27686_26_gram1761_checked : box27686_26_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1760_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1761_run (by decide +kernel)

private def box27686_26_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1760_right.bind (run row27686Orientation.signs 32 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b57382735273817321736352967184718741a62186213270a940b39861a598a397a387a382a390a38493a983b783a2738273527381732173a073a653765391436352a37163715371437170313270))).map Grid.toRows)
private def box27686_26_gram1762_run0 : Option (Grid 12) := box27686_26_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1762_run0_eq : (box27686_26_gram1760_right.bind (run row27686Orientation.signs 32 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b57382735273817321736352967184718741a62186213270a940b39861a598a397a387a382a390a38493a983b783a2738273527381732173a073a653765391436352a37163715371437170313270)) = box27686_26_gram1762_run0 := by decide +kernel

private def box27686_26_gram1762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1762_run0.bind (run row27686Orientation.signs 32 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b573827352738173217363529671))).map Grid.toRows)
private def box27686_26_gram1762_run32 : Option (Grid 12) := box27686_26_gram1762_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1762_run32_eq : (box27686_26_gram1762_run0.bind (run row27686Orientation.signs 32 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b573827352738173217363529671)) = box27686_26_gram1762_run32 := by decide +kernel

private def box27686_26_gram1762_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1762_run32.bind (run row27686Orientation.signs 4 0x76b3b763b7537682))).map Grid.toRows)
private def box27686_26_gram1762_run64 : Option (Grid 12) := box27686_26_gram1762_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1762_run64_eq : (box27686_26_gram1762_run32.bind (run row27686Orientation.signs 4 0x76b3b763b7537682)) = box27686_26_gram1762_run64 := by decide +kernel

private theorem box27686_26_gram1762_run : box27686_26_gram1760_right.bind (run row27686Orientation.signs 68 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b57382735273817321736352967184718741a62186213270a940b39861a598a397a387a382a390a38493a983b783a2738273527381732173a073a653765391436352a37163715371437170313270) = box27686_26_gram1762_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b57382735273817321736352967184718741a62186213270a940b39861a598a397a387a382a390a38493a983b783a2738273527381732173a073a653765391436352a37163715371437170313270 box27686_26_gram1762_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b573827352738173217363529671 box27686_26_gram1762_run32_eq (box27686_26_gram1762_run64_eq))

def box27686_26_gram1762 : Tree 12 := .close 68 0x76b3b763b7537682b762b562635287327632b7817681b281b5718261862186b963b996b8b398b19861a5b265b184917498a396a3b193b7839783b57382735273817321736352967184718741a62186213270a940b39861a598a397a387a382a390a38493a983b783a2738273527381732173a073a653765391436352a37163715371437170313270
private theorem box27686_26_gram1762_checked : box27686_26_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1760_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1762_run (by decide +kernel)

def box27686_26_gram1760 : Tree 12 := .split 41 0xb3988741a940984090a35273817380736372847187413270a94090a38493a98381738471a05170515031a940984087a3a0738073507384715371a341403184a7a67587a387a175a1a471a371637143717031 3 7 (26002963141404) box27686_26_gram1761 box27686_26_gram1762
private theorem box27686_26_gram1760_checked : box27686_26_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1758_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1760_run box27686_26_gram1760_left_eq box27686_26_gram1760_right_eq box27686_26_gram1761_checked box27686_26_gram1762_checked

def box27686_26_gram1758 : Tree 12 := .split 0 0x0 1 7 (-84002507784966) box27686_26_gram1759 box27686_26_gram1760
private theorem box27686_26_gram1758_checked : box27686_26_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1757_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1758_run box27686_26_gram1758_left_eq box27686_26_gram1758_right_eq box27686_26_gram1759_checked box27686_26_gram1760_checked

private def box27686_26_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1757_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_26_gram1763_run0 : Option (Grid 12) := box27686_26_gram1763_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1763_run0_eq : (box27686_26_gram1757_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_26_gram1763_run0 := by decide +kernel

private theorem box27686_26_gram1763_run : box27686_26_gram1757_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_26_gram1763_run0 :=
  box27686_26_gram1763_run0_eq

private def box27686_26_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1763_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1763_left : Option (Grid 12) := box27686_26_gram1763_leftRows.map Grid.ofRows
private theorem box27686_26_gram1763_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1763_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1763_left := by decide +kernel

private def box27686_26_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1763_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1763_right : Option (Grid 12) := box27686_26_gram1763_rightRows.map Grid.ofRows
private theorem box27686_26_gram1763_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1763_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1763_right := by decide +kernel

private def box27686_26_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1763_left.bind (run row27686Orientation.signs 25 0x87939840974084a787a380a38493a0738073a34197314031a9409810a67587a3a0738073914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_26_gram1764_run0 : Option (Grid 12) := box27686_26_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1764_run0_eq : (box27686_26_gram1763_left.bind (run row27686Orientation.signs 25 0x87939840974084a787a380a38493a0738073a34197314031a9409810a67587a3a0738073914375a1a471a371637143717031)) = box27686_26_gram1764_run0 := by decide +kernel

private theorem box27686_26_gram1764_run : box27686_26_gram1763_left.bind (run row27686Orientation.signs 25 0x87939840974084a787a380a38493a0738073a34197314031a9409810a67587a3a0738073914375a1a471a371637143717031) = box27686_26_gram1764_run0 :=
  box27686_26_gram1764_run0_eq

private def box27686_26_gram1764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1764_run0 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1764_left : Option (Grid 12) := box27686_26_gram1764_leftRows.map Grid.ofRows
private theorem box27686_26_gram1764_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1764_run0 0 0 3 7 (26002963141404) false = box27686_26_gram1764_left := by decide +kernel

private def box27686_26_gram1764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1764_run0 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1764_right : Option (Grid 12) := box27686_26_gram1764_rightRows.map Grid.ofRows
private theorem box27686_26_gram1764_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1764_run0 0 0 3 7 (26002963141404) true = box27686_26_gram1764_right := by decide +kernel

private def box27686_26_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1764_left.bind (run row27686Orientation.signs 32 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b7927692635292a0a9409740b398b79487a392a390a38793a98397839873a27352732173a0736372a34140313270a940974087a390a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_26_gram1765_run0 : Option (Grid 12) := box27686_26_gram1765_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1765_run0_eq : (box27686_26_gram1764_left.bind (run row27686Orientation.signs 32 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b7927692635292a0a9409740b398b79487a392a390a38793a98397839873a27352732173a0736372a34140313270a940974087a390a3a983a073a371537143717031)) = box27686_26_gram1765_run0 := by decide +kernel

private def box27686_26_gram1765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1765_run0.bind (run row27686Orientation.signs 32 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b792))).map Grid.toRows)
private def box27686_26_gram1765_run32 : Option (Grid 12) := box27686_26_gram1765_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1765_run32_eq : (box27686_26_gram1765_run0.bind (run row27686Orientation.signs 32 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b792)) = box27686_26_gram1765_run32 := by decide +kernel

private def box27686_26_gram1765_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1765_run32.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_26_gram1765_run64 : Option (Grid 12) := box27686_26_gram1765_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1765_run64_eq : (box27686_26_gram1765_run32.bind (run row27686Orientation.signs 1 0xb753)) = box27686_26_gram1765_run64 := by decide +kernel

private theorem box27686_26_gram1765_run : box27686_26_gram1764_left.bind (run row27686Orientation.signs 65 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b7927692635292a0a9409740b398b79487a392a390a38793a98397839873a27352732173a0736372a34140313270a940974087a390a3a983a073a371537143717031) = box27686_26_gram1765_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b7927692635292a0a9409740b398b79487a392a390a38793a98397839873a27352732173a0736372a34140313270a940974087a390a3a983a073a371537143717031 box27686_26_gram1765_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b792 box27686_26_gram1765_run32_eq (box27686_26_gram1765_run64_eq))

def box27686_26_gram1765 : Tree 12 := .close 65 0xb753b382b562b732826186b996b8b7a8b2a852b661a5b26596a3b2a3b5738273ba92b7929671a6218621b39861a5b265b794879397839873b57382738173a653b7927692635292a0a9409740b398b79487a392a390a38793a98397839873a27352732173a0736372a34140313270a940974087a390a3a983a073a371537143717031
private theorem box27686_26_gram1765_checked : box27686_26_gram1765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1764_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1765_run (by decide +kernel)

private def box27686_26_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1764_right.bind (run row27686Orientation.signs 32 0x956296b852b6b2a3b573b792ba81862186b9b398b19861a5b26596a3b19381939873b5738273a653b79296726352957192a0a94097409140b398b79492a390a3879397839873a2735273637240313270a940974087a390a3a98398732173a0739143a37163715371437170313270))).map Grid.toRows)
private def box27686_26_gram1766_run0 : Option (Grid 12) := box27686_26_gram1766_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1766_run0_eq : (box27686_26_gram1764_right.bind (run row27686Orientation.signs 32 0x956296b852b6b2a3b573b792ba81862186b9b398b19861a5b26596a3b19381939873b5738273a653b79296726352957192a0a94097409140b398b79492a390a3879397839873a2735273637240313270a940974087a390a3a98398732173a0739143a37163715371437170313270)) = box27686_26_gram1766_run0 := by decide +kernel

private def box27686_26_gram1766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1766_run0.bind (run row27686Orientation.signs 23 0x956296b852b6b2a3b573b792ba81862186b9b398b19861a5b26596a3b19381939873b5738273a653b79296726352))).map Grid.toRows)
private def box27686_26_gram1766_run32 : Option (Grid 12) := box27686_26_gram1766_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1766_run32_eq : (box27686_26_gram1766_run0.bind (run row27686Orientation.signs 23 0x956296b852b6b2a3b573b792ba81862186b9b398b19861a5b26596a3b19381939873b5738273a653b79296726352)) = box27686_26_gram1766_run32 := by decide +kernel

private theorem box27686_26_gram1766_run : box27686_26_gram1764_right.bind (run row27686Orientation.signs 55 0x956296b852b6b2a3b573b792ba81862186b9b398b19861a5b26596a3b19381939873b5738273a653b79296726352957192a0a94097409140b398b79492a390a3879397839873a2735273637240313270a940974087a390a3a98398732173a0739143a37163715371437170313270) = box27686_26_gram1766_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x956296b852b6b2a3b573b792ba81862186b9b398b19861a5b26596a3b19381939873b5738273a653b79296726352957192a0a94097409140b398b79492a390a3879397839873a2735273637240313270a940974087a390a3a98398732173a0739143a37163715371437170313270 box27686_26_gram1766_run0_eq (box27686_26_gram1766_run32_eq)

def box27686_26_gram1766 : Tree 12 := .close 55 0x956296b852b6b2a3b573b792ba81862186b9b398b19861a5b26596a3b19381939873b5738273a653b79296726352957192a0a94097409140b398b79492a390a3879397839873a2735273637240313270a940974087a390a3a98398732173a0739143a37163715371437170313270
private theorem box27686_26_gram1766_checked : box27686_26_gram1766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1764_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1766_run (by decide +kernel)

def box27686_26_gram1764 : Tree 12 := .split 25 0x87939840974084a787a380a38493a0738073a34197314031a9409810a67587a3a0738073914375a1a471a371637143717031 3 7 (26002963141404) box27686_26_gram1765 box27686_26_gram1766
private theorem box27686_26_gram1764_checked : box27686_26_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1763_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1764_run box27686_26_gram1764_left_eq box27686_26_gram1764_right_eq box27686_26_gram1765_checked box27686_26_gram1766_checked

private def box27686_26_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1763_right.bind (run row27686Orientation.signs 12 0x984084a78073a34197314031914387a175a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1767_run0 : Option (Grid 12) := box27686_26_gram1767_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1767_run0_eq : (box27686_26_gram1763_right.bind (run row27686Orientation.signs 12 0x984084a78073a34197314031914387a175a1a47143717031)) = box27686_26_gram1767_run0 := by decide +kernel

private theorem box27686_26_gram1767_run : box27686_26_gram1763_right.bind (run row27686Orientation.signs 12 0x984084a78073a34197314031914387a175a1a47143717031) = box27686_26_gram1767_run0 :=
  box27686_26_gram1767_run0_eq

private def box27686_26_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1767_run0 0 0 3 7 (26002963141404) false).map Grid.toRows)
private def box27686_26_gram1767_left : Option (Grid 12) := box27686_26_gram1767_leftRows.map Grid.ofRows
private theorem box27686_26_gram1767_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1767_run0 0 0 3 7 (26002963141404) false = box27686_26_gram1767_left := by decide +kernel

private def box27686_26_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1767_run0 0 0 3 7 (26002963141404) true).map Grid.toRows)
private def box27686_26_gram1767_right : Option (Grid 12) := box27686_26_gram1767_rightRows.map Grid.ofRows
private theorem box27686_26_gram1767_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1767_run0 0 0 3 7 (26002963141404) true = box27686_26_gram1767_right := by decide +kernel

private def box27686_26_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1767_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a59873817387a19671a621862176219740914061a582738173769282a19671a62192a061a597a387a392a390a3a983a2732173a65376536352a3413270a9409840974084a787a380a384935273a073807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1768_run0 : Option (Grid 12) := box27686_26_gram1768_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1768_run0_eq : (box27686_26_gram1767_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a59873817387a19671a621862176219740914061a582738173769282a19671a62192a061a597a387a392a390a3a983a2732173a65376536352a3413270a9409840974084a787a380a384935273a073807391436372a3715371437170313270)) = box27686_26_gram1768_run0 := by decide +kernel

private def box27686_26_gram1768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1768_run0.bind (run row27686Orientation.signs 23 0x96b898b696718621762186b996b861a59873817387a19671a621862176219740914061a582738173769282a19671))).map Grid.toRows)
private def box27686_26_gram1768_run32 : Option (Grid 12) := box27686_26_gram1768_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1768_run32_eq : (box27686_26_gram1768_run0.bind (run row27686Orientation.signs 23 0x96b898b696718621762186b996b861a59873817387a19671a621862176219740914061a582738173769282a19671)) = box27686_26_gram1768_run32 := by decide +kernel

private theorem box27686_26_gram1768_run : box27686_26_gram1767_left.bind (run row27686Orientation.signs 55 0x96b898b696718621762186b996b861a59873817387a19671a621862176219740914061a582738173769282a19671a62192a061a597a387a392a390a3a983a2732173a65376536352a3413270a9409840974084a787a380a384935273a073807391436372a3715371437170313270) = box27686_26_gram1768_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x96b898b696718621762186b996b861a59873817387a19671a621862176219740914061a582738173769282a19671a62192a061a597a387a392a390a3a983a2732173a65376536352a3413270a9409840974084a787a380a384935273a073807391436372a3715371437170313270 box27686_26_gram1768_run0_eq (box27686_26_gram1768_run32_eq)

def box27686_26_gram1768 : Tree 12 := .close 55 0x96b898b696718621762186b996b861a59873817387a19671a621862176219740914061a582738173769282a19671a62192a061a597a387a392a390a3a983a2732173a65376536352a3413270a9409840974084a787a380a384935273a073807391436372a3715371437170313270
private theorem box27686_26_gram1768_checked : box27686_26_gram1768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1767_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1768_run (by decide +kernel)

private def box27686_26_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1767_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a38261828261a62186b996b861a5819398739671a62186217621974061a58273817376928741a621914061a592a390a38493a9839783a27381732173a65363528471403192a03270a9409840974084a787a380a384935273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1769_run0 : Option (Grid 12) := box27686_26_gram1769_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1769_run0_eq : (box27686_26_gram1767_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a38261828261a62186b996b861a5819398739671a62186217621974061a58273817376928741a621914061a592a390a38493a9839783a27381732173a65363528471403192a03270a9409840974084a787a380a384935273a07391436372a3715371437170313270)) = box27686_26_gram1769_run0 := by decide +kernel

private def box27686_26_gram1769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1769_run0.bind (run row27686Orientation.signs 24 0x218661a5216582a3a38261828261a62186b996b861a5819398739671a62186217621974061a58273817376928741a621))).map Grid.toRows)
private def box27686_26_gram1769_run32 : Option (Grid 12) := box27686_26_gram1769_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1769_run32_eq : (box27686_26_gram1769_run0.bind (run row27686Orientation.signs 24 0x218661a5216582a3a38261828261a62186b996b861a5819398739671a62186217621974061a58273817376928741a621)) = box27686_26_gram1769_run32 := by decide +kernel

private theorem box27686_26_gram1769_run : box27686_26_gram1767_right.bind (run row27686Orientation.signs 56 0x218661a5216582a3a38261828261a62186b996b861a5819398739671a62186217621974061a58273817376928741a621914061a592a390a38493a9839783a27381732173a65363528471403192a03270a9409840974084a787a380a384935273a07391436372a3715371437170313270) = box27686_26_gram1769_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x218661a5216582a3a38261828261a62186b996b861a5819398739671a62186217621974061a58273817376928741a621914061a592a390a38493a9839783a27381732173a65363528471403192a03270a9409840974084a787a380a384935273a07391436372a3715371437170313270 box27686_26_gram1769_run0_eq (box27686_26_gram1769_run32_eq)

def box27686_26_gram1769 : Tree 12 := .close 56 0x218661a5216582a3a38261828261a62186b996b861a5819398739671a62186217621974061a58273817376928741a621914061a592a390a38493a9839783a27381732173a65363528471403192a03270a9409840974084a787a380a384935273a07391436372a3715371437170313270
private theorem box27686_26_gram1769_checked : box27686_26_gram1769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1767_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1769_run (by decide +kernel)

def box27686_26_gram1767 : Tree 12 := .split 12 0x984084a78073a34197314031914387a175a1a47143717031 3 7 (26002963141404) box27686_26_gram1768 box27686_26_gram1769
private theorem box27686_26_gram1767_checked : box27686_26_gram1767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1763_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1767_run box27686_26_gram1767_left_eq box27686_26_gram1767_right_eq box27686_26_gram1768_checked box27686_26_gram1769_checked

def box27686_26_gram1763 : Tree 12 := .split 2 0x87a3a341 1 7 (-84002507784966) box27686_26_gram1764 box27686_26_gram1767
private theorem box27686_26_gram1763_checked : box27686_26_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1757_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1763_run box27686_26_gram1763_left_eq box27686_26_gram1763_right_eq box27686_26_gram1764_checked box27686_26_gram1767_checked

def box27686_26_gram1757 : Tree 12 := .split 3 0x923043713270 1 10 (129547090978453) box27686_26_gram1758 box27686_26_gram1763
theorem box27686_26_gram1757_checked : box27686_26_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1756_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1757_run box27686_26_gram1757_left_eq box27686_26_gram1757_right_eq box27686_26_gram1758_checked box27686_26_gram1763_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
