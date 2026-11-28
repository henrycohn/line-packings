module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1893_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_27_gram1894_run0 : Option (Grid 12) := box27686_27_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1894_run0_eq : (box27686_27_gram1893_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_27_gram1894_run0 := by decide +kernel

private theorem box27686_27_gram1894_run : box27686_27_gram1893_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_27_gram1894_run0 :=
  box27686_27_gram1894_run0_eq

private def box27686_27_gram1894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1894_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram1894_left : Option (Grid 12) := box27686_27_gram1894_leftRows.map Grid.ofRows
private theorem box27686_27_gram1894_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1894_run0 0 0 1 10 (152481891742644) false = box27686_27_gram1894_left := by decide +kernel

private def box27686_27_gram1894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1894_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram1894_right : Option (Grid 12) := box27686_27_gram1894_rightRows.map Grid.ofRows
private theorem box27686_27_gram1894_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1894_run0 0 0 1 10 (152481891742644) true = box27686_27_gram1894_right := by decide +kernel

private def box27686_27_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1894_left.bind (run row27686Orientation.signs 7 0x914343a787a3a34143a787a1a471))).map Grid.toRows)
private def box27686_27_gram1895_run0 : Option (Grid 12) := box27686_27_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1895_run0_eq : (box27686_27_gram1894_left.bind (run row27686Orientation.signs 7 0x914343a787a3a34143a787a1a471)) = box27686_27_gram1895_run0 := by decide +kernel

private theorem box27686_27_gram1895_run : box27686_27_gram1894_left.bind (run row27686Orientation.signs 7 0x914343a787a3a34143a787a1a471) = box27686_27_gram1895_run0 :=
  box27686_27_gram1895_run0_eq

private def box27686_27_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1895_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1895_left : Option (Grid 12) := box27686_27_gram1895_leftRows.map Grid.ofRows
private theorem box27686_27_gram1895_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1895_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1895_left := by decide +kernel

private def box27686_27_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1895_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1895_right : Option (Grid 12) := box27686_27_gram1895_rightRows.map Grid.ofRows
private theorem box27686_27_gram1895_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1895_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1895_right := by decide +kernel

private def box27686_27_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1895_left.bind (run row27686Orientation.signs 14 0x9840849384719840403184a780735073914375a1a471437197317031))).map Grid.toRows)
private def box27686_27_gram1896_run0 : Option (Grid 12) := box27686_27_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1896_run0_eq : (box27686_27_gram1895_left.bind (run row27686Orientation.signs 14 0x9840849384719840403184a780735073914375a1a471437197317031)) = box27686_27_gram1896_run0 := by decide +kernel

private theorem box27686_27_gram1896_run : box27686_27_gram1895_left.bind (run row27686Orientation.signs 14 0x9840849384719840403184a780735073914375a1a471437197317031) = box27686_27_gram1896_run0 :=
  box27686_27_gram1896_run0_eq

private def box27686_27_gram1896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1896_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram1896_left : Option (Grid 12) := box27686_27_gram1896_leftRows.map Grid.ofRows
private theorem box27686_27_gram1896_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1896_run0 0 0 3 7 (26419243361390) false = box27686_27_gram1896_left := by decide +kernel

private def box27686_27_gram1896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1896_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram1896_right : Option (Grid 12) := box27686_27_gram1896_rightRows.map Grid.ofRows
private theorem box27686_27_gram1896_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1896_run0 0 0 3 7 (26419243361390) true = box27686_27_gram1896_right := by decide +kernel

private def box27686_27_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1896_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a62186217621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a62161a5a621a94061a5a653635287a3a27352732173a0736372a3414031327091435371437197317031))).map Grid.toRows)
private def box27686_27_gram1897_run0 : Option (Grid 12) := box27686_27_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1897_run0_eq : (box27686_27_gram1896_left.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a59671a62186217621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a62161a5a621a94061a5a653635287a3a27352732173a0736372a3414031327091435371437197317031)) = box27686_27_gram1897_run0 := by decide +kernel

private def box27686_27_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1897_run0.bind (run row27686Orientation.signs 16 0x81628691826186b996b898b661a59671a62186217621974086b961a590a38193))).map Grid.toRows)
private def box27686_27_gram1897_run32 : Option (Grid 12) := box27686_27_gram1897_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1897_run32_eq : (box27686_27_gram1897_run0.bind (run row27686Orientation.signs 16 0x81628691826186b996b898b661a59671a62186217621974086b961a590a38193)) = box27686_27_gram1897_run32 := by decide +kernel

private theorem box27686_27_gram1897_run : box27686_27_gram1896_left.bind (run row27686Orientation.signs 48 0x81628691826186b996b898b661a59671a62186217621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a62161a5a621a94061a5a653635287a3a27352732173a0736372a3414031327091435371437197317031) = box27686_27_gram1897_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x81628691826186b996b898b661a59671a62186217621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a62161a5a621a94061a5a653635287a3a27352732173a0736372a3414031327091435371437197317031 box27686_27_gram1897_run0_eq (box27686_27_gram1897_run32_eq)

def box27686_27_gram1897 : Tree 12 := .close 48 0x81628691826186b996b898b661a59671a62186217621974086b961a590a38193987382739671a6217621a9409740914061a590a376a2a62161a5a621a94061a5a653635287a3a27352732173a0736372a3414031327091435371437197317031
private theorem box27686_27_gram1897_checked : box27686_27_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1896_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1897_run (by decide +kernel)

private def box27686_27_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1896_right.bind (run row27686Orientation.signs 12 0xa940217340313270a0739143637263715371437170313270))).map Grid.toRows)
private def box27686_27_gram1898_run0 : Option (Grid 12) := box27686_27_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1898_run0_eq : (box27686_27_gram1896_right.bind (run row27686Orientation.signs 12 0xa940217340313270a0739143637263715371437170313270)) = box27686_27_gram1898_run0 := by decide +kernel

private theorem box27686_27_gram1898_run : box27686_27_gram1896_right.bind (run row27686Orientation.signs 12 0xa940217340313270a0739143637263715371437170313270) = box27686_27_gram1898_run0 :=
  box27686_27_gram1898_run0_eq

private def box27686_27_gram1898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1898_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram1898_left : Option (Grid 12) := box27686_27_gram1898_leftRows.map Grid.ofRows
private theorem box27686_27_gram1898_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1898_run0 0 0 1 10 (146834082333351) false = box27686_27_gram1898_left := by decide +kernel

private def box27686_27_gram1898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1898_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram1898_right : Option (Grid 12) := box27686_27_gram1898_rightRows.map Grid.ofRows
private theorem box27686_27_gram1898_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1898_run0 0 0 1 10 (146834082333351) true = box27686_27_gram1898_right := by decide +kernel

private def box27686_27_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1898_left.bind (run row27686Orientation.signs 32 0x97617690762060a996b861a596a390a3987363526052a0515031a6218621a940974086b961a597a387a396a390a38193a983987382735273a073a653967263525371a341a94097409140a67587a392a390a3a983a2735273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_27_gram1899_run0 : Option (Grid 12) := box27686_27_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1899_run0_eq : (box27686_27_gram1898_left.bind (run row27686Orientation.signs 32 0x97617690762060a996b861a596a390a3987363526052a0515031a6218621a940974086b961a597a387a396a390a38193a983987382735273a073a653967263525371a341a94097409140a67587a392a390a3a983a2735273a07375a1a471a371a341)) = box27686_27_gram1899_run0 := by decide +kernel

private def box27686_27_gram1899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1899_run0.bind (run row27686Orientation.signs 17 0x97617690762060a996b861a596a390a3987363526052a0515031a6218621a9409740))).map Grid.toRows)
private def box27686_27_gram1899_run32 : Option (Grid 12) := box27686_27_gram1899_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1899_run32_eq : (box27686_27_gram1899_run0.bind (run row27686Orientation.signs 17 0x97617690762060a996b861a596a390a3987363526052a0515031a6218621a9409740)) = box27686_27_gram1899_run32 := by decide +kernel

private theorem box27686_27_gram1899_run : box27686_27_gram1898_left.bind (run row27686Orientation.signs 49 0x97617690762060a996b861a596a390a3987363526052a0515031a6218621a940974086b961a597a387a396a390a38193a983987382735273a073a653967263525371a341a94097409140a67587a392a390a3a983a2735273a07375a1a471a371a341) = box27686_27_gram1899_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x97617690762060a996b861a596a390a3987363526052a0515031a6218621a940974086b961a597a387a396a390a38193a983987382735273a073a653967263525371a341a94097409140a67587a392a390a3a983a2735273a07375a1a471a371a341 box27686_27_gram1899_run0_eq (box27686_27_gram1899_run32_eq)

def box27686_27_gram1899 : Tree 12 := .close 49 0x97617690762060a996b861a596a390a3987363526052a0515031a6218621a940974086b961a597a387a396a390a38193a983987382735273a073a653967263525371a341a94097409140a67587a392a390a3a983a2735273a07375a1a471a371a341
private theorem box27686_27_gram1899_checked : box27686_27_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1898_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1899_run (by decide +kernel)

private def box27686_27_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1898_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621974086b961a596a390a3819398738273914363529671a621a9409740914043a761a587a390a3a2735273a073a653765363525371a3414031a94043a7a6755273a07375a1a471a341))).map Grid.toRows)
private def box27686_27_gram1900_run0 : Option (Grid 12) := box27686_27_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1900_run0_eq : (box27686_27_gram1898_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621974086b961a596a390a3819398738273914363529671a621a9409740914043a761a587a390a3a2735273a073a653765363525371a3414031a94043a7a6755273a07375a1a471a341)) = box27686_27_gram1900_run0 := by decide +kernel

private def box27686_27_gram1900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1900_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b661a59671a62186217621974086b961a596a3))).map Grid.toRows)
private def box27686_27_gram1900_run32 : Option (Grid 12) := box27686_27_gram1900_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1900_run32_eq : (box27686_27_gram1900_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b661a59671a62186217621974086b961a596a3)) = box27686_27_gram1900_run32 := by decide +kernel

private theorem box27686_27_gram1900_run : box27686_27_gram1898_right.bind (run row27686Orientation.signs 45 0x862186b996b898b661a59671a62186217621974086b961a596a390a3819398738273914363529671a621a9409740914043a761a587a390a3a2735273a073a653765363525371a3414031a94043a7a6755273a07375a1a471a341) = box27686_27_gram1900_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862186b996b898b661a59671a62186217621974086b961a596a390a3819398738273914363529671a621a9409740914043a761a587a390a3a2735273a073a653765363525371a3414031a94043a7a6755273a07375a1a471a341 box27686_27_gram1900_run0_eq (box27686_27_gram1900_run32_eq)

def box27686_27_gram1900 : Tree 12 := .close 45 0x862186b996b898b661a59671a62186217621974086b961a596a390a3819398738273914363529671a621a9409740914043a761a587a390a3a2735273a073a653765363525371a3414031a94043a7a6755273a07375a1a471a341
private theorem box27686_27_gram1900_checked : box27686_27_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1898_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1900_run (by decide +kernel)

def box27686_27_gram1898 : Tree 12 := .split 12 0xa940217340313270a0739143637263715371437170313270 1 10 (146834082333351) box27686_27_gram1899 box27686_27_gram1900
private theorem box27686_27_gram1898_checked : box27686_27_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1896_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1898_run box27686_27_gram1898_left_eq box27686_27_gram1898_right_eq box27686_27_gram1899_checked box27686_27_gram1900_checked

def box27686_27_gram1896 : Tree 12 := .split 14 0x9840849384719840403184a780735073914375a1a471437197317031 3 7 (26419243361390) box27686_27_gram1897 box27686_27_gram1898
private theorem box27686_27_gram1896_checked : box27686_27_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1895_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1896_run box27686_27_gram1896_left_eq box27686_27_gram1896_right_eq box27686_27_gram1897_checked box27686_27_gram1898_checked

private def box27686_27_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1895_right.bind (run row27686Orientation.signs 12 0x8471984087a3a341403184a7807387a175a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1901_run0 : Option (Grid 12) := box27686_27_gram1901_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1901_run0_eq : (box27686_27_gram1895_right.bind (run row27686Orientation.signs 12 0x8471984087a3a341403184a7807387a175a1a47143717031)) = box27686_27_gram1901_run0 := by decide +kernel

private theorem box27686_27_gram1901_run : box27686_27_gram1895_right.bind (run row27686Orientation.signs 12 0x8471984087a3a341403184a7807387a175a1a47143717031) = box27686_27_gram1901_run0 :=
  box27686_27_gram1901_run0_eq

private def box27686_27_gram1901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1901_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram1901_left : Option (Grid 12) := box27686_27_gram1901_leftRows.map Grid.ofRows
private theorem box27686_27_gram1901_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1901_run0 0 0 3 7 (26419243361390) false = box27686_27_gram1901_left := by decide +kernel

private def box27686_27_gram1901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1901_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram1901_right : Option (Grid 12) := box27686_27_gram1901_rightRows.map Grid.ofRows
private theorem box27686_27_gram1901_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1901_run0 0 0 3 7 (26419243361390) true = box27686_27_gram1901_right := by decide +kernel

private def box27686_27_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1901_left.bind (run row27686Orientation.signs 32 0x7693968398737692637297627691914086b996b898b661a592a39671a62186217621974086b961a590a3987381739671a62176216321a9409740914061a58273914376924031a621974043a761a587a392a390a3a2732173a653635282a1a341973192a03270a9409840849352732173a0738073914363725371437170313270))).map Grid.toRows)
private def box27686_27_gram1902_run0 : Option (Grid 12) := box27686_27_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1902_run0_eq : (box27686_27_gram1901_left.bind (run row27686Orientation.signs 32 0x7693968398737692637297627691914086b996b898b661a592a39671a62186217621974086b961a590a3987381739671a62176216321a9409740914061a58273914376924031a621974043a761a587a392a390a3a2732173a653635282a1a341973192a03270a9409840849352732173a0738073914363725371437170313270)) = box27686_27_gram1902_run0 := by decide +kernel

private def box27686_27_gram1902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1902_run0.bind (run row27686Orientation.signs 32 0x7693968398737692637297627691914086b996b898b661a592a39671a62186217621974086b961a590a3987381739671a62176216321a9409740914061a58273))).map Grid.toRows)
private def box27686_27_gram1902_run32 : Option (Grid 12) := box27686_27_gram1902_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1902_run32_eq : (box27686_27_gram1902_run0.bind (run row27686Orientation.signs 32 0x7693968398737692637297627691914086b996b898b661a592a39671a62186217621974086b961a590a3987381739671a62176216321a9409740914061a58273)) = box27686_27_gram1902_run32 := by decide +kernel

private theorem box27686_27_gram1902_run : box27686_27_gram1901_left.bind (run row27686Orientation.signs 64 0x7693968398737692637297627691914086b996b898b661a592a39671a62186217621974086b961a590a3987381739671a62176216321a9409740914061a58273914376924031a621974043a761a587a392a390a3a2732173a653635282a1a341973192a03270a9409840849352732173a0738073914363725371437170313270) = box27686_27_gram1902_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x7693968398737692637297627691914086b996b898b661a592a39671a62186217621974086b961a590a3987381739671a62176216321a9409740914061a58273914376924031a621974043a761a587a392a390a3a2732173a653635282a1a341973192a03270a9409840849352732173a0738073914363725371437170313270 box27686_27_gram1902_run0_eq (box27686_27_gram1902_run32_eq)

def box27686_27_gram1902 : Tree 12 := .close 64 0x7693968398737692637297627691914086b996b898b661a592a39671a62186217621974086b961a590a3987381739671a62176216321a9409740914061a58273914376924031a621974043a761a587a392a390a3a2732173a653635282a1a341973192a03270a9409840849352732173a0738073914363725371437170313270
private theorem box27686_27_gram1902_checked : box27686_27_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1901_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1902_run (by decide +kernel)

private def box27686_27_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1901_right.bind (run row27686Orientation.signs 32 0x968398636372769186b996b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a590a3769282a19731a62192a0a94061a592a390a3a27382732173a6539143635240313270a940984043a787a384935273a073807363726371537170313270))).map Grid.toRows)
private def box27686_27_gram1903_run0 : Option (Grid 12) := box27686_27_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1903_run0_eq : (box27686_27_gram1901_right.bind (run row27686Orientation.signs 32 0x968398636372769186b996b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a590a3769282a19731a62192a0a94061a592a390a3a27382732173a6539143635240313270a940984043a787a384935273a073807363726371537170313270)) = box27686_27_gram1903_run0 := by decide +kernel

private def box27686_27_gram1903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1903_run0.bind (run row27686Orientation.signs 22 0x968398636372769186b996b898b661a59671a6218621762186b961a58193987396719731a621762197409140))).map Grid.toRows)
private def box27686_27_gram1903_run32 : Option (Grid 12) := box27686_27_gram1903_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1903_run32_eq : (box27686_27_gram1903_run0.bind (run row27686Orientation.signs 22 0x968398636372769186b996b898b661a59671a6218621762186b961a58193987396719731a621762197409140)) = box27686_27_gram1903_run32 := by decide +kernel

private theorem box27686_27_gram1903_run : box27686_27_gram1901_right.bind (run row27686Orientation.signs 54 0x968398636372769186b996b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a590a3769282a19731a62192a0a94061a592a390a3a27382732173a6539143635240313270a940984043a787a384935273a073807363726371537170313270) = box27686_27_gram1903_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x968398636372769186b996b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a590a3769282a19731a62192a0a94061a592a390a3a27382732173a6539143635240313270a940984043a787a384935273a073807363726371537170313270 box27686_27_gram1903_run0_eq (box27686_27_gram1903_run32_eq)

def box27686_27_gram1903 : Tree 12 := .close 54 0x968398636372769186b996b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a590a3769282a19731a62192a0a94061a592a390a3a27382732173a6539143635240313270a940984043a787a384935273a073807363726371537170313270
private theorem box27686_27_gram1903_checked : box27686_27_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1901_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1903_run (by decide +kernel)

def box27686_27_gram1901 : Tree 12 := .split 12 0x8471984087a3a341403184a7807387a175a1a47143717031 3 7 (26419243361390) box27686_27_gram1902 box27686_27_gram1903
private theorem box27686_27_gram1901_checked : box27686_27_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1895_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1901_run box27686_27_gram1901_left_eq box27686_27_gram1901_right_eq box27686_27_gram1902_checked box27686_27_gram1903_checked

def box27686_27_gram1895 : Tree 12 := .split 7 0x914343a787a3a34143a787a1a471 1 7 (-84162388267941) box27686_27_gram1896 box27686_27_gram1901
private theorem box27686_27_gram1895_checked : box27686_27_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1894_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1895_run box27686_27_gram1895_left_eq box27686_27_gram1895_right_eq box27686_27_gram1896_checked box27686_27_gram1901_checked

private def box27686_27_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1894_right.bind (run row27686Orientation.signs 17 0xa341a031403143a787a3a34143a7a34143a7a34143a7a34184a787a387a1a471a341))).map Grid.toRows)
private def box27686_27_gram1904_run0 : Option (Grid 12) := box27686_27_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1904_run0_eq : (box27686_27_gram1894_right.bind (run row27686Orientation.signs 17 0xa341a031403143a787a3a34143a7a34143a7a34143a7a34184a787a387a1a471a341)) = box27686_27_gram1904_run0 := by decide +kernel

private theorem box27686_27_gram1904_run : box27686_27_gram1894_right.bind (run row27686Orientation.signs 17 0xa341a031403143a787a3a34143a7a34143a7a34143a7a34184a787a387a1a471a341) = box27686_27_gram1904_run0 :=
  box27686_27_gram1904_run0_eq

private def box27686_27_gram1904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1904_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1904_left : Option (Grid 12) := box27686_27_gram1904_leftRows.map Grid.ofRows
private theorem box27686_27_gram1904_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1904_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1904_left := by decide +kernel

private def box27686_27_gram1904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1904_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1904_right : Option (Grid 12) := box27686_27_gram1904_rightRows.map Grid.ofRows
private theorem box27686_27_gram1904_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1904_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1904_right := by decide +kernel

private def box27686_27_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1904_left.bind (run row27686Orientation.signs 13 0xa3414031a940984043a7a675a073807375a1a471847197317031))).map Grid.toRows)
private def box27686_27_gram1905_run0 : Option (Grid 12) := box27686_27_gram1905_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1905_run0_eq : (box27686_27_gram1904_left.bind (run row27686Orientation.signs 13 0xa3414031a940984043a7a675a073807375a1a471847197317031)) = box27686_27_gram1905_run0 := by decide +kernel

private theorem box27686_27_gram1905_run : box27686_27_gram1904_left.bind (run row27686Orientation.signs 13 0xa3414031a940984043a7a675a073807375a1a471847197317031) = box27686_27_gram1905_run0 :=
  box27686_27_gram1905_run0_eq

private def box27686_27_gram1905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1905_run0 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram1905_left : Option (Grid 12) := box27686_27_gram1905_leftRows.map Grid.ofRows
private theorem box27686_27_gram1905_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1905_run0 0 0 3 7 (26419243361390) false = box27686_27_gram1905_left := by decide +kernel

private def box27686_27_gram1905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1905_run0 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram1905_right : Option (Grid 12) := box27686_27_gram1905_rightRows.map Grid.ofRows
private theorem box27686_27_gram1905_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1905_run0 0 0 3 7 (26419243361390) true = box27686_27_gram1905_right := by decide +kernel

private def box27686_27_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1905_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621914086b961a59671a621762161a5a27382732173a653914376929672635292a032a0a940974092a381a390a39873a2735273a07363725371a34140313270a940974043a797a387a375a3a07353717031))).map Grid.toRows)
private def box27686_27_gram1906_run0 : Option (Grid 12) := box27686_27_gram1906_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1906_run0_eq : (box27686_27_gram1905_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621914086b961a59671a621762161a5a27382732173a653914376929672635292a032a0a940974092a381a390a39873a2735273a07363725371a34140313270a940974043a797a387a375a3a07353717031)) = box27686_27_gram1906_run0 := by decide +kernel

private def box27686_27_gram1906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1906_run0.bind (run row27686Orientation.signs 14 0x96b898b69873967186217621914086b961a59671a621762161a5a273))).map Grid.toRows)
private def box27686_27_gram1906_run32 : Option (Grid 12) := box27686_27_gram1906_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1906_run32_eq : (box27686_27_gram1906_run0.bind (run row27686Orientation.signs 14 0x96b898b69873967186217621914086b961a59671a621762161a5a273)) = box27686_27_gram1906_run32 := by decide +kernel

private theorem box27686_27_gram1906_run : box27686_27_gram1905_left.bind (run row27686Orientation.signs 46 0x96b898b69873967186217621914086b961a59671a621762161a5a27382732173a653914376929672635292a032a0a940974092a381a390a39873a2735273a07363725371a34140313270a940974043a797a387a375a3a07353717031) = box27686_27_gram1906_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b69873967186217621914086b961a59671a621762161a5a27382732173a653914376929672635292a032a0a940974092a381a390a39873a2735273a07363725371a34140313270a940974043a797a387a375a3a07353717031 box27686_27_gram1906_run0_eq (box27686_27_gram1906_run32_eq)

def box27686_27_gram1906 : Tree 12 := .close 46 0x96b898b69873967186217621914086b961a59671a621762161a5a27382732173a653914376929672635292a032a0a940974092a381a390a39873a2735273a07363725371a34140313270a940974043a797a387a375a3a07353717031
private theorem box27686_27_gram1906_checked : box27686_27_gram1906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1905_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1906_run (by decide +kernel)

private def box27686_27_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1905_right.bind (run row27686Orientation.signs 32 0x763276919761762163a996b898b661a591439671a6218621762186b943a761a596a38193987382739671a621a9409740914061a587a390a3a65391437692635232a0a940974092a390a3a27352732173a0736372a341403132a03270a94043a790a3a073637153717031))).map Grid.toRows)
private def box27686_27_gram1907_run0 : Option (Grid 12) := box27686_27_gram1907_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1907_run0_eq : (box27686_27_gram1905_right.bind (run row27686Orientation.signs 32 0x763276919761762163a996b898b661a591439671a6218621762186b943a761a596a38193987382739671a621a9409740914061a587a390a3a65391437692635232a0a940974092a390a3a27352732173a0736372a341403132a03270a94043a790a3a073637153717031)) = box27686_27_gram1907_run0 := by decide +kernel

private def box27686_27_gram1907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1907_run0.bind (run row27686Orientation.signs 21 0x763276919761762163a996b898b661a591439671a6218621762186b943a761a596a38193987382739671))).map Grid.toRows)
private def box27686_27_gram1907_run32 : Option (Grid 12) := box27686_27_gram1907_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1907_run32_eq : (box27686_27_gram1907_run0.bind (run row27686Orientation.signs 21 0x763276919761762163a996b898b661a591439671a6218621762186b943a761a596a38193987382739671)) = box27686_27_gram1907_run32 := by decide +kernel

private theorem box27686_27_gram1907_run : box27686_27_gram1905_right.bind (run row27686Orientation.signs 53 0x763276919761762163a996b898b661a591439671a6218621762186b943a761a596a38193987382739671a621a9409740914061a587a390a3a65391437692635232a0a940974092a390a3a27352732173a0736372a341403132a03270a94043a790a3a073637153717031) = box27686_27_gram1907_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x763276919761762163a996b898b661a591439671a6218621762186b943a761a596a38193987382739671a621a9409740914061a587a390a3a65391437692635232a0a940974092a390a3a27352732173a0736372a341403132a03270a94043a790a3a073637153717031 box27686_27_gram1907_run0_eq (box27686_27_gram1907_run32_eq)

def box27686_27_gram1907 : Tree 12 := .close 53 0x763276919761762163a996b898b661a591439671a6218621762186b943a761a596a38193987382739671a621a9409740914061a587a390a3a65391437692635232a0a940974092a390a3a27352732173a0736372a341403132a03270a94043a790a3a073637153717031
private theorem box27686_27_gram1907_checked : box27686_27_gram1907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1905_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1907_run (by decide +kernel)

def box27686_27_gram1905 : Tree 12 := .split 13 0xa3414031a940984043a7a675a073807375a1a471847197317031 3 7 (26419243361390) box27686_27_gram1906 box27686_27_gram1907
private theorem box27686_27_gram1905_checked : box27686_27_gram1905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1904_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1905_run box27686_27_gram1905_left_eq box27686_27_gram1905_right_eq box27686_27_gram1906_checked box27686_27_gram1907_checked

private def box27686_27_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1904_right.bind (run row27686Orientation.signs 32 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3a2732173a073a65363525371a341a031403132a0a940984043a775a390a380a3a2735273a07363725371a34140313270a94043a7a07375a1a471847163717031))).map Grid.toRows)
private def box27686_27_gram1908_run0 : Option (Grid 12) := box27686_27_gram1908_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1908_run0_eq : (box27686_27_gram1904_right.bind (run row27686Orientation.signs 32 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3a2732173a073a65363525371a341a031403132a0a940984043a775a390a380a3a2735273a07363725371a34140313270a94043a7a07375a1a471847163717031)) = box27686_27_gram1908_run0 := by decide +kernel

private def box27686_27_gram1908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1908_run0.bind (run row27686Orientation.signs 32 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3))).map Grid.toRows)
private def box27686_27_gram1908_run32 : Option (Grid 12) := box27686_27_gram1908_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1908_run32_eq : (box27686_27_gram1908_run0.bind (run row27686Orientation.signs 32 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3)) = box27686_27_gram1908_run32 := by decide +kernel

private def box27686_27_gram1908_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1908_run32.bind (run row27686Orientation.signs 32 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740))).map Grid.toRows)
private def box27686_27_gram1908_run64 : Option (Grid 12) := box27686_27_gram1908_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1908_run64_eq : (box27686_27_gram1908_run32.bind (run row27686Orientation.signs 32 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740)) = box27686_27_gram1908_run64 := by decide +kernel

private def box27686_27_gram1908_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1908_run64.bind (run row27686Orientation.signs 12 0x9563965363729562769163a996b898b661a596719571a621))).map Grid.toRows)
private def box27686_27_gram1908_run96 : Option (Grid 12) := box27686_27_gram1908_run96Rows.map Grid.ofRows
private theorem box27686_27_gram1908_run96_eq : (box27686_27_gram1908_run64.bind (run row27686Orientation.signs 12 0x9563965363729562769163a996b898b661a596719571a621)) = box27686_27_gram1908_run96 := by decide +kernel

private theorem box27686_27_gram1908_run : box27686_27_gram1904_right.bind (run row27686Orientation.signs 108 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3a2732173a073a65363525371a341a031403132a0a940984043a775a390a380a3a2735273a07363725371a34140313270a94043a7a07375a1a471847163717031) = box27686_27_gram1908_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3a2732173a073a65363525371a341a031403132a0a940984043a775a390a380a3a2735273a07363725371a34140313270a94043a7a07375a1a471847163717031 box27686_27_gram1908_run0_eq (run_from_eq row27686Orientation.signs 32 44 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3 box27686_27_gram1908_run32_eq (run_from_eq row27686Orientation.signs 32 12 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740 box27686_27_gram1908_run64_eq (box27686_27_gram1908_run96_eq)))

def box27686_27_gram1908 : Tree 12 := .close 108 0x9563965363729562769163a996b898b661a596719571a6218621a94098409740914086b961a5a67597a375a381a390a380a3a27382735273217391437692967184715371a341a0314031a621762192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a273217380739143769287a18471a341a0314031a62192a032a0a94043a761a5a67597a387a381a390a3a2732173a073a65363525371a341a031403132a0a940984043a775a390a380a3a2735273a07363725371a34140313270a94043a7a07375a1a471847163717031
private theorem box27686_27_gram1908_checked : box27686_27_gram1908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1904_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1908_run (by decide +kernel)

def box27686_27_gram1904 : Tree 12 := .split 17 0xa341a031403143a787a3a34143a7a34143a7a34143a7a34184a787a387a1a471a341 1 7 (-84162388267941) box27686_27_gram1905 box27686_27_gram1908
private theorem box27686_27_gram1904_checked : box27686_27_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1894_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1904_run box27686_27_gram1904_left_eq box27686_27_gram1904_right_eq box27686_27_gram1905_checked box27686_27_gram1908_checked

def box27686_27_gram1894 : Tree 12 := .split 1 0xa341 1 10 (152481891742644) box27686_27_gram1895 box27686_27_gram1904
theorem box27686_27_gram1894_checked : box27686_27_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1893_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1894_run box27686_27_gram1894_left_eq box27686_27_gram1894_right_eq box27686_27_gram1895_checked box27686_27_gram1904_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
