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
private def box27686_26_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1853_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_26_gram1854_run0 : Option (Grid 12) := box27686_26_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1854_run0_eq : (box27686_26_gram1853_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_26_gram1854_run0 := by decide +kernel

private theorem box27686_26_gram1854_run : box27686_26_gram1853_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_26_gram1854_run0 :=
  box27686_26_gram1854_run0_eq

private def box27686_26_gram1854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1854_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1854_left : Option (Grid 12) := box27686_26_gram1854_leftRows.map Grid.ofRows
private theorem box27686_26_gram1854_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1854_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1854_left := by decide +kernel

private def box27686_26_gram1854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1854_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1854_right : Option (Grid 12) := box27686_26_gram1854_rightRows.map Grid.ofRows
private theorem box27686_26_gram1854_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1854_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1854_right := by decide +kernel

private theorem box27686_26_gram1855_run : box27686_26_gram1854_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1854_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1854_left

private def box27686_26_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1854_left 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1855_left : Option (Grid 12) := box27686_26_gram1855_leftRows.map Grid.ofRows
private theorem box27686_26_gram1855_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1854_left 0 0 1 7 (-84002507784966) false = box27686_26_gram1855_left := by decide +kernel

private def box27686_26_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1854_left 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1855_right : Option (Grid 12) := box27686_26_gram1855_rightRows.map Grid.ofRows
private theorem box27686_26_gram1855_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1854_left 0 0 1 7 (-84002507784966) true = box27686_26_gram1855_right := by decide +kernel

private def box27686_26_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1855_left.bind (run row27686Orientation.signs 30 0xa91091a490a4a094a08491748493a98397838073a940984087a38493a9838073a051a3414031984084a787a380a38493a0735073a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1856_run0 : Option (Grid 12) := box27686_26_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1856_run0_eq : (box27686_26_gram1855_left.bind (run row27686Orientation.signs 30 0xa91091a490a4a094a08491748493a98397838073a940984087a38493a9838073a051a3414031984084a787a380a38493a0735073a471a37143717031)) = box27686_26_gram1856_run0 := by decide +kernel

private theorem box27686_26_gram1856_run : box27686_26_gram1855_left.bind (run row27686Orientation.signs 30 0xa91091a490a4a094a08491748493a98397838073a940984087a38493a9838073a051a3414031984084a787a380a38493a0735073a471a37143717031) = box27686_26_gram1856_run0 :=
  box27686_26_gram1856_run0_eq

def box27686_26_gram1856 : Tree 12 := .close 30 0xa91091a490a4a094a08491748493a98397838073a940984087a38493a9838073a051a3414031984084a787a380a38493a0735073a471a37143717031
private theorem box27686_26_gram1856_checked : box27686_26_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1855_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1856_run (by decide +kernel)

private def box27686_26_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1855_right.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3978387a184938193a9839873a94098409740914087a38493a9835273217380735371a341973140313270981084a787a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1857_run0 : Option (Grid 12) := box27686_26_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1857_run0_eq : (box27686_26_gram1855_right.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3978387a184938193a9839873a94098409740914087a38493a9835273217380735371a341973140313270981084a787a380a3a073914375a1a471a37143717031)) = box27686_26_gram1857_run0 := by decide +kernel

private def box27686_26_gram1857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1857_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3))).map Grid.toRows)
private def box27686_26_gram1857_run32 : Option (Grid 12) := box27686_26_gram1857_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1857_run32_eq : (box27686_26_gram1857_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3)) = box27686_26_gram1857_run32 := by decide +kernel

private def box27686_26_gram1857_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1857_run32.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a1))).map Grid.toRows)
private def box27686_26_gram1857_run64 : Option (Grid 12) := box27686_26_gram1857_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1857_run64_eq : (box27686_26_gram1857_run32.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a1)) = box27686_26_gram1857_run64 := by decide +kernel

private def box27686_26_gram1857_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1857_run64.bind (run row27686Orientation.signs 2 0xb265b273))).map Grid.toRows)
private def box27686_26_gram1857_run96 : Option (Grid 12) := box27686_26_gram1857_run96Rows.map Grid.ofRows
private theorem box27686_26_gram1857_run96_eq : (box27686_26_gram1857_run64.bind (run row27686Orientation.signs 2 0xb265b273)) = box27686_26_gram1857_run96 := by decide +kernel

private theorem box27686_26_gram1857_run : box27686_26_gram1855_right.bind (run row27686Orientation.signs 98 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3978387a184938193a9839873a94098409740914087a38493a9835273217380735371a341973140313270981084a787a380a3a073914375a1a471a37143717031) = box27686_26_gram1857_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3978387a184938193a9839873a94098409740914087a38493a9835273217380735371a341973140313270981084a787a380a3a073914375a1a471a37143717031 box27686_26_gram1857_run0_eq (run_from_eq row27686Orientation.signs 32 34 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3 box27686_26_gram1857_run32_eq (run_from_eq row27686Orientation.signs 32 2 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a1 box27686_26_gram1857_run64_eq (box27686_26_gram1857_run96_eq)))

def box27686_26_gram1857 : Tree 12 := .close 98 0xb265b273b753b562b781b281b571b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198b785b184917481939783b573807387a185a184a1b7818571874190319840b398b198b794b184b1938193917380738471874190319840b39891749783807387a184a181939173847187419031917498a3978387a184938193a9839873a94098409740914087a38493a9835273217380735371a341973140313270981084a787a380a3a073914375a1a471a37143717031
private theorem box27686_26_gram1857_checked : box27686_26_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1855_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1857_run (by decide +kernel)

def box27686_26_gram1855 : Tree 12 := .split 0 0x0 1 7 (-84002507784966) box27686_26_gram1856 box27686_26_gram1857
private theorem box27686_26_gram1855_checked : box27686_26_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1854_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1855_run box27686_26_gram1855_left_eq box27686_26_gram1855_right_eq box27686_26_gram1856_checked box27686_26_gram1857_checked

private theorem box27686_26_gram1858_run : box27686_26_gram1854_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1854_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1854_right

private def box27686_26_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1854_right 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1858_left : Option (Grid 12) := box27686_26_gram1858_leftRows.map Grid.ofRows
private theorem box27686_26_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1854_right 0 0 1 7 (-84002507784966) false = box27686_26_gram1858_left := by decide +kernel

private def box27686_26_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1854_right 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1858_right : Option (Grid 12) := box27686_26_gram1858_rightRows.map Grid.ofRows
private theorem box27686_26_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1854_right 0 0 1 7 (-84002507784966) true = box27686_26_gram1858_right := by decide +kernel

private def box27686_26_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1858_left.bind (run row27686Orientation.signs 32 0xb1839740b39898a38741a94090a381938471a940917490a38493a98397839873a94098409740914084a787a380a3a073a051a3414031507375a1a471437197317031))).map Grid.toRows)
private def box27686_26_gram1859_run0 : Option (Grid 12) := box27686_26_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1859_run0_eq : (box27686_26_gram1858_left.bind (run row27686Orientation.signs 32 0xb1839740b39898a38741a94090a381938471a940917490a38493a98397839873a94098409740914084a787a380a3a073a051a3414031507375a1a471437197317031)) = box27686_26_gram1859_run0 := by decide +kernel

private def box27686_26_gram1859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1859_run0.bind (run row27686Orientation.signs 1 0xb183))).map Grid.toRows)
private def box27686_26_gram1859_run32 : Option (Grid 12) := box27686_26_gram1859_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1859_run32_eq : (box27686_26_gram1859_run0.bind (run row27686Orientation.signs 1 0xb183)) = box27686_26_gram1859_run32 := by decide +kernel

private theorem box27686_26_gram1859_run : box27686_26_gram1858_left.bind (run row27686Orientation.signs 33 0xb1839740b39898a38741a94090a381938471a940917490a38493a98397839873a94098409740914084a787a380a3a073a051a3414031507375a1a471437197317031) = box27686_26_gram1859_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb1839740b39898a38741a94090a381938471a940917490a38493a98397839873a94098409740914084a787a380a3a073a051a3414031507375a1a471437197317031 box27686_26_gram1859_run0_eq (box27686_26_gram1859_run32_eq)

private def box27686_26_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1859_run32 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram1859_left : Option (Grid 12) := box27686_26_gram1859_leftRows.map Grid.ofRows
private theorem box27686_26_gram1859_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1859_run32 0 0 3 7 (49586486333752) false = box27686_26_gram1859_left := by decide +kernel

private def box27686_26_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1859_run32 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram1859_right : Option (Grid 12) := box27686_26_gram1859_rightRows.map Grid.ofRows
private theorem box27686_26_gram1859_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1859_run32 0 0 3 7 (49586486333752) true = box27686_26_gram1859_right := by decide +kernel

private def box27686_26_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1859_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b184917498a387a3b2a38193a98397839873b573a2738273527391732173ba81b78184718741a34132a03270a9409740b19884a787a3b7938493819397839173a07390739143537143717031))).map Grid.toRows)
private def box27686_26_gram1860_run0 : Option (Grid 12) := box27686_26_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1860_run0_eq : (box27686_26_gram1859_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b184917498a387a3b2a38193a98397839873b573a2738273527391732173ba81b78184718741a34132a03270a9409740b19884a787a3b7938493819397839173a07390739143537143717031)) = box27686_26_gram1860_run0 := by decide +kernel

private def box27686_26_gram1860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1860_run0.bind (run row27686Orientation.signs 19 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b184917498a387a3b2a38193))).map Grid.toRows)
private def box27686_26_gram1860_run32 : Option (Grid 12) := box27686_26_gram1860_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1860_run32_eq : (box27686_26_gram1860_run0.bind (run row27686Orientation.signs 19 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b184917498a387a3b2a38193)) = box27686_26_gram1860_run32 := by decide +kernel

private theorem box27686_26_gram1860_run : box27686_26_gram1859_left.bind (run row27686Orientation.signs 51 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b184917498a387a3b2a38193a98397839873b573a2738273527391732173ba81b78184718741a34132a03270a9409740b19884a787a3b7938493819397839173a07390739143537143717031) = box27686_26_gram1860_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b184917498a387a3b2a38193a98397839873b573a2738273527391732173ba81b78184718741a34132a03270a9409740b19884a787a3b7938493819397839173a07390739143537143717031 box27686_26_gram1860_run0_eq (box27686_26_gram1860_run32_eq)

def box27686_26_gram1860 : Tree 12 := .close 51 0xb265b573b273b753b562b732b781b281b7a8b398b19852b6b265b184917498a387a3b2a38193a98397839873b573a2738273527391732173ba81b78184718741a34132a03270a9409740b19884a787a3b7938493819397839173a07390739143537143717031
private theorem box27686_26_gram1860_checked : box27686_26_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1859_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1860_run (by decide +kernel)

private def box27686_26_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1859_right.bind (run row27686Orientation.signs 32 0x52b6b5735273b792b562b2818271874192a032a0b398b19852b6b265b184917498a392a38193a9839783b573a2738273527391732173b781b281847182718741a3413270a9409740b198b184917487a3b793849381939783827391732173a073914353714371327170313270))).map Grid.toRows)
private def box27686_26_gram1861_run0 : Option (Grid 12) := box27686_26_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1861_run0_eq : (box27686_26_gram1859_right.bind (run row27686Orientation.signs 32 0x52b6b5735273b792b562b2818271874192a032a0b398b19852b6b265b184917498a392a38193a9839783b573a2738273527391732173b781b281847182718741a3413270a9409740b198b184917487a3b793849381939783827391732173a073914353714371327170313270)) = box27686_26_gram1861_run0 := by decide +kernel

private def box27686_26_gram1861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1861_run0.bind (run row27686Orientation.signs 22 0x52b6b5735273b792b562b2818271874192a032a0b398b19852b6b265b184917498a392a38193a9839783b573))).map Grid.toRows)
private def box27686_26_gram1861_run32 : Option (Grid 12) := box27686_26_gram1861_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1861_run32_eq : (box27686_26_gram1861_run0.bind (run row27686Orientation.signs 22 0x52b6b5735273b792b562b2818271874192a032a0b398b19852b6b265b184917498a392a38193a9839783b573)) = box27686_26_gram1861_run32 := by decide +kernel

private theorem box27686_26_gram1861_run : box27686_26_gram1859_right.bind (run row27686Orientation.signs 54 0x52b6b5735273b792b562b2818271874192a032a0b398b19852b6b265b184917498a392a38193a9839783b573a2738273527391732173b781b281847182718741a3413270a9409740b198b184917487a3b793849381939783827391732173a073914353714371327170313270) = box27686_26_gram1861_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6b5735273b792b562b2818271874192a032a0b398b19852b6b265b184917498a392a38193a9839783b573a2738273527391732173b781b281847182718741a3413270a9409740b198b184917487a3b793849381939783827391732173a073914353714371327170313270 box27686_26_gram1861_run0_eq (box27686_26_gram1861_run32_eq)

def box27686_26_gram1861 : Tree 12 := .close 54 0x52b6b5735273b792b562b2818271874192a032a0b398b19852b6b265b184917498a392a38193a9839783b573a2738273527391732173b781b281847182718741a3413270a9409740b198b184917487a3b793849381939783827391732173a073914353714371327170313270
private theorem box27686_26_gram1861_checked : box27686_26_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1859_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1861_run (by decide +kernel)

def box27686_26_gram1859 : Tree 12 := .split 33 0xb1839740b39898a38741a94090a381938471a940917490a38493a98397839873a94098409740914084a787a380a3a073a051a3414031507375a1a471437197317031 3 7 (49586486333752) box27686_26_gram1860 box27686_26_gram1861
private theorem box27686_26_gram1859_checked : box27686_26_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1858_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1859_run box27686_26_gram1859_left_eq box27686_26_gram1859_right_eq box27686_26_gram1860_checked box27686_26_gram1861_checked

private def box27686_26_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1858_right.bind (run row27686Orientation.signs 13 0x98408073847184a787a3a34197314031a67575a1a47163714371))).map Grid.toRows)
private def box27686_26_gram1862_run0 : Option (Grid 12) := box27686_26_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1862_run0_eq : (box27686_26_gram1858_right.bind (run row27686Orientation.signs 13 0x98408073847184a787a3a34197314031a67575a1a47163714371)) = box27686_26_gram1862_run0 := by decide +kernel

private theorem box27686_26_gram1862_run : box27686_26_gram1858_right.bind (run row27686Orientation.signs 13 0x98408073847184a787a3a34197314031a67575a1a47163714371) = box27686_26_gram1862_run0 :=
  box27686_26_gram1862_run0_eq

private def box27686_26_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1862_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram1862_left : Option (Grid 12) := box27686_26_gram1862_leftRows.map Grid.ofRows
private theorem box27686_26_gram1862_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1862_run0 0 0 3 7 (49586486333752) false = box27686_26_gram1862_left := by decide +kernel

private def box27686_26_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1862_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram1862_right : Option (Grid 12) := box27686_26_gram1862_rightRows.map Grid.ofRows
private theorem box27686_26_gram1862_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1862_run0 0 0 3 7 (49586486333752) true = box27686_26_gram1862_right := by decide +kernel

private def box27686_26_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1862_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b896a561a596a3827376928741a621862161a5827384718741a62161a5819397839873a6539672635295719740914087a392a3a983a2735273217390436372a341403192a03270a9408493a073765391436372a371537143717031))).map Grid.toRows)
private def box27686_26_gram1863_run0 : Option (Grid 12) := box27686_26_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1863_run0_eq : (box27686_26_gram1862_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b896a561a596a3827376928741a621862161a5827384718741a62161a5819397839873a6539672635295719740914087a392a3a983a2735273217390436372a341403192a03270a9408493a073765391436372a371537143717031)) = box27686_26_gram1863_run0 := by decide +kernel

private def box27686_26_gram1863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1863_run0.bind (run row27686Orientation.signs 20 0x96b898b696718621762186b996b896a561a596a3827376928741a621862161a5827384718741a621))).map Grid.toRows)
private def box27686_26_gram1863_run32 : Option (Grid 12) := box27686_26_gram1863_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1863_run32_eq : (box27686_26_gram1863_run0.bind (run row27686Orientation.signs 20 0x96b898b696718621762186b996b896a561a596a3827376928741a621862161a5827384718741a621)) = box27686_26_gram1863_run32 := by decide +kernel

private theorem box27686_26_gram1863_run : box27686_26_gram1862_left.bind (run row27686Orientation.signs 52 0x96b898b696718621762186b996b896a561a596a3827376928741a621862161a5827384718741a62161a5819397839873a6539672635295719740914087a392a3a983a2735273217390436372a341403192a03270a9408493a073765391436372a371537143717031) = box27686_26_gram1863_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b696718621762186b996b896a561a596a3827376928741a621862161a5827384718741a62161a5819397839873a6539672635295719740914087a392a3a983a2735273217390436372a341403192a03270a9408493a073765391436372a371537143717031 box27686_26_gram1863_run0_eq (box27686_26_gram1863_run32_eq)

def box27686_26_gram1863 : Tree 12 := .close 52 0x96b898b696718621762186b996b896a561a596a3827376928741a621862161a5827384718741a62161a5819397839873a6539672635295719740914087a392a3a983a2735273217390436372a341403192a03270a9408493a073765391436372a371537143717031
private theorem box27686_26_gram1863_checked : box27686_26_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1862_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1863_run (by decide +kernel)

private def box27686_26_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1862_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a5827376928741a62161a5a62161a596a3819397839873a65363529740914087a392a3a983a2735273217363728471a341403192a03270a94087a38493a07391439043a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram1864_run0 : Option (Grid 12) := box27686_26_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1864_run0_eq : (box27686_26_gram1862_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a5827376928741a62161a5a62161a596a3819397839873a65363529740914087a392a3a983a2735273217363728471a341403192a03270a94087a38493a07391439043a3716371537143717031)) = box27686_26_gram1864_run0 := by decide +kernel

private def box27686_26_gram1864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1864_run0.bind (run row27686Orientation.signs 26 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a5827376928741a62161a5a621))).map Grid.toRows)
private def box27686_26_gram1864_run32 : Option (Grid 12) := box27686_26_gram1864_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1864_run32_eq : (box27686_26_gram1864_run0.bind (run row27686Orientation.signs 26 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a5827376928741a62161a5a621)) = box27686_26_gram1864_run32 := by decide +kernel

private theorem box27686_26_gram1864_run : box27686_26_gram1862_right.bind (run row27686Orientation.signs 58 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a5827376928741a62161a5a62161a596a3819397839873a65363529740914087a392a3a983a2735273217363728471a341403192a03270a94087a38493a07391439043a3716371537143717031) = box27686_26_gram1864_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a5827376928741a62161a5a62161a596a3819397839873a65363529740914087a392a3a983a2735273217363728471a341403192a03270a94087a38493a07391439043a3716371537143717031 box27686_26_gram1864_run0_eq (box27686_26_gram1864_run32_eq)

def box27686_26_gram1864 : Tree 12 := .close 58 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a59671a6218621762161a5827376928741a62161a5a62161a596a3819397839873a65363529740914087a392a3a983a2735273217363728471a341403192a03270a94087a38493a07391439043a3716371537143717031
private theorem box27686_26_gram1864_checked : box27686_26_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1862_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1864_run (by decide +kernel)

def box27686_26_gram1862 : Tree 12 := .split 13 0x98408073847184a787a3a34197314031a67575a1a47163714371 3 7 (49586486333752) box27686_26_gram1863 box27686_26_gram1864
private theorem box27686_26_gram1862_checked : box27686_26_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1858_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1862_run box27686_26_gram1862_left_eq box27686_26_gram1862_right_eq box27686_26_gram1863_checked box27686_26_gram1864_checked

def box27686_26_gram1858 : Tree 12 := .split 0 0x0 1 7 (-84002507784966) box27686_26_gram1859 box27686_26_gram1862
private theorem box27686_26_gram1858_checked : box27686_26_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1854_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1858_run box27686_26_gram1858_left_eq box27686_26_gram1858_right_eq box27686_26_gram1859_checked box27686_26_gram1862_checked

def box27686_26_gram1854 : Tree 12 := .split 3 0x923032707031 1 10 (129547090978453) box27686_26_gram1855 box27686_26_gram1858
theorem box27686_26_gram1854_checked : box27686_26_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1853_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1854_run box27686_26_gram1854_left_eq box27686_26_gram1854_right_eq box27686_26_gram1855_checked box27686_26_gram1858_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
