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
private def box27686_28_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2063_left.bind (run row27686Orientation.signs 6 0x923040313270507343717031))).map Grid.toRows)
private def box27686_28_gram2064_run0 : Option (Grid 12) := box27686_28_gram2064_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2064_run0_eq : (box27686_28_gram2063_left.bind (run row27686Orientation.signs 6 0x923040313270507343717031)) = box27686_28_gram2064_run0 := by decide +kernel

private theorem box27686_28_gram2064_run : box27686_28_gram2063_left.bind (run row27686Orientation.signs 6 0x923040313270507343717031) = box27686_28_gram2064_run0 :=
  box27686_28_gram2064_run0_eq

private def box27686_28_gram2064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2064_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2064_left : Option (Grid 12) := box27686_28_gram2064_leftRows.map Grid.ofRows
private theorem box27686_28_gram2064_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2064_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2064_left := by decide +kernel

private def box27686_28_gram2064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2064_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2064_right : Option (Grid 12) := box27686_28_gram2064_rightRows.map Grid.ofRows
private theorem box27686_28_gram2064_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2064_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2064_right := by decide +kernel

private def box27686_28_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2064_left.bind (run row27686Orientation.signs 3 0x87a175a1a051))).map Grid.toRows)
private def box27686_28_gram2065_run0 : Option (Grid 12) := box27686_28_gram2065_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2065_run0_eq : (box27686_28_gram2064_left.bind (run row27686Orientation.signs 3 0x87a175a1a051)) = box27686_28_gram2065_run0 := by decide +kernel

private theorem box27686_28_gram2065_run : box27686_28_gram2064_left.bind (run row27686Orientation.signs 3 0x87a175a1a051) = box27686_28_gram2065_run0 :=
  box27686_28_gram2065_run0_eq

private def box27686_28_gram2065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2065_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2065_left : Option (Grid 12) := box27686_28_gram2065_leftRows.map Grid.ofRows
private theorem box27686_28_gram2065_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2065_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2065_left := by decide +kernel

private def box27686_28_gram2065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2065_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2065_right : Option (Grid 12) := box27686_28_gram2065_rightRows.map Grid.ofRows
private theorem box27686_28_gram2065_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2065_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2065_right := by decide +kernel

private def box27686_28_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2065_left.bind (run row27686Orientation.signs 32 0x91749783917387a1819397839873917387a1917481939783987391739740917497a387a3a983a341403198a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram2066_run0 : Option (Grid 12) := box27686_28_gram2066_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2066_run0_eq : (box27686_28_gram2065_left.bind (run row27686Orientation.signs 32 0x91749783917387a1819397839873917387a1917481939783987391739740917497a387a3a983a341403198a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031)) = box27686_28_gram2066_run0 := by decide +kernel

private def box27686_28_gram2066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2066_run0.bind (run row27686Orientation.signs 6 0x91749783917387a181939783))).map Grid.toRows)
private def box27686_28_gram2066_run32 : Option (Grid 12) := box27686_28_gram2066_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2066_run32_eq : (box27686_28_gram2066_run0.bind (run row27686Orientation.signs 6 0x91749783917387a181939783)) = box27686_28_gram2066_run32 := by decide +kernel

private theorem box27686_28_gram2066_run : box27686_28_gram2065_left.bind (run row27686Orientation.signs 38 0x91749783917387a1819397839873917387a1917481939783987391739740917497a387a3a983a341403198a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031) = box27686_28_gram2066_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x91749783917387a1819397839873917387a1917481939783987391739740917497a387a3a983a341403198a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031 box27686_28_gram2066_run0_eq (box27686_28_gram2066_run32_eq)

def box27686_28_gram2066 : Tree 12 := .close 38 0x91749783917387a1819397839873917387a1917481939783987391739740917497a387a3a983a341403198a0a940984084a787a380a38493a983a07398539543a4715471a371537143717031
private theorem box27686_28_gram2066_checked : box27686_28_gram2066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2065_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2066_run (by decide +kernel)

private def box27686_28_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2065_right.bind (run row27686Orientation.signs 32 0x978387a198a381939840807384718741a94084938193a9839873a05198409740914087a384938073a341504197314031984084a787a380a3914387a175a184a154a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2067_run0 : Option (Grid 12) := box27686_28_gram2067_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2067_run0_eq : (box27686_28_gram2065_right.bind (run row27686Orientation.signs 32 0x978387a198a381939840807384718741a94084938193a9839873a05198409740914087a384938073a341504197314031984084a787a380a3914387a175a184a154a1a471a37143717031)) = box27686_28_gram2067_run0 := by decide +kernel

private def box27686_28_gram2067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2067_run0.bind (run row27686Orientation.signs 5 0x978387a198a381939840))).map Grid.toRows)
private def box27686_28_gram2067_run32 : Option (Grid 12) := box27686_28_gram2067_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2067_run32_eq : (box27686_28_gram2067_run0.bind (run row27686Orientation.signs 5 0x978387a198a381939840)) = box27686_28_gram2067_run32 := by decide +kernel

private theorem box27686_28_gram2067_run : box27686_28_gram2065_right.bind (run row27686Orientation.signs 37 0x978387a198a381939840807384718741a94084938193a9839873a05198409740914087a384938073a341504197314031984084a787a380a3914387a175a184a154a1a471a37143717031) = box27686_28_gram2067_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x978387a198a381939840807384718741a94084938193a9839873a05198409740914087a384938073a341504197314031984084a787a380a3914387a175a184a154a1a471a37143717031 box27686_28_gram2067_run0_eq (box27686_28_gram2067_run32_eq)

private def box27686_28_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2067_run32 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2067_left : Option (Grid 12) := box27686_28_gram2067_leftRows.map Grid.ofRows
private theorem box27686_28_gram2067_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2067_run32 0 0 3 7 (50360198565897) false = box27686_28_gram2067_left := by decide +kernel

private def box27686_28_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2067_run32 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2067_right : Option (Grid 12) := box27686_28_gram2067_rightRows.map Grid.ofRows
private theorem box27686_28_gram2067_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2067_run32 0 0 3 7 (50360198565897) true = box27686_28_gram2067_right := by decide +kernel

private def box27686_28_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2067_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b2818741b398b19852b6b2659174819397839873b5738273917387a1b781b2818741b398b198b1849174b793b1938193978398738273917387a187419740b3989174819397839873527391732173904387a1403132708493819397839143537143717031))).map Grid.toRows)
private def box27686_28_gram2068_run0 : Option (Grid 12) := box27686_28_gram2068_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2068_run0_eq : (box27686_28_gram2067_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b2818741b398b19852b6b2659174819397839873b5738273917387a1b781b2818741b398b198b1849174b793b1938193978398738273917387a187419740b3989174819397839873527391732173904387a1403132708493819397839143537143717031)) = box27686_28_gram2068_run0 := by decide +kernel

private def box27686_28_gram2068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2068_run0.bind (run row27686Orientation.signs 22 0xb753b562b732b781b2818741b398b19852b6b2659174819397839873b5738273917387a1b781b2818741b398))).map Grid.toRows)
private def box27686_28_gram2068_run32 : Option (Grid 12) := box27686_28_gram2068_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2068_run32_eq : (box27686_28_gram2068_run0.bind (run row27686Orientation.signs 22 0xb753b562b732b781b2818741b398b19852b6b2659174819397839873b5738273917387a1b781b2818741b398)) = box27686_28_gram2068_run32 := by decide +kernel

private theorem box27686_28_gram2068_run : box27686_28_gram2067_left.bind (run row27686Orientation.signs 54 0xb753b562b732b781b2818741b398b19852b6b2659174819397839873b5738273917387a1b781b2818741b398b198b1849174b793b1938193978398738273917387a187419740b3989174819397839873527391732173904387a1403132708493819397839143537143717031) = box27686_28_gram2068_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb753b562b732b781b2818741b398b19852b6b2659174819397839873b5738273917387a1b781b2818741b398b198b1849174b793b1938193978398738273917387a187419740b3989174819397839873527391732173904387a1403132708493819397839143537143717031 box27686_28_gram2068_run0_eq (box27686_28_gram2068_run32_eq)

def box27686_28_gram2068 : Tree 12 := .close 54 0xb753b562b732b781b2818741b398b19852b6b2659174819397839873b5738273917387a1b781b2818741b398b198b1849174b793b1938193978398738273917387a187419740b3989174819397839873527391732173904387a1403132708493819397839143537143717031
private theorem box27686_28_gram2068_checked : box27686_28_gram2068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2067_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2068_run (by decide +kernel)

private def box27686_28_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2067_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b2818741b398b198b1849174b793b1938193978398738273917387a19740b398917481939783527391732173904387a184a187414031327084938193978391739143537143717031))).map Grid.toRows)
private def box27686_28_gram2069_run0 : Option (Grid 12) := box27686_28_gram2069_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2069_run0_eq : (box27686_28_gram2067_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b2818741b398b198b1849174b793b1938193978398738273917387a19740b398917481939783527391732173904387a184a187414031327084938193978391739143537143717031)) = box27686_28_gram2069_run0 := by decide +kernel

private def box27686_28_gram2069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2069_run0.bind (run row27686Orientation.signs 7 0x52b6b573b781b2818741b398b198))).map Grid.toRows)
private def box27686_28_gram2069_run32 : Option (Grid 12) := box27686_28_gram2069_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2069_run32_eq : (box27686_28_gram2069_run0.bind (run row27686Orientation.signs 7 0x52b6b573b781b2818741b398b198)) = box27686_28_gram2069_run32 := by decide +kernel

private theorem box27686_28_gram2069_run : box27686_28_gram2067_right.bind (run row27686Orientation.signs 39 0x52b6b573b781b2818741b398b198b1849174b793b1938193978398738273917387a19740b398917481939783527391732173904387a184a187414031327084938193978391739143537143717031) = box27686_28_gram2069_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b573b781b2818741b398b198b1849174b793b1938193978398738273917387a19740b398917481939783527391732173904387a184a187414031327084938193978391739143537143717031 box27686_28_gram2069_run0_eq (box27686_28_gram2069_run32_eq)

def box27686_28_gram2069 : Tree 12 := .close 39 0x52b6b573b781b2818741b398b198b1849174b793b1938193978398738273917387a19740b398917481939783527391732173904387a184a187414031327084938193978391739143537143717031
private theorem box27686_28_gram2069_checked : box27686_28_gram2069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2067_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2069_run (by decide +kernel)

def box27686_28_gram2067 : Tree 12 := .split 37 0x978387a198a381939840807384718741a94084938193a9839873a05198409740914087a384938073a341504197314031984084a787a380a3914387a175a184a154a1a471a37143717031 3 7 (50360198565897) box27686_28_gram2068 box27686_28_gram2069
private theorem box27686_28_gram2067_checked : box27686_28_gram2067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2065_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2067_run box27686_28_gram2067_left_eq box27686_28_gram2067_right_eq box27686_28_gram2068_checked box27686_28_gram2069_checked

def box27686_28_gram2065 : Tree 12 := .split 3 0x87a175a1a051 1 7 (-84321838097613) box27686_28_gram2066 box27686_28_gram2067
private theorem box27686_28_gram2065_checked : box27686_28_gram2065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2064_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2065_run box27686_28_gram2065_left_eq box27686_28_gram2065_right_eq box27686_28_gram2066_checked box27686_28_gram2067_checked

private theorem box27686_28_gram2070_run : box27686_28_gram2064_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2064_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2064_right

private def box27686_28_gram2070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2064_right 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2070_left : Option (Grid 12) := box27686_28_gram2070_leftRows.map Grid.ofRows
private theorem box27686_28_gram2070_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2064_right 0 0 1 7 (-84321838097613) false = box27686_28_gram2070_left := by decide +kernel

private def box27686_28_gram2070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2064_right 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2070_right : Option (Grid 12) := box27686_28_gram2070_rightRows.map Grid.ofRows
private theorem box27686_28_gram2070_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2064_right 0 0 1 7 (-84321838097613) true = box27686_28_gram2070_right := by decide +kernel

private def box27686_28_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2070_left.bind (run row27686Orientation.signs 12 0x984084a787a380a3a073a341403175a1a471437197317031))).map Grid.toRows)
private def box27686_28_gram2071_run0 : Option (Grid 12) := box27686_28_gram2071_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2071_run0_eq : (box27686_28_gram2070_left.bind (run row27686Orientation.signs 12 0x984084a787a380a3a073a341403175a1a471437197317031)) = box27686_28_gram2071_run0 := by decide +kernel

private theorem box27686_28_gram2071_run : box27686_28_gram2070_left.bind (run row27686Orientation.signs 12 0x984084a787a380a3a073a341403175a1a471437197317031) = box27686_28_gram2071_run0 :=
  box27686_28_gram2071_run0_eq

private def box27686_28_gram2071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2071_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2071_left : Option (Grid 12) := box27686_28_gram2071_leftRows.map Grid.ofRows
private theorem box27686_28_gram2071_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2071_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2071_left := by decide +kernel

private def box27686_28_gram2071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2071_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2071_right : Option (Grid 12) := box27686_28_gram2071_rightRows.map Grid.ofRows
private theorem box27686_28_gram2071_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2071_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2071_right := by decide +kernel

private def box27686_28_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2071_left.bind (run row27686Orientation.signs 32 0x21b8b175b265b573b792b562b281b7a8b398b19852b6b26581939873b57382739173ba81b781b2819740b398b198b184917492a3b793879381939783b1839873a27382735273917390738471874192a032a09740b39884a797a387a38193a983987391732173a0739073a34140313270a9409740914087a38493537143717031))).map Grid.toRows)
private def box27686_28_gram2072_run0 : Option (Grid 12) := box27686_28_gram2072_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2072_run0_eq : (box27686_28_gram2071_left.bind (run row27686Orientation.signs 32 0x21b8b175b265b573b792b562b281b7a8b398b19852b6b26581939873b57382739173ba81b781b2819740b398b198b184917492a3b793879381939783b1839873a27382735273917390738471874192a032a09740b39884a797a387a38193a983987391732173a0739073a34140313270a9409740914087a38493537143717031)) = box27686_28_gram2072_run0 := by decide +kernel

private def box27686_28_gram2072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2072_run0.bind (run row27686Orientation.signs 32 0x21b8b175b265b573b792b562b281b7a8b398b19852b6b26581939873b57382739173ba81b781b2819740b398b198b184917492a3b793879381939783b1839873))).map Grid.toRows)
private def box27686_28_gram2072_run32 : Option (Grid 12) := box27686_28_gram2072_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2072_run32_eq : (box27686_28_gram2072_run0.bind (run row27686Orientation.signs 32 0x21b8b175b265b573b792b562b281b7a8b398b19852b6b26581939873b57382739173ba81b781b2819740b398b198b184917492a3b793879381939783b1839873)) = box27686_28_gram2072_run32 := by decide +kernel

private theorem box27686_28_gram2072_run : box27686_28_gram2071_left.bind (run row27686Orientation.signs 64 0x21b8b175b265b573b792b562b281b7a8b398b19852b6b26581939873b57382739173ba81b781b2819740b398b198b184917492a3b793879381939783b1839873a27382735273917390738471874192a032a09740b39884a797a387a38193a983987391732173a0739073a34140313270a9409740914087a38493537143717031) = box27686_28_gram2072_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x21b8b175b265b573b792b562b281b7a8b398b19852b6b26581939873b57382739173ba81b781b2819740b398b198b184917492a3b793879381939783b1839873a27382735273917390738471874192a032a09740b39884a797a387a38193a983987391732173a0739073a34140313270a9409740914087a38493537143717031 box27686_28_gram2072_run0_eq (box27686_28_gram2072_run32_eq)

def box27686_28_gram2072 : Tree 12 := .close 64 0x21b8b175b265b573b792b562b281b7a8b398b19852b6b26581939873b57382739173ba81b781b2819740b398b198b184917492a3b793879381939783b1839873a27382735273917390738471874192a032a09740b39884a797a387a38193a983987391732173a0739073a34140313270a9409740914087a38493537143717031
private theorem box27686_28_gram2072_checked : box27686_28_gram2072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2071_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2072_run (by decide +kernel)

private def box27686_28_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2071_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b79387939783b183987382739740b39898a387a392a38193a9839873a273527391732173a0739073a34140313270a940974084939783a07391435371437132717031))).map Grid.toRows)
private def box27686_28_gram2073_run0 : Option (Grid 12) := box27686_28_gram2073_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2073_run0_eq : (box27686_28_gram2071_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b79387939783b183987382739740b39898a387a392a38193a9839873a273527391732173a0739073a34140313270a940974084939783a07391435371437132717031)) = box27686_28_gram2073_run0 := by decide +kernel

private def box27686_28_gram2073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2073_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b793))).map Grid.toRows)
private def box27686_28_gram2073_run32 : Option (Grid 12) := box27686_28_gram2073_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2073_run32_eq : (box27686_28_gram2073_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b793)) = box27686_28_gram2073_run32 := by decide +kernel

private def box27686_28_gram2073_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2073_run32.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_28_gram2073_run64 : Option (Grid 12) := box27686_28_gram2073_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2073_run64_eq : (box27686_28_gram2073_run32.bind (run row27686Orientation.signs 1 0xb265)) = box27686_28_gram2073_run64 := by decide +kernel

private theorem box27686_28_gram2073_run : box27686_28_gram2071_right.bind (run row27686Orientation.signs 65 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b79387939783b183987382739740b39898a387a392a38193a9839873a273527391732173a0739073a34140313270a940974084939783a07391435371437132717031) = box27686_28_gram2073_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b79387939783b183987382739740b39898a387a392a38193a9839873a273527391732173a0739073a34140313270a940974084939783a07391435371437132717031 box27686_28_gram2073_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b793 box27686_28_gram2073_run32_eq (box27686_28_gram2073_run64_eq))

def box27686_28_gram2073 : Tree 12 := .close 65 0xb265b573b273b753b562b732b781b28152b6b175b265b573b792b781b281b19852b6b265b1848193b5739173b781b2818471827192a0a940b398b198b1849174b79387939783b183987382739740b39898a387a392a38193a9839873a273527391732173a0739073a34140313270a940974084939783a07391435371437132717031
private theorem box27686_28_gram2073_checked : box27686_28_gram2073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2071_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2073_run (by decide +kernel)

def box27686_28_gram2071 : Tree 12 := .split 12 0x984084a787a380a3a073a341403175a1a471437197317031 3 7 (50360198565897) box27686_28_gram2072 box27686_28_gram2073
private theorem box27686_28_gram2071_checked : box27686_28_gram2071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2070_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2071_run box27686_28_gram2071_left_eq box27686_28_gram2071_right_eq box27686_28_gram2072_checked box27686_28_gram2073_checked

private def box27686_28_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2070_right.bind (run row27686Orientation.signs 14 0x97314031a940984084a7a67587a380a3a07387a175a1a471a3714371))).map Grid.toRows)
private def box27686_28_gram2074_run0 : Option (Grid 12) := box27686_28_gram2074_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2074_run0_eq : (box27686_28_gram2070_right.bind (run row27686Orientation.signs 14 0x97314031a940984084a7a67587a380a3a07387a175a1a471a3714371)) = box27686_28_gram2074_run0 := by decide +kernel

private theorem box27686_28_gram2074_run : box27686_28_gram2070_right.bind (run row27686Orientation.signs 14 0x97314031a940984084a7a67587a380a3a07387a175a1a471a3714371) = box27686_28_gram2074_run0 :=
  box27686_28_gram2074_run0_eq

private def box27686_28_gram2074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2074_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2074_left : Option (Grid 12) := box27686_28_gram2074_leftRows.map Grid.ofRows
private theorem box27686_28_gram2074_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2074_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2074_left := by decide +kernel

private def box27686_28_gram2074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2074_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2074_right : Option (Grid 12) := box27686_28_gram2074_rightRows.map Grid.ofRows
private theorem box27686_28_gram2074_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2074_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2074_right := by decide +kernel

private def box27686_28_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2074_left.bind (run row27686Orientation.signs 32 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a5819397839873a65363529571a9409740914087a38493a9839873a27352732173a0736372a341403132709840974084a797a387a38493807391439043a371537143717031))).map Grid.toRows)
private def box27686_28_gram2075_run0 : Option (Grid 12) := box27686_28_gram2075_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2075_run0_eq : (box27686_28_gram2074_left.bind (run row27686Orientation.signs 32 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a5819397839873a65363529571a9409740914087a38493a9839873a27352732173a0736372a341403132709840974084a797a387a38493807391439043a371537143717031)) = box27686_28_gram2075_run0 := by decide +kernel

private def box27686_28_gram2075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2075_run0.bind (run row27686Orientation.signs 32 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a581939783))).map Grid.toRows)
private def box27686_28_gram2075_run32 : Option (Grid 12) := box27686_28_gram2075_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2075_run32_eq : (box27686_28_gram2075_run0.bind (run row27686Orientation.signs 32 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a581939783)) = box27686_28_gram2075_run32 := by decide +kernel

private def box27686_28_gram2075_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2075_run32.bind (run row27686Orientation.signs 2 0x21862165))).map Grid.toRows)
private def box27686_28_gram2075_run64 : Option (Grid 12) := box27686_28_gram2075_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2075_run64_eq : (box27686_28_gram2075_run32.bind (run row27686Orientation.signs 2 0x21862165)) = box27686_28_gram2075_run64 := by decide +kernel

private theorem box27686_28_gram2075_run : box27686_28_gram2074_left.bind (run row27686Orientation.signs 66 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a5819397839873a65363529571a9409740914087a38493a9839873a27352732173a0736372a341403132709840974084a797a387a38493807391439043a371537143717031) = box27686_28_gram2075_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a5819397839873a65363529571a9409740914087a38493a9839873a27352732173a0736372a341403132709840974084a797a387a38493807391439043a371537143717031 box27686_28_gram2075_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a581939783 box27686_28_gram2075_run32_eq (box27686_28_gram2075_run64_eq))

def box27686_28_gram2075 : Tree 12 := .close 66 0x2186216582a3a3826182826186b996b898b661a59671a6218621762186b996b896a561a59671a621862161a576a2a62161a582738741a62161a58471a62161a5819397839873a65363529571a9409740914087a38493a9839873a27352732173a0736372a341403132709840974084a797a387a38493807391439043a371537143717031
private theorem box27686_28_gram2075_checked : box27686_28_gram2075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2074_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2075_run (by decide +kernel)

private def box27686_28_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2074_right.bind (run row27686Orientation.signs 25 0x6352914087a35273217390436372a341503140313270a9409840974084a787a38493807391439043a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram2076_run0 : Option (Grid 12) := box27686_28_gram2076_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2076_run0_eq : (box27686_28_gram2074_right.bind (run row27686Orientation.signs 25 0x6352914087a35273217390436372a341503140313270a9409840974084a787a38493807391439043a3716371537143717031)) = box27686_28_gram2076_run0 := by decide +kernel

private theorem box27686_28_gram2076_run : box27686_28_gram2074_right.bind (run row27686Orientation.signs 25 0x6352914087a35273217390436372a341503140313270a9409840974084a787a38493807391439043a3716371537143717031) = box27686_28_gram2076_run0 :=
  box27686_28_gram2076_run0_eq

private def box27686_28_gram2076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2076_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2076_left : Option (Grid 12) := box27686_28_gram2076_leftRows.map Grid.ofRows
private theorem box27686_28_gram2076_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2076_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2076_left := by decide +kernel

private def box27686_28_gram2076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2076_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2076_right : Option (Grid 12) := box27686_28_gram2076_rightRows.map Grid.ofRows
private theorem box27686_28_gram2076_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2076_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2076_right := by decide +kernel

private def box27686_28_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2076_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a38193827363528261a6218621a940914086b996b861a598a387a396a390a3a983a27382735273a073a65363525371a341862132a0a94061a5a67587a382a381939873a27382735273a65375a182a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2077_run0 : Option (Grid 12) := box27686_28_gram2077_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2077_run0_eq : (box27686_28_gram2076_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a38193827363528261a6218621a940914086b996b861a598a387a396a390a3a983a27382735273a073a65363525371a341862132a0a94061a5a67587a382a381939873a27382735273a65375a182a1a471a051a341)) = box27686_28_gram2077_run0 := by decide +kernel

private def box27686_28_gram2077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2077_run0.bind (run row27686Orientation.signs 16 0x862186b996b861a598a396a38193827363528261a6218621a940914086b996b8))).map Grid.toRows)
private def box27686_28_gram2077_run32 : Option (Grid 12) := box27686_28_gram2077_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2077_run32_eq : (box27686_28_gram2077_run0.bind (run row27686Orientation.signs 16 0x862186b996b861a598a396a38193827363528261a6218621a940914086b996b8)) = box27686_28_gram2077_run32 := by decide +kernel

private theorem box27686_28_gram2077_run : box27686_28_gram2076_left.bind (run row27686Orientation.signs 48 0x862186b996b861a598a396a38193827363528261a6218621a940914086b996b861a598a387a396a390a3a983a27382735273a073a65363525371a341862132a0a94061a5a67587a382a381939873a27382735273a65375a182a1a471a051a341) = box27686_28_gram2077_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862186b996b861a598a396a38193827363528261a6218621a940914086b996b861a598a387a396a390a3a983a27382735273a073a65363525371a341862132a0a94061a5a67587a382a381939873a27382735273a65375a182a1a471a051a341 box27686_28_gram2077_run0_eq (box27686_28_gram2077_run32_eq)

def box27686_28_gram2077 : Tree 12 := .close 48 0x862186b996b861a598a396a38193827363528261a6218621a940914086b996b861a598a387a396a390a3a983a27382735273a073a65363525371a341862132a0a94061a5a67587a382a381939873a27382735273a65375a182a1a471a051a341
private theorem box27686_28_gram2077_checked : box27686_28_gram2077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2076_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2077_run (by decide +kernel)

private def box27686_28_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2076_right.bind (run row27686Orientation.signs 32 0x826186b996b861a598a39671a62186217621a9409740914086b961a598a397a396a38193a9839873a2738273a0739143904376926352a3414031a62192a0a940974043a761a5a67597a387a396a392a3a983a2735273a073a65375a182a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2078_run0 : Option (Grid 12) := box27686_28_gram2078_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2078_run0_eq : (box27686_28_gram2076_right.bind (run row27686Orientation.signs 32 0x826186b996b861a598a39671a62186217621a9409740914086b961a598a397a396a38193a9839873a2738273a0739143904376926352a3414031a62192a0a940974043a761a5a67597a387a396a392a3a983a2735273a073a65375a182a1a471a051a341)) = box27686_28_gram2078_run0 := by decide +kernel

private def box27686_28_gram2078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2078_run0.bind (run row27686Orientation.signs 18 0x826186b996b861a598a39671a62186217621a9409740914086b961a598a397a396a38193))).map Grid.toRows)
private def box27686_28_gram2078_run32 : Option (Grid 12) := box27686_28_gram2078_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2078_run32_eq : (box27686_28_gram2078_run0.bind (run row27686Orientation.signs 18 0x826186b996b861a598a39671a62186217621a9409740914086b961a598a397a396a38193)) = box27686_28_gram2078_run32 := by decide +kernel

private theorem box27686_28_gram2078_run : box27686_28_gram2076_right.bind (run row27686Orientation.signs 50 0x826186b996b861a598a39671a62186217621a9409740914086b961a598a397a396a38193a9839873a2738273a0739143904376926352a3414031a62192a0a940974043a761a5a67597a387a396a392a3a983a2735273a073a65375a182a1a471a051a341) = box27686_28_gram2078_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x826186b996b861a598a39671a62186217621a9409740914086b961a598a397a396a38193a9839873a2738273a0739143904376926352a3414031a62192a0a940974043a761a5a67597a387a396a392a3a983a2735273a073a65375a182a1a471a051a341 box27686_28_gram2078_run0_eq (box27686_28_gram2078_run32_eq)

def box27686_28_gram2078 : Tree 12 := .close 50 0x826186b996b861a598a39671a62186217621a9409740914086b961a598a397a396a38193a9839873a2738273a0739143904376926352a3414031a62192a0a940974043a761a5a67597a387a396a392a3a983a2735273a073a65375a182a1a471a051a341
private theorem box27686_28_gram2078_checked : box27686_28_gram2078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2076_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2078_run (by decide +kernel)

def box27686_28_gram2076 : Tree 12 := .split 25 0x6352914087a35273217390436372a341503140313270a9409840974084a787a38493807391439043a3716371537143717031 1 10 (135870877542342) box27686_28_gram2077 box27686_28_gram2078
private theorem box27686_28_gram2076_checked : box27686_28_gram2076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2074_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2076_run box27686_28_gram2076_left_eq box27686_28_gram2076_right_eq box27686_28_gram2077_checked box27686_28_gram2078_checked

def box27686_28_gram2074 : Tree 12 := .split 14 0x97314031a940984084a7a67587a380a3a07387a175a1a471a3714371 3 7 (50360198565897) box27686_28_gram2075 box27686_28_gram2076
private theorem box27686_28_gram2074_checked : box27686_28_gram2074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2070_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2074_run box27686_28_gram2074_left_eq box27686_28_gram2074_right_eq box27686_28_gram2075_checked box27686_28_gram2076_checked

def box27686_28_gram2070 : Tree 12 := .split 0 0x0 1 7 (-84321838097613) box27686_28_gram2071 box27686_28_gram2074
private theorem box27686_28_gram2070_checked : box27686_28_gram2070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2064_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2070_run box27686_28_gram2070_left_eq box27686_28_gram2070_right_eq box27686_28_gram2071_checked box27686_28_gram2074_checked

def box27686_28_gram2064 : Tree 12 := .split 6 0x923040313270507343717031 1 10 (130234429369519) box27686_28_gram2065 box27686_28_gram2070
theorem box27686_28_gram2064_checked : box27686_28_gram2064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2063_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2064_run box27686_28_gram2064_left_eq box27686_28_gram2064_right_eq box27686_28_gram2065_checked box27686_28_gram2070_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
