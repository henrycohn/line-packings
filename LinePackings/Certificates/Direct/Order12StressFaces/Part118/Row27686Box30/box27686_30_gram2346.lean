module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2345_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_30_gram2346_run0 : Option (Grid 12) := box27686_30_gram2346_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2346_run0_eq : (box27686_30_gram2345_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram2346_run0 := by decide +kernel

private theorem box27686_30_gram2346_run : box27686_30_gram2345_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram2346_run0 :=
  box27686_30_gram2346_run0_eq

private def box27686_30_gram2346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2346_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2346_left : Option (Grid 12) := box27686_30_gram2346_leftRows.map Grid.ofRows
private theorem box27686_30_gram2346_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2346_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2346_left := by decide +kernel

private def box27686_30_gram2346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2346_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2346_right : Option (Grid 12) := box27686_30_gram2346_rightRows.map Grid.ofRows
private theorem box27686_30_gram2346_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2346_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2346_right := by decide +kernel

private theorem box27686_30_gram2347_run : box27686_30_gram2346_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2346_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2346_left

private def box27686_30_gram2347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2346_left 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2347_left : Option (Grid 12) := box27686_30_gram2347_leftRows.map Grid.ofRows
private theorem box27686_30_gram2347_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2346_left 0 0 1 7 (-84639442869885) false = box27686_30_gram2347_left := by decide +kernel

private def box27686_30_gram2347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2346_left 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2347_right : Option (Grid 12) := box27686_30_gram2347_rightRows.map Grid.ofRows
private theorem box27686_30_gram2347_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2346_left 0 0 1 7 (-84639442869885) true = box27686_30_gram2347_right := by decide +kernel

private def box27686_30_gram2348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2347_left.bind (run row27686Orientation.signs 28 0x71a8879381939873917397319174978387a1819391739174978398739840974084a787a38493a341403180a3a073a471a371437197317031))).map Grid.toRows)
private def box27686_30_gram2348_run0 : Option (Grid 12) := box27686_30_gram2348_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2348_run0_eq : (box27686_30_gram2347_left.bind (run row27686Orientation.signs 28 0x71a8879381939873917397319174978387a1819391739174978398739840974084a787a38493a341403180a3a073a471a371437197317031)) = box27686_30_gram2348_run0 := by decide +kernel

private theorem box27686_30_gram2348_run : box27686_30_gram2347_left.bind (run row27686Orientation.signs 28 0x71a8879381939873917397319174978387a1819391739174978398739840974084a787a38493a341403180a3a073a471a371437197317031) = box27686_30_gram2348_run0 :=
  box27686_30_gram2348_run0_eq

def box27686_30_gram2348 : Tree 12 := .close 28 0x71a8879381939873917397319174978387a1819391739174978398739840974084a787a38493a341403180a3a073a471a371437197317031
private theorem box27686_30_gram2348_checked : box27686_30_gram2348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2347_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2348_run (by decide +kernel)

private def box27686_30_gram2349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2347_right.bind (run row27686Orientation.signs 17 0x80738493a3414031984084a787a380a3a07387a175a184a1a471a371437197317031))).map Grid.toRows)
private def box27686_30_gram2349_run0 : Option (Grid 12) := box27686_30_gram2349_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2349_run0_eq : (box27686_30_gram2347_right.bind (run row27686Orientation.signs 17 0x80738493a3414031984084a787a380a3a07387a175a184a1a471a371437197317031)) = box27686_30_gram2349_run0 := by decide +kernel

private theorem box27686_30_gram2349_run : box27686_30_gram2347_right.bind (run row27686Orientation.signs 17 0x80738493a3414031984084a787a380a3a07387a175a184a1a471a371437197317031) = box27686_30_gram2349_run0 :=
  box27686_30_gram2349_run0_eq

private def box27686_30_gram2349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2349_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2349_left : Option (Grid 12) := box27686_30_gram2349_leftRows.map Grid.ofRows
private theorem box27686_30_gram2349_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2349_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2349_left := by decide +kernel

private def box27686_30_gram2349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2349_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2349_right : Option (Grid 12) := box27686_30_gram2349_rightRows.map Grid.ofRows
private theorem box27686_30_gram2349_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2349_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2349_right := by decide +kernel

private def box27686_30_gram2350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2349_left.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740b39891748193978398739173907387a18193978387a184719740914081939873527321739043403132709740914087a3849391439043a3715371437170319840))).map Grid.toRows)
private def box27686_30_gram2350_run0 : Option (Grid 12) := box27686_30_gram2350_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2350_run0_eq : (box27686_30_gram2349_left.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740b39891748193978398739173907387a18193978387a184719740914081939873527321739043403132709740914087a3849391439043a3715371437170319840)) = box27686_30_gram2350_run0 := by decide +kernel

private def box27686_30_gram2350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2350_run0.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740))).map Grid.toRows)
private def box27686_30_gram2350_run32 : Option (Grid 12) := box27686_30_gram2350_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2350_run32_eq : (box27686_30_gram2350_run0.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740)) = box27686_30_gram2350_run32 := by decide +kernel

private def box27686_30_gram2350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2350_run32.bind (run row27686Orientation.signs 25 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6))).map Grid.toRows)
private def box27686_30_gram2350_run64 : Option (Grid 12) := box27686_30_gram2350_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2350_run64_eq : (box27686_30_gram2350_run32.bind (run row27686Orientation.signs 25 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6)) = box27686_30_gram2350_run64 := by decide +kernel

private theorem box27686_30_gram2350_run : box27686_30_gram2349_left.bind (run row27686Orientation.signs 89 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740b39891748193978398739173907387a18193978387a184719740914081939873527321739043403132709740914087a3849391439043a3715371437170319840) = box27686_30_gram2350_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740b39891748193978398739173907387a18193978387a184719740914081939873527321739043403132709740914087a3849391439043a3715371437170319840 box27686_30_gram2350_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740 box27686_30_gram2350_run32_eq (box27686_30_gram2350_run64_eq))

def box27686_30_gram2350 : Tree 12 := .close 89 0xb1626152b28121b8b19852b6b175b265917481939783987382739173b562b162615287a1b781b281b57187419740b19852b6b265b1849174819397839873b5738273917387a1b781b2818471874190319740b398b198b1849174b79381939783b18398738273917387a18471874190319740b39891748193978398739173907387a18193978387a184719740914081939873527321739043403132709740914087a3849391439043a3715371437170319840
private theorem box27686_30_gram2350_checked : box27686_30_gram2350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2349_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2350_run (by decide +kernel)

private def box27686_30_gram2351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2349_right.bind (run row27686Orientation.signs 32 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031b3989174819397839873917387a184a1847181939783917387a1974081939783987352732173904340313270974087a3849391439043a3715371437170319840))).map Grid.toRows)
private def box27686_30_gram2351_run0 : Option (Grid 12) := box27686_30_gram2351_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2351_run0_eq : (box27686_30_gram2349_right.bind (run row27686Orientation.signs 32 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031b3989174819397839873917387a184a1847181939783917387a1974081939783987352732173904340313270974087a3849391439043a3715371437170319840)) = box27686_30_gram2351_run0 := by decide +kernel

private def box27686_30_gram2351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2351_run0.bind (run row27686Orientation.signs 32 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031))).map Grid.toRows)
private def box27686_30_gram2351_run32 : Option (Grid 12) := box27686_30_gram2351_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2351_run32_eq : (box27686_30_gram2351_run0.bind (run row27686Orientation.signs 32 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031)) = box27686_30_gram2351_run32 := by decide +kernel

private def box27686_30_gram2351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2351_run32.bind (run row27686Orientation.signs 18 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741))).map Grid.toRows)
private def box27686_30_gram2351_run64 : Option (Grid 12) := box27686_30_gram2351_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2351_run64_eq : (box27686_30_gram2351_run32.bind (run row27686Orientation.signs 18 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741)) = box27686_30_gram2351_run64 := by decide +kernel

private theorem box27686_30_gram2351_run : box27686_30_gram2349_right.bind (run row27686Orientation.signs 82 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031b3989174819397839873917387a184a1847181939783917387a1974081939783987352732173904340313270974087a3849391439043a3715371437170319840) = box27686_30_gram2351_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031b3989174819397839873917387a184a1847181939783917387a1974081939783987352732173904340313270974087a3849391439043a3715371437170319840 box27686_30_gram2351_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031 box27686_30_gram2351_run32_eq (box27686_30_gram2351_run64_eq))

def box27686_30_gram2351 : Tree 12 := .close 82 0x7251752121b852b6b175b2658193987382739173b562b162615287a1b781b281b5718741b19852b6b265b1849174819397839873b5738273917387a184a1b781b28187419740b398b198b1849174b79381939783b18398738273917387a1847187419031b3989174819397839873917387a184a1847181939783917387a1974081939783987352732173904340313270974087a3849391439043a3715371437170319840
private theorem box27686_30_gram2351_checked : box27686_30_gram2351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2349_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2351_run (by decide +kernel)

def box27686_30_gram2349 : Tree 12 := .split 17 0x80738493a3414031984084a787a380a3a07387a175a184a1a471a371437197317031 3 7 (51137553204794) box27686_30_gram2350 box27686_30_gram2351
private theorem box27686_30_gram2349_checked : box27686_30_gram2349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2347_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2349_run box27686_30_gram2349_left_eq box27686_30_gram2349_right_eq box27686_30_gram2350_checked box27686_30_gram2351_checked

def box27686_30_gram2347 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram2348 box27686_30_gram2349
private theorem box27686_30_gram2347_checked : box27686_30_gram2347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2346_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2347_run box27686_30_gram2347_left_eq box27686_30_gram2347_right_eq box27686_30_gram2348_checked box27686_30_gram2349_checked

private theorem box27686_30_gram2352_run : box27686_30_gram2346_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2346_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2346_right

private def box27686_30_gram2352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2346_right 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2352_left : Option (Grid 12) := box27686_30_gram2352_leftRows.map Grid.ofRows
private theorem box27686_30_gram2352_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2346_right 0 0 1 7 (-84639442869885) false = box27686_30_gram2352_left := by decide +kernel

private def box27686_30_gram2352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2346_right 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2352_right : Option (Grid 12) := box27686_30_gram2352_rightRows.map Grid.ofRows
private theorem box27686_30_gram2352_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2346_right 0 0 1 7 (-84639442869885) true = box27686_30_gram2352_right := by decide +kernel

private def box27686_30_gram2353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2352_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031))).map Grid.toRows)
private def box27686_30_gram2353_run0 : Option (Grid 12) := box27686_30_gram2353_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2353_run0_eq : (box27686_30_gram2352_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031)) = box27686_30_gram2353_run0 := by decide +kernel

private theorem box27686_30_gram2353_run : box27686_30_gram2352_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031) = box27686_30_gram2353_run0 :=
  box27686_30_gram2353_run0_eq

private def box27686_30_gram2353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2353_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2353_left : Option (Grid 12) := box27686_30_gram2353_leftRows.map Grid.ofRows
private theorem box27686_30_gram2353_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2353_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2353_left := by decide +kernel

private def box27686_30_gram2353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2353_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2353_right : Option (Grid 12) := box27686_30_gram2353_rightRows.map Grid.ofRows
private theorem box27686_30_gram2353_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2353_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2353_right := by decide +kernel

private def box27686_30_gram2354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2353_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b39892a3879381939783b0839873a27352739073807332a09740914097a387a3a9832173a0739073a34140313270a9409740b39884939873a0739143537143717031))).map Grid.toRows)
private def box27686_30_gram2354_run0 : Option (Grid 12) := box27686_30_gram2354_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2354_run0_eq : (box27686_30_gram2353_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b39892a3879381939783b0839873a27352739073807332a09740914097a387a3a9832173a0739073a34140313270a9409740b39884939873a0739143537143717031)) = box27686_30_gram2354_run0 := by decide +kernel

private def box27686_30_gram2354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2354_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b398))).map Grid.toRows)
private def box27686_30_gram2354_run32 : Option (Grid 12) := box27686_30_gram2354_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2354_run32_eq : (box27686_30_gram2354_run0.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b398)) = box27686_30_gram2354_run32 := by decide +kernel

private def box27686_30_gram2354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2354_run32.bind (run row27686Orientation.signs 22 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0))).map Grid.toRows)
private def box27686_30_gram2354_run64 : Option (Grid 12) := box27686_30_gram2354_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2354_run64_eq : (box27686_30_gram2354_run32.bind (run row27686Orientation.signs 22 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0)) = box27686_30_gram2354_run64 := by decide +kernel

private theorem box27686_30_gram2354_run : box27686_30_gram2353_left.bind (run row27686Orientation.signs 86 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b39892a3879381939783b0839873a27352739073807332a09740914097a387a3a9832173a0739073a34140313270a9409740b39884939873a0739143537143717031) = box27686_30_gram2354_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b39892a3879381939783b0839873a27352739073807332a09740914097a387a3a9832173a0739073a34140313270a9409740b39884939873a0739143537143717031 box27686_30_gram2354_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b398 box27686_30_gram2354_run32_eq (box27686_30_gram2354_run64_eq))

def box27686_30_gram2354 : Tree 12 := .close 86 0xa15252b6b573b732b281b175b265b5738273b792b398b198b26587939873b573b792b265b573b792b28192a0a9409740b7a8b265b57382739073b792b398b265b1849873b573ba81b781b7409740b398b198b09887938193b1839873917390738073847192a0a9409740b39892a3879381939783b0839873a27352739073807332a09740914097a387a3a9832173a0739073a34140313270a9409740b39884939873a0739143537143717031
private theorem box27686_30_gram2354_checked : box27686_30_gram2354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2353_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2354_run (by decide +kernel)

private def box27686_30_gram2355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2353_right.bind (run row27686Orientation.signs 31 0xb183a940b398879381939173907397409783b0839873907380739740b39887a398732173a07390736372a341403132709740849391435371437132717031))).map Grid.toRows)
private def box27686_30_gram2355_run0 : Option (Grid 12) := box27686_30_gram2355_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2355_run0_eq : (box27686_30_gram2353_right.bind (run row27686Orientation.signs 31 0xb183a940b398879381939173907397409783b0839873907380739740b39887a398732173a07390736372a341403132709740849391435371437132717031)) = box27686_30_gram2355_run0 := by decide +kernel

private theorem box27686_30_gram2355_run : box27686_30_gram2353_right.bind (run row27686Orientation.signs 31 0xb183a940b398879381939173907397409783b0839873907380739740b39887a398732173a07390736372a341403132709740849391435371437132717031) = box27686_30_gram2355_run0 :=
  box27686_30_gram2355_run0_eq

private def box27686_30_gram2355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2355_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2355_left : Option (Grid 12) := box27686_30_gram2355_leftRows.map Grid.ofRows
private theorem box27686_30_gram2355_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2355_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2355_left := by decide +kernel

private def box27686_30_gram2355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2355_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2355_right : Option (Grid 12) := box27686_30_gram2355_rightRows.map Grid.ofRows
private theorem box27686_30_gram2355_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2355_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2355_right := by decide +kernel

private def box27686_30_gram2356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2355_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b261b398b19852b661a5b265b184917498a3b2a381939783b573a27382739173a6536352ba81b781a341a940b398b19884a7917498a397a387a3b793a983527375a1a471a341))).map Grid.toRows)
private def box27686_30_gram2356_run0 : Option (Grid 12) := box27686_30_gram2356_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2356_run0_eq : (box27686_30_gram2355_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b261b398b19852b661a5b265b184917498a3b2a381939783b573a27382739173a6536352ba81b781a341a940b398b19884a7917498a397a387a3b793a983527375a1a471a341)) = box27686_30_gram2356_run0 := by decide +kernel

private def box27686_30_gram2356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2356_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b281b261b398b198))).map Grid.toRows)
private def box27686_30_gram2356_run32 : Option (Grid 12) := box27686_30_gram2356_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2356_run32_eq : (box27686_30_gram2356_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b281b261b398b198)) = box27686_30_gram2356_run32 := by decide +kernel

private theorem box27686_30_gram2356_run : box27686_30_gram2355_left.bind (run row27686Orientation.signs 39 0xb753b562b732b281b261b398b19852b661a5b265b184917498a3b2a381939783b573a27382739173a6536352ba81b781a341a940b398b19884a7917498a397a387a3b793a983527375a1a471a341) = box27686_30_gram2356_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b562b732b281b261b398b19852b661a5b265b184917498a3b2a381939783b573a27382739173a6536352ba81b781a341a940b398b19884a7917498a397a387a3b793a983527375a1a471a341 box27686_30_gram2356_run0_eq (box27686_30_gram2356_run32_eq)

def box27686_30_gram2356 : Tree 12 := .close 39 0xb753b562b732b281b261b398b19852b661a5b265b184917498a3b2a381939783b573a27382739173a6536352ba81b781a341a940b398b19884a7917498a397a387a3b793a983527375a1a471a341
private theorem box27686_30_gram2356_checked : box27686_30_gram2356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2355_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2356_run (by decide +kernel)

private def box27686_30_gram2357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2355_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573ba92b792b7a8b398b26598a3b573ba81b781a34192a0a940b740b398b198b09898a392a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2357_run0 : Option (Grid 12) := box27686_30_gram2357_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2357_run0_eq : (box27686_30_gram2355_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573ba92b792b7a8b398b26598a3b573ba81b781a34192a0a940b740b398b198b09898a392a390a3a983a2735273a07375a1a471a051a341)) = box27686_30_gram2357_run0 := by decide +kernel

private theorem box27686_30_gram2357_run : box27686_30_gram2355_right.bind (run row27686Orientation.signs 30 0x52b6b2a3b573ba92b792b7a8b398b26598a3b573ba81b781a34192a0a940b740b398b198b09898a392a390a3a983a2735273a07375a1a471a051a341) = box27686_30_gram2357_run0 :=
  box27686_30_gram2357_run0_eq

def box27686_30_gram2357 : Tree 12 := .close 30 0x52b6b2a3b573ba92b792b7a8b398b26598a3b573ba81b781a34192a0a940b740b398b198b09898a392a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_30_gram2357_checked : box27686_30_gram2357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2355_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2357_run (by decide +kernel)

def box27686_30_gram2355 : Tree 12 := .split 31 0xb183a940b398879381939173907397409783b0839873907380739740b39887a398732173a07390736372a341403132709740849391435371437132717031 1 10 (136536296550634) box27686_30_gram2356 box27686_30_gram2357
private theorem box27686_30_gram2355_checked : box27686_30_gram2355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2353_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2355_run box27686_30_gram2355_left_eq box27686_30_gram2355_right_eq box27686_30_gram2356_checked box27686_30_gram2357_checked

def box27686_30_gram2353 : Tree 12 := .split 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031 3 7 (51137553204794) box27686_30_gram2354 box27686_30_gram2355
private theorem box27686_30_gram2353_checked : box27686_30_gram2353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2352_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2353_run box27686_30_gram2353_left_eq box27686_30_gram2353_right_eq box27686_30_gram2354_checked box27686_30_gram2355_checked

private def box27686_30_gram2358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2352_right.bind (run row27686Orientation.signs 16 0x97314031984084a787a380a3a0738073507387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram2358_run0 : Option (Grid 12) := box27686_30_gram2358_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2358_run0_eq : (box27686_30_gram2352_right.bind (run row27686Orientation.signs 16 0x97314031984084a787a380a3a0738073507387a175a1a471a371637143717031)) = box27686_30_gram2358_run0 := by decide +kernel

private theorem box27686_30_gram2358_run : box27686_30_gram2352_right.bind (run row27686Orientation.signs 16 0x97314031984084a787a380a3a0738073507387a175a1a471a371637143717031) = box27686_30_gram2358_run0 :=
  box27686_30_gram2358_run0_eq

private def box27686_30_gram2358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2358_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2358_left : Option (Grid 12) := box27686_30_gram2358_leftRows.map Grid.ofRows
private theorem box27686_30_gram2358_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2358_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2358_left := by decide +kernel

private def box27686_30_gram2358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2358_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2358_right : Option (Grid 12) := box27686_30_gram2358_rightRows.map Grid.ofRows
private theorem box27686_30_gram2358_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2358_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2358_right := by decide +kernel

private def box27686_30_gram2359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2358_left.bind (run row27686Orientation.signs 17 0x9840974084a787a3849321738073a3414031327091436372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2359_run0 : Option (Grid 12) := box27686_30_gram2359_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2359_run0_eq : (box27686_30_gram2358_left.bind (run row27686Orientation.signs 17 0x9840974084a787a3849321738073a3414031327091436372a3715371437170313270)) = box27686_30_gram2359_run0 := by decide +kernel

private theorem box27686_30_gram2359_run : box27686_30_gram2358_left.bind (run row27686Orientation.signs 17 0x9840974084a787a3849321738073a3414031327091436372a3715371437170313270) = box27686_30_gram2359_run0 :=
  box27686_30_gram2359_run0_eq

private def box27686_30_gram2359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2359_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2359_left : Option (Grid 12) := box27686_30_gram2359_leftRows.map Grid.ofRows
private theorem box27686_30_gram2359_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2359_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2359_left := by decide +kernel

private def box27686_30_gram2359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2359_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2359_right : Option (Grid 12) := box27686_30_gram2359_rightRows.map Grid.ofRows
private theorem box27686_30_gram2359_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2359_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2359_right := by decide +kernel

private def box27686_30_gram2360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2359_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a382736352a6218621a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67587a35273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2360_run0 : Option (Grid 12) := box27686_30_gram2360_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2360_run0_eq : (box27686_30_gram2359_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a382736352a6218621a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67587a35273a07375a182a1a471a371)) = box27686_30_gram2360_run0 := by decide +kernel

private def box27686_30_gram2360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2360_run0.bind (run row27686Orientation.signs 6 0x8162826186b996b861a598a3))).map Grid.toRows)
private def box27686_30_gram2360_run32 : Option (Grid 12) := box27686_30_gram2360_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2360_run32_eq : (box27686_30_gram2360_run0.bind (run row27686Orientation.signs 6 0x8162826186b996b861a598a3)) = box27686_30_gram2360_run32 := by decide +kernel

private theorem box27686_30_gram2360_run : box27686_30_gram2359_left.bind (run row27686Orientation.signs 38 0x8162826186b996b861a598a396a382736352a6218621a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67587a35273a07375a182a1a471a371) = box27686_30_gram2360_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x8162826186b996b861a598a396a382736352a6218621a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67587a35273a07375a182a1a471a371 box27686_30_gram2360_run0_eq (box27686_30_gram2360_run32_eq)

def box27686_30_gram2360 : Tree 12 := .close 38 0x8162826186b996b861a598a396a382736352a6218621a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67587a35273a07375a182a1a471a371
private theorem box27686_30_gram2360_checked : box27686_30_gram2360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2359_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2360_run (by decide +kernel)

private def box27686_30_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2359_right.bind (run row27686Orientation.signs 32 0x529696759562763263a996b896a392a39783987363529571a621862192a0a9409740914086b961a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a35273a073765375a182a1a471a341))).map Grid.toRows)
private def box27686_30_gram2361_run0 : Option (Grid 12) := box27686_30_gram2361_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2361_run0_eq : (box27686_30_gram2359_right.bind (run row27686Orientation.signs 32 0x529696759562763263a996b896a392a39783987363529571a621862192a0a9409740914086b961a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a35273a073765375a182a1a471a341)) = box27686_30_gram2361_run0 := by decide +kernel

private def box27686_30_gram2361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2361_run0.bind (run row27686Orientation.signs 18 0x529696759562763263a996b896a392a39783987363529571a621862192a0a94097409140))).map Grid.toRows)
private def box27686_30_gram2361_run32 : Option (Grid 12) := box27686_30_gram2361_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2361_run32_eq : (box27686_30_gram2361_run0.bind (run row27686Orientation.signs 18 0x529696759562763263a996b896a392a39783987363529571a621862192a0a94097409140)) = box27686_30_gram2361_run32 := by decide +kernel

private theorem box27686_30_gram2361_run : box27686_30_gram2359_right.bind (run row27686Orientation.signs 50 0x529696759562763263a996b896a392a39783987363529571a621862192a0a9409740914086b961a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a35273a073765375a182a1a471a341) = box27686_30_gram2361_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x529696759562763263a996b896a392a39783987363529571a621862192a0a9409740914086b961a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a35273a073765375a182a1a471a341 box27686_30_gram2361_run0_eq (box27686_30_gram2361_run32_eq)

def box27686_30_gram2361 : Tree 12 := .close 50 0x529696759562763263a996b896a392a39783987363529571a621862192a0a9409740914086b961a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341403132a0a940914043a7a67587a35273a073765375a182a1a471a341
private theorem box27686_30_gram2361_checked : box27686_30_gram2361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2359_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2361_run (by decide +kernel)

def box27686_30_gram2359 : Tree 12 := .split 17 0x9840974084a787a3849321738073a3414031327091436372a3715371437170313270 1 10 (136536296550634) box27686_30_gram2360 box27686_30_gram2361
private theorem box27686_30_gram2359_checked : box27686_30_gram2359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2358_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2359_run box27686_30_gram2359_left_eq box27686_30_gram2359_right_eq box27686_30_gram2360_checked box27686_30_gram2361_checked

private def box27686_30_gram2362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2358_right.bind (run row27686Orientation.signs 20 0x97402173503140313270a940984084a787a384938073914390436372a37163715371437170313270))).map Grid.toRows)
private def box27686_30_gram2362_run0 : Option (Grid 12) := box27686_30_gram2362_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2362_run0_eq : (box27686_30_gram2358_right.bind (run row27686Orientation.signs 20 0x97402173503140313270a940984084a787a384938073914390436372a37163715371437170313270)) = box27686_30_gram2362_run0 := by decide +kernel

private theorem box27686_30_gram2362_run : box27686_30_gram2358_right.bind (run row27686Orientation.signs 20 0x97402173503140313270a940984084a787a384938073914390436372a37163715371437170313270) = box27686_30_gram2362_run0 :=
  box27686_30_gram2362_run0_eq

private def box27686_30_gram2362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2362_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2362_left : Option (Grid 12) := box27686_30_gram2362_leftRows.map Grid.ofRows
private theorem box27686_30_gram2362_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2362_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2362_left := by decide +kernel

private def box27686_30_gram2362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2362_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2362_right : Option (Grid 12) := box27686_30_gram2362_rightRows.map Grid.ofRows
private theorem box27686_30_gram2362_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2362_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2362_right := by decide +kernel

private def box27686_30_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2362_left.bind (run row27686Orientation.signs 32 0x716561827632826186b963a996b861a598a396a382736352a621862132a0a94086b961a598a387a396a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a3527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2363_run0 : Option (Grid 12) := box27686_30_gram2363_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2363_run0_eq : (box27686_30_gram2362_left.bind (run row27686Orientation.signs 32 0x716561827632826186b963a996b861a598a396a382736352a621862132a0a94086b961a598a387a396a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a3527375a182a1a471a051a341)) = box27686_30_gram2363_run0 := by decide +kernel

private def box27686_30_gram2363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2363_run0.bind (run row27686Orientation.signs 10 0x716561827632826186b963a996b861a598a396a3))).map Grid.toRows)
private def box27686_30_gram2363_run32 : Option (Grid 12) := box27686_30_gram2363_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2363_run32_eq : (box27686_30_gram2363_run0.bind (run row27686Orientation.signs 10 0x716561827632826186b963a996b861a598a396a3)) = box27686_30_gram2363_run32 := by decide +kernel

private theorem box27686_30_gram2363_run : box27686_30_gram2362_left.bind (run row27686Orientation.signs 42 0x716561827632826186b963a996b861a598a396a382736352a621862132a0a94086b961a598a387a396a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a3527375a182a1a471a051a341) = box27686_30_gram2363_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x716561827632826186b963a996b861a598a396a382736352a621862132a0a94086b961a598a387a396a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a3527375a182a1a471a051a341 box27686_30_gram2363_run0_eq (box27686_30_gram2363_run32_eq)

def box27686_30_gram2363 : Tree 12 := .close 42 0x716561827632826186b963a996b861a598a396a382736352a621862132a0a94086b961a598a387a396a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a3527375a182a1a471a051a341
private theorem box27686_30_gram2363_checked : box27686_30_gram2363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2362_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2363_run (by decide +kernel)

private def box27686_30_gram2364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2362_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a596a38193a983978398738273a621862186b961a587a396a381939873a2738273a6539143769263525371a341403192a032a0a94043a7a67597a387a392a3a983a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2364_run0 : Option (Grid 12) := box27686_30_gram2364_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2364_run0_eq : (box27686_30_gram2362_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a596a38193a983978398738273a621862186b961a587a396a381939873a2738273a6539143769263525371a341403192a032a0a94043a7a67597a387a392a3a983a2735273a07375a182a1a471a051a341)) = box27686_30_gram2364_run0 := by decide +kernel

private def box27686_30_gram2364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2364_run0.bind (run row27686Orientation.signs 17 0x98b69873967186217621974086b996b861a596a38193a983978398738273a6218621))).map Grid.toRows)
private def box27686_30_gram2364_run32 : Option (Grid 12) := box27686_30_gram2364_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2364_run32_eq : (box27686_30_gram2364_run0.bind (run row27686Orientation.signs 17 0x98b69873967186217621974086b996b861a596a38193a983978398738273a6218621)) = box27686_30_gram2364_run32 := by decide +kernel

private theorem box27686_30_gram2364_run : box27686_30_gram2362_right.bind (run row27686Orientation.signs 49 0x98b69873967186217621974086b996b861a596a38193a983978398738273a621862186b961a587a396a381939873a2738273a6539143769263525371a341403192a032a0a94043a7a67597a387a392a3a983a2735273a07375a182a1a471a051a341) = box27686_30_gram2364_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b69873967186217621974086b996b861a596a38193a983978398738273a621862186b961a587a396a381939873a2738273a6539143769263525371a341403192a032a0a94043a7a67597a387a392a3a983a2735273a07375a182a1a471a051a341 box27686_30_gram2364_run0_eq (box27686_30_gram2364_run32_eq)

def box27686_30_gram2364 : Tree 12 := .close 49 0x98b69873967186217621974086b996b861a596a38193a983978398738273a621862186b961a587a396a381939873a2738273a6539143769263525371a341403192a032a0a94043a7a67597a387a392a3a983a2735273a07375a182a1a471a051a341
private theorem box27686_30_gram2364_checked : box27686_30_gram2364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2362_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2364_run (by decide +kernel)

def box27686_30_gram2362 : Tree 12 := .split 20 0x97402173503140313270a940984084a787a384938073914390436372a37163715371437170313270 1 10 (136536296550634) box27686_30_gram2363 box27686_30_gram2364
private theorem box27686_30_gram2362_checked : box27686_30_gram2362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2358_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2362_run box27686_30_gram2362_left_eq box27686_30_gram2362_right_eq box27686_30_gram2363_checked box27686_30_gram2364_checked

def box27686_30_gram2358 : Tree 12 := .split 16 0x97314031984084a787a380a3a0738073507387a175a1a471a371637143717031 3 7 (51137553204794) box27686_30_gram2359 box27686_30_gram2362
private theorem box27686_30_gram2358_checked : box27686_30_gram2358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2352_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2358_run box27686_30_gram2358_left_eq box27686_30_gram2358_right_eq box27686_30_gram2359_checked box27686_30_gram2362_checked

def box27686_30_gram2352 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram2353 box27686_30_gram2358
private theorem box27686_30_gram2352_checked : box27686_30_gram2352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2346_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2352_run box27686_30_gram2352_left_eq box27686_30_gram2352_right_eq box27686_30_gram2353_checked box27686_30_gram2358_checked

def box27686_30_gram2346 : Tree 12 := .split 3 0x923032707031 1 10 (130922616308685) box27686_30_gram2347 box27686_30_gram2352
theorem box27686_30_gram2346_checked : box27686_30_gram2346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2345_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2346_run box27686_30_gram2346_left_eq box27686_30_gram2346_right_eq box27686_30_gram2347_checked box27686_30_gram2352_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
