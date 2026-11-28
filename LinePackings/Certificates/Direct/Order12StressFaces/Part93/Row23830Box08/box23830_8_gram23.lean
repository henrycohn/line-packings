module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.Bounds

/-! # Gram checks for row 23830 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_8_gram23_run : box23830_8_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_8_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_8_gram5_right

private def box23830_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram5_right 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23830_8_gram23_left : Option (Grid 12) := box23830_8_gram23_leftRows.map Grid.ofRows
private theorem box23830_8_gram23_left_eq : splitChild? row23830Orientation.signs box23830_8_gram5_right 0 0 0 5 (185612445021838) false = box23830_8_gram23_left := by decide +kernel

private def box23830_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram5_right 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23830_8_gram23_right : Option (Grid 12) := box23830_8_gram23_rightRows.map Grid.ofRows
private theorem box23830_8_gram23_right_eq : splitChild? row23830Orientation.signs box23830_8_gram5_right 0 0 0 5 (185612445021838) true = box23830_8_gram23_right := by decide +kernel

private def box23830_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram23_left.bind (run row23830Orientation.signs 3 0x738570325310))).map Grid.toRows)
private def box23830_8_gram24_run0 : Option (Grid 12) := box23830_8_gram24_run0Rows.map Grid.ofRows
private theorem box23830_8_gram24_run0_eq : (box23830_8_gram23_left.bind (run row23830Orientation.signs 3 0x738570325310)) = box23830_8_gram24_run0 := by decide +kernel

private theorem box23830_8_gram24_run : box23830_8_gram23_left.bind (run row23830Orientation.signs 3 0x738570325310) = box23830_8_gram24_run0 :=
  box23830_8_gram24_run0_eq

private def box23830_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram24_run0 0 0 1 11 (101921112011968) false).map Grid.toRows)
private def box23830_8_gram24_left : Option (Grid 12) := box23830_8_gram24_leftRows.map Grid.ofRows
private theorem box23830_8_gram24_left_eq : splitChild? row23830Orientation.signs box23830_8_gram24_run0 0 0 1 11 (101921112011968) false = box23830_8_gram24_left := by decide +kernel

private def box23830_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram24_run0 0 0 1 11 (101921112011968) true).map Grid.toRows)
private def box23830_8_gram24_right : Option (Grid 12) := box23830_8_gram24_rightRows.map Grid.ofRows
private theorem box23830_8_gram24_right_eq : splitChild? row23830Orientation.signs box23830_8_gram24_run0 0 0 1 11 (101921112011968) true = box23830_8_gram24_right := by decide +kernel

private def box23830_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram24_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051))).map Grid.toRows)
private def box23830_8_gram25_run0 : Option (Grid 12) := box23830_8_gram25_run0Rows.map Grid.ofRows
private theorem box23830_8_gram25_run0_eq : (box23830_8_gram24_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051)) = box23830_8_gram25_run0 := by decide +kernel

private theorem box23830_8_gram25_run : box23830_8_gram24_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051) = box23830_8_gram25_run0 :=
  box23830_8_gram25_run0_eq

private def box23830_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram25_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box23830_8_gram25_left : Option (Grid 12) := box23830_8_gram25_leftRows.map Grid.ofRows
private theorem box23830_8_gram25_left_eq : splitChild? row23830Orientation.signs box23830_8_gram25_run0 0 0 0 5 (174862264382303) false = box23830_8_gram25_left := by decide +kernel

private def box23830_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram25_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box23830_8_gram25_right : Option (Grid 12) := box23830_8_gram25_rightRows.map Grid.ofRows
private theorem box23830_8_gram25_right_eq : splitChild? row23830Orientation.signs box23830_8_gram25_run0 0 0 0 5 (174862264382303) true = box23830_8_gram25_right := by decide +kernel

private def box23830_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram25_left.bind (run row23830Orientation.signs 32 0x6587758685767685867576a4657286b16541742064a774a676a461b28672617276527532425165412130742071203210738576a4825361b2753271328691b251425164b091b061b0b690213074203210738598b3425370537532b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_8_gram26_run0 : Option (Grid 12) := box23830_8_gram26_run0Rows.map Grid.ofRows
private theorem box23830_8_gram26_run0_eq : (box23830_8_gram25_left.bind (run row23830Orientation.signs 32 0x6587758685767685867576a4657286b16541742064a774a676a461b28672617276527532425165412130742071203210738576a4825361b2753271328691b251425164b091b061b0b690213074203210738598b3425370537532b3514351b0514051325021505310)) = box23830_8_gram26_run0 := by decide +kernel

private def box23830_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram26_run0.bind (run row23830Orientation.signs 20 0x6587758685767685867576a4657286b16541742064a774a676a461b2867261727652753242516541))).map Grid.toRows)
private def box23830_8_gram26_run32 : Option (Grid 12) := box23830_8_gram26_run32Rows.map Grid.ofRows
private theorem box23830_8_gram26_run32_eq : (box23830_8_gram26_run0.bind (run row23830Orientation.signs 20 0x6587758685767685867576a4657286b16541742064a774a676a461b2867261727652753242516541)) = box23830_8_gram26_run32 := by decide +kernel

private theorem box23830_8_gram26_run : box23830_8_gram25_left.bind (run row23830Orientation.signs 52 0x6587758685767685867576a4657286b16541742064a774a676a461b28672617276527532425165412130742071203210738576a4825361b2753271328691b251425164b091b061b0b690213074203210738598b3425370537532b3514351b0514051325021505310) = box23830_8_gram26_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0x6587758685767685867576a4657286b16541742064a774a676a461b28672617276527532425165412130742071203210738576a4825361b2753271328691b251425164b091b061b0b690213074203210738598b3425370537532b3514351b0514051325021505310 box23830_8_gram26_run0_eq (box23830_8_gram26_run32_eq)

def box23830_8_gram26 : Tree 12 := .close 52 0x6587758685767685867576a4657286b16541742064a774a676a461b28672617276527532425165412130742071203210738576a4825361b2753271328691b251425164b091b061b0b690213074203210738598b3425370537532b3514351b0514051325021505310
private theorem box23830_8_gram26_checked : box23830_8_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram26_run (by decide +kernel)

private def box23830_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram25_right.bind (run row23830Orientation.signs 32 0x738586936352753273856572617275326541738576a4753274207385825342537532713264b091b061b071203210738598b37053b3514351b051405121505310))).map Grid.toRows)
private def box23830_8_gram27_run0 : Option (Grid 12) := box23830_8_gram27_run0Rows.map Grid.ofRows
private theorem box23830_8_gram27_run0_eq : (box23830_8_gram25_right.bind (run row23830Orientation.signs 32 0x738586936352753273856572617275326541738576a4753274207385825342537532713264b091b061b071203210738598b37053b3514351b051405121505310)) = box23830_8_gram27_run0 := by decide +kernel

private theorem box23830_8_gram27_run : box23830_8_gram25_right.bind (run row23830Orientation.signs 32 0x738586936352753273856572617275326541738576a4753274207385825342537532713264b091b061b071203210738598b37053b3514351b051405121505310) = box23830_8_gram27_run0 :=
  box23830_8_gram27_run0_eq

private def box23830_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram27_run0 0 0 1 11 (96228963610977) false).map Grid.toRows)
private def box23830_8_gram27_left : Option (Grid 12) := box23830_8_gram27_leftRows.map Grid.ofRows
private theorem box23830_8_gram27_left_eq : splitChild? row23830Orientation.signs box23830_8_gram27_run0 0 0 1 11 (96228963610977) false = box23830_8_gram27_left := by decide +kernel

private def box23830_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram27_run0 0 0 1 11 (96228963610977) true).map Grid.toRows)
private def box23830_8_gram27_right : Option (Grid 12) := box23830_8_gram27_rightRows.map Grid.ofRows
private theorem box23830_8_gram27_right_eq : splitChild? row23830Orientation.signs box23830_8_gram27_run0 0 0 1 11 (96228963610977) true = box23830_8_gram27_right := by decide +kernel

private def box23830_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram27_left.bind (run row23830Orientation.signs 32 0x946064a774a6768576a490436572753286b143514051654194b064b061b0b690742064a774a67685738586754253867265727652753286b185b154b18691b051654161b0))).map Grid.toRows)
private def box23830_8_gram28_run0 : Option (Grid 12) := box23830_8_gram28_run0Rows.map Grid.ofRows
private theorem box23830_8_gram28_run0_eq : (box23830_8_gram27_left.bind (run row23830Orientation.signs 32 0x946064a774a6768576a490436572753286b143514051654194b064b061b0b690742064a774a67685738586754253867265727652753286b185b154b18691b051654161b0)) = box23830_8_gram28_run0 := by decide +kernel

private def box23830_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram28_run0.bind (run row23830Orientation.signs 2 0x946064a7))).map Grid.toRows)
private def box23830_8_gram28_run32 : Option (Grid 12) := box23830_8_gram28_run32Rows.map Grid.ofRows
private theorem box23830_8_gram28_run32_eq : (box23830_8_gram28_run0.bind (run row23830Orientation.signs 2 0x946064a7)) = box23830_8_gram28_run32 := by decide +kernel

private theorem box23830_8_gram28_run : box23830_8_gram27_left.bind (run row23830Orientation.signs 34 0x946064a774a6768576a490436572753286b143514051654194b064b061b0b690742064a774a67685738586754253867265727652753286b185b154b18691b051654161b0) = box23830_8_gram28_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x946064a774a6768576a490436572753286b143514051654194b064b061b0b690742064a774a67685738586754253867265727652753286b185b154b18691b051654161b0 box23830_8_gram28_run0_eq (box23830_8_gram28_run32_eq)

def box23830_8_gram28 : Tree 12 := .close 34 0x946064a774a6768576a490436572753286b143514051654194b064b061b0b690742064a774a67685738586754253867265727652753286b185b154b18691b051654161b0
private theorem box23830_8_gram28_checked : box23830_8_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram28_run (by decide +kernel)

private def box23830_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram27_right.bind (run row23830Orientation.signs 32 0x40a6a076768576a460a4a0947094a9646572a07297627562753286b1654194b064b061b0b69092403240742097b864a774a6a27676857385867576a44253904386727652753286b1869143514051654194b064b091b061b0b690b760b7207420425385b154b1b251b051))).map Grid.toRows)
private def box23830_8_gram29_run0 : Option (Grid 12) := box23830_8_gram29_run0Rows.map Grid.ofRows
private theorem box23830_8_gram29_run0_eq : (box23830_8_gram27_right.bind (run row23830Orientation.signs 32 0x40a6a076768576a460a4a0947094a9646572a07297627562753286b1654194b064b061b0b69092403240742097b864a774a6a27676857385867576a44253904386727652753286b1869143514051654194b064b091b061b0b690b760b7207420425385b154b1b251b051)) = box23830_8_gram29_run0 := by decide +kernel

private def box23830_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram29_run0.bind (run row23830Orientation.signs 21 0x40a6a076768576a460a4a0947094a9646572a07297627562753286b1654194b064b061b0b69092403240))).map Grid.toRows)
private def box23830_8_gram29_run32 : Option (Grid 12) := box23830_8_gram29_run32Rows.map Grid.ofRows
private theorem box23830_8_gram29_run32_eq : (box23830_8_gram29_run0.bind (run row23830Orientation.signs 21 0x40a6a076768576a460a4a0947094a9646572a07297627562753286b1654194b064b061b0b69092403240)) = box23830_8_gram29_run32 := by decide +kernel

private theorem box23830_8_gram29_run : box23830_8_gram27_right.bind (run row23830Orientation.signs 53 0x40a6a076768576a460a4a0947094a9646572a07297627562753286b1654194b064b061b0b69092403240742097b864a774a6a27676857385867576a44253904386727652753286b1869143514051654194b064b091b061b0b690b760b7207420425385b154b1b251b051) = box23830_8_gram29_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0x40a6a076768576a460a4a0947094a9646572a07297627562753286b1654194b064b061b0b69092403240742097b864a774a6a27676857385867576a44253904386727652753286b1869143514051654194b064b091b061b0b690b760b7207420425385b154b1b251b051 box23830_8_gram29_run0_eq (box23830_8_gram29_run32_eq)

def box23830_8_gram29 : Tree 12 := .close 53 0x40a6a076768576a460a4a0947094a9646572a07297627562753286b1654194b064b061b0b69092403240742097b864a774a6a27676857385867576a44253904386727652753286b1869143514051654194b064b091b061b0b690b760b7207420425385b154b1b251b051
private theorem box23830_8_gram29_checked : box23830_8_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram29_run (by decide +kernel)

def box23830_8_gram27 : Tree 12 := .split 32 0x738586936352753273856572617275326541738576a4753274207385825342537532713264b091b061b071203210738598b37053b3514351b051405121505310 1 11 (96228963610977) box23830_8_gram28 box23830_8_gram29
private theorem box23830_8_gram27_checked : box23830_8_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram27_run box23830_8_gram27_left_eq box23830_8_gram27_right_eq box23830_8_gram28_checked box23830_8_gram29_checked

def box23830_8_gram25 : Tree 12 := .split 4 0x86b9b69054b1b051 0 5 (174862264382303) box23830_8_gram26 box23830_8_gram27
private theorem box23830_8_gram25_checked : box23830_8_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram25_run box23830_8_gram25_left_eq box23830_8_gram25_right_eq box23830_8_gram26_checked box23830_8_gram27_checked

private def box23830_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram24_right.bind (run row23830Orientation.signs 5 0xa3944051b69054b1b051))).map Grid.toRows)
private def box23830_8_gram30_run0 : Option (Grid 12) := box23830_8_gram30_run0Rows.map Grid.ofRows
private theorem box23830_8_gram30_run0_eq : (box23830_8_gram24_right.bind (run row23830Orientation.signs 5 0xa3944051b69054b1b051)) = box23830_8_gram30_run0 := by decide +kernel

private theorem box23830_8_gram30_run : box23830_8_gram24_right.bind (run row23830Orientation.signs 5 0xa3944051b69054b1b051) = box23830_8_gram30_run0 :=
  box23830_8_gram30_run0_eq

private def box23830_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram30_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box23830_8_gram30_left : Option (Grid 12) := box23830_8_gram30_leftRows.map Grid.ofRows
private theorem box23830_8_gram30_left_eq : splitChild? row23830Orientation.signs box23830_8_gram30_run0 0 0 0 5 (174862264382303) false = box23830_8_gram30_left := by decide +kernel

private def box23830_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram30_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box23830_8_gram30_right : Option (Grid 12) := box23830_8_gram30_rightRows.map Grid.ofRows
private theorem box23830_8_gram30_right_eq : splitChild? row23830Orientation.signs box23830_8_gram30_run0 0 0 0 5 (174862264382303) true = box23830_8_gram30_right := by decide +kernel

private def box23830_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram30_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a2b1a091a961a041ba4021303210a16461b26172a0727120a27676a4ba94a19494b064b091b0b690213074207053b2514251b051405132502150))).map Grid.toRows)
private def box23830_8_gram31_run0 : Option (Grid 12) := box23830_8_gram31_run0Rows.map Grid.ofRows
private theorem box23830_8_gram31_run0_eq : (box23830_8_gram30_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a2b1a091a961a041ba4021303210a16461b26172a0727120a27676a4ba94a19494b064b091b0b690213074207053b2514251b051405132502150)) = box23830_8_gram31_run0 := by decide +kernel

private theorem box23830_8_gram31_run : box23830_8_gram30_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a2b1a091a961a041ba4021303210a16461b26172a0727120a27676a4ba94a19494b064b091b0b690213074207053b2514251b051405132502150) = box23830_8_gram31_run0 :=
  box23830_8_gram31_run0_eq

def box23830_8_gram31 : Tree 12 := .close 32 0x60a4a094a072a2b1a091a961a041ba4021303210a16461b26172a0727120a27676a4ba94a19494b064b091b0b690213074207053b2514251b051405132502150
private theorem box23830_8_gram31_checked : box23830_8_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram31_run (by decide +kernel)

private def box23830_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram30_right.bind (run row23830Orientation.signs 32 0x42a6a296a27676a46490a9409240742094a6a072a940a296a072a940a243a372a072924042537053a243a37294b064b0321073854253a243a37243514251b051325021505310))).map Grid.toRows)
private def box23830_8_gram32_run0 : Option (Grid 12) := box23830_8_gram32_run0Rows.map Grid.ofRows
private theorem box23830_8_gram32_run0_eq : (box23830_8_gram30_right.bind (run row23830Orientation.signs 32 0x42a6a296a27676a46490a9409240742094a6a072a940a296a072a940a243a372a072924042537053a243a37294b064b0321073854253a243a37243514251b051325021505310)) = box23830_8_gram32_run0 := by decide +kernel

private def box23830_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram32_run0.bind (run row23830Orientation.signs 3 0x42a6a296a276))).map Grid.toRows)
private def box23830_8_gram32_run32 : Option (Grid 12) := box23830_8_gram32_run32Rows.map Grid.ofRows
private theorem box23830_8_gram32_run32_eq : (box23830_8_gram32_run0.bind (run row23830Orientation.signs 3 0x42a6a296a276)) = box23830_8_gram32_run32 := by decide +kernel

private theorem box23830_8_gram32_run : box23830_8_gram30_right.bind (run row23830Orientation.signs 35 0x42a6a296a27676a46490a9409240742094a6a072a940a296a072a940a243a372a072924042537053a243a37294b064b0321073854253a243a37243514251b051325021505310) = box23830_8_gram32_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x42a6a296a27676a46490a9409240742094a6a072a940a296a072a940a243a372a072924042537053a243a37294b064b0321073854253a243a37243514251b051325021505310 box23830_8_gram32_run0_eq (box23830_8_gram32_run32_eq)

def box23830_8_gram32 : Tree 12 := .close 35 0x42a6a296a27676a46490a9409240742094a6a072a940a296a072a940a243a372a072924042537053a243a37294b064b0321073854253a243a37243514251b051325021505310
private theorem box23830_8_gram32_checked : box23830_8_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram32_run (by decide +kernel)

def box23830_8_gram30 : Tree 12 := .split 5 0xa3944051b69054b1b051 0 5 (174862264382303) box23830_8_gram31 box23830_8_gram32
private theorem box23830_8_gram30_checked : box23830_8_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram30_run box23830_8_gram30_left_eq box23830_8_gram30_right_eq box23830_8_gram31_checked box23830_8_gram32_checked

def box23830_8_gram24 : Tree 12 := .split 3 0x738570325310 1 11 (101921112011968) box23830_8_gram25 box23830_8_gram30
private theorem box23830_8_gram24_checked : box23830_8_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram24_run box23830_8_gram24_left_eq box23830_8_gram24_right_eq box23830_8_gram25_checked box23830_8_gram30_checked

private def box23830_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram23_right.bind (run row23830Orientation.signs 1 0x7385))).map Grid.toRows)
private def box23830_8_gram33_run0 : Option (Grid 12) := box23830_8_gram33_run0Rows.map Grid.ofRows
private theorem box23830_8_gram33_run0_eq : (box23830_8_gram23_right.bind (run row23830Orientation.signs 1 0x7385)) = box23830_8_gram33_run0 := by decide +kernel

private theorem box23830_8_gram33_run : box23830_8_gram23_right.bind (run row23830Orientation.signs 1 0x7385) = box23830_8_gram33_run0 :=
  box23830_8_gram33_run0_eq

private def box23830_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram33_run0 0 0 1 11 (101921112011968) false).map Grid.toRows)
private def box23830_8_gram33_left : Option (Grid 12) := box23830_8_gram33_leftRows.map Grid.ofRows
private theorem box23830_8_gram33_left_eq : splitChild? row23830Orientation.signs box23830_8_gram33_run0 0 0 1 11 (101921112011968) false = box23830_8_gram33_left := by decide +kernel

private def box23830_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram33_run0 0 0 1 11 (101921112011968) true).map Grid.toRows)
private def box23830_8_gram33_right : Option (Grid 12) := box23830_8_gram33_rightRows.map Grid.ofRows
private theorem box23830_8_gram33_right_eq : splitChild? row23830Orientation.signs box23830_8_gram33_run0 0 0 1 11 (101921112011968) true = box23830_8_gram33_right := by decide +kernel

private def box23830_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram33_left.bind (run row23830Orientation.signs 4 0x94b0405154b1b051))).map Grid.toRows)
private def box23830_8_gram34_run0 : Option (Grid 12) := box23830_8_gram34_run0Rows.map Grid.ofRows
private theorem box23830_8_gram34_run0_eq : (box23830_8_gram33_left.bind (run row23830Orientation.signs 4 0x94b0405154b1b051)) = box23830_8_gram34_run0 := by decide +kernel

private theorem box23830_8_gram34_run : box23830_8_gram33_left.bind (run row23830Orientation.signs 4 0x94b0405154b1b051) = box23830_8_gram34_run0 :=
  box23830_8_gram34_run0_eq

private def box23830_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram34_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram34_left : Option (Grid 12) := box23830_8_gram34_leftRows.map Grid.ofRows
private theorem box23830_8_gram34_left_eq : splitChild? row23830Orientation.signs box23830_8_gram34_run0 0 0 0 5 (196362625661373) false = box23830_8_gram34_left := by decide +kernel

private def box23830_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram34_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram34_right : Option (Grid 12) := box23830_8_gram34_rightRows.map Grid.ofRows
private theorem box23830_8_gram34_right_eq : splitChild? row23830Orientation.signs box23830_8_gram34_run0 0 0 0 5 (196362625661373) true = box23830_8_gram34_right := by decide +kernel

private def box23830_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram34_left.bind (run row23830Orientation.signs 32 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690649074a676a490437652654194b064b061b0b690649074209783425371537053904394b071203210738598b3705390437032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_8_gram35_run0 : Option (Grid 12) := box23830_8_gram35_run0Rows.map Grid.ofRows
private theorem box23830_8_gram35_run0_eq : (box23830_8_gram34_left.bind (run row23830Orientation.signs 32 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690649074a676a490437652654194b064b061b0b690649074209783425371537053904394b071203210738598b3705390437032b3514351b0514051325021505310)) = box23830_8_gram35_run0 := by decide +kernel

private def box23830_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram35_run0.bind (run row23830Orientation.signs 32 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690))).map Grid.toRows)
private def box23830_8_gram35_run32 : Option (Grid 12) := box23830_8_gram35_run32Rows.map Grid.ofRows
private theorem box23830_8_gram35_run32_eq : (box23830_8_gram35_run0.bind (run row23830Orientation.signs 32 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690)) = box23830_8_gram35_run32 := by decide +kernel

private def box23830_8_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram35_run32.bind (run row23830Orientation.signs 2 0x60a4a072))).map Grid.toRows)
private def box23830_8_gram35_run64 : Option (Grid 12) := box23830_8_gram35_run64Rows.map Grid.ofRows
private theorem box23830_8_gram35_run64_eq : (box23830_8_gram35_run32.bind (run row23830Orientation.signs 2 0x60a4a072)) = box23830_8_gram35_run64 := by decide +kernel

private theorem box23830_8_gram35_run : box23830_8_gram34_left.bind (run row23830Orientation.signs 66 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690649074a676a490437652654194b064b061b0b690649074209783425371537053904394b071203210738598b3705390437032b3514351b0514051325021505310) = box23830_8_gram35_run64 :=
  run_from_eq row23830Orientation.signs 32 34 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690649074a676a490437652654194b064b061b0b690649074209783425371537053904394b071203210738598b3705390437032b3514351b0514051325021505310 box23830_8_gram35_run0_eq (run_from_eq row23830Orientation.signs 32 2 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690 box23830_8_gram35_run32_eq (box23830_8_gram35_run64_eq))

def box23830_8_gram35 : Tree 12 := .close 66 0x60a4a072a0b1ba40a296a276a1b476a4a1646172a072ba40a94074a6a27676a47094a0729762924074a6a27676a4ba947652654174a676a461727652654164b061b0b690649074a676a490437652654194b064b061b0b690649074209783425371537053904394b071203210738598b3705390437032b3514351b0514051325021505310
private theorem box23830_8_gram35_checked : box23830_8_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram35_run (by decide +kernel)

private def box23830_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram34_right.bind (run row23830Orientation.signs 32 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b69064907120321074a676a490437652654194b064b061b0b69064909240742097834253715321539043703294b03240738598b342539043b3514351b051405121505310))).map Grid.toRows)
private def box23830_8_gram36_run0 : Option (Grid 12) := box23830_8_gram36_run0Rows.map Grid.ofRows
private theorem box23830_8_gram36_run0_eq : (box23830_8_gram34_right.bind (run row23830Orientation.signs 32 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b69064907120321074a676a490437652654194b064b061b0b69064909240742097834253715321539043703294b03240738598b342539043b3514351b051405121505310)) = box23830_8_gram36_run0 := by decide +kernel

private def box23830_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram36_run0.bind (run row23830Orientation.signs 32 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b6906490))).map Grid.toRows)
private def box23830_8_gram36_run32 : Option (Grid 12) := box23830_8_gram36_run32Rows.map Grid.ofRows
private theorem box23830_8_gram36_run32_eq : (box23830_8_gram36_run0.bind (run row23830Orientation.signs 32 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b6906490)) = box23830_8_gram36_run32 := by decide +kernel

private def box23830_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram36_run32.bind (run row23830Orientation.signs 25 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b690))).map Grid.toRows)
private def box23830_8_gram36_run64 : Option (Grid 12) := box23830_8_gram36_run64Rows.map Grid.ofRows
private theorem box23830_8_gram36_run64_eq : (box23830_8_gram36_run32.bind (run row23830Orientation.signs 25 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b690)) = box23830_8_gram36_run64 := by decide +kernel

private theorem box23830_8_gram36_run : box23830_8_gram34_right.bind (run row23830Orientation.signs 89 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b69064907120321074a676a490437652654194b064b061b0b69064909240742097834253715321539043703294b03240738598b342539043b3514351b051405121505310) = box23830_8_gram36_run64 :=
  run_from_eq row23830Orientation.signs 32 57 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b69064907120321074a676a490437652654194b064b061b0b69064909240742097834253715321539043703294b03240738598b342539043b3514351b051405121505310 box23830_8_gram36_run0_eq (run_from_eq row23830Orientation.signs 32 25 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b6906490 box23830_8_gram36_run32_eq (box23830_8_gram36_run64_eq))

def box23830_8_gram36 : Tree 12 := .close 89 0x60a4a0949043a072a962a940924094a642a6a296a27676a47094976276526541a94074a6a072a296a27676a494b064b0b69064909240742074a676a44253904361727652654194b064b061b0b69074207120321074a676a47094425321539043617297627652654194b064b061b0b69064907120321074a676a490437652654194b064b061b0b69064909240742097834253715321539043703294b03240738598b342539043b3514351b051405121505310
private theorem box23830_8_gram36_checked : box23830_8_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram36_run (by decide +kernel)

def box23830_8_gram34 : Tree 12 := .split 4 0x94b0405154b1b051 0 5 (196362625661373) box23830_8_gram35 box23830_8_gram36
private theorem box23830_8_gram34_checked : box23830_8_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram34_run box23830_8_gram34_left_eq box23830_8_gram34_right_eq box23830_8_gram35_checked box23830_8_gram36_checked

private def box23830_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram33_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_8_gram37_run0 : Option (Grid 12) := box23830_8_gram37_run0Rows.map Grid.ofRows
private theorem box23830_8_gram37_run0_eq : (box23830_8_gram33_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_8_gram37_run0 := by decide +kernel

private theorem box23830_8_gram37_run : box23830_8_gram33_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_8_gram37_run0 :=
  box23830_8_gram37_run0_eq

private def box23830_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram37_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram37_left : Option (Grid 12) := box23830_8_gram37_leftRows.map Grid.ofRows
private theorem box23830_8_gram37_left_eq : splitChild? row23830Orientation.signs box23830_8_gram37_run0 0 0 0 5 (196362625661373) false = box23830_8_gram37_left := by decide +kernel

private def box23830_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram37_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram37_right : Option (Grid 12) := box23830_8_gram37_rightRows.map Grid.ofRows
private theorem box23830_8_gram37_right_eq : splitChild? row23830Orientation.signs box23830_8_gram37_run0 0 0 0 5 (196362625661373) true = box23830_8_gram37_right := by decide +kernel

private def box23830_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram37_left.bind (run row23830Orientation.signs 9 0x7053904394b070324351b051405132505310))).map Grid.toRows)
private def box23830_8_gram38_run0 : Option (Grid 12) := box23830_8_gram38_run0Rows.map Grid.ofRows
private theorem box23830_8_gram38_run0_eq : (box23830_8_gram37_left.bind (run row23830Orientation.signs 9 0x7053904394b070324351b051405132505310)) = box23830_8_gram38_run0 := by decide +kernel

private theorem box23830_8_gram38_run : box23830_8_gram37_left.bind (run row23830Orientation.signs 9 0x7053904394b070324351b051405132505310) = box23830_8_gram38_run0 :=
  box23830_8_gram38_run0_eq

private def box23830_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram38_run0 0 0 1 11 (107613260412959) false).map Grid.toRows)
private def box23830_8_gram38_left : Option (Grid 12) := box23830_8_gram38_leftRows.map Grid.ofRows
private theorem box23830_8_gram38_left_eq : splitChild? row23830Orientation.signs box23830_8_gram38_run0 0 0 1 11 (107613260412959) false = box23830_8_gram38_left := by decide +kernel

private def box23830_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram38_run0 0 0 1 11 (107613260412959) true).map Grid.toRows)
private def box23830_8_gram38_right : Option (Grid 12) := box23830_8_gram38_rightRows.map Grid.ofRows
private theorem box23830_8_gram38_right_eq : splitChild? row23830Orientation.signs box23830_8_gram38_run0 0 0 1 11 (107613260412959) true = box23830_8_gram38_right := by decide +kernel

private def box23830_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram38_left.bind (run row23830Orientation.signs 32 0xa974a964976497839762734294b03240742064a742a774a6a296a27676a47652654164b061b0b69064909240742074a676a498b3425370539043765243514051654194b064b061b0b69032407420b3107385425385b154b1b051))).map Grid.toRows)
private def box23830_8_gram39_run0 : Option (Grid 12) := box23830_8_gram39_run0Rows.map Grid.ofRows
private theorem box23830_8_gram39_run0_eq : (box23830_8_gram38_left.bind (run row23830Orientation.signs 32 0xa974a964976497839762734294b03240742064a742a774a6a296a27676a47652654164b061b0b69064909240742074a676a498b3425370539043765243514051654194b064b061b0b69032407420b3107385425385b154b1b051)) = box23830_8_gram39_run0 := by decide +kernel

private def box23830_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram39_run0.bind (run row23830Orientation.signs 13 0xa974a964976497839762734294b03240742064a742a774a6a296))).map Grid.toRows)
private def box23830_8_gram39_run32 : Option (Grid 12) := box23830_8_gram39_run32Rows.map Grid.ofRows
private theorem box23830_8_gram39_run32_eq : (box23830_8_gram39_run0.bind (run row23830Orientation.signs 13 0xa974a964976497839762734294b03240742064a742a774a6a296)) = box23830_8_gram39_run32 := by decide +kernel

private theorem box23830_8_gram39_run : box23830_8_gram38_left.bind (run row23830Orientation.signs 45 0xa974a964976497839762734294b03240742064a742a774a6a296a27676a47652654164b061b0b69064909240742074a676a498b3425370539043765243514051654194b064b061b0b69032407420b3107385425385b154b1b051) = box23830_8_gram39_run32 :=
  run_from_eq row23830Orientation.signs 32 13 0xa974a964976497839762734294b03240742064a742a774a6a296a27676a47652654164b061b0b69064909240742074a676a498b3425370539043765243514051654194b064b061b0b69032407420b3107385425385b154b1b051 box23830_8_gram39_run0_eq (box23830_8_gram39_run32_eq)

def box23830_8_gram39 : Tree 12 := .close 45 0xa974a964976497839762734294b03240742064a742a774a6a296a27676a47652654164b061b0b69064909240742074a676a498b3425370539043765243514051654194b064b061b0b69032407420b3107385425385b154b1b051
private theorem box23830_8_gram39_checked : box23830_8_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram39_run (by decide +kernel)

private def box23830_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram38_right.bind (run row23830Orientation.signs 23 0x60a4a094a964a072a04194b064a774a6a27676a4a1647652654164b061b0b6907420904343514051425354b1b051))).map Grid.toRows)
private def box23830_8_gram40_run0 : Option (Grid 12) := box23830_8_gram40_run0Rows.map Grid.ofRows
private theorem box23830_8_gram40_run0_eq : (box23830_8_gram38_right.bind (run row23830Orientation.signs 23 0x60a4a094a964a072a04194b064a774a6a27676a4a1647652654164b061b0b6907420904343514051425354b1b051)) = box23830_8_gram40_run0 := by decide +kernel

private theorem box23830_8_gram40_run : box23830_8_gram38_right.bind (run row23830Orientation.signs 23 0x60a4a094a964a072a04194b064a774a6a27676a4a1647652654164b061b0b6907420904343514051425354b1b051) = box23830_8_gram40_run0 :=
  box23830_8_gram40_run0_eq

def box23830_8_gram40 : Tree 12 := .close 23 0x60a4a094a964a072a04194b064a774a6a27676a4a1647652654164b061b0b6907420904343514051425354b1b051
private theorem box23830_8_gram40_checked : box23830_8_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram40_run (by decide +kernel)

def box23830_8_gram38 : Tree 12 := .split 9 0x7053904394b070324351b051405132505310 1 11 (107613260412959) box23830_8_gram39 box23830_8_gram40
private theorem box23830_8_gram38_checked : box23830_8_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram38_run box23830_8_gram38_left_eq box23830_8_gram38_right_eq box23830_8_gram39_checked box23830_8_gram40_checked

private def box23830_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram37_right.bind (run row23830Orientation.signs 21 0x7032649032102153904394b032102153904394b032102153904394b0321073854351b051405121505310))).map Grid.toRows)
private def box23830_8_gram41_run0 : Option (Grid 12) := box23830_8_gram41_run0Rows.map Grid.ofRows
private theorem box23830_8_gram41_run0_eq : (box23830_8_gram37_right.bind (run row23830Orientation.signs 21 0x7032649032102153904394b032102153904394b032102153904394b0321073854351b051405121505310)) = box23830_8_gram41_run0 := by decide +kernel

private theorem box23830_8_gram41_run : box23830_8_gram37_right.bind (run row23830Orientation.signs 21 0x7032649032102153904394b032102153904394b032102153904394b0321073854351b051405121505310) = box23830_8_gram41_run0 :=
  box23830_8_gram41_run0_eq

private def box23830_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram41_run0 0 0 1 11 (107613260412959) false).map Grid.toRows)
private def box23830_8_gram41_left : Option (Grid 12) := box23830_8_gram41_leftRows.map Grid.ofRows
private theorem box23830_8_gram41_left_eq : splitChild? row23830Orientation.signs box23830_8_gram41_run0 0 0 1 11 (107613260412959) false = box23830_8_gram41_left := by decide +kernel

private def box23830_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram41_run0 0 0 1 11 (107613260412959) true).map Grid.toRows)
private def box23830_8_gram41_right : Option (Grid 12) := box23830_8_gram41_rightRows.map Grid.ofRows
private theorem box23830_8_gram41_right_eq : splitChild? row23830Orientation.signs box23830_8_gram41_run0 0 0 1 11 (107613260412959) true = box23830_8_gram41_right := by decide +kernel

private def box23830_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram41_left.bind (run row23830Orientation.signs 25 0x64a774a676a47652654164b061b0b690742064a774a676a49043765243514051654194b064b061b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_8_gram42_run0 : Option (Grid 12) := box23830_8_gram42_run0Rows.map Grid.ofRows
private theorem box23830_8_gram42_run0_eq : (box23830_8_gram41_left.bind (run row23830Orientation.signs 25 0x64a774a676a47652654164b061b0b690742064a774a676a49043765243514051654194b064b061b0b6907420425354b1b051)) = box23830_8_gram42_run0 := by decide +kernel

private theorem box23830_8_gram42_run : box23830_8_gram41_left.bind (run row23830Orientation.signs 25 0x64a774a676a47652654164b061b0b690742064a774a676a49043765243514051654194b064b061b0b6907420425354b1b051) = box23830_8_gram42_run0 :=
  box23830_8_gram42_run0_eq

def box23830_8_gram42 : Tree 12 := .close 25 0x64a774a676a47652654164b061b0b690742064a774a676a49043765243514051654194b064b061b0b6907420425354b1b051
private theorem box23830_8_gram42_checked : box23830_8_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram42_run (by decide +kernel)

private def box23830_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram41_right.bind (run row23830Orientation.signs 32 0x9264425394b064b0b6909240324064a742a774a6a296a27676a490437652654194b064b061b0b6909240742064a774a676a4425390437652703243514051654194b064b061b0b69032407420425354b1b051))).map Grid.toRows)
private def box23830_8_gram43_run0 : Option (Grid 12) := box23830_8_gram43_run0Rows.map Grid.ofRows
private theorem box23830_8_gram43_run0_eq : (box23830_8_gram41_right.bind (run row23830Orientation.signs 32 0x9264425394b064b0b6909240324064a742a774a6a296a27676a490437652654194b064b061b0b6909240742064a774a676a4425390437652703243514051654194b064b061b0b69032407420425354b1b051)) = box23830_8_gram43_run0 := by decide +kernel

private def box23830_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram43_run0.bind (run row23830Orientation.signs 9 0x9264425394b064b0b6909240324064a742a7))).map Grid.toRows)
private def box23830_8_gram43_run32 : Option (Grid 12) := box23830_8_gram43_run32Rows.map Grid.ofRows
private theorem box23830_8_gram43_run32_eq : (box23830_8_gram43_run0.bind (run row23830Orientation.signs 9 0x9264425394b064b0b6909240324064a742a7)) = box23830_8_gram43_run32 := by decide +kernel

private theorem box23830_8_gram43_run : box23830_8_gram41_right.bind (run row23830Orientation.signs 41 0x9264425394b064b0b6909240324064a742a774a6a296a27676a490437652654194b064b061b0b6909240742064a774a676a4425390437652703243514051654194b064b061b0b69032407420425354b1b051) = box23830_8_gram43_run32 :=
  run_from_eq row23830Orientation.signs 32 9 0x9264425394b064b0b6909240324064a742a774a6a296a27676a490437652654194b064b061b0b6909240742064a774a676a4425390437652703243514051654194b064b061b0b69032407420425354b1b051 box23830_8_gram43_run0_eq (box23830_8_gram43_run32_eq)

def box23830_8_gram43 : Tree 12 := .close 41 0x9264425394b064b0b6909240324064a742a774a6a296a27676a490437652654194b064b061b0b6909240742064a774a676a4425390437652703243514051654194b064b061b0b69032407420425354b1b051
private theorem box23830_8_gram43_checked : box23830_8_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram43_run (by decide +kernel)

def box23830_8_gram41 : Tree 12 := .split 21 0x7032649032102153904394b032102153904394b032102153904394b0321073854351b051405121505310 1 11 (107613260412959) box23830_8_gram42 box23830_8_gram43
private theorem box23830_8_gram41_checked : box23830_8_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram41_run box23830_8_gram41_left_eq box23830_8_gram41_right_eq box23830_8_gram42_checked box23830_8_gram43_checked

def box23830_8_gram37 : Tree 12 := .split 1 0x54b1 0 5 (196362625661373) box23830_8_gram38 box23830_8_gram41
private theorem box23830_8_gram37_checked : box23830_8_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram37_run box23830_8_gram37_left_eq box23830_8_gram37_right_eq box23830_8_gram38_checked box23830_8_gram41_checked

def box23830_8_gram33 : Tree 12 := .split 1 0x7385 1 11 (101921112011968) box23830_8_gram34 box23830_8_gram37
private theorem box23830_8_gram33_checked : box23830_8_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram33_run box23830_8_gram33_left_eq box23830_8_gram33_right_eq box23830_8_gram34_checked box23830_8_gram37_checked

def box23830_8_gram23 : Tree 12 := .split 0 0x0 0 5 (185612445021838) box23830_8_gram24 box23830_8_gram33
theorem box23830_8_gram23_checked : box23830_8_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram23_run box23830_8_gram23_left_eq box23830_8_gram23_right_eq box23830_8_gram24_checked box23830_8_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
