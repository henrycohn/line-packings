module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_14_gram28_run : box23830_14_gram6_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram6_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram6_right

private def box23830_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram6_right 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box23830_14_gram28_left : Option (Grid 12) := box23830_14_gram28_leftRows.map Grid.ofRows
private theorem box23830_14_gram28_left_eq : splitChild? row23830Orientation.signs box23830_14_gram6_right 0 0 0 5 (177104068401801) false = box23830_14_gram28_left := by decide +kernel

private def box23830_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram6_right 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box23830_14_gram28_right : Option (Grid 12) := box23830_14_gram28_rightRows.map Grid.ofRows
private theorem box23830_14_gram28_right_eq : splitChild? row23830Orientation.signs box23830_14_gram6_right 0 0 0 5 (177104068401801) true = box23830_14_gram28_right := by decide +kernel

private def box23830_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram28_left.bind (run row23830Orientation.signs 15 0x321073857532703221303210213032102130321073852130325021505310))).map Grid.toRows)
private def box23830_14_gram29_run0 : Option (Grid 12) := box23830_14_gram29_run0Rows.map Grid.ofRows
private theorem box23830_14_gram29_run0_eq : (box23830_14_gram28_left.bind (run row23830Orientation.signs 15 0x321073857532703221303210213032102130321073852130325021505310)) = box23830_14_gram29_run0 := by decide +kernel

private theorem box23830_14_gram29_run : box23830_14_gram28_left.bind (run row23830Orientation.signs 15 0x321073857532703221303210213032102130321073852130325021505310) = box23830_14_gram29_run0 :=
  box23830_14_gram29_run0_eq

private def box23830_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram29_run0 0 0 1 11 (103251776723324) false).map Grid.toRows)
private def box23830_14_gram29_left : Option (Grid 12) := box23830_14_gram29_leftRows.map Grid.ofRows
private theorem box23830_14_gram29_left_eq : splitChild? row23830Orientation.signs box23830_14_gram29_run0 0 0 1 11 (103251776723324) false = box23830_14_gram29_left := by decide +kernel

private def box23830_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram29_run0 0 0 1 11 (103251776723324) true).map Grid.toRows)
private def box23830_14_gram29_right : Option (Grid 12) := box23830_14_gram29_rightRows.map Grid.ofRows
private theorem box23830_14_gram29_right_eq : splitChild? row23830Orientation.signs box23830_14_gram29_run0 0 0 1 11 (103251776723324) true = box23830_14_gram29_right := by decide +kernel

private def box23830_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram29_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram30_run0 : Option (Grid 12) := box23830_14_gram30_run0Rows.map Grid.ofRows
private theorem box23830_14_gram30_run0_eq : (box23830_14_gram29_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram30_run0 := by decide +kernel

private theorem box23830_14_gram30_run : box23830_14_gram29_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram30_run0 :=
  box23830_14_gram30_run0_eq

private def box23830_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram30_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box23830_14_gram30_left : Option (Grid 12) := box23830_14_gram30_leftRows.map Grid.ofRows
private theorem box23830_14_gram30_left_eq : splitChild? row23830Orientation.signs box23830_14_gram30_run0 0 0 0 5 (171733176178350) false = box23830_14_gram30_left := by decide +kernel

private def box23830_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram30_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box23830_14_gram30_right : Option (Grid 12) := box23830_14_gram30_rightRows.map Grid.ofRows
private theorem box23830_14_gram30_right_eq : splitChild? row23830Orientation.signs box23830_14_gram30_run0 0 0 0 5 (171733176178350) true = box23830_14_gram30_right := by decide +kernel

private def box23830_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram30_left.bind (run row23830Orientation.signs 9 0x325121305320325153203210213032102150))).map Grid.toRows)
private def box23830_14_gram31_run0 : Option (Grid 12) := box23830_14_gram31_run0Rows.map Grid.ofRows
private theorem box23830_14_gram31_run0_eq : (box23830_14_gram30_left.bind (run row23830Orientation.signs 9 0x325121305320325153203210213032102150)) = box23830_14_gram31_run0 := by decide +kernel

private theorem box23830_14_gram31_run : box23830_14_gram30_left.bind (run row23830Orientation.signs 9 0x325121305320325153203210213032102150) = box23830_14_gram31_run0 :=
  box23830_14_gram31_run0_eq

def box23830_14_gram31 : Tree 12 := .close 9 0x325121305320325153203210213032102150
private theorem box23830_14_gram31_checked : box23830_14_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram31_run (by decide +kernel)

private def box23830_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram30_right.bind (run row23830Orientation.signs 22 0xa3727052b73275327132b321732171203210a243a372213032107385a39475324351b2514251405121505310))).map Grid.toRows)
private def box23830_14_gram32_run0 : Option (Grid 12) := box23830_14_gram32_run0Rows.map Grid.ofRows
private theorem box23830_14_gram32_run0_eq : (box23830_14_gram30_right.bind (run row23830Orientation.signs 22 0xa3727052b73275327132b321732171203210a243a372213032107385a39475324351b2514251405121505310)) = box23830_14_gram32_run0 := by decide +kernel

private theorem box23830_14_gram32_run : box23830_14_gram30_right.bind (run row23830Orientation.signs 22 0xa3727052b73275327132b321732171203210a243a372213032107385a39475324351b2514251405121505310) = box23830_14_gram32_run0 :=
  box23830_14_gram32_run0_eq

private def box23830_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram32_run0 0 0 1 11 (97932247118708) false).map Grid.toRows)
private def box23830_14_gram32_left : Option (Grid 12) := box23830_14_gram32_leftRows.map Grid.ofRows
private theorem box23830_14_gram32_left_eq : splitChild? row23830Orientation.signs box23830_14_gram32_run0 0 0 1 11 (97932247118708) false = box23830_14_gram32_left := by decide +kernel

private def box23830_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram32_run0 0 0 1 11 (97932247118708) true).map Grid.toRows)
private def box23830_14_gram32_right : Option (Grid 12) := box23830_14_gram32_rightRows.map Grid.ofRows
private theorem box23830_14_gram32_right_eq : splitChild? row23830Orientation.signs box23830_14_gram32_run0 0 0 1 11 (97932247118708) true = box23830_14_gram32_right := by decide +kernel

private def box23830_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram32_left.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba40a0b7a296a1b4a0b4b7a460727652ba60ba40a94076a4a043904365b2a372a07294b064b0b69092407420a2439043a372743243514251405194b0a24354b1b781b251b051))).map Grid.toRows)
private def box23830_14_gram33_run0 : Option (Grid 12) := box23830_14_gram33_run0Rows.map Grid.ofRows
private theorem box23830_14_gram33_run0_eq : (box23830_14_gram32_left.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba40a0b7a296a1b4a0b4b7a460727652ba60ba40a94076a4a043904365b2a372a07294b064b0b69092407420a2439043a372743243514251405194b0a24354b1b781b251b051)) = box23830_14_gram33_run0 := by decide +kernel

private def box23830_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram33_run0.bind (run row23830Orientation.signs 10 0xa064a0726042a2b164b064a0b690ba40a0b7a296))).map Grid.toRows)
private def box23830_14_gram33_run32 : Option (Grid 12) := box23830_14_gram33_run32Rows.map Grid.ofRows
private theorem box23830_14_gram33_run32_eq : (box23830_14_gram33_run0.bind (run row23830Orientation.signs 10 0xa064a0726042a2b164b064a0b690ba40a0b7a296)) = box23830_14_gram33_run32 := by decide +kernel

private theorem box23830_14_gram33_run : box23830_14_gram32_left.bind (run row23830Orientation.signs 42 0xa064a0726042a2b164b064a0b690ba40a0b7a296a1b4a0b4b7a460727652ba60ba40a94076a4a043904365b2a372a07294b064b0b69092407420a2439043a372743243514251405194b0a24354b1b781b251b051) = box23830_14_gram33_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa064a0726042a2b164b064a0b690ba40a0b7a296a1b4a0b4b7a460727652ba60ba40a94076a4a043904365b2a372a07294b064b0b69092407420a2439043a372743243514251405194b0a24354b1b781b251b051 box23830_14_gram33_run0_eq (box23830_14_gram33_run32_eq)

def box23830_14_gram33 : Tree 12 := .close 42 0xa064a0726042a2b164b064a0b690ba40a0b7a296a1b4a0b4b7a460727652ba60ba40a94076a4a043904365b2a372a07294b064b0b69092407420a2439043a372743243514251405194b0a24354b1b781b251b051
private theorem box23830_14_gram33_checked : box23830_14_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram33_run (by decide +kernel)

private def box23830_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram32_right.bind (run row23830Orientation.signs 32 0xa432a3214321a24042a6a296a196a375a5b4a1b4a394a094a96461b2617291b064a0b690ba60ba40a9409240a0b476a4904360b2a07294b064b0b690ba607420a243904360b2a372a07243514251405194b0b690a24354b142b1b251b051))).map Grid.toRows)
private def box23830_14_gram34_run0 : Option (Grid 12) := box23830_14_gram34_run0Rows.map Grid.ofRows
private theorem box23830_14_gram34_run0_eq : (box23830_14_gram32_right.bind (run row23830Orientation.signs 32 0xa432a3214321a24042a6a296a196a375a5b4a1b4a394a094a96461b2617291b064a0b690ba60ba40a9409240a0b476a4904360b2a07294b064b0b690ba607420a243904360b2a372a07243514251405194b0b690a24354b142b1b251b051)) = box23830_14_gram34_run0 := by decide +kernel

private def box23830_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram34_run0.bind (run row23830Orientation.signs 15 0xa432a3214321a24042a6a296a196a375a5b4a1b4a394a094a96461b26172))).map Grid.toRows)
private def box23830_14_gram34_run32 : Option (Grid 12) := box23830_14_gram34_run32Rows.map Grid.ofRows
private theorem box23830_14_gram34_run32_eq : (box23830_14_gram34_run0.bind (run row23830Orientation.signs 15 0xa432a3214321a24042a6a296a196a375a5b4a1b4a394a094a96461b26172)) = box23830_14_gram34_run32 := by decide +kernel

private theorem box23830_14_gram34_run : box23830_14_gram32_right.bind (run row23830Orientation.signs 47 0xa432a3214321a24042a6a296a196a375a5b4a1b4a394a094a96461b2617291b064a0b690ba60ba40a9409240a0b476a4904360b2a07294b064b0b690ba607420a243904360b2a372a07243514251405194b0b690a24354b142b1b251b051) = box23830_14_gram34_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0xa432a3214321a24042a6a296a196a375a5b4a1b4a394a094a96461b2617291b064a0b690ba60ba40a9409240a0b476a4904360b2a07294b064b0b690ba607420a243904360b2a372a07243514251405194b0b690a24354b142b1b251b051 box23830_14_gram34_run0_eq (box23830_14_gram34_run32_eq)

def box23830_14_gram34 : Tree 12 := .close 47 0xa432a3214321a24042a6a296a196a375a5b4a1b4a394a094a96461b2617291b064a0b690ba60ba40a9409240a0b476a4904360b2a07294b064b0b690ba607420a243904360b2a372a07243514251405194b0b690a24354b142b1b251b051
private theorem box23830_14_gram34_checked : box23830_14_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram34_run (by decide +kernel)

def box23830_14_gram32 : Tree 12 := .split 22 0xa3727052b73275327132b321732171203210a243a372213032107385a39475324351b2514251405121505310 1 11 (97932247118708) box23830_14_gram33 box23830_14_gram34
private theorem box23830_14_gram32_checked : box23830_14_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram32_run box23830_14_gram32_left_eq box23830_14_gram32_right_eq box23830_14_gram33_checked box23830_14_gram34_checked

def box23830_14_gram30 : Tree 12 := .split 1 0x54b1 0 5 (171733176178350) box23830_14_gram31 box23830_14_gram32
private theorem box23830_14_gram30_checked : box23830_14_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram30_run box23830_14_gram30_left_eq box23830_14_gram30_right_eq box23830_14_gram31_checked box23830_14_gram32_checked

private def box23830_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram29_right.bind (run row23830Orientation.signs 17 0xa372a243a372a243a372a243a372a243a372a243a372a39443514251b69054b1b051))).map Grid.toRows)
private def box23830_14_gram35_run0 : Option (Grid 12) := box23830_14_gram35_run0Rows.map Grid.ofRows
private theorem box23830_14_gram35_run0_eq : (box23830_14_gram29_right.bind (run row23830Orientation.signs 17 0xa372a243a372a243a372a243a372a243a372a243a372a39443514251b69054b1b051)) = box23830_14_gram35_run0 := by decide +kernel

private theorem box23830_14_gram35_run : box23830_14_gram29_right.bind (run row23830Orientation.signs 17 0xa372a243a372a243a372a243a372a243a372a243a372a39443514251b69054b1b051) = box23830_14_gram35_run0 :=
  box23830_14_gram35_run0_eq

private def box23830_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram35_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box23830_14_gram35_left : Option (Grid 12) := box23830_14_gram35_leftRows.map Grid.ofRows
private theorem box23830_14_gram35_left_eq : splitChild? row23830Orientation.signs box23830_14_gram35_run0 0 0 0 5 (171733176178350) false = box23830_14_gram35_left := by decide +kernel

private def box23830_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram35_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box23830_14_gram35_right : Option (Grid 12) := box23830_14_gram35_rightRows.map Grid.ofRows
private theorem box23830_14_gram35_right_eq : splitChild? row23830Orientation.signs box23830_14_gram35_run0 0 0 0 5 (171733176178350) true = box23830_14_gram35_right := by decide +kernel

private def box23830_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram35_left.bind (run row23830Orientation.signs 32 0xa3212130a3b8a296a875a5b4a1b4a39485b39283825375323251b3217321ba60a9602150ba40a9402130532071205310a243a04360b2a372a072705275324351b2513251b0514321502194b0b690735021305320321098b3a243904360b2b3514351b2514251b051405121505310))).map Grid.toRows)
private def box23830_14_gram36_run0 : Option (Grid 12) := box23830_14_gram36_run0Rows.map Grid.ofRows
private theorem box23830_14_gram36_run0_eq : (box23830_14_gram35_left.bind (run row23830Orientation.signs 32 0xa3212130a3b8a296a875a5b4a1b4a39485b39283825375323251b3217321ba60a9602150ba40a9402130532071205310a243a04360b2a372a072705275324351b2513251b0514321502194b0b690735021305320321098b3a243904360b2b3514351b2514251b051405121505310)) = box23830_14_gram36_run0 := by decide +kernel

private def box23830_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram36_run0.bind (run row23830Orientation.signs 23 0xa3212130a3b8a296a875a5b4a1b4a39485b39283825375323251b3217321ba60a9602150ba40a940213053207120))).map Grid.toRows)
private def box23830_14_gram36_run32 : Option (Grid 12) := box23830_14_gram36_run32Rows.map Grid.ofRows
private theorem box23830_14_gram36_run32_eq : (box23830_14_gram36_run0.bind (run row23830Orientation.signs 23 0xa3212130a3b8a296a875a5b4a1b4a39485b39283825375323251b3217321ba60a9602150ba40a940213053207120)) = box23830_14_gram36_run32 := by decide +kernel

private theorem box23830_14_gram36_run : box23830_14_gram35_left.bind (run row23830Orientation.signs 55 0xa3212130a3b8a296a875a5b4a1b4a39485b39283825375323251b3217321ba60a9602150ba40a9402130532071205310a243a04360b2a372a072705275324351b2513251b0514321502194b0b690735021305320321098b3a243904360b2b3514351b2514251b051405121505310) = box23830_14_gram36_run32 :=
  run_from_eq row23830Orientation.signs 32 23 0xa3212130a3b8a296a875a5b4a1b4a39485b39283825375323251b3217321ba60a9602150ba40a9402130532071205310a243a04360b2a372a072705275324351b2513251b0514321502194b0b690735021305320321098b3a243904360b2b3514351b2514251b051405121505310 box23830_14_gram36_run0_eq (box23830_14_gram36_run32_eq)

def box23830_14_gram36 : Tree 12 := .close 55 0xa3212130a3b8a296a875a5b4a1b4a39485b39283825375323251b3217321ba60a9602150ba40a9402130532071205310a243a04360b2a372a072705275324351b2513251b0514321502194b0b690735021305320321098b3a243904360b2b3514351b2514251b051405121505310
private theorem box23830_14_gram36_checked : box23830_14_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram36_run (by decide +kernel)

private def box23830_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram35_right.bind (run row23830Orientation.signs 32 0x40a6a096a0b460a4a094a07264b064a0b690ba60a960a940a296a0b492838253a24360b2a372a072b251425164b0b690ba60a94021303210738598b3a24360b2a372a07270527532b251425194b0213032107385a24390437532b35143514251b051405121505310))).map Grid.toRows)
private def box23830_14_gram37_run0 : Option (Grid 12) := box23830_14_gram37_run0Rows.map Grid.ofRows
private theorem box23830_14_gram37_run0_eq : (box23830_14_gram35_right.bind (run row23830Orientation.signs 32 0x40a6a096a0b460a4a094a07264b064a0b690ba60a960a940a296a0b492838253a24360b2a372a072b251425164b0b690ba60a94021303210738598b3a24360b2a372a07270527532b251425194b0213032107385a24390437532b35143514251b051405121505310)) = box23830_14_gram37_run0 := by decide +kernel

private def box23830_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram37_run0.bind (run row23830Orientation.signs 20 0x40a6a096a0b460a4a094a07264b064a0b690ba60a960a940a296a0b492838253a24360b2a372a072))).map Grid.toRows)
private def box23830_14_gram37_run32 : Option (Grid 12) := box23830_14_gram37_run32Rows.map Grid.ofRows
private theorem box23830_14_gram37_run32_eq : (box23830_14_gram37_run0.bind (run row23830Orientation.signs 20 0x40a6a096a0b460a4a094a07264b064a0b690ba60a960a940a296a0b492838253a24360b2a372a072)) = box23830_14_gram37_run32 := by decide +kernel

private theorem box23830_14_gram37_run : box23830_14_gram35_right.bind (run row23830Orientation.signs 52 0x40a6a096a0b460a4a094a07264b064a0b690ba60a960a940a296a0b492838253a24360b2a372a072b251425164b0b690ba60a94021303210738598b3a24360b2a372a07270527532b251425194b0213032107385a24390437532b35143514251b051405121505310) = box23830_14_gram37_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0x40a6a096a0b460a4a094a07264b064a0b690ba60a960a940a296a0b492838253a24360b2a372a072b251425164b0b690ba60a94021303210738598b3a24360b2a372a07270527532b251425194b0213032107385a24390437532b35143514251b051405121505310 box23830_14_gram37_run0_eq (box23830_14_gram37_run32_eq)

def box23830_14_gram37 : Tree 12 := .close 52 0x40a6a096a0b460a4a094a07264b064a0b690ba60a960a940a296a0b492838253a24360b2a372a072b251425164b0b690ba60a94021303210738598b3a24360b2a372a07270527532b251425194b0213032107385a24390437532b35143514251b051405121505310
private theorem box23830_14_gram37_checked : box23830_14_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram37_run (by decide +kernel)

def box23830_14_gram35 : Tree 12 := .split 17 0xa372a243a372a243a372a243a372a243a372a243a372a39443514251b69054b1b051 0 5 (171733176178350) box23830_14_gram36 box23830_14_gram37
private theorem box23830_14_gram35_checked : box23830_14_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram35_run box23830_14_gram35_left_eq box23830_14_gram35_right_eq box23830_14_gram36_checked box23830_14_gram37_checked

def box23830_14_gram29 : Tree 12 := .split 15 0x321073857532703221303210213032102130321073852130325021505310 1 11 (103251776723324) box23830_14_gram30 box23830_14_gram35
private theorem box23830_14_gram29_checked : box23830_14_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram29_run box23830_14_gram29_left_eq box23830_14_gram29_right_eq box23830_14_gram30_checked box23830_14_gram35_checked

private def box23830_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram28_right.bind (run row23830Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23830_14_gram38_run0 : Option (Grid 12) := box23830_14_gram38_run0Rows.map Grid.ofRows
private theorem box23830_14_gram38_run0_eq : (box23830_14_gram28_right.bind (run row23830Orientation.signs 4 0x3210738521505310)) = box23830_14_gram38_run0 := by decide +kernel

private theorem box23830_14_gram38_run : box23830_14_gram28_right.bind (run row23830Orientation.signs 4 0x3210738521505310) = box23830_14_gram38_run0 :=
  box23830_14_gram38_run0_eq

private def box23830_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram38_run0 0 0 1 11 (103251776723324) false).map Grid.toRows)
private def box23830_14_gram38_left : Option (Grid 12) := box23830_14_gram38_leftRows.map Grid.ofRows
private theorem box23830_14_gram38_left_eq : splitChild? row23830Orientation.signs box23830_14_gram38_run0 0 0 1 11 (103251776723324) false = box23830_14_gram38_left := by decide +kernel

private def box23830_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram38_run0 0 0 1 11 (103251776723324) true).map Grid.toRows)
private def box23830_14_gram38_right : Option (Grid 12) := box23830_14_gram38_rightRows.map Grid.ofRows
private theorem box23830_14_gram38_right_eq : splitChild? row23830Orientation.signs box23830_14_gram38_run0 0 0 1 11 (103251776723324) true = box23830_14_gram38_right := by decide +kernel

private def box23830_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram38_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_14_gram39_run0 : Option (Grid 12) := box23830_14_gram39_run0Rows.map Grid.ofRows
private theorem box23830_14_gram39_run0_eq : (box23830_14_gram38_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_14_gram39_run0 := by decide +kernel

private theorem box23830_14_gram39_run : box23830_14_gram38_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_14_gram39_run0 :=
  box23830_14_gram39_run0_eq

private def box23830_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram39_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23830_14_gram39_left : Option (Grid 12) := box23830_14_gram39_leftRows.map Grid.ofRows
private theorem box23830_14_gram39_left_eq : splitChild? row23830Orientation.signs box23830_14_gram39_run0 0 0 0 5 (182474960625252) false = box23830_14_gram39_left := by decide +kernel

private def box23830_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram39_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23830_14_gram39_right : Option (Grid 12) := box23830_14_gram39_rightRows.map Grid.ofRows
private theorem box23830_14_gram39_right_eq : splitChild? row23830Orientation.signs box23830_14_gram39_run0 0 0 0 5 (182474960625252) true = box23830_14_gram39_right := by decide +kernel

private def box23830_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram39_left.bind (run row23830Orientation.signs 17 0x7385a37270527532a24332107385a394a37275327032435142514051325021505310))).map Grid.toRows)
private def box23830_14_gram40_run0 : Option (Grid 12) := box23830_14_gram40_run0Rows.map Grid.ofRows
private theorem box23830_14_gram40_run0_eq : (box23830_14_gram39_left.bind (run row23830Orientation.signs 17 0x7385a37270527532a24332107385a394a37275327032435142514051325021505310)) = box23830_14_gram40_run0 := by decide +kernel

private theorem box23830_14_gram40_run : box23830_14_gram39_left.bind (run row23830Orientation.signs 17 0x7385a37270527532a24332107385a394a37275327032435142514051325021505310) = box23830_14_gram40_run0 :=
  box23830_14_gram40_run0_eq

private def box23830_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram40_run0 0 0 1 11 (97932247118708) false).map Grid.toRows)
private def box23830_14_gram40_left : Option (Grid 12) := box23830_14_gram40_leftRows.map Grid.ofRows
private theorem box23830_14_gram40_left_eq : splitChild? row23830Orientation.signs box23830_14_gram40_run0 0 0 1 11 (97932247118708) false = box23830_14_gram40_left := by decide +kernel

private def box23830_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram40_run0 0 0 1 11 (97932247118708) true).map Grid.toRows)
private def box23830_14_gram40_right : Option (Grid 12) := box23830_14_gram40_rightRows.map Grid.ofRows
private theorem box23830_14_gram40_right_eq : splitChild? row23830Orientation.signs box23830_14_gram40_run0 0 0 1 11 (97932247118708) true = box23830_14_gram40_right := by decide +kernel

private def box23830_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram40_left.bind (run row23830Orientation.signs 32 0x60a46094a072704264b0b69064a774a6a296a27676a4607264b0b690924064a774a676a490437642743294b064b0b6907420425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_14_gram41_run0 : Option (Grid 12) := box23830_14_gram41_run0Rows.map Grid.ofRows
private theorem box23830_14_gram41_run0_eq : (box23830_14_gram40_left.bind (run row23830Orientation.signs 32 0x60a46094a072704264b0b69064a774a6a296a27676a4607264b0b690924064a774a676a490437642743294b064b0b6907420425390434351405194b054b1b051)) = box23830_14_gram41_run0 := by decide +kernel

private theorem box23830_14_gram41_run : box23830_14_gram40_left.bind (run row23830Orientation.signs 32 0x60a46094a072704264b0b69064a774a6a296a27676a4607264b0b690924064a774a676a490437642743294b064b0b6907420425390434351405194b054b1b051) = box23830_14_gram41_run0 :=
  box23830_14_gram41_run0_eq

def box23830_14_gram41 : Tree 12 := .close 32 0x60a46094a072704264b0b69064a774a6a296a27676a4607264b0b690924064a774a676a490437642743294b064b0b6907420425390434351405194b054b1b051
private theorem box23830_14_gram41_checked : box23830_14_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram41_run (by decide +kernel)

private def box23830_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram40_right.bind (run row23830Orientation.signs 32 0xa394a964a34294b064b0a3b064a0b690a296a0b4a0726072764264b0b690ba60ba40a940924076a4a2439043a372a07294b064b0b69074204253a2439043a37243514251405194b0a24354b142b1b351b251b051))).map Grid.toRows)
private def box23830_14_gram42_run0 : Option (Grid 12) := box23830_14_gram42_run0Rows.map Grid.ofRows
private theorem box23830_14_gram42_run0_eq : (box23830_14_gram40_right.bind (run row23830Orientation.signs 32 0xa394a964a34294b064b0a3b064a0b690a296a0b4a0726072764264b0b690ba60ba40a940924076a4a2439043a372a07294b064b0b69074204253a2439043a37243514251405194b0a24354b142b1b351b251b051)) = box23830_14_gram42_run0 := by decide +kernel

private def box23830_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram42_run0.bind (run row23830Orientation.signs 10 0xa394a964a34294b064b0a3b064a0b690a296a0b4))).map Grid.toRows)
private def box23830_14_gram42_run32 : Option (Grid 12) := box23830_14_gram42_run32Rows.map Grid.ofRows
private theorem box23830_14_gram42_run32_eq : (box23830_14_gram42_run0.bind (run row23830Orientation.signs 10 0xa394a964a34294b064b0a3b064a0b690a296a0b4)) = box23830_14_gram42_run32 := by decide +kernel

private theorem box23830_14_gram42_run : box23830_14_gram40_right.bind (run row23830Orientation.signs 42 0xa394a964a34294b064b0a3b064a0b690a296a0b4a0726072764264b0b690ba60ba40a940924076a4a2439043a372a07294b064b0b69074204253a2439043a37243514251405194b0a24354b142b1b351b251b051) = box23830_14_gram42_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa394a964a34294b064b0a3b064a0b690a296a0b4a0726072764264b0b690ba60ba40a940924076a4a2439043a372a07294b064b0b69074204253a2439043a37243514251405194b0a24354b142b1b351b251b051 box23830_14_gram42_run0_eq (box23830_14_gram42_run32_eq)

def box23830_14_gram42 : Tree 12 := .close 42 0xa394a964a34294b064b0a3b064a0b690a296a0b4a0726072764264b0b690ba60ba40a940924076a4a2439043a372a07294b064b0b69074204253a2439043a37243514251405194b0a24354b142b1b351b251b051
private theorem box23830_14_gram42_checked : box23830_14_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram42_run (by decide +kernel)

def box23830_14_gram40 : Tree 12 := .split 17 0x7385a37270527532a24332107385a394a37275327032435142514051325021505310 1 11 (97932247118708) box23830_14_gram41 box23830_14_gram42
private theorem box23830_14_gram40_checked : box23830_14_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram40_run box23830_14_gram40_left_eq box23830_14_gram40_right_eq box23830_14_gram41_checked box23830_14_gram42_checked

private def box23830_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram39_right.bind (run row23830Orientation.signs 19 0xa372705275327385a3949043753294b0738532107532703243514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram43_run0 : Option (Grid 12) := box23830_14_gram43_run0Rows.map Grid.ofRows
private theorem box23830_14_gram43_run0_eq : (box23830_14_gram39_right.bind (run row23830Orientation.signs 19 0xa372705275327385a3949043753294b0738532107532703243514251b0514051325021505310)) = box23830_14_gram43_run0 := by decide +kernel

private theorem box23830_14_gram43_run : box23830_14_gram39_right.bind (run row23830Orientation.signs 19 0xa372705275327385a3949043753294b0738532107532703243514251b0514051325021505310) = box23830_14_gram43_run0 :=
  box23830_14_gram43_run0_eq

private def box23830_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram43_run0 0 0 1 11 (97932247118708) false).map Grid.toRows)
private def box23830_14_gram43_left : Option (Grid 12) := box23830_14_gram43_leftRows.map Grid.ofRows
private theorem box23830_14_gram43_left_eq : splitChild? row23830Orientation.signs box23830_14_gram43_run0 0 0 1 11 (97932247118708) false = box23830_14_gram43_left := by decide +kernel

private def box23830_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram43_run0 0 0 1 11 (97932247118708) true).map Grid.toRows)
private def box23830_14_gram43_right : Option (Grid 12) := box23830_14_gram43_rightRows.map Grid.ofRows
private theorem box23830_14_gram43_right_eq : splitChild? row23830Orientation.signs box23830_14_gram43_run0 0 0 1 11 (97932247118708) true = box23830_14_gram43_right := by decide +kernel

private def box23830_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram43_left.bind (run row23830Orientation.signs 32 0x764064a774a676a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_14_gram44_run0 : Option (Grid 12) := box23830_14_gram44_run0Rows.map Grid.ofRows
private theorem box23830_14_gram44_run0_eq : (box23830_14_gram43_left.bind (run row23830Orientation.signs 32 0x764064a774a676a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051)) = box23830_14_gram44_run0 := by decide +kernel

private theorem box23830_14_gram44_run : box23830_14_gram43_left.bind (run row23830Orientation.signs 32 0x764064a774a676a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051) = box23830_14_gram44_run0 :=
  box23830_14_gram44_run0_eq

def box23830_14_gram44 : Tree 12 := .close 32 0x764064a774a676a4764264b0b69064a774a676a4904360727642743294b064b0b6906490742076a44253904374324351405194b064b0b6907420425354b1b051
private theorem box23830_14_gram44_checked : box23830_14_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram44_run (by decide +kernel)

private def box23830_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram43_right.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a0949043a07294b064b0b690ba60a960ba40a9409240a296a2439043a372a072a96294b0b69092404253a2439043a3724351405194b04253a24354b142b1b251b051))).map Grid.toRows)
private def box23830_14_gram45_run0 : Option (Grid 12) := box23830_14_gram45_run0Rows.map Grid.ofRows
private theorem box23830_14_gram45_run0_eq : (box23830_14_gram43_right.bind (run row23830Orientation.signs 32 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a0949043a07294b064b0b690ba60a960ba40a9409240a296a2439043a372a072a96294b0b69092404253a2439043a3724351405194b04253a24354b142b1b251b051)) = box23830_14_gram45_run0 := by decide +kernel

private def box23830_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram45_run0.bind (run row23830Orientation.signs 14 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a094))).map Grid.toRows)
private def box23830_14_gram45_run32 : Option (Grid 12) := box23830_14_gram45_run32Rows.map Grid.ofRows
private theorem box23830_14_gram45_run32_eq : (box23830_14_gram45_run0.bind (run row23830Orientation.signs 14 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a094)) = box23830_14_gram45_run32 := by decide +kernel

private theorem box23830_14_gram45_run : box23830_14_gram43_right.bind (run row23830Orientation.signs 46 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a0949043a07294b064b0b690ba60a960ba40a9409240a296a2439043a372a072a96294b0b69092404253a2439043a3724351405194b04253a24354b142b1b251b051) = box23830_14_gram45_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a0949043a07294b064b0b690ba60a960ba40a9409240a296a2439043a372a072a96294b0b69092404253a2439043a3724351405194b04253a24354b142b1b251b051 box23830_14_gram45_run0_eq (box23830_14_gram45_run32_eq)

def box23830_14_gram45 : Tree 12 := .close 46 0xa064a0726042a2b164b064a0b690ba60ba40a296a1b4a0b460a4a0949043a07294b064b0b690ba60a960ba40a9409240a296a2439043a372a072a96294b0b69092404253a2439043a3724351405194b04253a24354b142b1b251b051
private theorem box23830_14_gram45_checked : box23830_14_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram45_run (by decide +kernel)

def box23830_14_gram43 : Tree 12 := .split 19 0xa372705275327385a3949043753294b0738532107532703243514251b0514051325021505310 1 11 (97932247118708) box23830_14_gram44 box23830_14_gram45
private theorem box23830_14_gram43_checked : box23830_14_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram43_run box23830_14_gram43_left_eq box23830_14_gram43_right_eq box23830_14_gram44_checked box23830_14_gram45_checked

def box23830_14_gram39 : Tree 12 := .split 1 0x54b1 0 5 (182474960625252) box23830_14_gram40 box23830_14_gram43
private theorem box23830_14_gram39_checked : box23830_14_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box23830_14_gram39_run box23830_14_gram39_left_eq box23830_14_gram39_right_eq box23830_14_gram40_checked box23830_14_gram43_checked

private def box23830_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram38_right.bind (run row23830Orientation.signs 7 0xa243a394a3724351425198b154b1))).map Grid.toRows)
private def box23830_14_gram46_run0 : Option (Grid 12) := box23830_14_gram46_run0Rows.map Grid.ofRows
private theorem box23830_14_gram46_run0_eq : (box23830_14_gram38_right.bind (run row23830Orientation.signs 7 0xa243a394a3724351425198b154b1)) = box23830_14_gram46_run0 := by decide +kernel

private theorem box23830_14_gram46_run : box23830_14_gram38_right.bind (run row23830Orientation.signs 7 0xa243a394a3724351425198b154b1) = box23830_14_gram46_run0 :=
  box23830_14_gram46_run0_eq

private def box23830_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram46_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23830_14_gram46_left : Option (Grid 12) := box23830_14_gram46_leftRows.map Grid.ofRows
private theorem box23830_14_gram46_left_eq : splitChild? row23830Orientation.signs box23830_14_gram46_run0 0 0 0 5 (182474960625252) false = box23830_14_gram46_left := by decide +kernel

private def box23830_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram46_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23830_14_gram46_right : Option (Grid 12) := box23830_14_gram46_rightRows.map Grid.ofRows
private theorem box23830_14_gram46_right_eq : splitChild? row23830Orientation.signs box23830_14_gram46_run0 0 0 0 5 (182474960625252) true = box23830_14_gram46_right := by decide +kernel

private def box23830_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram46_left.bind (run row23830Orientation.signs 32 0xa394a964a342432164a094a642a6a296a094a964a372a07264a0a940a296a243a372a07270527532a940a296a243a372a072a940a243a372a072738592838253a243a3727532703294b064b0b6903210738590838053a243a372753243514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram47_run0 : Option (Grid 12) := box23830_14_gram47_run0Rows.map Grid.ofRows
private theorem box23830_14_gram47_run0_eq : (box23830_14_gram46_left.bind (run row23830Orientation.signs 32 0xa394a964a342432164a094a642a6a296a094a964a372a07264a0a940a296a243a372a07270527532a940a296a243a372a072a940a243a372a072738592838253a243a3727532703294b064b0b6903210738590838053a243a372753243514251b0514051325021505310)) = box23830_14_gram47_run0 := by decide +kernel

private def box23830_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram47_run0.bind (run row23830Orientation.signs 21 0xa394a964a342432164a094a642a6a296a094a964a372a07264a0a940a296a243a372a07270527532a940))).map Grid.toRows)
private def box23830_14_gram47_run32 : Option (Grid 12) := box23830_14_gram47_run32Rows.map Grid.ofRows
private theorem box23830_14_gram47_run32_eq : (box23830_14_gram47_run0.bind (run row23830Orientation.signs 21 0xa394a964a342432164a094a642a6a296a094a964a372a07264a0a940a296a243a372a07270527532a940)) = box23830_14_gram47_run32 := by decide +kernel

private theorem box23830_14_gram47_run : box23830_14_gram46_left.bind (run row23830Orientation.signs 53 0xa394a964a342432164a094a642a6a296a094a964a372a07264a0a940a296a243a372a07270527532a940a296a243a372a072a940a243a372a072738592838253a243a3727532703294b064b0b6903210738590838053a243a372753243514251b0514051325021505310) = box23830_14_gram47_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0xa394a964a342432164a094a642a6a296a094a964a372a07264a0a940a296a243a372a07270527532a940a296a243a372a072a940a243a372a072738592838253a243a3727532703294b064b0b6903210738590838053a243a372753243514251b0514051325021505310 box23830_14_gram47_run0_eq (box23830_14_gram47_run32_eq)

def box23830_14_gram47 : Tree 12 := .close 53 0xa394a964a342432164a094a642a6a296a094a964a372a07264a0a940a296a243a372a07270527532a940a296a243a372a072a940a243a372a072738592838253a243a3727532703294b064b0b6903210738590838053a243a372753243514251b0514051325021505310
private theorem box23830_14_gram47_checked : box23830_14_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box23830_14_gram47_run (by decide +kernel)

private def box23830_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram46_right.bind (run row23830Orientation.signs 32 0x60a4a043a372a072a342604264a0a243a372a072a3b0a296ba40a940a0727052a296a940a243a372a072a243a3727385928382534253a243a3727532703294b064b0b6903210738590838053a243a3727532b35143514251b0514051325021505310))).map Grid.toRows)
private def box23830_14_gram48_run0 : Option (Grid 12) := box23830_14_gram48_run0Rows.map Grid.ofRows
private theorem box23830_14_gram48_run0_eq : (box23830_14_gram46_right.bind (run row23830Orientation.signs 32 0x60a4a043a372a072a342604264a0a243a372a072a3b0a296ba40a940a0727052a296a940a243a372a072a243a3727385928382534253a243a3727532703294b064b0b6903210738590838053a243a3727532b35143514251b0514051325021505310)) = box23830_14_gram48_run0 := by decide +kernel

private def box23830_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram48_run0.bind (run row23830Orientation.signs 17 0x60a4a043a372a072a342604264a0a243a372a072a3b0a296ba40a940a0727052a296))).map Grid.toRows)
private def box23830_14_gram48_run32 : Option (Grid 12) := box23830_14_gram48_run32Rows.map Grid.ofRows
private theorem box23830_14_gram48_run32_eq : (box23830_14_gram48_run0.bind (run row23830Orientation.signs 17 0x60a4a043a372a072a342604264a0a243a372a072a3b0a296ba40a940a0727052a296)) = box23830_14_gram48_run32 := by decide +kernel

private theorem box23830_14_gram48_run : box23830_14_gram46_right.bind (run row23830Orientation.signs 49 0x60a4a043a372a072a342604264a0a243a372a072a3b0a296ba40a940a0727052a296a940a243a372a072a243a3727385928382534253a243a3727532703294b064b0b6903210738590838053a243a3727532b35143514251b0514051325021505310) = box23830_14_gram48_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x60a4a043a372a072a342604264a0a243a372a072a3b0a296ba40a940a0727052a296a940a243a372a072a243a3727385928382534253a243a3727532703294b064b0b6903210738590838053a243a3727532b35143514251b0514051325021505310 box23830_14_gram48_run0_eq (box23830_14_gram48_run32_eq)

def box23830_14_gram48 : Tree 12 := .close 49 0x60a4a043a372a072a342604264a0a243a372a072a3b0a296ba40a940a0727052a296a940a243a372a072a243a3727385928382534253a243a3727532703294b064b0b6903210738590838053a243a3727532b35143514251b0514051325021505310
private theorem box23830_14_gram48_checked : box23830_14_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram48_run (by decide +kernel)

def box23830_14_gram46 : Tree 12 := .split 7 0xa243a394a3724351425198b154b1 0 5 (182474960625252) box23830_14_gram47 box23830_14_gram48
private theorem box23830_14_gram46_checked : box23830_14_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram46_run box23830_14_gram46_left_eq box23830_14_gram46_right_eq box23830_14_gram47_checked box23830_14_gram48_checked

def box23830_14_gram38 : Tree 12 := .split 4 0x3210738521505310 1 11 (103251776723324) box23830_14_gram39 box23830_14_gram46
private theorem box23830_14_gram38_checked : box23830_14_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram38_run box23830_14_gram38_left_eq box23830_14_gram38_right_eq box23830_14_gram39_checked box23830_14_gram46_checked

def box23830_14_gram28 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box23830_14_gram29 box23830_14_gram38
theorem box23830_14_gram28_checked : box23830_14_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_14_gram28_run box23830_14_gram28_left_eq box23830_14_gram28_right_eq box23830_14_gram29_checked box23830_14_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
