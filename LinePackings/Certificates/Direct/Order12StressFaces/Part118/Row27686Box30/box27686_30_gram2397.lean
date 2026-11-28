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
private def box27686_30_gram2397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2396_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_30_gram2397_run0 : Option (Grid 12) := box27686_30_gram2397_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2397_run0_eq : (box27686_30_gram2396_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_30_gram2397_run0 := by decide +kernel

private theorem box27686_30_gram2397_run : box27686_30_gram2396_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_30_gram2397_run0 :=
  box27686_30_gram2397_run0_eq

private def box27686_30_gram2397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2397_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram2397_left : Option (Grid 12) := box27686_30_gram2397_leftRows.map Grid.ofRows
private theorem box27686_30_gram2397_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2397_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2397_left := by decide +kernel

private def box27686_30_gram2397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2397_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram2397_right : Option (Grid 12) := box27686_30_gram2397_rightRows.map Grid.ofRows
private theorem box27686_30_gram2397_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2397_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2397_right := by decide +kernel

private def box27686_30_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2397_left.bind (run row27686Orientation.signs 5 0x9140403143a7a341a471))).map Grid.toRows)
private def box27686_30_gram2398_run0 : Option (Grid 12) := box27686_30_gram2398_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2398_run0_eq : (box27686_30_gram2397_left.bind (run row27686Orientation.signs 5 0x9140403143a7a341a471)) = box27686_30_gram2398_run0 := by decide +kernel

private theorem box27686_30_gram2398_run : box27686_30_gram2397_left.bind (run row27686Orientation.signs 5 0x9140403143a7a341a471) = box27686_30_gram2398_run0 :=
  box27686_30_gram2398_run0_eq

private def box27686_30_gram2398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2398_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2398_left : Option (Grid 12) := box27686_30_gram2398_leftRows.map Grid.ofRows
private theorem box27686_30_gram2398_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2398_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2398_left := by decide +kernel

private def box27686_30_gram2398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2398_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2398_right : Option (Grid 12) := box27686_30_gram2398_rightRows.map Grid.ofRows
private theorem box27686_30_gram2398_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2398_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2398_right := by decide +kernel

private def box27686_30_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2398_left.bind (run row27686Orientation.signs 16 0x984084a787a38073a051a341403187a3507375a1a471a3716371437197417031))).map Grid.toRows)
private def box27686_30_gram2399_run0 : Option (Grid 12) := box27686_30_gram2399_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2399_run0_eq : (box27686_30_gram2398_left.bind (run row27686Orientation.signs 16 0x984084a787a38073a051a341403187a3507375a1a471a3716371437197417031)) = box27686_30_gram2399_run0 := by decide +kernel

private theorem box27686_30_gram2399_run : box27686_30_gram2398_left.bind (run row27686Orientation.signs 16 0x984084a787a38073a051a341403187a3507375a1a471a3716371437197417031) = box27686_30_gram2399_run0 :=
  box27686_30_gram2399_run0_eq

private def box27686_30_gram2399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2399_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2399_left : Option (Grid 12) := box27686_30_gram2399_leftRows.map Grid.ofRows
private theorem box27686_30_gram2399_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2399_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2399_left := by decide +kernel

private def box27686_30_gram2399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2399_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2399_right : Option (Grid 12) := box27686_30_gram2399_rightRows.map Grid.ofRows
private theorem box27686_30_gram2399_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2399_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2399_right := by decide +kernel

private def box27686_30_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2399_left.bind (run row27686Orientation.signs 10 0x21736372403132a03270a940a073537143717031))).map Grid.toRows)
private def box27686_30_gram2400_run0 : Option (Grid 12) := box27686_30_gram2400_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2400_run0_eq : (box27686_30_gram2399_left.bind (run row27686Orientation.signs 10 0x21736372403132a03270a940a073537143717031)) = box27686_30_gram2400_run0 := by decide +kernel

private theorem box27686_30_gram2400_run : box27686_30_gram2399_left.bind (run row27686Orientation.signs 10 0x21736372403132a03270a940a073537143717031) = box27686_30_gram2400_run0 :=
  box27686_30_gram2400_run0_eq

private def box27686_30_gram2400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2400_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2400_left : Option (Grid 12) := box27686_30_gram2400_leftRows.map Grid.ofRows
private theorem box27686_30_gram2400_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2400_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2400_left := by decide +kernel

private def box27686_30_gram2400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2400_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2400_right : Option (Grid 12) := box27686_30_gram2400_rightRows.map Grid.ofRows
private theorem box27686_30_gram2400_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2400_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2400_right := by decide +kernel

private def box27686_30_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2400_left.bind (run row27686Orientation.signs 32 0x81626132826186b963a996b861a598a396a3a983987382736352a341a621862132a0a94086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2401_run0 : Option (Grid 12) := box27686_30_gram2401_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2401_run0_eq : (box27686_30_gram2400_left.bind (run row27686Orientation.signs 32 0x81626132826186b963a996b861a598a396a3a983987382736352a341a621862132a0a94086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341)) = box27686_30_gram2401_run0 := by decide +kernel

private def box27686_30_gram2401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2401_run0.bind (run row27686Orientation.signs 21 0x81626132826186b963a996b861a598a396a3a983987382736352a341a621862132a0a94086b943a761a5))).map Grid.toRows)
private def box27686_30_gram2401_run32 : Option (Grid 12) := box27686_30_gram2401_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2401_run32_eq : (box27686_30_gram2401_run0.bind (run row27686Orientation.signs 21 0x81626132826186b963a996b861a598a396a3a983987382736352a341a621862132a0a94086b943a761a5)) = box27686_30_gram2401_run32 := by decide +kernel

private theorem box27686_30_gram2401_run : box27686_30_gram2400_left.bind (run row27686Orientation.signs 53 0x81626132826186b963a996b861a598a396a3a983987382736352a341a621862132a0a94086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341) = box27686_30_gram2401_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81626132826186b963a996b861a598a396a3a983987382736352a341a621862132a0a94086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341 box27686_30_gram2401_run0_eq (box27686_30_gram2401_run32_eq)

def box27686_30_gram2401 : Tree 12 := .close 53 0x81626132826186b963a996b861a598a396a3a983987382736352a341a621862132a0a94086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341
private theorem box27686_30_gram2401_checked : box27686_30_gram2401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2400_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2401_run (by decide +kernel)

private def box27686_30_gram2402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2400_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671862176216321974086b961a587a396a390a38193987382732173914376926352a3414031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a65363525371a341403132a043a7a6755273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2402_run0 : Option (Grid 12) := box27686_30_gram2402_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2402_run0_eq : (box27686_30_gram2400_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671862176216321974086b961a587a396a390a38193987382732173914376926352a3414031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a65363525371a341403132a043a7a6755273a07375a1a471a051a341)) = box27686_30_gram2402_run0 := by decide +kernel

private def box27686_30_gram2402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2402_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698739671862176216321974086b961a587a396a390a381939873827321739143))).map Grid.toRows)
private def box27686_30_gram2402_run32 : Option (Grid 12) := box27686_30_gram2402_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2402_run32_eq : (box27686_30_gram2402_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698739671862176216321974086b961a587a396a390a381939873827321739143)) = box27686_30_gram2402_run32 := by decide +kernel

private theorem box27686_30_gram2402_run : box27686_30_gram2400_right.bind (run row27686Orientation.signs 52 0x63b996b8b39898b698739671862176216321974086b961a587a396a390a38193987382732173914376926352a3414031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a65363525371a341403132a043a7a6755273a07375a1a471a051a341) = box27686_30_gram2402_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b698739671862176216321974086b961a587a396a390a38193987382732173914376926352a3414031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a65363525371a341403132a043a7a6755273a07375a1a471a051a341 box27686_30_gram2402_run0_eq (box27686_30_gram2402_run32_eq)

def box27686_30_gram2402 : Tree 12 := .close 52 0x63b996b8b39898b698739671862176216321974086b961a587a396a390a38193987382732173914376926352a3414031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a65363525371a341403132a043a7a6755273a07375a1a471a051a341
private theorem box27686_30_gram2402_checked : box27686_30_gram2402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2400_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2402_run (by decide +kernel)

def box27686_30_gram2400 : Tree 12 := .split 10 0x21736372403132a03270a940a073537143717031 1 10 (147763657034532) box27686_30_gram2401 box27686_30_gram2402
private theorem box27686_30_gram2400_checked : box27686_30_gram2400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2399_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2400_run box27686_30_gram2400_left_eq box27686_30_gram2400_right_eq box27686_30_gram2401_checked box27686_30_gram2402_checked

private def box27686_30_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2399_right.bind (run row27686Orientation.signs 17 0xa94090739740637240313270984084a787a32173a073807363715371437132717031))).map Grid.toRows)
private def box27686_30_gram2403_run0 : Option (Grid 12) := box27686_30_gram2403_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2403_run0_eq : (box27686_30_gram2399_right.bind (run row27686Orientation.signs 17 0xa94090739740637240313270984084a787a32173a073807363715371437132717031)) = box27686_30_gram2403_run0 := by decide +kernel

private theorem box27686_30_gram2403_run : box27686_30_gram2399_right.bind (run row27686Orientation.signs 17 0xa94090739740637240313270984084a787a32173a073807363715371437132717031) = box27686_30_gram2403_run0 :=
  box27686_30_gram2403_run0_eq

private def box27686_30_gram2403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2403_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2403_left : Option (Grid 12) := box27686_30_gram2403_leftRows.map Grid.ofRows
private theorem box27686_30_gram2403_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2403_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2403_left := by decide +kernel

private def box27686_30_gram2403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2403_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2403_right : Option (Grid 12) := box27686_30_gram2403_rightRows.map Grid.ofRows
private theorem box27686_30_gram2403_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2403_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2403_right := by decide +kernel

private def box27686_30_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2403_left.bind (run row27686Orientation.signs 32 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a3414031a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2404_run0 : Option (Grid 12) := box27686_30_gram2404_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2404_run0_eq : (box27686_30_gram2403_left.bind (run row27686Orientation.signs 32 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a3414031a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341)) = box27686_30_gram2404_run0 := by decide +kernel

private def box27686_30_gram2404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2404_run0.bind (run row27686Orientation.signs 32 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a7))).map Grid.toRows)
private def box27686_30_gram2404_run32 : Option (Grid 12) := box27686_30_gram2404_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2404_run32_eq : (box27686_30_gram2404_run0.bind (run row27686Orientation.signs 32 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a7)) = box27686_30_gram2404_run32 := by decide +kernel

private def box27686_30_gram2404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2404_run32.bind (run row27686Orientation.signs 11 0xa194917497a3a493a98398639163a382618263727681))).map Grid.toRows)
private def box27686_30_gram2404_run64 : Option (Grid 12) := box27686_30_gram2404_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2404_run64_eq : (box27686_30_gram2404_run32.bind (run row27686Orientation.signs 11 0xa194917497a3a493a98398639163a382618263727681)) = box27686_30_gram2404_run64 := by decide +kernel

private theorem box27686_30_gram2404_run : box27686_30_gram2403_left.bind (run row27686Orientation.signs 75 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a3414031a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341) = box27686_30_gram2404_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a3414031a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341 box27686_30_gram2404_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a7 box27686_30_gram2404_run32_eq (box27686_30_gram2404_run64_eq))

def box27686_30_gram2404 : Tree 12 := .close 75 0xa194917497a3a493a98398639163a382618263727681967182618621762132a0762086b963a960a996b861a598a387a396a38193a98397839873a273827391436352a341a621862132a021a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a3414031a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341
private theorem box27686_30_gram2404_checked : box27686_30_gram2404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2403_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2404_run (by decide +kernel)

private def box27686_30_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2403_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a396a390a3819398738273217391436352a3414031a62132a043a761a587a3a27352732173a65363525371a34132a0a94043a7a67590a3a2735273a073765375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2405_run0 : Option (Grid 12) := box27686_30_gram2405_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2405_run0_eq : (box27686_30_gram2403_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a396a390a3819398738273217391436352a3414031a62132a043a761a587a3a27352732173a65363525371a34132a0a94043a7a67590a3a2735273a073765375a1a471a051a341)) = box27686_30_gram2405_run0 := by decide +kernel

private def box27686_30_gram2405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2405_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69873967186217621974086b961a587a396a390a38193))).map Grid.toRows)
private def box27686_30_gram2405_run32 : Option (Grid 12) := box27686_30_gram2405_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2405_run32_eq : (box27686_30_gram2405_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69873967186217621974086b961a587a396a390a38193)) = box27686_30_gram2405_run32 := by decide +kernel

private theorem box27686_30_gram2405_run : box27686_30_gram2403_right.bind (run row27686Orientation.signs 46 0x86b996b898b69873967186217621974086b961a587a396a390a3819398738273217391436352a3414031a62132a043a761a587a3a27352732173a65363525371a34132a0a94043a7a67590a3a2735273a073765375a1a471a051a341) = box27686_30_gram2405_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b69873967186217621974086b961a587a396a390a3819398738273217391436352a3414031a62132a043a761a587a3a27352732173a65363525371a34132a0a94043a7a67590a3a2735273a073765375a1a471a051a341 box27686_30_gram2405_run0_eq (box27686_30_gram2405_run32_eq)

def box27686_30_gram2405 : Tree 12 := .close 46 0x86b996b898b69873967186217621974086b961a587a396a390a3819398738273217391436352a3414031a62132a043a761a587a3a27352732173a65363525371a34132a0a94043a7a67590a3a2735273a073765375a1a471a051a341
private theorem box27686_30_gram2405_checked : box27686_30_gram2405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2403_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2405_run (by decide +kernel)

def box27686_30_gram2403 : Tree 12 := .split 17 0xa94090739740637240313270984084a787a32173a073807363715371437132717031 1 10 (147763657034532) box27686_30_gram2404 box27686_30_gram2405
private theorem box27686_30_gram2403_checked : box27686_30_gram2403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2399_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2403_run box27686_30_gram2403_left_eq box27686_30_gram2403_right_eq box27686_30_gram2404_checked box27686_30_gram2405_checked

def box27686_30_gram2399 : Tree 12 := .split 16 0x984084a787a38073a051a341403187a3507375a1a471a3716371437197417031 3 7 (51137553204794) box27686_30_gram2400 box27686_30_gram2403
private theorem box27686_30_gram2399_checked : box27686_30_gram2399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2398_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2399_run box27686_30_gram2399_left_eq box27686_30_gram2399_right_eq box27686_30_gram2400_checked box27686_30_gram2403_checked

private def box27686_30_gram2406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2398_right.bind (run row27686Orientation.signs 7 0xa67587a3507387a175a1a4719741))).map Grid.toRows)
private def box27686_30_gram2406_run0 : Option (Grid 12) := box27686_30_gram2406_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2406_run0_eq : (box27686_30_gram2398_right.bind (run row27686Orientation.signs 7 0xa67587a3507387a175a1a4719741)) = box27686_30_gram2406_run0 := by decide +kernel

private theorem box27686_30_gram2406_run : box27686_30_gram2398_right.bind (run row27686Orientation.signs 7 0xa67587a3507387a175a1a4719741) = box27686_30_gram2406_run0 :=
  box27686_30_gram2406_run0_eq

private def box27686_30_gram2406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2406_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2406_left : Option (Grid 12) := box27686_30_gram2406_leftRows.map Grid.ofRows
private theorem box27686_30_gram2406_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2406_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2406_left := by decide +kernel

private def box27686_30_gram2406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2406_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2406_right : Option (Grid 12) := box27686_30_gram2406_rightRows.map Grid.ofRows
private theorem box27686_30_gram2406_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2406_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2406_right := by decide +kernel

private def box27686_30_gram2407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2406_left.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5a341a62161a5a62143a761a5a62161a5a273a65376536352a341984043a7849352732173807390436372a34140313270984084a743a787a38073a37153717031))).map Grid.toRows)
private def box27686_30_gram2407_run0 : Option (Grid 12) := box27686_30_gram2407_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2407_run0_eq : (box27686_30_gram2406_left.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5a341a62161a5a62143a761a5a62161a5a273a65376536352a341984043a7849352732173807390436372a34140313270984084a743a787a38073a37153717031)) = box27686_30_gram2407_run0 := by decide +kernel

private def box27686_30_gram2407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2407_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5))).map Grid.toRows)
private def box27686_30_gram2407_run32 : Option (Grid 12) := box27686_30_gram2407_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2407_run32_eq : (box27686_30_gram2407_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5)) = box27686_30_gram2407_run32 := by decide +kernel

private def box27686_30_gram2407_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2407_run32.bind (run row27686Orientation.signs 8 0x96b898b69671862186b996b898b661a5))).map Grid.toRows)
private def box27686_30_gram2407_run64 : Option (Grid 12) := box27686_30_gram2407_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2407_run64_eq : (box27686_30_gram2407_run32.bind (run row27686Orientation.signs 8 0x96b898b69671862186b996b898b661a5)) = box27686_30_gram2407_run64 := by decide +kernel

private theorem box27686_30_gram2407_run : box27686_30_gram2406_left.bind (run row27686Orientation.signs 72 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5a341a62161a5a62143a761a5a62161a5a273a65376536352a341984043a7849352732173807390436372a34140313270984084a743a787a38073a37153717031) = box27686_30_gram2407_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5a341a62161a5a62143a761a5a62161a5a273a65376536352a341984043a7849352732173807390436372a34140313270984084a743a787a38073a37153717031 box27686_30_gram2407_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5 box27686_30_gram2407_run32_eq (box27686_30_gram2407_run64_eq))

def box27686_30_gram2407 : Tree 12 := .close 72 0x96b898b69671862186b996b898b661a581939671a6218621762186b996b898b661a59671a6218621762186b961a581939873a27382739671a62176219740914061a587a3914390434031a62143a761a5a341a62161a5a62143a761a5a62161a5a273a65376536352a341984043a7849352732173807390436372a34140313270984084a743a787a38073a37153717031
private theorem box27686_30_gram2407_checked : box27686_30_gram2407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2406_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2407_run (by decide +kernel)

private def box27686_30_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2406_right.bind (run row27686Orientation.signs 21 0xa9409840974084a780739043635243a787a3527321736372a051a3415031403132706371537143717031))).map Grid.toRows)
private def box27686_30_gram2408_run0 : Option (Grid 12) := box27686_30_gram2408_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2408_run0_eq : (box27686_30_gram2406_right.bind (run row27686Orientation.signs 21 0xa9409840974084a780739043635243a787a3527321736372a051a3415031403132706371537143717031)) = box27686_30_gram2408_run0 := by decide +kernel

private theorem box27686_30_gram2408_run : box27686_30_gram2406_right.bind (run row27686Orientation.signs 21 0xa9409840974084a780739043635243a787a3527321736372a051a3415031403132706371537143717031) = box27686_30_gram2408_run0 :=
  box27686_30_gram2408_run0_eq

private def box27686_30_gram2408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2408_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2408_left : Option (Grid 12) := box27686_30_gram2408_leftRows.map Grid.ofRows
private theorem box27686_30_gram2408_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2408_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2408_left := by decide +kernel

private def box27686_30_gram2408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2408_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2408_right : Option (Grid 12) := box27686_30_gram2408_rightRows.map Grid.ofRows
private theorem box27686_30_gram2408_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2408_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2408_right := by decide +kernel

private def box27686_30_gram2409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2408_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621974086b961a5967587a381939873827380739143904396719571a3414031a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2409_run0 : Option (Grid 12) := box27686_30_gram2409_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2409_run0_eq : (box27686_30_gram2408_left.bind (run row27686Orientation.signs 32 0x409898b69671847186217621974086b961a5967587a381939873827380739143904396719571a3414031a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a182a1a471a051a341)) = box27686_30_gram2409_run0 := by decide +kernel

private def box27686_30_gram2409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2409_run0.bind (run row27686Orientation.signs 14 0x409898b69671847186217621974086b961a5967587a3819398738273))).map Grid.toRows)
private def box27686_30_gram2409_run32 : Option (Grid 12) := box27686_30_gram2409_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2409_run32_eq : (box27686_30_gram2409_run0.bind (run row27686Orientation.signs 14 0x409898b69671847186217621974086b961a5967587a3819398738273)) = box27686_30_gram2409_run32 := by decide +kernel

private theorem box27686_30_gram2409_run : box27686_30_gram2408_left.bind (run row27686Orientation.signs 46 0x409898b69671847186217621974086b961a5967587a381939873827380739143904396719571a3414031a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a182a1a471a051a341) = box27686_30_gram2409_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b69671847186217621974086b961a5967587a381939873827380739143904396719571a3414031a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a182a1a471a051a341 box27686_30_gram2409_run0_eq (box27686_30_gram2409_run32_eq)

def box27686_30_gram2409 : Tree 12 := .close 46 0x409898b69671847186217621974086b961a5967587a381939873827380739143904396719571a3414031a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a182a1a471a051a341
private theorem box27686_30_gram2409_checked : box27686_30_gram2409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2408_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2409_run (by decide +kernel)

private def box27686_30_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2408_right.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a6218621762186b961a59675819398738273914396719571a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a1a471a341))).map Grid.toRows)
private def box27686_30_gram2410_run0 : Option (Grid 12) := box27686_30_gram2410_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2410_run0_eq : (box27686_30_gram2408_right.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a6218621762186b961a59675819398738273914396719571a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a1a471a341)) = box27686_30_gram2410_run0 := by decide +kernel

private def box27686_30_gram2410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2410_run0.bind (run row27686Orientation.signs 11 0x976276919671976196b898b661a59671a62186217621))).map Grid.toRows)
private def box27686_30_gram2410_run32 : Option (Grid 12) := box27686_30_gram2410_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2410_run32_eq : (box27686_30_gram2410_run0.bind (run row27686Orientation.signs 11 0x976276919671976196b898b661a59671a62186217621)) = box27686_30_gram2410_run32 := by decide +kernel

private theorem box27686_30_gram2410_run : box27686_30_gram2408_right.bind (run row27686Orientation.signs 43 0x976276919671976196b898b661a59671a6218621762186b961a59675819398738273914396719571a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a1a471a341) = box27686_30_gram2410_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x976276919671976196b898b661a59671a6218621762186b961a59675819398738273914396719571a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a1a471a341 box27686_30_gram2410_run0_eq (box27686_30_gram2410_run32_eq)

def box27686_30_gram2410 : Tree 12 := .close 43 0x976276919671976196b898b661a59671a6218621762186b961a59675819398738273914396719571a6217621974043a761a587a3a273914390437692a3414031a62192a043a761a596a392a3a273a65375a1a471a341
private theorem box27686_30_gram2410_checked : box27686_30_gram2410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2408_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2410_run (by decide +kernel)

def box27686_30_gram2408 : Tree 12 := .split 21 0xa9409840974084a780739043635243a787a3527321736372a051a3415031403132706371537143717031 1 10 (147763657034532) box27686_30_gram2409 box27686_30_gram2410
private theorem box27686_30_gram2408_checked : box27686_30_gram2408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2406_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2408_run box27686_30_gram2408_left_eq box27686_30_gram2408_right_eq box27686_30_gram2409_checked box27686_30_gram2410_checked

def box27686_30_gram2406 : Tree 12 := .split 7 0xa67587a3507387a175a1a4719741 3 7 (51137553204794) box27686_30_gram2407 box27686_30_gram2408
private theorem box27686_30_gram2406_checked : box27686_30_gram2406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2398_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2406_run box27686_30_gram2406_left_eq box27686_30_gram2406_right_eq box27686_30_gram2407_checked box27686_30_gram2408_checked

def box27686_30_gram2398 : Tree 12 := .split 5 0x9140403143a7a341a471 1 7 (-84639442869885) box27686_30_gram2399 box27686_30_gram2406
private theorem box27686_30_gram2398_checked : box27686_30_gram2398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2397_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2398_run box27686_30_gram2398_left_eq box27686_30_gram2398_right_eq box27686_30_gram2399_checked box27686_30_gram2406_checked

private def box27686_30_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2397_right.bind (run row27686Orientation.signs 8 0x87a1914087a3a341403143a7a471a341))).map Grid.toRows)
private def box27686_30_gram2411_run0 : Option (Grid 12) := box27686_30_gram2411_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2411_run0_eq : (box27686_30_gram2397_right.bind (run row27686Orientation.signs 8 0x87a1914087a3a341403143a7a471a341)) = box27686_30_gram2411_run0 := by decide +kernel

private theorem box27686_30_gram2411_run : box27686_30_gram2397_right.bind (run row27686Orientation.signs 8 0x87a1914087a3a341403143a7a471a341) = box27686_30_gram2411_run0 :=
  box27686_30_gram2411_run0_eq

private def box27686_30_gram2411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2411_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2411_left : Option (Grid 12) := box27686_30_gram2411_leftRows.map Grid.ofRows
private theorem box27686_30_gram2411_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2411_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2411_left := by decide +kernel

private def box27686_30_gram2411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2411_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2411_right : Option (Grid 12) := box27686_30_gram2411_rightRows.map Grid.ofRows
private theorem box27686_30_gram2411_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2411_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2411_right := by decide +kernel

private def box27686_30_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2411_left.bind (run row27686Orientation.signs 16 0xa341403143a75371a051a341984084a743a7a6758073507375a1a47197417031))).map Grid.toRows)
private def box27686_30_gram2412_run0 : Option (Grid 12) := box27686_30_gram2412_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2412_run0_eq : (box27686_30_gram2411_left.bind (run row27686Orientation.signs 16 0xa341403143a75371a051a341984084a743a7a6758073507375a1a47197417031)) = box27686_30_gram2412_run0 := by decide +kernel

private theorem box27686_30_gram2412_run : box27686_30_gram2411_left.bind (run row27686Orientation.signs 16 0xa341403143a75371a051a341984084a743a7a6758073507375a1a47197417031) = box27686_30_gram2412_run0 :=
  box27686_30_gram2412_run0_eq

private def box27686_30_gram2412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2412_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2412_left : Option (Grid 12) := box27686_30_gram2412_leftRows.map Grid.ofRows
private theorem box27686_30_gram2412_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2412_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2412_left := by decide +kernel

private def box27686_30_gram2412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2412_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2412_right : Option (Grid 12) := box27686_30_gram2412_rightRows.map Grid.ofRows
private theorem box27686_30_gram2412_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2412_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2412_right := by decide +kernel

private def box27686_30_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2412_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a27382739143904376924031a62192a032a0a940974043a761a587a3a073a653904396726352a34132a0974043a792a3a27352732173a073904376a26372a341403132a03270a94043a7a273a0737031))).map Grid.toRows)
private def box27686_30_gram2413_run0 : Option (Grid 12) := box27686_30_gram2413_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2413_run0_eq : (box27686_30_gram2412_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a27382739143904376924031a62192a032a0a940974043a761a587a3a073a653904396726352a34132a0974043a792a3a27352732173a073904376a26372a341403132a03270a94043a7a273a0737031)) = box27686_30_gram2413_run0 := by decide +kernel

private def box27686_30_gram2413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2413_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a27382739143904376924031a62192a0))).map Grid.toRows)
private def box27686_30_gram2413_run32 : Option (Grid 12) := box27686_30_gram2413_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2413_run32_eq : (box27686_30_gram2413_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a27382739143904376924031a62192a0)) = box27686_30_gram2413_run32 := by decide +kernel

private theorem box27686_30_gram2413_run : box27686_30_gram2412_left.bind (run row27686Orientation.signs 59 0x862186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a27382739143904376924031a62192a032a0a940974043a761a587a3a073a653904396726352a34132a0974043a792a3a27352732173a073904376a26372a341403132a03270a94043a7a273a0737031) = box27686_30_gram2413_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x862186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a27382739143904376924031a62192a032a0a940974043a761a587a3a073a653904396726352a34132a0974043a792a3a27352732173a073904376a26372a341403132a03270a94043a7a273a0737031 box27686_30_gram2413_run0_eq (box27686_30_gram2413_run32_eq)

def box27686_30_gram2413 : Tree 12 := .close 59 0x862186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a27382739143904376924031a62192a032a0a940974043a761a587a3a073a653904396726352a34132a0974043a792a3a27352732173a073904376a26372a341403132a03270a94043a7a273a0737031
private theorem box27686_30_gram2413_checked : box27686_30_gram2413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2412_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2413_run (by decide +kernel)

private def box27686_30_gram2414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2412_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a6218621762186b961a581939873827321739671a621762132a0974061a5a2739143904376924031a62161a587a396a392a32173a653635232a0a2735273a0736372a34132a03270a940974043a7a073637153717031))).map Grid.toRows)
private def box27686_30_gram2414_run0 : Option (Grid 12) := box27686_30_gram2414_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2414_run0_eq : (box27686_30_gram2412_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a6218621762186b961a581939873827321739671a621762132a0974061a5a2739143904376924031a62161a587a396a392a32173a653635232a0a2735273a0736372a34132a03270a940974043a7a073637153717031)) = box27686_30_gram2414_run0 := by decide +kernel

private def box27686_30_gram2414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2414_run0.bind (run row27686Orientation.signs 18 0x8691862186b996b898b661a59671a6218621762186b961a581939873827321739671a621))).map Grid.toRows)
private def box27686_30_gram2414_run32 : Option (Grid 12) := box27686_30_gram2414_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2414_run32_eq : (box27686_30_gram2414_run0.bind (run row27686Orientation.signs 18 0x8691862186b996b898b661a59671a6218621762186b961a581939873827321739671a621)) = box27686_30_gram2414_run32 := by decide +kernel

private theorem box27686_30_gram2414_run : box27686_30_gram2412_right.bind (run row27686Orientation.signs 50 0x8691862186b996b898b661a59671a6218621762186b961a581939873827321739671a621762132a0974061a5a2739143904376924031a62161a587a396a392a32173a653635232a0a2735273a0736372a34132a03270a940974043a7a073637153717031) = box27686_30_gram2414_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8691862186b996b898b661a59671a6218621762186b961a581939873827321739671a621762132a0974061a5a2739143904376924031a62161a587a396a392a32173a653635232a0a2735273a0736372a34132a03270a940974043a7a073637153717031 box27686_30_gram2414_run0_eq (box27686_30_gram2414_run32_eq)

def box27686_30_gram2414 : Tree 12 := .close 50 0x8691862186b996b898b661a59671a6218621762186b961a581939873827321739671a621762132a0974061a5a2739143904376924031a62161a587a396a392a32173a653635232a0a2735273a0736372a34132a03270a940974043a7a073637153717031
private theorem box27686_30_gram2414_checked : box27686_30_gram2414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2412_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2414_run (by decide +kernel)

def box27686_30_gram2412 : Tree 12 := .split 16 0xa341403143a75371a051a341984084a743a7a6758073507375a1a47197417031 3 7 (51137553204794) box27686_30_gram2413 box27686_30_gram2414
private theorem box27686_30_gram2412_checked : box27686_30_gram2412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2411_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2412_run box27686_30_gram2412_left_eq box27686_30_gram2412_right_eq box27686_30_gram2413_checked box27686_30_gram2414_checked

private def box27686_30_gram2415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2411_right.bind (run row27686Orientation.signs 10 0x984084a787a38073a341403175a1a47143717031))).map Grid.toRows)
private def box27686_30_gram2415_run0 : Option (Grid 12) := box27686_30_gram2415_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2415_run0_eq : (box27686_30_gram2411_right.bind (run row27686Orientation.signs 10 0x984084a787a38073a341403175a1a47143717031)) = box27686_30_gram2415_run0 := by decide +kernel

private theorem box27686_30_gram2415_run : box27686_30_gram2411_right.bind (run row27686Orientation.signs 10 0x984084a787a38073a341403175a1a47143717031) = box27686_30_gram2415_run0 :=
  box27686_30_gram2415_run0_eq

private def box27686_30_gram2415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2415_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2415_left : Option (Grid 12) := box27686_30_gram2415_leftRows.map Grid.ofRows
private theorem box27686_30_gram2415_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2415_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2415_left := by decide +kernel

private def box27686_30_gram2415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2415_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2415_right : Option (Grid 12) := box27686_30_gram2415_rightRows.map Grid.ofRows
private theorem box27686_30_gram2415_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2415_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2415_right := by decide +kernel

private def box27686_30_gram2416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2415_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a381939873827390439671a3414031a621762161a587a3a27391437692a62192a032a0a940974043a761a5a2732173a073a65390436352a3414031327043a7527363725371973170313270))).map Grid.toRows)
private def box27686_30_gram2416_run0 : Option (Grid 12) := box27686_30_gram2416_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2416_run0_eq : (box27686_30_gram2415_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a381939873827390439671a3414031a621762161a587a3a27391437692a62192a032a0a940974043a761a5a2732173a073a65390436352a3414031327043a7527363725371973170313270)) = box27686_30_gram2416_run0 := by decide +kernel

private def box27686_30_gram2416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2416_run0.bind (run row27686Orientation.signs 16 0x86b996b898b69873967186217621974086b961a587a381939873827390439671))).map Grid.toRows)
private def box27686_30_gram2416_run32 : Option (Grid 12) := box27686_30_gram2416_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2416_run32_eq : (box27686_30_gram2416_run0.bind (run row27686Orientation.signs 16 0x86b996b898b69873967186217621974086b961a587a381939873827390439671)) = box27686_30_gram2416_run32 := by decide +kernel

private theorem box27686_30_gram2416_run : box27686_30_gram2415_left.bind (run row27686Orientation.signs 48 0x86b996b898b69873967186217621974086b961a587a381939873827390439671a3414031a621762161a587a3a27391437692a62192a032a0a940974043a761a5a2732173a073a65390436352a3414031327043a7527363725371973170313270) = box27686_30_gram2416_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b69873967186217621974086b961a587a381939873827390439671a3414031a621762161a587a3a27391437692a62192a032a0a940974043a761a5a2732173a073a65390436352a3414031327043a7527363725371973170313270 box27686_30_gram2416_run0_eq (box27686_30_gram2416_run32_eq)

def box27686_30_gram2416 : Tree 12 := .close 48 0x86b996b898b69873967186217621974086b961a587a381939873827390439671a3414031a621762161a587a3a27391437692a62192a032a0a940974043a761a5a2732173a073a65390436352a3414031327043a7527363725371973170313270
private theorem box27686_30_gram2416_checked : box27686_30_gram2416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2415_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2416_run (by decide +kernel)

private def box27686_30_gram2417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2415_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a0974043a761a587a3a273914390437692a3414031a62192a043a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270))).map Grid.toRows)
private def box27686_30_gram2417_run0 : Option (Grid 12) := box27686_30_gram2417_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2417_run0_eq : (box27686_30_gram2415_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a0974043a761a587a3a273914390437692a3414031a62192a043a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270)) = box27686_30_gram2417_run0 := by decide +kernel

private def box27686_30_gram2417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2417_run0.bind (run row27686Orientation.signs 22 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a0))).map Grid.toRows)
private def box27686_30_gram2417_run32 : Option (Grid 12) := box27686_30_gram2417_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2417_run32_eq : (box27686_30_gram2417_run0.bind (run row27686Orientation.signs 22 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a0)) = box27686_30_gram2417_run32 := by decide +kernel

private theorem box27686_30_gram2417_run : box27686_30_gram2415_right.bind (run row27686Orientation.signs 54 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a0974043a761a587a3a273914390437692a3414031a62192a043a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270) = box27686_30_gram2417_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a0974043a761a587a3a273914390437692a3414031a62192a043a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270 box27686_30_gram2417_run0_eq (box27686_30_gram2417_run32_eq)

def box27686_30_gram2417 : Tree 12 := .close 54 0x86b996b898b69873967186217621974086b961a587a3819398738273914390439671a3414031a621762132a0974043a761a587a3a273914390437692a3414031a62192a043a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270
private theorem box27686_30_gram2417_checked : box27686_30_gram2417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2415_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2417_run (by decide +kernel)

def box27686_30_gram2415 : Tree 12 := .split 10 0x984084a787a38073a341403175a1a47143717031 3 7 (51137553204794) box27686_30_gram2416 box27686_30_gram2417
private theorem box27686_30_gram2415_checked : box27686_30_gram2415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2411_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2415_run box27686_30_gram2415_left_eq box27686_30_gram2415_right_eq box27686_30_gram2416_checked box27686_30_gram2417_checked

def box27686_30_gram2411 : Tree 12 := .split 8 0x87a1914087a3a341403143a7a471a341 1 7 (-84639442869885) box27686_30_gram2412 box27686_30_gram2415
private theorem box27686_30_gram2411_checked : box27686_30_gram2411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2397_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2411_run box27686_30_gram2411_left_eq box27686_30_gram2411_right_eq box27686_30_gram2412_checked box27686_30_gram2415_checked

def box27686_30_gram2397 : Tree 12 := .split 3 0x923032707031 1 10 (153377337276481) box27686_30_gram2398 box27686_30_gram2411
theorem box27686_30_gram2397_checked : box27686_30_gram2397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2396_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2397_run box27686_30_gram2397_left_eq box27686_30_gram2397_right_eq box27686_30_gram2398_checked box27686_30_gram2411_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
