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
private theorem box27686_30_gram2307_run : box27686_30_gram2289_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2289_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2289_right

private def box27686_30_gram2307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2289_right 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram2307_left : Option (Grid 12) := box27686_30_gram2307_leftRows.map Grid.ofRows
private theorem box27686_30_gram2307_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2289_right 0 0 1 10 (153377337276481) false = box27686_30_gram2307_left := by decide +kernel

private def box27686_30_gram2307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2289_right 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram2307_right : Option (Grid 12) := box27686_30_gram2307_rightRows.map Grid.ofRows
private theorem box27686_30_gram2307_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2289_right 0 0 1 10 (153377337276481) true = box27686_30_gram2307_right := by decide +kernel

private theorem box27686_30_gram2308_run : box27686_30_gram2307_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2307_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2307_left

private def box27686_30_gram2308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2307_left 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2308_left : Option (Grid 12) := box27686_30_gram2308_leftRows.map Grid.ofRows
private theorem box27686_30_gram2308_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2307_left 0 0 1 7 (-84639442869885) false = box27686_30_gram2308_left := by decide +kernel

private def box27686_30_gram2308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2307_left 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2308_right : Option (Grid 12) := box27686_30_gram2308_rightRows.map Grid.ofRows
private theorem box27686_30_gram2308_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2307_left 0 0 1 7 (-84639442869885) true = box27686_30_gram2308_right := by decide +kernel

private def box27686_30_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2308_left.bind (run row27686Orientation.signs 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031))).map Grid.toRows)
private def box27686_30_gram2309_run0 : Option (Grid 12) := box27686_30_gram2309_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2309_run0_eq : (box27686_30_gram2308_left.bind (run row27686Orientation.signs 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031)) = box27686_30_gram2309_run0 := by decide +kernel

private theorem box27686_30_gram2309_run : box27686_30_gram2308_left.bind (run row27686Orientation.signs 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031) = box27686_30_gram2309_run0 :=
  box27686_30_gram2309_run0_eq

private def box27686_30_gram2309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2309_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2309_left : Option (Grid 12) := box27686_30_gram2309_leftRows.map Grid.ofRows
private theorem box27686_30_gram2309_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2309_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2309_left := by decide +kernel

private def box27686_30_gram2309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2309_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2309_right : Option (Grid 12) := box27686_30_gram2309_rightRows.map Grid.ofRows
private theorem box27686_30_gram2309_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2309_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2309_right := by decide +kernel

private def box27686_30_gram2310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2309_left.bind (run row27686Orientation.signs 6 0x63723270a940537143717031))).map Grid.toRows)
private def box27686_30_gram2310_run0 : Option (Grid 12) := box27686_30_gram2310_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2310_run0_eq : (box27686_30_gram2309_left.bind (run row27686Orientation.signs 6 0x63723270a940537143717031)) = box27686_30_gram2310_run0 := by decide +kernel

private theorem box27686_30_gram2310_run : box27686_30_gram2309_left.bind (run row27686Orientation.signs 6 0x63723270a940537143717031) = box27686_30_gram2310_run0 :=
  box27686_30_gram2310_run0_eq

private def box27686_30_gram2310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2310_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2310_left : Option (Grid 12) := box27686_30_gram2310_leftRows.map Grid.ofRows
private theorem box27686_30_gram2310_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2310_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2310_left := by decide +kernel

private def box27686_30_gram2310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2310_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2310_right : Option (Grid 12) := box27686_30_gram2310_rightRows.map Grid.ofRows
private theorem box27686_30_gram2310_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2310_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2310_right := by decide +kernel

private def box27686_30_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2310_left.bind (run row27686Orientation.signs 32 0x98b69671862176219740914086b996b861a597a396a390a3819398738273914376926352a6218621914086b961a587a396a392a3a9839873a273827352732173a65363525371a34132a0a9409740a67587a390a3a9835273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2311_run0 : Option (Grid 12) := box27686_30_gram2311_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2311_run0_eq : (box27686_30_gram2310_left.bind (run row27686Orientation.signs 32 0x98b69671862176219740914086b996b861a597a396a390a3819398738273914376926352a6218621914086b961a587a396a392a3a9839873a273827352732173a65363525371a34132a0a9409740a67587a390a3a9835273a07375a182a1a471a051a341)) = box27686_30_gram2311_run0 := by decide +kernel

private def box27686_30_gram2311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2311_run0.bind (run row27686Orientation.signs 18 0x98b69671862176219740914086b996b861a597a396a390a3819398738273914376926352))).map Grid.toRows)
private def box27686_30_gram2311_run32 : Option (Grid 12) := box27686_30_gram2311_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2311_run32_eq : (box27686_30_gram2311_run0.bind (run row27686Orientation.signs 18 0x98b69671862176219740914086b996b861a597a396a390a3819398738273914376926352)) = box27686_30_gram2311_run32 := by decide +kernel

private theorem box27686_30_gram2311_run : box27686_30_gram2310_left.bind (run row27686Orientation.signs 50 0x98b69671862176219740914086b996b861a597a396a390a3819398738273914376926352a6218621914086b961a587a396a392a3a9839873a273827352732173a65363525371a34132a0a9409740a67587a390a3a9835273a07375a182a1a471a051a341) = box27686_30_gram2311_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b69671862176219740914086b996b861a597a396a390a3819398738273914376926352a6218621914086b961a587a396a392a3a9839873a273827352732173a65363525371a34132a0a9409740a67587a390a3a9835273a07375a182a1a471a051a341 box27686_30_gram2311_run0_eq (box27686_30_gram2311_run32_eq)

def box27686_30_gram2311 : Tree 12 := .close 50 0x98b69671862176219740914086b996b861a597a396a390a3819398738273914376926352a6218621914086b961a587a396a392a3a9839873a273827352732173a65363525371a34132a0a9409740a67587a390a3a9835273a07375a182a1a471a051a341
private theorem box27686_30_gram2311_checked : box27686_30_gram2311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2310_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2311_run (by decide +kernel)

private def box27686_30_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2310_right.bind (run row27686Orientation.signs 32 0x529696a35273a653632192a063a996b861a592a3987396719571a62186217621a940974086b961a587a396a390a3819398738273914376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a65363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2312_run0 : Option (Grid 12) := box27686_30_gram2312_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2312_run0_eq : (box27686_30_gram2310_right.bind (run row27686Orientation.signs 32 0x529696a35273a653632192a063a996b861a592a3987396719571a62186217621a940974086b961a587a396a390a3819398738273914376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a65363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341)) = box27686_30_gram2312_run0 := by decide +kernel

private def box27686_30_gram2312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2312_run0.bind (run row27686Orientation.signs 30 0x529696a35273a653632192a063a996b861a592a3987396719571a62186217621a940974086b961a587a396a390a3819398738273914376926352a341))).map Grid.toRows)
private def box27686_30_gram2312_run32 : Option (Grid 12) := box27686_30_gram2312_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2312_run32_eq : (box27686_30_gram2312_run0.bind (run row27686Orientation.signs 30 0x529696a35273a653632192a063a996b861a592a3987396719571a62186217621a940974086b961a587a396a390a3819398738273914376926352a341)) = box27686_30_gram2312_run32 := by decide +kernel

private theorem box27686_30_gram2312_run : box27686_30_gram2310_right.bind (run row27686Orientation.signs 62 0x529696a35273a653632192a063a996b861a592a3987396719571a62186217621a940974086b961a587a396a390a3819398738273914376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a65363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341) = box27686_30_gram2312_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x529696a35273a653632192a063a996b861a592a3987396719571a62186217621a940974086b961a587a396a390a3819398738273914376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a65363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341 box27686_30_gram2312_run0_eq (box27686_30_gram2312_run32_eq)

def box27686_30_gram2312 : Tree 12 := .close 62 0x529696a35273a653632192a063a996b861a592a3987396719571a62186217621a940974086b961a587a396a390a3819398738273914376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a65363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341
private theorem box27686_30_gram2312_checked : box27686_30_gram2312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2310_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2312_run (by decide +kernel)

def box27686_30_gram2310 : Tree 12 := .split 6 0x63723270a940537143717031 1 10 (147763657034532) box27686_30_gram2311 box27686_30_gram2312
private theorem box27686_30_gram2310_checked : box27686_30_gram2310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2309_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2310_run box27686_30_gram2310_left_eq box27686_30_gram2310_right_eq box27686_30_gram2311_checked box27686_30_gram2312_checked

private def box27686_30_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2309_right.bind (run row27686Orientation.signs 11 0x21736372403132a03270a940a0736371537143717031))).map Grid.toRows)
private def box27686_30_gram2313_run0 : Option (Grid 12) := box27686_30_gram2313_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2313_run0_eq : (box27686_30_gram2309_right.bind (run row27686Orientation.signs 11 0x21736372403132a03270a940a0736371537143717031)) = box27686_30_gram2313_run0 := by decide +kernel

private theorem box27686_30_gram2313_run : box27686_30_gram2309_right.bind (run row27686Orientation.signs 11 0x21736372403132a03270a940a0736371537143717031) = box27686_30_gram2313_run0 :=
  box27686_30_gram2313_run0_eq

private def box27686_30_gram2313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2313_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2313_left : Option (Grid 12) := box27686_30_gram2313_leftRows.map Grid.ofRows
private theorem box27686_30_gram2313_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2313_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2313_left := by decide +kernel

private def box27686_30_gram2313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2313_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2313_right : Option (Grid 12) := box27686_30_gram2313_rightRows.map Grid.ofRows
private theorem box27686_30_gram2313_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2313_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2313_right := by decide +kernel

private def box27686_30_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2313_left.bind (run row27686Orientation.signs 32 0x80728762763276818261862186b963a996b861a587a396a38193a98398738273807391436352a341a621862132a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2314_run0 : Option (Grid 12) := box27686_30_gram2314_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2314_run0_eq : (box27686_30_gram2313_left.bind (run row27686Orientation.signs 32 0x80728762763276818261862186b963a996b861a587a396a38193a98398738273807391436352a341a621862132a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341)) = box27686_30_gram2314_run0 := by decide +kernel

private def box27686_30_gram2314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2314_run0.bind (run row27686Orientation.signs 29 0x80728762763276818261862186b963a996b861a587a396a38193a98398738273807391436352a341a621862132a0a9409740914086b943a761a5))).map Grid.toRows)
private def box27686_30_gram2314_run32 : Option (Grid 12) := box27686_30_gram2314_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2314_run32_eq : (box27686_30_gram2314_run0.bind (run row27686Orientation.signs 29 0x80728762763276818261862186b963a996b861a587a396a38193a98398738273807391436352a341a621862132a0a9409740914086b943a761a5)) = box27686_30_gram2314_run32 := by decide +kernel

private theorem box27686_30_gram2314_run : box27686_30_gram2313_left.bind (run row27686Orientation.signs 61 0x80728762763276818261862186b963a996b861a587a396a38193a98398738273807391436352a341a621862132a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341) = box27686_30_gram2314_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x80728762763276818261862186b963a996b861a587a396a38193a98398738273807391436352a341a621862132a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341 box27686_30_gram2314_run0_eq (box27686_30_gram2314_run32_eq)

def box27686_30_gram2314 : Tree 12 := .close 61 0x80728762763276818261862186b963a996b861a587a396a38193a98398738273807391436352a341a621862132a0a9409740914086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341
private theorem box27686_30_gram2314_checked : box27686_30_gram2314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2313_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2314_run (by decide +kernel)

private def box27686_30_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2313_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a598739671a62186217621974086b961a587a396a390a3819398738273914376926352a341a62192a0a9409740914043a761a587a392a390a3a2735273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram2315_run0 : Option (Grid 12) := box27686_30_gram2315_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2315_run0_eq : (box27686_30_gram2313_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a598739671a62186217621974086b961a587a396a390a3819398738273914376926352a341a62192a0a9409740914043a761a587a392a390a3a2735273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341)) = box27686_30_gram2315_run0 := by decide +kernel

private def box27686_30_gram2315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2315_run0.bind (run row27686Orientation.signs 18 0x869186b996b898b661a598739671a62186217621974086b961a587a396a390a381939873))).map Grid.toRows)
private def box27686_30_gram2315_run32 : Option (Grid 12) := box27686_30_gram2315_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2315_run32_eq : (box27686_30_gram2315_run0.bind (run row27686Orientation.signs 18 0x869186b996b898b661a598739671a62186217621974086b961a587a396a390a381939873)) = box27686_30_gram2315_run32 := by decide +kernel

private theorem box27686_30_gram2315_run : box27686_30_gram2313_right.bind (run row27686Orientation.signs 50 0x869186b996b898b661a598739671a62186217621974086b961a587a396a390a3819398738273914376926352a341a62192a0a9409740914043a761a587a392a390a3a2735273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341) = box27686_30_gram2315_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x869186b996b898b661a598739671a62186217621974086b961a587a396a390a3819398738273914376926352a341a62192a0a9409740914043a761a587a392a390a3a2735273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341 box27686_30_gram2315_run0_eq (box27686_30_gram2315_run32_eq)

def box27686_30_gram2315 : Tree 12 := .close 50 0x869186b996b898b661a598739671a62186217621974086b961a587a396a390a3819398738273914376926352a341a62192a0a9409740914043a761a587a392a390a3a2735273a65363525371a341403132a0a94043a7a6755273a07375a1a471a051a341
private theorem box27686_30_gram2315_checked : box27686_30_gram2315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2313_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2315_run (by decide +kernel)

def box27686_30_gram2313 : Tree 12 := .split 11 0x21736372403132a03270a940a0736371537143717031 1 10 (147763657034532) box27686_30_gram2314 box27686_30_gram2315
private theorem box27686_30_gram2313_checked : box27686_30_gram2313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2309_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2313_run box27686_30_gram2313_left_eq box27686_30_gram2313_right_eq box27686_30_gram2314_checked box27686_30_gram2315_checked

def box27686_30_gram2309 : Tree 12 := .split 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031 3 7 (39405954205447) box27686_30_gram2310 box27686_30_gram2313
private theorem box27686_30_gram2309_checked : box27686_30_gram2309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2308_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2309_run box27686_30_gram2309_left_eq box27686_30_gram2309_right_eq box27686_30_gram2310_checked box27686_30_gram2313_checked

private def box27686_30_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2308_right.bind (run row27686Orientation.signs 13 0x847198408073a341403184a743a787a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2316_run0 : Option (Grid 12) := box27686_30_gram2316_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2316_run0_eq : (box27686_30_gram2308_right.bind (run row27686Orientation.signs 13 0x847198408073a341403184a743a787a387a175a1a471a3717031)) = box27686_30_gram2316_run0 := by decide +kernel

private theorem box27686_30_gram2316_run : box27686_30_gram2308_right.bind (run row27686Orientation.signs 13 0x847198408073a341403184a743a787a387a175a1a471a3717031) = box27686_30_gram2316_run0 :=
  box27686_30_gram2316_run0_eq

private def box27686_30_gram2316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2316_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2316_left : Option (Grid 12) := box27686_30_gram2316_leftRows.map Grid.ofRows
private theorem box27686_30_gram2316_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2316_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2316_left := by decide +kernel

private def box27686_30_gram2316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2316_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2316_right : Option (Grid 12) := box27686_30_gram2316_rightRows.map Grid.ofRows
private theorem box27686_30_gram2316_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2316_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2316_right := by decide +kernel

private def box27686_30_gram2317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2316_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a94043a761a5a3414031a62143a761a590a3a2732173a073a653765391436352a3413270a940984084a743a787a384935273a0738073904363725371437170313270))).map Grid.toRows)
private def box27686_30_gram2317_run0 : Option (Grid 12) := box27686_30_gram2317_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2317_run0_eq : (box27686_30_gram2316_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a94043a761a5a3414031a62143a761a590a3a2732173a073a653765391436352a3413270a940984084a743a787a384935273a0738073904363725371437170313270)) = box27686_30_gram2317_run0 := by decide +kernel

private def box27686_30_gram2317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2317_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a940))).map Grid.toRows)
private def box27686_30_gram2317_run32 : Option (Grid 12) := box27686_30_gram2317_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2317_run32_eq : (box27686_30_gram2317_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a940)) = box27686_30_gram2317_run32 := by decide +kernel

private def box27686_30_gram2317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2317_run32.bind (run row27686Orientation.signs 8 0x8691862186b996b898b661a5819386b9))).map Grid.toRows)
private def box27686_30_gram2317_run64 : Option (Grid 12) := box27686_30_gram2317_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2317_run64_eq : (box27686_30_gram2317_run32.bind (run row27686Orientation.signs 8 0x8691862186b996b898b661a5819386b9)) = box27686_30_gram2317_run64 := by decide +kernel

private theorem box27686_30_gram2317_run : box27686_30_gram2316_left.bind (run row27686Orientation.signs 72 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a94043a761a5a3414031a62143a761a590a3a2732173a073a653765391436352a3413270a940984084a743a787a384935273a0738073904363725371437170313270) = box27686_30_gram2317_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a94043a761a5a3414031a62143a761a590a3a2732173a073a653765391436352a3413270a940984084a743a787a384935273a0738073904363725371437170313270 box27686_30_gram2317_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a940 box27686_30_gram2317_run32_eq (box27686_30_gram2317_run64_eq))

def box27686_30_gram2317 : Tree 12 := .close 72 0x8691862186b996b898b661a5819386b996b898b69671a62186217621974086b961a590a3819398738273914396719731a6217621a9409740914061a54031a62161a587a390a3a273a3419731a621a94043a761a5a3414031a62143a761a590a3a2732173a073a653765391436352a3413270a940984084a743a787a384935273a0738073904363725371437170313270
private theorem box27686_30_gram2317_checked : box27686_30_gram2317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2316_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2317_run (by decide +kernel)

private def box27686_30_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2316_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a62143a761a587a3a34197314031a62143a761a5a273a341a62143a761a5a62161a5a2732173a65376536352a3413270984084935273807363725371437170313270))).map Grid.toRows)
private def box27686_30_gram2318_run0 : Option (Grid 12) := box27686_30_gram2318_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2318_run0_eq : (box27686_30_gram2316_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a62143a761a587a3a34197314031a62143a761a5a273a341a62143a761a5a62161a5a2732173a65376536352a3413270984084935273807363725371437170313270)) = box27686_30_gram2318_run0 := by decide +kernel

private def box27686_30_gram2318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2318_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a621))).map Grid.toRows)
private def box27686_30_gram2318_run32 : Option (Grid 12) := box27686_30_gram2318_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2318_run32_eq : (box27686_30_gram2318_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a621)) = box27686_30_gram2318_run32 := by decide +kernel

private def box27686_30_gram2318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2318_run32.bind (run row27686Orientation.signs 9 0x81628691826186b996b898b661a581939671))).map Grid.toRows)
private def box27686_30_gram2318_run64 : Option (Grid 12) := box27686_30_gram2318_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2318_run64_eq : (box27686_30_gram2318_run32.bind (run row27686Orientation.signs 9 0x81628691826186b996b898b661a581939671)) = box27686_30_gram2318_run64 := by decide +kernel

private theorem box27686_30_gram2318_run : box27686_30_gram2316_right.bind (run row27686Orientation.signs 73 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a62143a761a587a3a34197314031a62143a761a5a273a341a62143a761a5a62161a5a2732173a65376536352a3413270984084935273807363725371437170313270) = box27686_30_gram2318_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a62143a761a587a3a34197314031a62143a761a5a273a341a62143a761a5a62161a5a2732173a65376536352a3413270984084935273807363725371437170313270 box27686_30_gram2318_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a621 box27686_30_gram2318_run32_eq (box27686_30_gram2318_run64_eq))

def box27686_30_gram2318 : Tree 12 := .close 73 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a58193987396719731a621862176219740914086b961a58193987396714031a62176219740914061a5a273827391439043a62143a761a587a3a34197314031a62143a761a5a273a341a62143a761a5a62161a5a2732173a65376536352a3413270984084935273807363725371437170313270
private theorem box27686_30_gram2318_checked : box27686_30_gram2318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2316_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2318_run (by decide +kernel)

def box27686_30_gram2316 : Tree 12 := .split 13 0x847198408073a341403184a743a787a387a175a1a471a3717031 3 7 (39405954205447) box27686_30_gram2317 box27686_30_gram2318
private theorem box27686_30_gram2316_checked : box27686_30_gram2316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2308_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2316_run box27686_30_gram2316_left_eq box27686_30_gram2316_right_eq box27686_30_gram2317_checked box27686_30_gram2318_checked

def box27686_30_gram2308 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram2309 box27686_30_gram2316
private theorem box27686_30_gram2308_checked : box27686_30_gram2308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2307_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2308_run box27686_30_gram2308_left_eq box27686_30_gram2308_right_eq box27686_30_gram2309_checked box27686_30_gram2316_checked

private def box27686_30_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2307_right.bind (run row27686Orientation.signs 6 0xa341403143a787a387a1a471))).map Grid.toRows)
private def box27686_30_gram2319_run0 : Option (Grid 12) := box27686_30_gram2319_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2319_run0_eq : (box27686_30_gram2307_right.bind (run row27686Orientation.signs 6 0xa341403143a787a387a1a471)) = box27686_30_gram2319_run0 := by decide +kernel

private theorem box27686_30_gram2319_run : box27686_30_gram2307_right.bind (run row27686Orientation.signs 6 0xa341403143a787a387a1a471) = box27686_30_gram2319_run0 :=
  box27686_30_gram2319_run0_eq

private def box27686_30_gram2319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2319_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2319_left : Option (Grid 12) := box27686_30_gram2319_leftRows.map Grid.ofRows
private theorem box27686_30_gram2319_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2319_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2319_left := by decide +kernel

private def box27686_30_gram2319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2319_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2319_right : Option (Grid 12) := box27686_30_gram2319_rightRows.map Grid.ofRows
private theorem box27686_30_gram2319_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2319_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2319_right := by decide +kernel

private def box27686_30_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2319_left.bind (run row27686Orientation.signs 14 0x97a35371a341a940984084a743a7a67580a3a07375a1a47163717031))).map Grid.toRows)
private def box27686_30_gram2320_run0 : Option (Grid 12) := box27686_30_gram2320_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2320_run0_eq : (box27686_30_gram2319_left.bind (run row27686Orientation.signs 14 0x97a35371a341a940984084a743a7a67580a3a07375a1a47163717031)) = box27686_30_gram2320_run0 := by decide +kernel

private theorem box27686_30_gram2320_run : box27686_30_gram2319_left.bind (run row27686Orientation.signs 14 0x97a35371a341a940984084a743a7a67580a3a07375a1a47163717031) = box27686_30_gram2320_run0 :=
  box27686_30_gram2320_run0_eq

private def box27686_30_gram2320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2320_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2320_left : Option (Grid 12) := box27686_30_gram2320_leftRows.map Grid.ofRows
private theorem box27686_30_gram2320_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2320_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2320_left := by decide +kernel

private def box27686_30_gram2320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2320_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2320_right : Option (Grid 12) := box27686_30_gram2320_rightRows.map Grid.ofRows
private theorem box27686_30_gram2320_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2320_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2320_right := by decide +kernel

private def box27686_30_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2320_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b861a58193987391439671a621862176219740914086b961a5819398739673a27382737692a3414031a62192a0a9409740914043a761a587a396a392a390a3a273a6539143635232a0a94090a352732173a0736372a3414031327043a77031))).map Grid.toRows)
private def box27686_30_gram2321_run0 : Option (Grid 12) := box27686_30_gram2321_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2321_run0_eq : (box27686_30_gram2320_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b861a58193987391439671a621862176219740914086b961a5819398739673a27382737692a3414031a62192a0a9409740914043a761a587a396a392a390a3a273a6539143635232a0a94090a352732173a0736372a3414031327043a77031)) = box27686_30_gram2321_run0 := by decide +kernel

private def box27686_30_gram2321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2321_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b6967186217621632186b996b861a58193987391439671a621862176219740914086b961a5819398739673))).map Grid.toRows)
private def box27686_30_gram2321_run32 : Option (Grid 12) := box27686_30_gram2321_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2321_run32_eq : (box27686_30_gram2321_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b6967186217621632186b996b861a58193987391439671a621862176219740914086b961a5819398739673)) = box27686_30_gram2321_run32 := by decide +kernel

private theorem box27686_30_gram2321_run : box27686_30_gram2320_left.bind (run row27686Orientation.signs 56 0x63b8b39898b6967186217621632186b996b861a58193987391439671a621862176219740914086b961a5819398739673a27382737692a3414031a62192a0a9409740914043a761a587a396a392a390a3a273a6539143635232a0a94090a352732173a0736372a3414031327043a77031) = box27686_30_gram2321_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b8b39898b6967186217621632186b996b861a58193987391439671a621862176219740914086b961a5819398739673a27382737692a3414031a62192a0a9409740914043a761a587a396a392a390a3a273a6539143635232a0a94090a352732173a0736372a3414031327043a77031 box27686_30_gram2321_run0_eq (box27686_30_gram2321_run32_eq)

def box27686_30_gram2321 : Tree 12 := .close 56 0x63b8b39898b6967186217621632186b996b861a58193987391439671a621862176219740914086b961a5819398739673a27382737692a3414031a62192a0a9409740914043a761a587a396a392a390a3a273a6539143635232a0a94090a352732173a0736372a3414031327043a77031
private theorem box27686_30_gram2321_checked : box27686_30_gram2321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2320_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2321_run (by decide +kernel)

private def box27686_30_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2320_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987382739671a6217621974061a587a3914376924031a6219740914043a761a596a392a3a65390436352a273527321736372a341403132a03270a94043a7a073637153717031))).map Grid.toRows)
private def box27686_30_gram2322_run0 : Option (Grid 12) := box27686_30_gram2322_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2322_run0_eq : (box27686_30_gram2320_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987382739671a6217621974061a587a3914376924031a6219740914043a761a596a392a3a65390436352a273527321736372a341403132a03270a94043a7a073637153717031)) = box27686_30_gram2322_run0 := by decide +kernel

private def box27686_30_gram2322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2322_run0.bind (run row27686Orientation.signs 11 0x96b898b696718621762186b961a58193987382739671))).map Grid.toRows)
private def box27686_30_gram2322_run32 : Option (Grid 12) := box27686_30_gram2322_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2322_run32_eq : (box27686_30_gram2322_run0.bind (run row27686Orientation.signs 11 0x96b898b696718621762186b961a58193987382739671)) = box27686_30_gram2322_run32 := by decide +kernel

private theorem box27686_30_gram2322_run : box27686_30_gram2320_right.bind (run row27686Orientation.signs 43 0x96b898b696718621762186b961a58193987382739671a6217621974061a587a3914376924031a6219740914043a761a596a392a3a65390436352a273527321736372a341403132a03270a94043a7a073637153717031) = box27686_30_gram2322_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b696718621762186b961a58193987382739671a6217621974061a587a3914376924031a6219740914043a761a596a392a3a65390436352a273527321736372a341403132a03270a94043a7a073637153717031 box27686_30_gram2322_run0_eq (box27686_30_gram2322_run32_eq)

def box27686_30_gram2322 : Tree 12 := .close 43 0x96b898b696718621762186b961a58193987382739671a6217621974061a587a3914376924031a6219740914043a761a596a392a3a65390436352a273527321736372a341403132a03270a94043a7a073637153717031
private theorem box27686_30_gram2322_checked : box27686_30_gram2322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2320_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2322_run (by decide +kernel)

def box27686_30_gram2320 : Tree 12 := .split 14 0x97a35371a341a940984084a743a7a67580a3a07375a1a47163717031 3 7 (39405954205447) box27686_30_gram2321 box27686_30_gram2322
private theorem box27686_30_gram2320_checked : box27686_30_gram2320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2319_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2320_run box27686_30_gram2320_left_eq box27686_30_gram2320_right_eq box27686_30_gram2321_checked box27686_30_gram2322_checked

private def box27686_30_gram2323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2319_right.bind (run row27686Orientation.signs 18 0xa940a341a0314031984043a780a3a0739043a341403184a743a7a67575a1a47143717031))).map Grid.toRows)
private def box27686_30_gram2323_run0 : Option (Grid 12) := box27686_30_gram2323_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2323_run0_eq : (box27686_30_gram2319_right.bind (run row27686Orientation.signs 18 0xa940a341a0314031984043a780a3a0739043a341403184a743a7a67575a1a47143717031)) = box27686_30_gram2323_run0 := by decide +kernel

private theorem box27686_30_gram2323_run : box27686_30_gram2319_right.bind (run row27686Orientation.signs 18 0xa940a341a0314031984043a780a3a0739043a341403184a743a7a67575a1a47143717031) = box27686_30_gram2323_run0 :=
  box27686_30_gram2323_run0_eq

private def box27686_30_gram2323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2323_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2323_left : Option (Grid 12) := box27686_30_gram2323_leftRows.map Grid.ofRows
private theorem box27686_30_gram2323_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2323_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2323_left := by decide +kernel

private def box27686_30_gram2323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2323_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2323_right : Option (Grid 12) := box27686_30_gram2323_rightRows.map Grid.ofRows
private theorem box27686_30_gram2323_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2323_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2323_right := by decide +kernel

private def box27686_30_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2323_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a597a387a381a39873827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a341403192a032a03270a94043a797a392a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_30_gram2324_run0 : Option (Grid 12) := box27686_30_gram2324_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2324_run0_eq : (box27686_30_gram2323_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b961a597a387a381a39873827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a341403192a032a03270a94043a797a392a3a2735273a0736372537170313270)) = box27686_30_gram2324_run0 := by decide +kernel

private def box27686_30_gram2324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2324_run0.bind (run row27686Orientation.signs 26 0x86b996b898b69873967186217621974086b961a597a387a381a39873827321739143965296719571a3414031a621762192a032a0))).map Grid.toRows)
private def box27686_30_gram2324_run32 : Option (Grid 12) := box27686_30_gram2324_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2324_run32_eq : (box27686_30_gram2324_run0.bind (run row27686Orientation.signs 26 0x86b996b898b69873967186217621974086b961a597a387a381a39873827321739143965296719571a3414031a621762192a032a0)) = box27686_30_gram2324_run32 := by decide +kernel

private theorem box27686_30_gram2324_run : box27686_30_gram2323_left.bind (run row27686Orientation.signs 58 0x86b996b898b69873967186217621974086b961a597a387a381a39873827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a341403192a032a03270a94043a797a392a3a2735273a0736372537170313270) = box27686_30_gram2324_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x86b996b898b69873967186217621974086b961a597a387a381a39873827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a341403192a032a03270a94043a797a392a3a2735273a0736372537170313270 box27686_30_gram2324_run0_eq (box27686_30_gram2324_run32_eq)

def box27686_30_gram2324 : Tree 12 := .close 58 0x86b996b898b69873967186217621974086b961a597a387a381a39873827321739143965296719571a3414031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a341403192a032a03270a94043a797a392a3a2735273a0736372537170313270
private theorem box27686_30_gram2324_checked : box27686_30_gram2324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2323_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2324_run (by decide +kernel)

private def box27686_30_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2323_right.bind (run row27686Orientation.signs 32 0x529692a35273967196b898b661a596719571a6218621762186b961a5819398739671a62176219740914061a5a27382732173a65391439043769296726352403192a032a03270a940974043a797a387a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_30_gram2325_run0 : Option (Grid 12) := box27686_30_gram2325_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2325_run0_eq : (box27686_30_gram2323_right.bind (run row27686Orientation.signs 32 0x529692a35273967196b898b661a596719571a6218621762186b961a5819398739671a62176219740914061a5a27382732173a65391439043769296726352403192a032a03270a940974043a797a387a392a390a3a2735273a0736372537170313270)) = box27686_30_gram2325_run0 := by decide +kernel

private def box27686_30_gram2325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2325_run0.bind (run row27686Orientation.signs 17 0x529692a35273967196b898b661a596719571a6218621762186b961a5819398739671))).map Grid.toRows)
private def box27686_30_gram2325_run32 : Option (Grid 12) := box27686_30_gram2325_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2325_run32_eq : (box27686_30_gram2325_run0.bind (run row27686Orientation.signs 17 0x529692a35273967196b898b661a596719571a6218621762186b961a5819398739671)) = box27686_30_gram2325_run32 := by decide +kernel

private theorem box27686_30_gram2325_run : box27686_30_gram2323_right.bind (run row27686Orientation.signs 49 0x529692a35273967196b898b661a596719571a6218621762186b961a5819398739671a62176219740914061a5a27382732173a65391439043769296726352403192a032a03270a940974043a797a387a392a390a3a2735273a0736372537170313270) = box27686_30_gram2325_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x529692a35273967196b898b661a596719571a6218621762186b961a5819398739671a62176219740914061a5a27382732173a65391439043769296726352403192a032a03270a940974043a797a387a392a390a3a2735273a0736372537170313270 box27686_30_gram2325_run0_eq (box27686_30_gram2325_run32_eq)

def box27686_30_gram2325 : Tree 12 := .close 49 0x529692a35273967196b898b661a596719571a6218621762186b961a5819398739671a62176219740914061a5a27382732173a65391439043769296726352403192a032a03270a940974043a797a387a392a390a3a2735273a0736372537170313270
private theorem box27686_30_gram2325_checked : box27686_30_gram2325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2323_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2325_run (by decide +kernel)

def box27686_30_gram2323 : Tree 12 := .split 18 0xa940a341a0314031984043a780a3a0739043a341403184a743a7a67575a1a47143717031 3 7 (39405954205447) box27686_30_gram2324 box27686_30_gram2325
private theorem box27686_30_gram2323_checked : box27686_30_gram2323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2319_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2323_run box27686_30_gram2323_left_eq box27686_30_gram2323_right_eq box27686_30_gram2324_checked box27686_30_gram2325_checked

def box27686_30_gram2319 : Tree 12 := .split 6 0xa341403143a787a387a1a471 1 7 (-84639442869885) box27686_30_gram2320 box27686_30_gram2323
private theorem box27686_30_gram2319_checked : box27686_30_gram2319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2307_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2319_run box27686_30_gram2319_left_eq box27686_30_gram2319_right_eq box27686_30_gram2320_checked box27686_30_gram2323_checked

def box27686_30_gram2307 : Tree 12 := .split 0 0x0 1 10 (153377337276481) box27686_30_gram2308 box27686_30_gram2319
theorem box27686_30_gram2307_checked : box27686_30_gram2307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2289_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2307_run box27686_30_gram2307_left_eq box27686_30_gram2307_right_eq box27686_30_gram2308_checked box27686_30_gram2319_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
