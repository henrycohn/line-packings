module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1026_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram1027_run0 : Option (Grid 12) := box27686_10_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1027_run0_eq : (box27686_10_gram1026_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram1027_run0 := by decide +kernel

private theorem box27686_10_gram1027_run : box27686_10_gram1026_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram1027_run0 :=
  box27686_10_gram1027_run0_eq

private def box27686_10_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1027_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram1027_left : Option (Grid 12) := box27686_10_gram1027_leftRows.map Grid.ofRows
private theorem box27686_10_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1027_run0 0 0 1 10 (135756195730783) false = box27686_10_gram1027_left := by decide +kernel

private def box27686_10_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1027_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram1027_right : Option (Grid 12) := box27686_10_gram1027_rightRows.map Grid.ofRows
private theorem box27686_10_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1027_run0 0 0 1 10 (135756195730783) true = box27686_10_gram1027_right := by decide +kernel

private def box27686_10_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1027_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_10_gram1028_run0 : Option (Grid 12) := box27686_10_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1028_run0_eq : (box27686_10_gram1027_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_10_gram1028_run0 := by decide +kernel

private theorem box27686_10_gram1028_run : box27686_10_gram1027_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_10_gram1028_run0 :=
  box27686_10_gram1028_run0_eq

private def box27686_10_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1028_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram1028_left : Option (Grid 12) := box27686_10_gram1028_leftRows.map Grid.ofRows
private theorem box27686_10_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1028_run0 0 0 3 7 (97624688250760) false = box27686_10_gram1028_left := by decide +kernel

private def box27686_10_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1028_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram1028_right : Option (Grid 12) := box27686_10_gram1028_rightRows.map Grid.ofRows
private theorem box27686_10_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1028_run0 0 0 3 7 (97624688250760) true = box27686_10_gram1028_right := by decide +kernel

private def box27686_10_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1028_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_10_gram1029_run0 : Option (Grid 12) := box27686_10_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1029_run0_eq : (box27686_10_gram1028_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_10_gram1029_run0 := by decide +kernel

private theorem box27686_10_gram1029_run : box27686_10_gram1028_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_10_gram1029_run0 :=
  box27686_10_gram1029_run0_eq

private def box27686_10_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1029_run0 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram1029_left : Option (Grid 12) := box27686_10_gram1029_leftRows.map Grid.ofRows
private theorem box27686_10_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1029_run0 0 0 1 7 (-54015346685616) false = box27686_10_gram1029_left := by decide +kernel

private def box27686_10_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1029_run0 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram1029_right : Option (Grid 12) := box27686_10_gram1029_rightRows.map Grid.ofRows
private theorem box27686_10_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1029_run0 0 0 1 7 (-54015346685616) true = box27686_10_gram1029_right := by decide +kernel

private def box27686_10_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1029_left.bind (run row27686Orientation.signs 32 0x52b6b281b5712180b19882a7b18481939173b78187418490984091749783b1838273807387a1847190318490b398b79381939173984091749783807387a18193917384a0984091749783807387a181939840849352738073403184a03270983084a787a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_10_gram1030_run0 : Option (Grid 12) := box27686_10_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1030_run0_eq : (box27686_10_gram1029_left.bind (run row27686Orientation.signs 32 0x52b6b281b5712180b19882a7b18481939173b78187418490984091749783b1838273807387a1847190318490b398b79381939173984091749783807387a18193917384a0984091749783807387a181939840849352738073403184a03270983084a787a380a3a073914375a1a471a37143717031)) = box27686_10_gram1030_run0 := by decide +kernel

private def box27686_10_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1030_run0.bind (run row27686Orientation.signs 26 0x52b6b281b5712180b19882a7b18481939173b78187418490984091749783b1838273807387a1847190318490b398b79381939173))).map Grid.toRows)
private def box27686_10_gram1030_run32 : Option (Grid 12) := box27686_10_gram1030_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1030_run32_eq : (box27686_10_gram1030_run0.bind (run row27686Orientation.signs 26 0x52b6b281b5712180b19882a7b18481939173b78187418490984091749783b1838273807387a1847190318490b398b79381939173)) = box27686_10_gram1030_run32 := by decide +kernel

private theorem box27686_10_gram1030_run : box27686_10_gram1029_left.bind (run row27686Orientation.signs 58 0x52b6b281b5712180b19882a7b18481939173b78187418490984091749783b1838273807387a1847190318490b398b79381939173984091749783807387a18193917384a0984091749783807387a181939840849352738073403184a03270983084a787a380a3a073914375a1a471a37143717031) = box27686_10_gram1030_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b281b5712180b19882a7b18481939173b78187418490984091749783b1838273807387a1847190318490b398b79381939173984091749783807387a18193917384a0984091749783807387a181939840849352738073403184a03270983084a787a380a3a073914375a1a471a37143717031 box27686_10_gram1030_run0_eq (box27686_10_gram1030_run32_eq)

def box27686_10_gram1030 : Tree 12 := .close 58 0x52b6b281b5712180b19882a7b18481939173b78187418490984091749783b1838273807387a1847190318490b398b79381939173984091749783807387a18193917384a0984091749783807387a181939840849352738073403184a03270983084a787a380a3a073914375a1a471a37143717031
private theorem box27686_10_gram1030_checked : box27686_10_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1029_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1030_run (by decide +kernel)

private def box27686_10_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1029_right.bind (run row27686Orientation.signs 17 0x819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_10_gram1031_run0 : Option (Grid 12) := box27686_10_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1031_run0_eq : (box27686_10_gram1029_right.bind (run row27686Orientation.signs 17 0x819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031)) = box27686_10_gram1031_run0 := by decide +kernel

private theorem box27686_10_gram1031_run : box27686_10_gram1029_right.bind (run row27686Orientation.signs 17 0x819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031) = box27686_10_gram1031_run0 :=
  box27686_10_gram1031_run0_eq

private def box27686_10_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1031_run0 0 0 1 10 (124078931581473) false).map Grid.toRows)
private def box27686_10_gram1031_left : Option (Grid 12) := box27686_10_gram1031_leftRows.map Grid.ofRows
private theorem box27686_10_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1031_run0 0 0 1 10 (124078931581473) false = box27686_10_gram1031_left := by decide +kernel

private def box27686_10_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1031_run0 0 0 1 10 (124078931581473) true).map Grid.toRows)
private def box27686_10_gram1031_right : Option (Grid 12) := box27686_10_gram1031_rightRows.map Grid.ofRows
private theorem box27686_10_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1031_run0 0 0 1 10 (124078931581473) true = box27686_10_gram1031_right := by decide +kernel

private def box27686_10_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1031_left.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571b398b19882a7b597b297b19781939173b792b78195718741973192a021a08490a980a9409840b1849174b7939783b1838273807387a18471a05190315031b39881935273917353718490984091749783a273807387a175a184a1a471))).map Grid.toRows)
private def box27686_10_gram1032_run0 : Option (Grid 12) := box27686_10_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1032_run0_eq : (box27686_10_gram1031_left.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571b398b19882a7b597b297b19781939173b792b78195718741973192a021a08490a980a9409840b1849174b7939783b1838273807387a18471a05190315031b39881935273917353718490984091749783a273807387a175a184a1a471)) = box27686_10_gram1032_run0 := by decide +kernel

private def box27686_10_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1032_run0.bind (run row27686Orientation.signs 20 0x32b5b395b265b562b2819571b398b19882a7b597b297b19781939173b792b78195718741973192a0))).map Grid.toRows)
private def box27686_10_gram1032_run32 : Option (Grid 12) := box27686_10_gram1032_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1032_run32_eq : (box27686_10_gram1032_run0.bind (run row27686Orientation.signs 20 0x32b5b395b265b562b2819571b398b19882a7b597b297b19781939173b792b78195718741973192a0)) = box27686_10_gram1032_run32 := by decide +kernel

private theorem box27686_10_gram1032_run : box27686_10_gram1031_left.bind (run row27686Orientation.signs 52 0x32b5b395b265b562b2819571b398b19882a7b597b297b19781939173b792b78195718741973192a021a08490a980a9409840b1849174b7939783b1838273807387a18471a05190315031b39881935273917353718490984091749783a273807387a175a184a1a471) = box27686_10_gram1032_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x32b5b395b265b562b2819571b398b19882a7b597b297b19781939173b792b78195718741973192a021a08490a980a9409840b1849174b7939783b1838273807387a18471a05190315031b39881935273917353718490984091749783a273807387a175a184a1a471 box27686_10_gram1032_run0_eq (box27686_10_gram1032_run32_eq)

def box27686_10_gram1032 : Tree 12 := .close 52 0x32b5b395b265b562b2819571b398b19882a7b597b297b19781939173b792b78195718741973192a021a08490a980a9409840b1849174b7939783b1838273807387a18471a05190315031b39881935273917353718490984091749783a273807387a175a184a1a471
private theorem box27686_10_gram1032_checked : box27686_10_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1031_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1032_run (by decide +kernel)

private def box27686_10_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1031_right.bind (run row27686Orientation.signs 24 0xb39887a1a051503198408193914376925371403184a092a043a732a761a5a9839783a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_10_gram1033_run0 : Option (Grid 12) := box27686_10_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1033_run0_eq : (box27686_10_gram1031_right.bind (run row27686Orientation.signs 24 0xb39887a1a051503198408193914376925371403184a092a043a732a761a5a9839783a273a073807387a175a1a471a371)) = box27686_10_gram1033_run0 := by decide +kernel

private theorem box27686_10_gram1033_run : box27686_10_gram1031_right.bind (run row27686Orientation.signs 24 0xb39887a1a051503198408193914376925371403184a092a043a732a761a5a9839783a273a073807387a175a1a471a371) = box27686_10_gram1033_run0 :=
  box27686_10_gram1033_run0_eq

private def box27686_10_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1033_run0 0 0 3 7 (91613849785433) false).map Grid.toRows)
private def box27686_10_gram1033_left : Option (Grid 12) := box27686_10_gram1033_leftRows.map Grid.ofRows
private theorem box27686_10_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1033_run0 0 0 3 7 (91613849785433) false = box27686_10_gram1033_left := by decide +kernel

private def box27686_10_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1033_run0 0 0 3 7 (91613849785433) true).map Grid.toRows)
private def box27686_10_gram1033_right : Option (Grid 12) := box27686_10_gram1033_rightRows.map Grid.ofRows
private theorem box27686_10_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1033_run0 0 0 3 7 (91613849785433) true = box27686_10_gram1033_right := by decide +kernel

private def box27686_10_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1033_left.bind (run row27686Orientation.signs 32 0x60828072607287a17681608186718261762186b996b861758193827380739843914376929672615287a19731862184a092a082a03270a940213043a782a732a721a78193a9839783a2735273807391439043a072a371437170313270))).map Grid.toRows)
private def box27686_10_gram1034_run0 : Option (Grid 12) := box27686_10_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1034_run0_eq : (box27686_10_gram1033_left.bind (run row27686Orientation.signs 32 0x60828072607287a17681608186718261762186b996b861758193827380739843914376929672615287a19731862184a092a082a03270a940213043a782a732a721a78193a9839783a2735273807391439043a072a371437170313270)) = box27686_10_gram1034_run0 := by decide +kernel

private def box27686_10_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1034_run0.bind (run row27686Orientation.signs 14 0x60828072607287a17681608186718261762186b996b8617581938273))).map Grid.toRows)
private def box27686_10_gram1034_run32 : Option (Grid 12) := box27686_10_gram1034_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1034_run32_eq : (box27686_10_gram1034_run0.bind (run row27686Orientation.signs 14 0x60828072607287a17681608186718261762186b996b8617581938273)) = box27686_10_gram1034_run32 := by decide +kernel

private theorem box27686_10_gram1034_run : box27686_10_gram1033_left.bind (run row27686Orientation.signs 46 0x60828072607287a17681608186718261762186b996b861758193827380739843914376929672615287a19731862184a092a082a03270a940213043a782a732a721a78193a9839783a2735273807391439043a072a371437170313270) = box27686_10_gram1034_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x60828072607287a17681608186718261762186b996b861758193827380739843914376929672615287a19731862184a092a082a03270a940213043a782a732a721a78193a9839783a2735273807391439043a072a371437170313270 box27686_10_gram1034_run0_eq (box27686_10_gram1034_run32_eq)

def box27686_10_gram1034 : Tree 12 := .close 46 0x60828072607287a17681608186718261762186b996b861758193827380739843914376929672615287a19731862184a092a082a03270a940213043a782a732a721a78193a9839783a2735273807391439043a072a371437170313270
private theorem box27686_10_gram1034_checked : box27686_10_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1033_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1034_run (by decide +kernel)

private def box27686_10_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1033_right.bind (run row27686Orientation.signs 32 0xb1766175b765b183b573b763b753b792b762b562b162635252a1b2818261923186217621632192a082a02130321086b996b8b39821a761a5b18484938193b183a2735273a6539843914390439672635252a1862184a092a082a0a9803270213043a732a721a7a2735273a07380736372a072a371973170313270))).map Grid.toRows)
private def box27686_10_gram1035_run0 : Option (Grid 12) := box27686_10_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1035_run0_eq : (box27686_10_gram1033_right.bind (run row27686Orientation.signs 32 0xb1766175b765b183b573b763b753b792b762b562b162635252a1b2818261923186217621632192a082a02130321086b996b8b39821a761a5b18484938193b183a2735273a6539843914390439672635252a1862184a092a082a0a9803270213043a732a721a7a2735273a07380736372a072a371973170313270)) = box27686_10_gram1035_run0 := by decide +kernel

private def box27686_10_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1035_run0.bind (run row27686Orientation.signs 29 0xb1766175b765b183b573b763b753b792b762b562b162635252a1b2818261923186217621632192a082a02130321086b996b8b39821a761a5b184))).map Grid.toRows)
private def box27686_10_gram1035_run32 : Option (Grid 12) := box27686_10_gram1035_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1035_run32_eq : (box27686_10_gram1035_run0.bind (run row27686Orientation.signs 29 0xb1766175b765b183b573b763b753b792b762b562b162635252a1b2818261923186217621632192a082a02130321086b996b8b39821a761a5b184)) = box27686_10_gram1035_run32 := by decide +kernel

private theorem box27686_10_gram1035_run : box27686_10_gram1033_right.bind (run row27686Orientation.signs 61 0xb1766175b765b183b573b763b753b792b762b562b162635252a1b2818261923186217621632192a082a02130321086b996b8b39821a761a5b18484938193b183a2735273a6539843914390439672635252a1862184a092a082a0a9803270213043a732a721a7a2735273a07380736372a072a371973170313270) = box27686_10_gram1035_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb1766175b765b183b573b763b753b792b762b562b162635252a1b2818261923186217621632192a082a02130321086b996b8b39821a761a5b18484938193b183a2735273a6539843914390439672635252a1862184a092a082a0a9803270213043a732a721a7a2735273a07380736372a072a371973170313270 box27686_10_gram1035_run0_eq (box27686_10_gram1035_run32_eq)

def box27686_10_gram1035 : Tree 12 := .close 61 0xb1766175b765b183b573b763b753b792b762b562b162635252a1b2818261923186217621632192a082a02130321086b996b8b39821a761a5b18484938193b183a2735273a6539843914390439672635252a1862184a092a082a0a9803270213043a732a721a7a2735273a07380736372a072a371973170313270
private theorem box27686_10_gram1035_checked : box27686_10_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1033_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1035_run (by decide +kernel)

def box27686_10_gram1033 : Tree 12 := .split 24 0xb39887a1a051503198408193914376925371403184a092a043a732a761a5a9839783a273a073807387a175a1a471a371 3 7 (91613849785433) box27686_10_gram1034 box27686_10_gram1035
private theorem box27686_10_gram1033_checked : box27686_10_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1031_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1033_run box27686_10_gram1033_left_eq box27686_10_gram1033_right_eq box27686_10_gram1034_checked box27686_10_gram1035_checked

def box27686_10_gram1031 : Tree 12 := .split 17 0x819398a084a0a940807391434031327084a743a787a3a073a072a471a37143717031 1 10 (124078931581473) box27686_10_gram1032 box27686_10_gram1033
private theorem box27686_10_gram1031_checked : box27686_10_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1029_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1031_run box27686_10_gram1031_left_eq box27686_10_gram1031_right_eq box27686_10_gram1032_checked box27686_10_gram1033_checked

def box27686_10_gram1029 : Tree 12 := .split 3 0x923043a7a371 1 7 (-54015346685616) box27686_10_gram1030 box27686_10_gram1031
private theorem box27686_10_gram1029_checked : box27686_10_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1028_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1029_run box27686_10_gram1029_left_eq box27686_10_gram1029_right_eq box27686_10_gram1030_checked box27686_10_gram1031_checked

private def box27686_10_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1028_right.bind (run row27686Orientation.signs 4 0x4031923043a7a371))).map Grid.toRows)
private def box27686_10_gram1036_run0 : Option (Grid 12) := box27686_10_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1036_run0_eq : (box27686_10_gram1028_right.bind (run row27686Orientation.signs 4 0x4031923043a7a371)) = box27686_10_gram1036_run0 := by decide +kernel

private theorem box27686_10_gram1036_run : box27686_10_gram1028_right.bind (run row27686Orientation.signs 4 0x4031923043a7a371) = box27686_10_gram1036_run0 :=
  box27686_10_gram1036_run0_eq

private def box27686_10_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1036_run0 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram1036_left : Option (Grid 12) := box27686_10_gram1036_leftRows.map Grid.ofRows
private theorem box27686_10_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1036_run0 0 0 1 7 (-54015346685616) false = box27686_10_gram1036_left := by decide +kernel

private def box27686_10_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1036_run0 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram1036_right : Option (Grid 12) := box27686_10_gram1036_rightRows.map Grid.ofRows
private theorem box27686_10_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1036_run0 0 0 1 7 (-54015346685616) true = box27686_10_gram1036_right := by decide +kernel

private def box27686_10_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1036_left.bind (run row27686Orientation.signs 27 0x804384a08043503184a0327084938193807353717051403198a0a94087a3a273a0738073914375a1a471a37163714371327175317031))).map Grid.toRows)
private def box27686_10_gram1037_run0 : Option (Grid 12) := box27686_10_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1037_run0_eq : (box27686_10_gram1036_left.bind (run row27686Orientation.signs 27 0x804384a08043503184a0327084938193807353717051403198a0a94087a3a273a0738073914375a1a471a37163714371327175317031)) = box27686_10_gram1037_run0 := by decide +kernel

private theorem box27686_10_gram1037_run : box27686_10_gram1036_left.bind (run row27686Orientation.signs 27 0x804384a08043503184a0327084938193807353717051403198a0a94087a3a273a0738073914375a1a471a37163714371327175317031) = box27686_10_gram1037_run0 :=
  box27686_10_gram1037_run0_eq

private def box27686_10_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1037_run0 0 0 1 10 (124078931581473) false).map Grid.toRows)
private def box27686_10_gram1037_left : Option (Grid 12) := box27686_10_gram1037_leftRows.map Grid.ofRows
private theorem box27686_10_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1037_run0 0 0 1 10 (124078931581473) false = box27686_10_gram1037_left := by decide +kernel

private def box27686_10_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1037_run0 0 0 1 10 (124078931581473) true).map Grid.toRows)
private def box27686_10_gram1037_right : Option (Grid 12) := box27686_10_gram1037_rightRows.map Grid.ofRows
private theorem box27686_10_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1037_run0 0 0 1 10 (124078931581473) true = box27686_10_gram1037_right := by decide +kernel

private def box27686_10_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1037_left.bind (run row27686Orientation.signs 17 0xa980a940984090a88094a0844081903184a08490a94091749783807387a1a471a051))).map Grid.toRows)
private def box27686_10_gram1038_run0 : Option (Grid 12) := box27686_10_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1038_run0_eq : (box27686_10_gram1037_left.bind (run row27686Orientation.signs 17 0xa980a940984090a88094a0844081903184a08490a94091749783807387a1a471a051)) = box27686_10_gram1038_run0 := by decide +kernel

private theorem box27686_10_gram1038_run : box27686_10_gram1037_left.bind (run row27686Orientation.signs 17 0xa980a940984090a88094a0844081903184a08490a94091749783807387a1a471a051) = box27686_10_gram1038_run0 :=
  box27686_10_gram1038_run0_eq

def box27686_10_gram1038 : Tree 12 := .close 17 0xa980a940984090a88094a0844081903184a08490a94091749783807387a1a471a051
private theorem box27686_10_gram1038_checked : box27686_10_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1037_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1038_run (by decide +kernel)

private def box27686_10_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1037_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320b39843a7819352739843914380436072615254715371a271a4514351705154314031602184a0213043a732a7a6755273a073804375a154a1a471a371a05184a0))).map Grid.toRows)
private def box27686_10_gram1039_run0 : Option (Grid 12) := box27686_10_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1039_run0_eq : (box27686_10_gram1037_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320b39843a7819352739843914380436072615254715371a271a4514351705154314031602184a0213043a732a7a6755273a073804375a154a1a471a371a05184a0)) = box27686_10_gram1039_run0 := by decide +kernel

private def box27686_10_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1039_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320))).map Grid.toRows)
private def box27686_10_gram1039_run32 : Option (Grid 12) := box27686_10_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1039_run32_eq : (box27686_10_gram1039_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320)) = box27686_10_gram1039_run32 := by decide +kernel

private def box27686_10_gram1039_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1039_run32.bind (run row27686Orientation.signs 11 0x81b6b1766175b7939783b183b792b16287a1b2818261))).map Grid.toRows)
private def box27686_10_gram1039_run64 : Option (Grid 12) := box27686_10_gram1039_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1039_run64_eq : (box27686_10_gram1039_run32.bind (run row27686Orientation.signs 11 0x81b6b1766175b7939783b183b792b16287a1b2818261)) = box27686_10_gram1039_run64 := by decide +kernel

private theorem box27686_10_gram1039_run : box27686_10_gram1037_right.bind (run row27686Orientation.signs 75 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320b39843a7819352739843914380436072615254715371a271a4514351705154314031602184a0213043a732a7a6755273a073804375a154a1a471a371a05184a0) = box27686_10_gram1039_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320b39843a7819352739843914380436072615254715371a271a4514351705154314031602184a0213043a732a7a6755273a073804375a154a1a471a371a05184a0 box27686_10_gram1039_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320 box27686_10_gram1039_run32_eq (box27686_10_gram1039_run64_eq))

def box27686_10_gram1039 : Tree 12 := .close 75 0x81b6b1766175b7939783b183b792b16287a1b281826197418621762182a0213086b996b8b39832a761a5b18496a3b2a384938193b183a65376539843914380436352a3514351862184a092a082a0a9803270a9406320b39843a7819352739843914380436072615254715371a271a4514351705154314031602184a0213043a732a7a6755273a073804375a154a1a471a371a05184a0
private theorem box27686_10_gram1039_checked : box27686_10_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1037_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1039_run (by decide +kernel)

def box27686_10_gram1037 : Tree 12 := .split 27 0x804384a08043503184a0327084938193807353717051403198a0a94087a3a273a0738073914375a1a471a37163714371327175317031 1 10 (124078931581473) box27686_10_gram1038 box27686_10_gram1039
private theorem box27686_10_gram1037_checked : box27686_10_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1036_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1037_run box27686_10_gram1037_left_eq box27686_10_gram1037_right_eq box27686_10_gram1038_checked box27686_10_gram1039_checked

private def box27686_10_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1036_right.bind (run row27686Orientation.signs 22 0x819398408493a2739143403198a084a03270a94084a743a732a7a0738073a07287a1a471a371437197317031))).map Grid.toRows)
private def box27686_10_gram1040_run0 : Option (Grid 12) := box27686_10_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1040_run0_eq : (box27686_10_gram1036_right.bind (run row27686Orientation.signs 22 0x819398408493a2739143403198a084a03270a94084a743a732a7a0738073a07287a1a471a371437197317031)) = box27686_10_gram1040_run0 := by decide +kernel

private theorem box27686_10_gram1040_run : box27686_10_gram1036_right.bind (run row27686Orientation.signs 22 0x819398408493a2739143403198a084a03270a94084a743a732a7a0738073a07287a1a471a371437197317031) = box27686_10_gram1040_run0 :=
  box27686_10_gram1040_run0_eq

private def box27686_10_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1040_run0 0 0 1 10 (124078931581473) false).map Grid.toRows)
private def box27686_10_gram1040_left : Option (Grid 12) := box27686_10_gram1040_leftRows.map Grid.ofRows
private theorem box27686_10_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1040_run0 0 0 1 10 (124078931581473) false = box27686_10_gram1040_left := by decide +kernel

private def box27686_10_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1040_run0 0 0 1 10 (124078931581473) true).map Grid.toRows)
private def box27686_10_gram1040_right : Option (Grid 12) := box27686_10_gram1040_rightRows.map Grid.ofRows
private theorem box27686_10_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1040_run0 0 0 1 10 (124078931581473) true = box27686_10_gram1040_right := by decide +kernel

private def box27686_10_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1040_left.bind (run row27686Orientation.signs 32 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271874184a0849098402130b398917497835273807387a1a051503184903270a9409840819353717051403184a043a791749783b083807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_10_gram1041_run0 : Option (Grid 12) := box27686_10_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1041_run0_eq : (box27686_10_gram1040_left.bind (run row27686Orientation.signs 32 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271874184a0849098402130b398917497835273807387a1a051503184903270a9409840819353717051403184a043a791749783b083807387a175a1a471a371a051)) = box27686_10_gram1041_run0 := by decide +kernel

private def box27686_10_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1041_run0.bind (run row27686Orientation.signs 32 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271))).map Grid.toRows)
private def box27686_10_gram1041_run32 : Option (Grid 12) := box27686_10_gram1041_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1041_run32_eq : (box27686_10_gram1041_run0.bind (run row27686Orientation.signs 32 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271)) = box27686_10_gram1041_run32 := by decide +kernel

private def box27686_10_gram1041_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1041_run32.bind (run row27686Orientation.signs 32 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a980))).map Grid.toRows)
private def box27686_10_gram1041_run64 : Option (Grid 12) := box27686_10_gram1041_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1041_run64_eq : (box27686_10_gram1041_run32.bind (run row27686Orientation.signs 32 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a980)) = box27686_10_gram1041_run64 := by decide +kernel

private def box27686_10_gram1041_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1041_run64.bind (run row27686Orientation.signs 13 0xb0626052b2818271218082b9b198b098b19752b6b2658193b273))).map Grid.toRows)
private def box27686_10_gram1041_run96 : Option (Grid 12) := box27686_10_gram1041_run96Rows.map Grid.ofRows
private theorem box27686_10_gram1041_run96_eq : (box27686_10_gram1041_run64.bind (run row27686Orientation.signs 13 0xb0626052b2818271218082b9b198b098b19752b6b2658193b273)) = box27686_10_gram1041_run96 := by decide +kernel

private theorem box27686_10_gram1041_run : box27686_10_gram1040_left.bind (run row27686Orientation.signs 109 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271874184a0849098402130b398917497835273807387a1a051503184903270a9409840819353717051403184a043a791749783b083807387a175a1a471a371a051) = box27686_10_gram1041_run96 :=
  run_from_eq row27686Orientation.signs 32 77 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271874184a0849098402130b398917497835273807387a1a051503184903270a9409840819353717051403184a043a791749783b083807387a175a1a471a371a051 box27686_10_gram1041_run0_eq (run_from_eq row27686Orientation.signs 32 45 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271 box27686_10_gram1041_run32_eq (run_from_eq row27686Orientation.signs 32 13 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a980 box27686_10_gram1041_run64_eq (box27686_10_gram1041_run96_eq)))

def box27686_10_gram1041 : Tree 12 := .close 109 0xb0626052b2818271218082b9b198b098b19752b6b2658193b2738273917381738073b79287a1b7819731903192a0a9809840b398b59752b6b265b1849174b2a3978381738073b79287a1ba81b78140819571903192a08490a9809840b398b198b597b197b184b2a381939173b792b78195719731903184a092a08490a9809840b398b1849174b2a39783b183807387a19840b398b7938193a271874184a0849098402130b398917497835273807387a1a051503184903270a9409840819353717051403184a043a791749783b083807387a175a1a471a371a051
private theorem box27686_10_gram1041_checked : box27686_10_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1040_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1041_run (by decide +kernel)

private def box27686_10_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1040_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983a37296718571a271a6217621a321a94097402130321021a761a587a370a2a271a0515031a6212130321021a75371a2717051213032a761a5a67575a1a471a371))).map Grid.toRows)
private def box27686_10_gram1042_run0 : Option (Grid 12) := box27686_10_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1042_run0_eq : (box27686_10_gram1040_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983a37296718571a271a6217621a321a94097402130321021a761a587a370a2a271a0515031a6212130321021a75371a2717051213032a761a5a67575a1a471a371)) = box27686_10_gram1042_run0 := by decide +kernel

private def box27686_10_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1042_run0.bind (run row27686Orientation.signs 5 0x98b686a598a385a3a983))).map Grid.toRows)
private def box27686_10_gram1042_run32 : Option (Grid 12) := box27686_10_gram1042_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1042_run32_eq : (box27686_10_gram1042_run0.bind (run row27686Orientation.signs 5 0x98b686a598a385a3a983)) = box27686_10_gram1042_run32 := by decide +kernel

private theorem box27686_10_gram1042_run : box27686_10_gram1040_right.bind (run row27686Orientation.signs 37 0x98b686a598a385a3a983a37296718571a271a6217621a321a94097402130321021a761a587a370a2a271a0515031a6212130321021a75371a2717051213032a761a5a67575a1a471a371) = box27686_10_gram1042_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b686a598a385a3a983a37296718571a271a6217621a321a94097402130321021a761a587a370a2a271a0515031a6212130321021a75371a2717051213032a761a5a67575a1a471a371 box27686_10_gram1042_run0_eq (box27686_10_gram1042_run32_eq)

def box27686_10_gram1042 : Tree 12 := .close 37 0x98b686a598a385a3a983a37296718571a271a6217621a321a94097402130321021a761a587a370a2a271a0515031a6212130321021a75371a2717051213032a761a5a67575a1a471a371
private theorem box27686_10_gram1042_checked : box27686_10_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1040_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1042_run (by decide +kernel)

def box27686_10_gram1040 : Tree 12 := .split 22 0x819398408493a2739143403198a084a03270a94084a743a732a7a0738073a07287a1a471a371437197317031 1 10 (124078931581473) box27686_10_gram1041 box27686_10_gram1042
private theorem box27686_10_gram1040_checked : box27686_10_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1036_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1040_run box27686_10_gram1040_left_eq box27686_10_gram1040_right_eq box27686_10_gram1041_checked box27686_10_gram1042_checked

def box27686_10_gram1036 : Tree 12 := .split 4 0x4031923043a7a371 1 7 (-54015346685616) box27686_10_gram1037 box27686_10_gram1040
private theorem box27686_10_gram1036_checked : box27686_10_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1028_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1036_run box27686_10_gram1036_left_eq box27686_10_gram1036_right_eq box27686_10_gram1037_checked box27686_10_gram1040_checked

def box27686_10_gram1028 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (97624688250760) box27686_10_gram1029 box27686_10_gram1036
private theorem box27686_10_gram1028_checked : box27686_10_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1027_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1028_run box27686_10_gram1028_left_eq box27686_10_gram1028_right_eq box27686_10_gram1029_checked box27686_10_gram1036_checked

private def box27686_10_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1027_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1))).map Grid.toRows)
private def box27686_10_gram1043_run0 : Option (Grid 12) := box27686_10_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1043_run0_eq : (box27686_10_gram1027_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1)) = box27686_10_gram1043_run0 := by decide +kernel

private theorem box27686_10_gram1043_run : box27686_10_gram1027_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1) = box27686_10_gram1043_run0 :=
  box27686_10_gram1043_run0_eq

private def box27686_10_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1043_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram1043_left : Option (Grid 12) := box27686_10_gram1043_leftRows.map Grid.ofRows
private theorem box27686_10_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1043_run0 0 0 3 7 (97624688250760) false = box27686_10_gram1043_left := by decide +kernel

private def box27686_10_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1043_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram1043_right : Option (Grid 12) := box27686_10_gram1043_rightRows.map Grid.ofRows
private theorem box27686_10_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1043_run0 0 0 3 7 (97624688250760) true = box27686_10_gram1043_right := by decide +kernel

private def box27686_10_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1043_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_10_gram1044_run0 : Option (Grid 12) := box27686_10_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1044_run0_eq : (box27686_10_gram1043_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_10_gram1044_run0 := by decide +kernel

private theorem box27686_10_gram1044_run : box27686_10_gram1043_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_10_gram1044_run0 :=
  box27686_10_gram1044_run0_eq

private def box27686_10_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1044_run0 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram1044_left : Option (Grid 12) := box27686_10_gram1044_leftRows.map Grid.ofRows
private theorem box27686_10_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1044_run0 0 0 1 7 (-54015346685616) false = box27686_10_gram1044_left := by decide +kernel

private def box27686_10_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1044_run0 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram1044_right : Option (Grid 12) := box27686_10_gram1044_rightRows.map Grid.ofRows
private theorem box27686_10_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1044_run0 0 0 1 7 (-54015346685616) true = box27686_10_gram1044_right := by decide +kernel

private def box27686_10_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1044_left.bind (run row27686Orientation.signs 12 0x2130a273503132705371974132a7914375a1a37143717031))).map Grid.toRows)
private def box27686_10_gram1045_run0 : Option (Grid 12) := box27686_10_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1045_run0_eq : (box27686_10_gram1044_left.bind (run row27686Orientation.signs 12 0x2130a273503132705371974132a7914375a1a37143717031)) = box27686_10_gram1045_run0 := by decide +kernel

private theorem box27686_10_gram1045_run : box27686_10_gram1044_left.bind (run row27686Orientation.signs 12 0x2130a273503132705371974132a7914375a1a37143717031) = box27686_10_gram1045_run0 :=
  box27686_10_gram1045_run0_eq

private def box27686_10_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1045_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram1045_left : Option (Grid 12) := box27686_10_gram1045_leftRows.map Grid.ofRows
private theorem box27686_10_gram1045_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1045_run0 0 0 1 10 (147433459880093) false = box27686_10_gram1045_left := by decide +kernel

private def box27686_10_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1045_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram1045_right : Option (Grid 12) := box27686_10_gram1045_rightRows.map Grid.ofRows
private theorem box27686_10_gram1045_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1045_run0 0 0 1 10 (147433459880093) true = box27686_10_gram1045_right := by decide +kernel

private def box27686_10_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1045_left.bind (run row27686Orientation.signs 31 0x409898b686a596758573807387a1a6719571762184a0974061a584938193807391434031a62198a0a94043a761a587a380a375a1a471a371a271a051a621))).map Grid.toRows)
private def box27686_10_gram1046_run0 : Option (Grid 12) := box27686_10_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1046_run0_eq : (box27686_10_gram1045_left.bind (run row27686Orientation.signs 31 0x409898b686a596758573807387a1a6719571762184a0974061a584938193807391434031a62198a0a94043a761a587a380a375a1a471a371a271a051a621)) = box27686_10_gram1046_run0 := by decide +kernel

private theorem box27686_10_gram1046_run : box27686_10_gram1045_left.bind (run row27686Orientation.signs 31 0x409898b686a596758573807387a1a6719571762184a0974061a584938193807391434031a62198a0a94043a761a587a380a375a1a471a371a271a051a621) = box27686_10_gram1046_run0 :=
  box27686_10_gram1046_run0_eq

def box27686_10_gram1046 : Tree 12 := .close 31 0x409898b686a596758573807387a1a6719571762184a0974061a584938193807391434031a62198a0a94043a761a587a380a375a1a471a371a271a051a621
private theorem box27686_10_gram1046_checked : box27686_10_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1045_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1046_run (by decide +kernel)

private def box27686_10_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1045_right.bind (run row27686Orientation.signs 9 0x3120217442714231213042a732a7a471a371))).map Grid.toRows)
private def box27686_10_gram1047_run0 : Option (Grid 12) := box27686_10_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1047_run0_eq : (box27686_10_gram1045_right.bind (run row27686Orientation.signs 9 0x3120217442714231213042a732a7a471a371)) = box27686_10_gram1047_run0 := by decide +kernel

private theorem box27686_10_gram1047_run : box27686_10_gram1045_right.bind (run row27686Orientation.signs 9 0x3120217442714231213042a732a7a471a371) = box27686_10_gram1047_run0 :=
  box27686_10_gram1047_run0_eq

def box27686_10_gram1047 : Tree 12 := .close 9 0x3120217442714231213042a732a7a471a371
private theorem box27686_10_gram1047_checked : box27686_10_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1045_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1047_run (by decide +kernel)

def box27686_10_gram1045 : Tree 12 := .split 12 0x2130a273503132705371974132a7914375a1a37143717031 1 10 (147433459880093) box27686_10_gram1046 box27686_10_gram1047
private theorem box27686_10_gram1045_checked : box27686_10_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1044_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1045_run box27686_10_gram1045_left_eq box27686_10_gram1045_right_eq box27686_10_gram1046_checked box27686_10_gram1047_checked

private def box27686_10_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1044_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031))).map Grid.toRows)
private def box27686_10_gram1048_run0 : Option (Grid 12) := box27686_10_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1048_run0_eq : (box27686_10_gram1044_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031)) = box27686_10_gram1048_run0 := by decide +kernel

private theorem box27686_10_gram1048_run : box27686_10_gram1044_right.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031) = box27686_10_gram1048_run0 :=
  box27686_10_gram1048_run0_eq

def box27686_10_gram1048 : Tree 12 := .close 18 0x321032a721a7a273a372a3212130321021a7a273a372a2713270213032a7a273a3717031
private theorem box27686_10_gram1048_checked : box27686_10_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1048_run (by decide +kernel)

def box27686_10_gram1044 : Tree 12 := .split 2 0x32707031 1 7 (-54015346685616) box27686_10_gram1045 box27686_10_gram1048
private theorem box27686_10_gram1044_checked : box27686_10_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1043_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1044_run box27686_10_gram1044_left_eq box27686_10_gram1044_right_eq box27686_10_gram1045_checked box27686_10_gram1048_checked

private def box27686_10_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1043_right.bind (run row27686Orientation.signs 10 0x2130a05160213270213032a7a273a37170313270))).map Grid.toRows)
private def box27686_10_gram1049_run0 : Option (Grid 12) := box27686_10_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1049_run0_eq : (box27686_10_gram1043_right.bind (run row27686Orientation.signs 10 0x2130a05160213270213032a7a273a37170313270)) = box27686_10_gram1049_run0 := by decide +kernel

private theorem box27686_10_gram1049_run : box27686_10_gram1043_right.bind (run row27686Orientation.signs 10 0x2130a05160213270213032a7a273a37170313270) = box27686_10_gram1049_run0 :=
  box27686_10_gram1049_run0_eq

private def box27686_10_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1049_run0 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram1049_left : Option (Grid 12) := box27686_10_gram1049_leftRows.map Grid.ofRows
private theorem box27686_10_gram1049_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1049_run0 0 0 1 7 (-54015346685616) false = box27686_10_gram1049_left := by decide +kernel

private def box27686_10_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1049_run0 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram1049_right : Option (Grid 12) := box27686_10_gram1049_rightRows.map Grid.ofRows
private theorem box27686_10_gram1049_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1049_run0 0 0 1 7 (-54015346685616) true = box27686_10_gram1049_right := by decide +kernel

private def box27686_10_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1049_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a584937653a372957154715371a2714271a45195415431423150314031a62198a084a03270a9402130632084a732a787a3a07380739143607275a1a471a37153714371a2717051973175317031))).map Grid.toRows)
private def box27686_10_gram1050_run0 : Option (Grid 12) := box27686_10_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1050_run0_eq : (box27686_10_gram1049_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a584937653a372957154715371a2714271a45195415431423150314031a62198a084a03270a9402130632084a732a787a3a07380739143607275a1a471a37153714371a2717051973175317031)) = box27686_10_gram1050_run0 := by decide +kernel

private def box27686_10_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1050_run0.bind (run row27686Orientation.signs 26 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a584937653a372957154715371))).map Grid.toRows)
private def box27686_10_gram1050_run32 : Option (Grid 12) := box27686_10_gram1050_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1050_run32_eq : (box27686_10_gram1050_run0.bind (run row27686Orientation.signs 26 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a584937653a372957154715371)) = box27686_10_gram1050_run32 := by decide +kernel

private theorem box27686_10_gram1050_run : box27686_10_gram1049_left.bind (run row27686Orientation.signs 58 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a584937653a372957154715371a2714271a45195415431423150314031a62198a084a03270a9402130632084a732a787a3a07380739143607275a1a471a37153714371a2717051973175317031) = box27686_10_gram1050_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a584937653a372957154715371a2714271a45195415431423150314031a62198a084a03270a9402130632084a732a787a3a07380739143607275a1a471a37153714371a2717051973175317031 box27686_10_gram1050_run0_eq (box27686_10_gram1050_run32_eq)

def box27686_10_gram1050 : Tree 12 := .close 58 0xa382a372a2718271826182302130321086b996756175217487a37621984097409540213042a761a584937653a372957154715371a2714271a45195415431423150314031a62198a084a03270a9402130632084a732a787a3a07380739143607275a1a471a37153714371a2717051973175317031
private theorem box27686_10_gram1050_checked : box27686_10_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1049_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1050_run (by decide +kernel)

private def box27686_10_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1049_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271))).map Grid.toRows)
private def box27686_10_gram1051_run0 : Option (Grid 12) := box27686_10_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1051_run0_eq : (box27686_10_gram1049_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271)) = box27686_10_gram1051_run0 := by decide +kernel

private theorem box27686_10_gram1051_run : box27686_10_gram1049_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271) = box27686_10_gram1051_run0 :=
  box27686_10_gram1051_run0_eq

def box27686_10_gram1051 : Tree 12 := .close 11 0x724142312130321042a732a721a7a471a3714371a271
private theorem box27686_10_gram1051_checked : box27686_10_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1049_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1051_run (by decide +kernel)

def box27686_10_gram1049 : Tree 12 := .split 10 0x2130a05160213270213032a7a273a37170313270 1 7 (-54015346685616) box27686_10_gram1050 box27686_10_gram1051
private theorem box27686_10_gram1049_checked : box27686_10_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1043_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1049_run box27686_10_gram1049_left_eq box27686_10_gram1049_right_eq box27686_10_gram1050_checked box27686_10_gram1051_checked

def box27686_10_gram1043 : Tree 12 := .split 4 0x705161a5507375a1 3 7 (97624688250760) box27686_10_gram1044 box27686_10_gram1049
private theorem box27686_10_gram1043_checked : box27686_10_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1027_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1043_run box27686_10_gram1043_left_eq box27686_10_gram1043_right_eq box27686_10_gram1044_checked box27686_10_gram1049_checked

def box27686_10_gram1027 : Tree 12 := .split 1 0x7031 1 10 (135756195730783) box27686_10_gram1028 box27686_10_gram1043
theorem box27686_10_gram1027_checked : box27686_10_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1026_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1027_run box27686_10_gram1027_left_eq box27686_10_gram1027_right_eq box27686_10_gram1028_checked box27686_10_gram1043_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
