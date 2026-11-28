module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2491_left.bind (run row27686Orientation.signs 4 0xa94175a132719731))).map Grid.toRows)
private def box27686_31_gram2492_run0 : Option (Grid 12) := box27686_31_gram2492_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2492_run0_eq : (box27686_31_gram2491_left.bind (run row27686Orientation.signs 4 0xa94175a132719731)) = box27686_31_gram2492_run0 := by decide +kernel

private theorem box27686_31_gram2492_run : box27686_31_gram2491_left.bind (run row27686Orientation.signs 4 0xa94175a132719731) = box27686_31_gram2492_run0 :=
  box27686_31_gram2492_run0_eq

private def box27686_31_gram2492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2492_run0 0 0 3 7 (57385793225457) false).map Grid.toRows)
private def box27686_31_gram2492_left : Option (Grid 12) := box27686_31_gram2492_leftRows.map Grid.ofRows
private theorem box27686_31_gram2492_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2492_run0 0 0 3 7 (57385793225457) false = box27686_31_gram2492_left := by decide +kernel

private def box27686_31_gram2492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2492_run0 0 0 3 7 (57385793225457) true).map Grid.toRows)
private def box27686_31_gram2492_right : Option (Grid 12) := box27686_31_gram2492_rightRows.map Grid.ofRows
private theorem box27686_31_gram2492_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2492_run0 0 0 3 7 (57385793225457) true = box27686_31_gram2492_right := by decide +kernel

private def box27686_31_gram2493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2492_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_31_gram2493_run0 : Option (Grid 12) := box27686_31_gram2493_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2493_run0_eq : (box27686_31_gram2492_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_31_gram2493_run0 := by decide +kernel

private theorem box27686_31_gram2493_run : box27686_31_gram2492_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_31_gram2493_run0 :=
  box27686_31_gram2493_run0_eq

private def box27686_31_gram2493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2493_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram2493_left : Option (Grid 12) := box27686_31_gram2493_leftRows.map Grid.ofRows
private theorem box27686_31_gram2493_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2493_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2493_left := by decide +kernel

private def box27686_31_gram2493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2493_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram2493_right : Option (Grid 12) := box27686_31_gram2493_rightRows.map Grid.ofRows
private theorem box27686_31_gram2493_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2493_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2493_right := by decide +kernel

private def box27686_31_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2493_left.bind (run row27686Orientation.signs 10 0x984084939840807384a787a38493a341a471a051))).map Grid.toRows)
private def box27686_31_gram2494_run0 : Option (Grid 12) := box27686_31_gram2494_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2494_run0_eq : (box27686_31_gram2493_left.bind (run row27686Orientation.signs 10 0x984084939840807384a787a38493a341a471a051)) = box27686_31_gram2494_run0 := by decide +kernel

private theorem box27686_31_gram2494_run : box27686_31_gram2493_left.bind (run row27686Orientation.signs 10 0x984084939840807384a787a38493a341a471a051) = box27686_31_gram2494_run0 :=
  box27686_31_gram2494_run0_eq

private def box27686_31_gram2494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2494_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2494_left : Option (Grid 12) := box27686_31_gram2494_leftRows.map Grid.ofRows
private theorem box27686_31_gram2494_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2494_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2494_left := by decide +kernel

private def box27686_31_gram2494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2494_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2494_right : Option (Grid 12) := box27686_31_gram2494_rightRows.map Grid.ofRows
private theorem box27686_31_gram2494_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2494_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2494_right := by decide +kernel

private def box27686_31_gram2495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2494_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a94098408493a983a0738073a47143717031))).map Grid.toRows)
private def box27686_31_gram2495_run0 : Option (Grid 12) := box27686_31_gram2495_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2495_run0_eq : (box27686_31_gram2494_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a94098408493a983a0738073a47143717031)) = box27686_31_gram2495_run0 := by decide +kernel

private theorem box27686_31_gram2495_run : box27686_31_gram2494_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a94098408493a983a0738073a47143717031) = box27686_31_gram2495_run0 :=
  box27686_31_gram2495_run0_eq

def box27686_31_gram2495 : Tree 12 := .close 14 0xa09490a3a983a34198a0a94098408493a983a0738073a47143717031
private theorem box27686_31_gram2495_checked : box27686_31_gram2495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2494_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2495_run (by decide +kernel)

private def box27686_31_gram2496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2494_right.bind (run row27686Orientation.signs 19 0x93a898a3a9839873a34198a0a9409840974084a787a380a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram2496_run0 : Option (Grid 12) := box27686_31_gram2496_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2496_run0_eq : (box27686_31_gram2494_right.bind (run row27686Orientation.signs 19 0x93a898a3a9839873a34198a0a9409840974084a787a380a38493a983a073a471a37143717031)) = box27686_31_gram2496_run0 := by decide +kernel

private theorem box27686_31_gram2496_run : box27686_31_gram2494_right.bind (run row27686Orientation.signs 19 0x93a898a3a9839873a34198a0a9409840974084a787a380a38493a983a073a471a37143717031) = box27686_31_gram2496_run0 :=
  box27686_31_gram2496_run0_eq

def box27686_31_gram2496 : Tree 12 := .close 19 0x93a898a3a9839873a34198a0a9409840974084a787a380a38493a983a073a471a37143717031
private theorem box27686_31_gram2496_checked : box27686_31_gram2496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2494_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2496_run (by decide +kernel)

def box27686_31_gram2494 : Tree 12 := .split 10 0x984084939840807384a787a38493a341a471a051 1 7 (-106546193237363) box27686_31_gram2495 box27686_31_gram2496
private theorem box27686_31_gram2494_checked : box27686_31_gram2494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2493_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2494_run box27686_31_gram2494_left_eq box27686_31_gram2494_right_eq box27686_31_gram2495_checked box27686_31_gram2496_checked

private def box27686_31_gram2497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2493_right.bind (run row27686Orientation.signs 13 0x87a3403198a34351a341a94061a5a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2497_run0 : Option (Grid 12) := box27686_31_gram2497_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2497_run0_eq : (box27686_31_gram2493_right.bind (run row27686Orientation.signs 13 0x87a3403198a34351a341a94061a5a07375a154a1a471a051a341)) = box27686_31_gram2497_run0 := by decide +kernel

private theorem box27686_31_gram2497_run : box27686_31_gram2493_right.bind (run row27686Orientation.signs 13 0x87a3403198a34351a341a94061a5a07375a154a1a471a051a341) = box27686_31_gram2497_run0 :=
  box27686_31_gram2497_run0_eq

private def box27686_31_gram2497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2497_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2497_left : Option (Grid 12) := box27686_31_gram2497_leftRows.map Grid.ofRows
private theorem box27686_31_gram2497_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2497_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2497_left := by decide +kernel

private def box27686_31_gram2497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2497_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2497_right : Option (Grid 12) := box27686_31_gram2497_rightRows.map Grid.ofRows
private theorem box27686_31_gram2497_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2497_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2497_right := by decide +kernel

private def box27686_31_gram2498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2497_left.bind (run row27686Orientation.signs 32 0xa094a983a3419031a490913043a990a4917497a390a3a493a9834351a341403198a0a940984084a7a37584939173a073807375a1a47154715371437175317031))).map Grid.toRows)
private def box27686_31_gram2498_run0 : Option (Grid 12) := box27686_31_gram2498_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2498_run0_eq : (box27686_31_gram2497_left.bind (run row27686Orientation.signs 32 0xa094a983a3419031a490913043a990a4917497a390a3a493a9834351a341403198a0a940984084a7a37584939173a073807375a1a47154715371437175317031)) = box27686_31_gram2498_run0 := by decide +kernel

private theorem box27686_31_gram2498_run : box27686_31_gram2497_left.bind (run row27686Orientation.signs 32 0xa094a983a3419031a490913043a990a4917497a390a3a493a9834351a341403198a0a940984084a7a37584939173a073807375a1a47154715371437175317031) = box27686_31_gram2498_run0 :=
  box27686_31_gram2498_run0_eq

def box27686_31_gram2498 : Tree 12 := .close 32 0xa094a983a3419031a490913043a990a4917497a390a3a493a9834351a341403198a0a940984084a7a37584939173a073807375a1a47154715371437175317031
private theorem box27686_31_gram2498_checked : box27686_31_gram2498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2497_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2498_run (by decide +kernel)

private def box27686_31_gram2499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2497_right.bind (run row27686Orientation.signs 17 0x90a3a983a9409840974084a787a37051a341403192708073507375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2499_run0 : Option (Grid 12) := box27686_31_gram2499_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2499_run0_eq : (box27686_31_gram2497_right.bind (run row27686Orientation.signs 17 0x90a3a983a9409840974084a787a37051a341403192708073507375a1a47143717031)) = box27686_31_gram2499_run0 := by decide +kernel

private theorem box27686_31_gram2499_run : box27686_31_gram2497_right.bind (run row27686Orientation.signs 17 0x90a3a983a9409840974084a787a37051a341403192708073507375a1a47143717031) = box27686_31_gram2499_run0 :=
  box27686_31_gram2499_run0_eq

private def box27686_31_gram2499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2499_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2499_left : Option (Grid 12) := box27686_31_gram2499_leftRows.map Grid.ofRows
private theorem box27686_31_gram2499_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2499_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2499_left := by decide +kernel

private def box27686_31_gram2499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2499_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2499_right : Option (Grid 12) := box27686_31_gram2499_rightRows.map Grid.ofRows
private theorem box27686_31_gram2499_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2499_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2499_right := by decide +kernel

private def box27686_31_gram2500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2499_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26598a387a3b573ba81b781a341a490a940b398b198b184917498a397a387a3b79387938193a9839783b18352739173a0739073a3413270a9409740b39887a38493819397839873a07390739143537143717031))).map Grid.toRows)
private def box27686_31_gram2500_run0 : Option (Grid 12) := box27686_31_gram2500_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2500_run0_eq : (box27686_31_gram2499_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b398b26598a387a3b573ba81b781a341a490a940b398b198b184917498a397a387a3b79387938193a9839783b18352739173a0739073a3413270a9409740b39887a38493819397839873a07390739143537143717031)) = box27686_31_gram2500_run0 := by decide +kernel

private def box27686_31_gram2500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2500_run0.bind (run row27686Orientation.signs 16 0x52b6b573b273b732b7a8b398b26598a387a3b573ba81b781a341a490a940b398))).map Grid.toRows)
private def box27686_31_gram2500_run32 : Option (Grid 12) := box27686_31_gram2500_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2500_run32_eq : (box27686_31_gram2500_run0.bind (run row27686Orientation.signs 16 0x52b6b573b273b732b7a8b398b26598a387a3b573ba81b781a341a490a940b398)) = box27686_31_gram2500_run32 := by decide +kernel

private theorem box27686_31_gram2500_run : box27686_31_gram2499_left.bind (run row27686Orientation.signs 48 0x52b6b573b273b732b7a8b398b26598a387a3b573ba81b781a341a490a940b398b198b184917498a397a387a3b79387938193a9839783b18352739173a0739073a3413270a9409740b39887a38493819397839873a07390739143537143717031) = box27686_31_gram2500_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b573b273b732b7a8b398b26598a387a3b573ba81b781a341a490a940b398b198b184917498a397a387a3b79387938193a9839783b18352739173a0739073a3413270a9409740b39887a38493819397839873a07390739143537143717031 box27686_31_gram2500_run0_eq (box27686_31_gram2500_run32_eq)

def box27686_31_gram2500 : Tree 12 := .close 48 0x52b6b573b273b732b7a8b398b26598a387a3b573ba81b781a341a490a940b398b198b184917498a397a387a3b79387938193a9839783b18352739173a0739073a3413270a9409740b39887a38493819397839873a07390739143537143717031
private theorem box27686_31_gram2500_checked : box27686_31_gram2500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2499_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2500_run (by decide +kernel)

private def box27686_31_gram2501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2499_right.bind (run row27686Orientation.signs 32 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490a940974021306320a9839783a2735273a07390736152a34140316021327097402130a67587a38793978398735273914363715371437132717051753170313270))).map Grid.toRows)
private def box27686_31_gram2501_run0 : Option (Grid 12) := box27686_31_gram2501_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2501_run0_eq : (box27686_31_gram2499_right.bind (run row27686Orientation.signs 32 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490a940974021306320a9839783a2735273a07390736152a34140316021327097402130a67587a38793978398735273914363715371437132717051753170313270)) = box27686_31_gram2501_run0 := by decide +kernel

private def box27686_31_gram2501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2501_run0.bind (run row27686Orientation.signs 32 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490))).map Grid.toRows)
private def box27686_31_gram2501_run32 : Option (Grid 12) := box27686_31_gram2501_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2501_run32_eq : (box27686_31_gram2501_run0.bind (run row27686Orientation.signs 32 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490)) = box27686_31_gram2501_run32 := by decide +kernel

private def box27686_31_gram2501_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2501_run32.bind (run row27686Orientation.signs 32 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3))).map Grid.toRows)
private def box27686_31_gram2501_run64 : Option (Grid 12) := box27686_31_gram2501_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2501_run64_eq : (box27686_31_gram2501_run32.bind (run row27686Orientation.signs 32 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3)) = box27686_31_gram2501_run64 := by decide +kernel

private theorem box27686_31_gram2501_run : box27686_31_gram2499_right.bind (run row27686Orientation.signs 96 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490a940974021306320a9839783a2735273a07390736152a34140316021327097402130a67587a38793978398735273914363715371437132717051753170313270) = box27686_31_gram2501_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490a940974021306320a9839783a2735273a07390736152a34140316021327097402130a67587a38793978398735273914363715371437132717051753170313270 box27686_31_gram2501_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490 box27686_31_gram2501_run32_eq (box27686_31_gram2501_run64_eq))

def box27686_31_gram2501 : Tree 12 := .close 96 0x52969675976592a3978396737653956276329671762192a063a996b896a561a598a387a3a9839073a341a621862182a0a490a94086b996b861a598a396a392a3a98397839573a273a073907380739571a341a621862182a0a490a940974086b961a598a387a396a38193a983a273827391739073807376536352a341a621a490a940974021306320a9839783a2735273a07390736152a34140316021327097402130a67587a38793978398735273914363715371437132717051753170313270
private theorem box27686_31_gram2501_checked : box27686_31_gram2501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2499_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2501_run (by decide +kernel)

def box27686_31_gram2499 : Tree 12 := .split 17 0x90a3a983a9409840974084a787a37051a341403192708073507375a1a47143717031 3 7 (51527598439919) box27686_31_gram2500 box27686_31_gram2501
private theorem box27686_31_gram2499_checked : box27686_31_gram2499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2497_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2499_run box27686_31_gram2499_left_eq box27686_31_gram2499_right_eq box27686_31_gram2500_checked box27686_31_gram2501_checked

def box27686_31_gram2497 : Tree 12 := .split 13 0x87a3403198a34351a341a94061a5a07375a154a1a471a051a341 1 7 (-106546193237363) box27686_31_gram2498 box27686_31_gram2499
private theorem box27686_31_gram2497_checked : box27686_31_gram2497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2493_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2497_run box27686_31_gram2497_left_eq box27686_31_gram2497_right_eq box27686_31_gram2498_checked box27686_31_gram2499_checked

def box27686_31_gram2493 : Tree 12 := .split 4 0x4031507343717031 1 10 (131267027983804) box27686_31_gram2494 box27686_31_gram2497
private theorem box27686_31_gram2493_checked : box27686_31_gram2493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2492_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2493_run box27686_31_gram2493_left_eq box27686_31_gram2493_right_eq box27686_31_gram2494_checked box27686_31_gram2497_checked

private def box27686_31_gram2502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2492_right.bind (run row27686Orientation.signs 16 0x3210213032102130321021303210213032109173217350734371327175317031))).map Grid.toRows)
private def box27686_31_gram2502_run0 : Option (Grid 12) := box27686_31_gram2502_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2502_run0_eq : (box27686_31_gram2492_right.bind (run row27686Orientation.signs 16 0x3210213032102130321021303210213032109173217350734371327175317031)) = box27686_31_gram2502_run0 := by decide +kernel

private theorem box27686_31_gram2502_run : box27686_31_gram2492_right.bind (run row27686Orientation.signs 16 0x3210213032102130321021303210213032109173217350734371327175317031) = box27686_31_gram2502_run0 :=
  box27686_31_gram2502_run0_eq

private def box27686_31_gram2502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2502_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram2502_left : Option (Grid 12) := box27686_31_gram2502_leftRows.map Grid.ofRows
private theorem box27686_31_gram2502_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2502_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2502_left := by decide +kernel

private def box27686_31_gram2502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2502_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram2502_right : Option (Grid 12) := box27686_31_gram2502_rightRows.map Grid.ofRows
private theorem box27686_31_gram2502_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2502_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2502_right := by decide +kernel

private def box27686_31_gram2503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2502_left.bind (run row27686Orientation.signs 25 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051))).map Grid.toRows)
private def box27686_31_gram2503_run0 : Option (Grid 12) := box27686_31_gram2503_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2503_run0_eq : (box27686_31_gram2502_left.bind (run row27686Orientation.signs 25 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051)) = box27686_31_gram2503_run0 := by decide +kernel

private theorem box27686_31_gram2503_run : box27686_31_gram2502_left.bind (run row27686Orientation.signs 25 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051) = box27686_31_gram2503_run0 :=
  box27686_31_gram2503_run0_eq

private def box27686_31_gram2503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2503_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2503_left : Option (Grid 12) := box27686_31_gram2503_leftRows.map Grid.ofRows
private theorem box27686_31_gram2503_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2503_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2503_left := by decide +kernel

private def box27686_31_gram2503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2503_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2503_right : Option (Grid 12) := box27686_31_gram2503_rightRows.map Grid.ofRows
private theorem box27686_31_gram2503_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2503_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2503_right := by decide +kernel

private def box27686_31_gram2504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2503_left.bind (run row27686Orientation.signs 13 0x40a8a4758493807375a154a1a471547143717531703187a09840))).map Grid.toRows)
private def box27686_31_gram2504_run0 : Option (Grid 12) := box27686_31_gram2504_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2504_run0_eq : (box27686_31_gram2503_left.bind (run row27686Orientation.signs 13 0x40a8a4758493807375a154a1a471547143717531703187a09840)) = box27686_31_gram2504_run0 := by decide +kernel

private theorem box27686_31_gram2504_run : box27686_31_gram2503_left.bind (run row27686Orientation.signs 13 0x40a8a4758493807375a154a1a471547143717531703187a09840) = box27686_31_gram2504_run0 :=
  box27686_31_gram2504_run0_eq

def box27686_31_gram2504 : Tree 12 := .close 13 0x40a8a4758493807375a154a1a471547143717531703187a09840
private theorem box27686_31_gram2504_checked : box27686_31_gram2504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2503_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2504_run (by decide +kernel)

private def box27686_31_gram2505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2503_right.bind (run row27686Orientation.signs 24 0x93a8a34198a0a490a980a940984090a880a4a0848493a983807387a187a084a0a940819380739143a471437170319840))).map Grid.toRows)
private def box27686_31_gram2505_run0 : Option (Grid 12) := box27686_31_gram2505_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2505_run0_eq : (box27686_31_gram2503_right.bind (run row27686Orientation.signs 24 0x93a8a34198a0a490a980a940984090a880a4a0848493a983807387a187a084a0a940819380739143a471437170319840)) = box27686_31_gram2505_run0 := by decide +kernel

private theorem box27686_31_gram2505_run : box27686_31_gram2503_right.bind (run row27686Orientation.signs 24 0x93a8a34198a0a490a980a940984090a880a4a0848493a983807387a187a084a0a940819380739143a471437170319840) = box27686_31_gram2505_run0 :=
  box27686_31_gram2505_run0_eq

def box27686_31_gram2505 : Tree 12 := .close 24 0x93a8a34198a0a490a980a940984090a880a4a0848493a983807387a187a084a0a940819380739143a471437170319840
private theorem box27686_31_gram2505_checked : box27686_31_gram2505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2503_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2505_run (by decide +kernel)

def box27686_31_gram2503 : Tree 12 := .split 25 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807384a787a3a073a3414031435154a1a471a051 1 7 (-106546193237363) box27686_31_gram2504 box27686_31_gram2505
private theorem box27686_31_gram2503_checked : box27686_31_gram2503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2502_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2503_run box27686_31_gram2503_left_eq box27686_31_gram2503_right_eq box27686_31_gram2504_checked box27686_31_gram2505_checked

private def box27686_31_gram2506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2502_right.bind (run row27686Orientation.signs 14 0x87a3a3414031632084a7a37587a34351a341602175a154a1a471a051))).map Grid.toRows)
private def box27686_31_gram2506_run0 : Option (Grid 12) := box27686_31_gram2506_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2506_run0_eq : (box27686_31_gram2502_right.bind (run row27686Orientation.signs 14 0x87a3a3414031632084a7a37587a34351a341602175a154a1a471a051)) = box27686_31_gram2506_run0 := by decide +kernel

private theorem box27686_31_gram2506_run : box27686_31_gram2502_right.bind (run row27686Orientation.signs 14 0x87a3a3414031632084a7a37587a34351a341602175a154a1a471a051) = box27686_31_gram2506_run0 :=
  box27686_31_gram2506_run0_eq

private def box27686_31_gram2506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2506_run0 0 0 1 7 (-106546193237363) false).map Grid.toRows)
private def box27686_31_gram2506_left : Option (Grid 12) := box27686_31_gram2506_leftRows.map Grid.ofRows
private theorem box27686_31_gram2506_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2506_run0 0 0 1 7 (-106546193237363) false = box27686_31_gram2506_left := by decide +kernel

private def box27686_31_gram2506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2506_run0 0 0 1 7 (-106546193237363) true).map Grid.toRows)
private def box27686_31_gram2506_right : Option (Grid 12) := box27686_31_gram2506_rightRows.map Grid.ofRows
private theorem box27686_31_gram2506_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2506_run0 0 0 1 7 (-106546193237363) true = box27686_31_gram2506_right := by decide +kernel

private def box27686_31_gram2507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2506_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_31_gram2507_run0 : Option (Grid 12) := box27686_31_gram2507_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2507_run0_eq : (box27686_31_gram2506_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_31_gram2507_run0 := by decide +kernel

private theorem box27686_31_gram2507_run : box27686_31_gram2506_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_31_gram2507_run0 :=
  box27686_31_gram2507_run0_eq

def box27686_31_gram2507 : Tree 12 := .close 2 0xa7517531
private theorem box27686_31_gram2507_checked : box27686_31_gram2507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2506_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2507_run (by decide +kernel)

private def box27686_31_gram2508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2506_right.bind (run row27686Orientation.signs 32 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a9409740a37587a390a38793a983a273527361525471537143517051a341403198a0a94098409740a675a37584935273a073807375a154a1a4716371537143717031))).map Grid.toRows)
private def box27686_31_gram2508_run0 : Option (Grid 12) := box27686_31_gram2508_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2508_run0_eq : (box27686_31_gram2506_right.bind (run row27686Orientation.signs 32 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a9409740a37587a390a38793a983a273527361525471537143517051a341403198a0a94098409740a675a37584935273a073807375a154a1a4716371537143717031)) = box27686_31_gram2508_run0 := by decide +kernel

private def box27686_31_gram2508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2508_run0.bind (run row27686Orientation.signs 32 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a940))).map Grid.toRows)
private def box27686_31_gram2508_run32 : Option (Grid 12) := box27686_31_gram2508_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2508_run32_eq : (box27686_31_gram2508_run0.bind (run row27686Orientation.signs 32 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a940)) = box27686_31_gram2508_run32 := by decide +kernel

private def box27686_31_gram2508_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2508_run32.bind (run row27686Orientation.signs 22 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a98380737653))).map Grid.toRows)
private def box27686_31_gram2508_run64 : Option (Grid 12) := box27686_31_gram2508_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2508_run64_eq : (box27686_31_gram2508_run32.bind (run row27686Orientation.signs 22 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a98380737653)) = box27686_31_gram2508_run64 := by decide +kernel

private theorem box27686_31_gram2508_run : box27686_31_gram2506_right.bind (run row27686Orientation.signs 86 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a9409740a37587a390a38793a983a273527361525471537143517051a341403198a0a94098409740a675a37584935273a073807375a154a1a4716371537143717031) = box27686_31_gram2508_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a9409740a37587a390a38793a983a273527361525471537143517051a341403198a0a94098409740a675a37584935273a073807375a154a1a4716371537143717031 box27686_31_gram2508_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a940 box27686_31_gram2508_run32_eq (box27686_31_gram2508_run64_eq))

def box27686_31_gram2508 : Tree 12 := .close 86 0x93a8a39898b6967598a397838621762187a082a0a9409740954086b996b861a598a396a390a3a9838073765363529571a3414031a621862187a082a0a940213086b961a598a396a390a38193a9839873a27382735273a0738073914363524351a34150314031a6213270a9409740a37587a390a38793a983a273527361525471537143517051a341403198a0a94098409740a675a37584935273a073807375a154a1a4716371537143717031
private theorem box27686_31_gram2508_checked : box27686_31_gram2508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2506_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2508_run (by decide +kernel)

def box27686_31_gram2506 : Tree 12 := .split 14 0x87a3a3414031632084a7a37587a34351a341602175a154a1a471a051 1 7 (-106546193237363) box27686_31_gram2507 box27686_31_gram2508
private theorem box27686_31_gram2506_checked : box27686_31_gram2506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2502_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2506_run box27686_31_gram2506_left_eq box27686_31_gram2506_right_eq box27686_31_gram2507_checked box27686_31_gram2508_checked

def box27686_31_gram2502 : Tree 12 := .split 16 0x3210213032102130321021303210213032109173217350734371327175317031 1 10 (131267027983804) box27686_31_gram2503 box27686_31_gram2506
private theorem box27686_31_gram2502_checked : box27686_31_gram2502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2492_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2502_run box27686_31_gram2502_left_eq box27686_31_gram2502_right_eq box27686_31_gram2503_checked box27686_31_gram2506_checked

def box27686_31_gram2492 : Tree 12 := .split 4 0xa94175a132719731 3 7 (57385793225457) box27686_31_gram2493 box27686_31_gram2502
theorem box27686_31_gram2492_checked : box27686_31_gram2492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2491_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2492_run box27686_31_gram2492_left_eq box27686_31_gram2492_right_eq box27686_31_gram2493_checked box27686_31_gram2502_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
