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
private def box27686_28_gram2491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2490_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_28_gram2491_run0 : Option (Grid 12) := box27686_28_gram2491_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2491_run0_eq : (box27686_28_gram2490_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_28_gram2491_run0 := by decide +kernel

private theorem box27686_28_gram2491_run : box27686_28_gram2490_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_28_gram2491_run0 :=
  box27686_28_gram2491_run0_eq

private def box27686_28_gram2491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2491_run0 0 0 3 7 (44479290965040) false).map Grid.toRows)
private def box27686_28_gram2491_left : Option (Grid 12) := box27686_28_gram2491_leftRows.map Grid.ofRows
private theorem box27686_28_gram2491_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2491_run0 0 0 3 7 (44479290965040) false = box27686_28_gram2491_left := by decide +kernel

private def box27686_28_gram2491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2491_run0 0 0 3 7 (44479290965040) true).map Grid.toRows)
private def box27686_28_gram2491_right : Option (Grid 12) := box27686_28_gram2491_rightRows.map Grid.ofRows
private theorem box27686_28_gram2491_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2491_run0 0 0 3 7 (44479290965040) true = box27686_28_gram2491_right := by decide +kernel

private def box27686_28_gram2492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2491_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_28_gram2492_run0 : Option (Grid 12) := box27686_28_gram2492_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2492_run0_eq : (box27686_28_gram2491_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_28_gram2492_run0 := by decide +kernel

private theorem box27686_28_gram2492_run : box27686_28_gram2491_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_28_gram2492_run0 :=
  box27686_28_gram2492_run0_eq

private def box27686_28_gram2492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2492_run0 0 0 1 10 (181831780391347) false).map Grid.toRows)
private def box27686_28_gram2492_left : Option (Grid 12) := box27686_28_gram2492_leftRows.map Grid.ofRows
private theorem box27686_28_gram2492_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2492_run0 0 0 1 10 (181831780391347) false = box27686_28_gram2492_left := by decide +kernel

private def box27686_28_gram2492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2492_run0 0 0 1 10 (181831780391347) true).map Grid.toRows)
private def box27686_28_gram2492_right : Option (Grid 12) := box27686_28_gram2492_rightRows.map Grid.ofRows
private theorem box27686_28_gram2492_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2492_run0 0 0 1 10 (181831780391347) true = box27686_28_gram2492_right := by decide +kernel

private def box27686_28_gram2493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2492_left.bind (run row27686Orientation.signs 14 0x97a3a940a983a3419840321084a743a787a380a387a1a471a051a031))).map Grid.toRows)
private def box27686_28_gram2493_run0 : Option (Grid 12) := box27686_28_gram2493_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2493_run0_eq : (box27686_28_gram2492_left.bind (run row27686Orientation.signs 14 0x97a3a940a983a3419840321084a743a787a380a387a1a471a051a031)) = box27686_28_gram2493_run0 := by decide +kernel

private theorem box27686_28_gram2493_run : box27686_28_gram2492_left.bind (run row27686Orientation.signs 14 0x97a3a940a983a3419840321084a743a787a380a387a1a471a051a031) = box27686_28_gram2493_run0 :=
  box27686_28_gram2493_run0_eq

private def box27686_28_gram2493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2493_run0 0 0 1 7 (-103107932132076) false).map Grid.toRows)
private def box27686_28_gram2493_left : Option (Grid 12) := box27686_28_gram2493_leftRows.map Grid.ofRows
private theorem box27686_28_gram2493_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2493_run0 0 0 1 7 (-103107932132076) false = box27686_28_gram2493_left := by decide +kernel

private def box27686_28_gram2493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2493_run0 0 0 1 7 (-103107932132076) true).map Grid.toRows)
private def box27686_28_gram2493_right : Option (Grid 12) := box27686_28_gram2493_rightRows.map Grid.ofRows
private theorem box27686_28_gram2493_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2493_run0 0 0 1 7 (-103107932132076) true = box27686_28_gram2493_right := by decide +kernel

private def box27686_28_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2493_left.bind (run row27686Orientation.signs 23 0xb3a8a27387a1ba81403132a075a381a3b193a2739143a341a03132a09140b3a843a7a273a3414031a47153714371))).map Grid.toRows)
private def box27686_28_gram2494_run0 : Option (Grid 12) := box27686_28_gram2494_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2494_run0_eq : (box27686_28_gram2493_left.bind (run row27686Orientation.signs 23 0xb3a8a27387a1ba81403132a075a381a3b193a2739143a341a03132a09140b3a843a7a273a3414031a47153714371)) = box27686_28_gram2494_run0 := by decide +kernel

private theorem box27686_28_gram2494_run : box27686_28_gram2493_left.bind (run row27686Orientation.signs 23 0xb3a8a27387a1ba81403132a075a381a3b193a2739143a341a03132a09140b3a843a7a273a3414031a47153714371) = box27686_28_gram2494_run0 :=
  box27686_28_gram2494_run0_eq

private def box27686_28_gram2494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2494_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram2494_left : Option (Grid 12) := box27686_28_gram2494_leftRows.map Grid.ofRows
private theorem box27686_28_gram2494_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2494_run0 0 0 3 7 (32717475763326) false = box27686_28_gram2494_left := by decide +kernel

private def box27686_28_gram2494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2494_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram2494_right : Option (Grid 12) := box27686_28_gram2494_rightRows.map Grid.ofRows
private theorem box27686_28_gram2494_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2494_run0 0 0 3 7 (32717475763326) true = box27686_28_gram2494_right := by decide +kernel

private def box27686_28_gram2495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2494_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273527332a0b397b793a27332a09740b7a8b39890a3ba93a9739873a273403132a09840974043a787a390a37031a940))).map Grid.toRows)
private def box27686_28_gram2495_run0 : Option (Grid 12) := box27686_28_gram2495_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2495_run0_eq : (box27686_28_gram2494_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273527332a0b397b793a27332a09740b7a8b39890a3ba93a9739873a273403132a09840974043a787a390a37031a940)) = box27686_28_gram2495_run0 := by decide +kernel

private theorem box27686_28_gram2495_run : box27686_28_gram2494_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273527332a0b397b793a27332a09740b7a8b39890a3ba93a9739873a273403132a09840974043a787a390a37031a940) = box27686_28_gram2495_run0 :=
  box27686_28_gram2495_run0_eq

def box27686_28_gram2495 : Tree 12 := .close 27 0x52b6b265b573b273527332a0b397b793a27332a09740b7a8b39890a3ba93a9739873a273403132a09840974043a787a390a37031a940
private theorem box27686_28_gram2495_checked : box27686_28_gram2495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2494_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2495_run (by decide +kernel)

private def box27686_28_gram2496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2494_right.bind (run row27686Orientation.signs 32 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a9739873a2735273a073a15354715371a45173516051a34154315031403132a0a9409840974043a761a587a375a390a370a3a273a073537132717531703132a0a940))).map Grid.toRows)
private def box27686_28_gram2496_run0 : Option (Grid 12) := box27686_28_gram2496_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2496_run0_eq : (box27686_28_gram2494_right.bind (run row27686Orientation.signs 32 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a9739873a2735273a073a15354715371a45173516051a34154315031403132a0a9409840974043a761a587a375a390a370a3a273a073537132717531703132a0a940)) = box27686_28_gram2496_run0 := by decide +kernel

private def box27686_28_gram2496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2496_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a973))).map Grid.toRows)
private def box27686_28_gram2496_run32 : Option (Grid 12) := box27686_28_gram2496_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2496_run32_eq : (box27686_28_gram2496_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a973)) = box27686_28_gram2496_run32 := by decide +kernel

private def box27686_28_gram2496_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2496_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a3))).map Grid.toRows)
private def box27686_28_gram2496_run64 : Option (Grid 12) := box27686_28_gram2496_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2496_run64_eq : (box27686_28_gram2496_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a3)) = box27686_28_gram2496_run64 := by decide +kernel

private theorem box27686_28_gram2496_run : box27686_28_gram2494_right.bind (run row27686Orientation.signs 78 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a9739873a2735273a073a15354715371a45173516051a34154315031403132a0a9409840974043a761a587a375a390a370a3a273a073537132717531703132a0a940) = box27686_28_gram2496_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a9739873a2735273a073a15354715371a45173516051a34154315031403132a0a9409840974043a761a587a375a390a370a3a273a073537132717531703132a0a940 box27686_28_gram2496_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a973 box27686_28_gram2496_run32_eq (box27686_28_gram2496_run64_eq))

def box27686_28_gram2496 : Tree 12 := .close 78 0xb753b562b732b261735132a0b7a8b2a8b1a8b398b19861a5a67575a381a3ba93b193a9739873a273827352732173a073a653a1539143635253717351a051a34132a097406320a9b8b3a8b39843a74375705487a375a390a3ba93a9739873a2735273a073a15354715371a45173516051a34154315031403132a0a9409840974043a761a587a375a390a370a3a273a073537132717531703132a0a940
private theorem box27686_28_gram2496_checked : box27686_28_gram2496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2494_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2496_run (by decide +kernel)

def box27686_28_gram2494 : Tree 12 := .split 23 0xb3a8a27387a1ba81403132a075a381a3b193a2739143a341a03132a09140b3a843a7a273a3414031a47153714371 3 7 (32717475763326) box27686_28_gram2495 box27686_28_gram2496
private theorem box27686_28_gram2494_checked : box27686_28_gram2494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2493_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2494_run box27686_28_gram2494_left_eq box27686_28_gram2494_right_eq box27686_28_gram2495_checked box27686_28_gram2496_checked

private def box27686_28_gram2497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2493_right.bind (run row27686Orientation.signs 32 0x97409140a27387a1a341a031403132a0a940b3a843a795a381a390a370a3a273a341a031403132a0a940984043a790a3a2735371a3414031a94084a743a775a3a471))).map Grid.toRows)
private def box27686_28_gram2497_run0 : Option (Grid 12) := box27686_28_gram2497_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2497_run0_eq : (box27686_28_gram2493_right.bind (run row27686Orientation.signs 32 0x97409140a27387a1a341a031403132a0a940b3a843a795a381a390a370a3a273a341a031403132a0a940984043a790a3a2735371a3414031a94084a743a775a3a471)) = box27686_28_gram2497_run0 := by decide +kernel

private def box27686_28_gram2497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2497_run0.bind (run row27686Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27686_28_gram2497_run32 : Option (Grid 12) := box27686_28_gram2497_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2497_run32_eq : (box27686_28_gram2497_run0.bind (run row27686Orientation.signs 1 0x9740)) = box27686_28_gram2497_run32 := by decide +kernel

private theorem box27686_28_gram2497_run : box27686_28_gram2493_right.bind (run row27686Orientation.signs 33 0x97409140a27387a1a341a031403132a0a940b3a843a795a381a390a370a3a273a341a031403132a0a940984043a790a3a2735371a3414031a94084a743a775a3a471) = box27686_28_gram2497_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x97409140a27387a1a341a031403132a0a940b3a843a795a381a390a370a3a273a341a031403132a0a940984043a790a3a2735371a3414031a94084a743a775a3a471 box27686_28_gram2497_run0_eq (box27686_28_gram2497_run32_eq)

private def box27686_28_gram2497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2497_run32 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram2497_left : Option (Grid 12) := box27686_28_gram2497_leftRows.map Grid.ofRows
private theorem box27686_28_gram2497_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2497_run32 0 0 3 7 (32717475763326) false = box27686_28_gram2497_left := by decide +kernel

private def box27686_28_gram2497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2497_run32 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram2497_right : Option (Grid 12) := box27686_28_gram2497_rightRows.map Grid.ofRows
private theorem box27686_28_gram2497_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2497_run32 0 0 3 7 (32717475763326) true = box27686_28_gram2497_right := by decide +kernel

private def box27686_28_gram2498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2497_left.bind (run row27686Orientation.signs 32 0x52b65273b571537132a0b7a8b2a8b198b17587a375a381a3ba93b793b193a9739873b573a2738273a073914387a1b7815371a341703132a03270a9409740b7a8b1a843a797a387a375a371a390a370a3ba93b193a973a173a07391437031))).map Grid.toRows)
private def box27686_28_gram2498_run0 : Option (Grid 12) := box27686_28_gram2498_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2498_run0_eq : (box27686_28_gram2497_left.bind (run row27686Orientation.signs 32 0x52b65273b571537132a0b7a8b2a8b198b17587a375a381a3ba93b793b193a9739873b573a2738273a073914387a1b7815371a341703132a03270a9409740b7a8b1a843a797a387a375a371a390a370a3ba93b193a973a173a07391437031)) = box27686_28_gram2498_run0 := by decide +kernel

private def box27686_28_gram2498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2498_run0.bind (run row27686Orientation.signs 15 0x52b65273b571537132a0b7a8b2a8b198b17587a375a381a3ba93b793b193))).map Grid.toRows)
private def box27686_28_gram2498_run32 : Option (Grid 12) := box27686_28_gram2498_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2498_run32_eq : (box27686_28_gram2498_run0.bind (run row27686Orientation.signs 15 0x52b65273b571537132a0b7a8b2a8b198b17587a375a381a3ba93b793b193)) = box27686_28_gram2498_run32 := by decide +kernel

private theorem box27686_28_gram2498_run : box27686_28_gram2497_left.bind (run row27686Orientation.signs 47 0x52b65273b571537132a0b7a8b2a8b198b17587a375a381a3ba93b793b193a9739873b573a2738273a073914387a1b7815371a341703132a03270a9409740b7a8b1a843a797a387a375a371a390a370a3ba93b193a973a173a07391437031) = box27686_28_gram2498_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b65273b571537132a0b7a8b2a8b198b17587a375a381a3ba93b793b193a9739873b573a2738273a073914387a1b7815371a341703132a03270a9409740b7a8b1a843a797a387a375a371a390a370a3ba93b193a973a173a07391437031 box27686_28_gram2498_run0_eq (box27686_28_gram2498_run32_eq)

def box27686_28_gram2498 : Tree 12 := .close 47 0x52b65273b571537132a0b7a8b2a8b198b17587a375a381a3ba93b793b193a9739873b573a2738273a073914387a1b7815371a341703132a03270a9409740b7a8b1a843a797a387a375a371a390a370a3ba93b193a973a173a07391437031
private theorem box27686_28_gram2498_checked : box27686_28_gram2498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2497_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2498_run (by decide +kernel)

private def box27686_28_gram2499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2497_right.bind (run row27686Orientation.signs 32 0xa152218052b6a27332a0b2a8b5979573a27382735273ba81b781b5719571a03132a097409140b7a8b1a8b19897a387a375a390a3ba93b193a973a273914387a15371a341a031403132a0a940984097409140b3a843a775a381a390a380a38493a27384715371a341403132a043a787a375a3a273703132a0))).map Grid.toRows)
private def box27686_28_gram2499_run0 : Option (Grid 12) := box27686_28_gram2499_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2499_run0_eq : (box27686_28_gram2497_right.bind (run row27686Orientation.signs 32 0xa152218052b6a27332a0b2a8b5979573a27382735273ba81b781b5719571a03132a097409140b7a8b1a8b19897a387a375a390a3ba93b193a973a273914387a15371a341a031403132a0a940984097409140b3a843a775a381a390a380a38493a27384715371a341403132a043a787a375a3a273703132a0)) = box27686_28_gram2499_run0 := by decide +kernel

private def box27686_28_gram2499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2499_run0.bind (run row27686Orientation.signs 28 0xa152218052b6a27332a0b2a8b5979573a27382735273ba81b781b5719571a03132a097409140b7a8b1a8b19897a387a375a390a3ba93b193))).map Grid.toRows)
private def box27686_28_gram2499_run32 : Option (Grid 12) := box27686_28_gram2499_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2499_run32_eq : (box27686_28_gram2499_run0.bind (run row27686Orientation.signs 28 0xa152218052b6a27332a0b2a8b5979573a27382735273ba81b781b5719571a03132a097409140b7a8b1a8b19897a387a375a390a3ba93b193)) = box27686_28_gram2499_run32 := by decide +kernel

private theorem box27686_28_gram2499_run : box27686_28_gram2497_right.bind (run row27686Orientation.signs 60 0xa152218052b6a27332a0b2a8b5979573a27382735273ba81b781b5719571a03132a097409140b7a8b1a8b19897a387a375a390a3ba93b193a973a273914387a15371a341a031403132a0a940984097409140b3a843a775a381a390a380a38493a27384715371a341403132a043a787a375a3a273703132a0) = box27686_28_gram2499_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xa152218052b6a27332a0b2a8b5979573a27382735273ba81b781b5719571a03132a097409140b7a8b1a8b19897a387a375a390a3ba93b193a973a273914387a15371a341a031403132a0a940984097409140b3a843a775a381a390a380a38493a27384715371a341403132a043a787a375a3a273703132a0 box27686_28_gram2499_run0_eq (box27686_28_gram2499_run32_eq)

def box27686_28_gram2499 : Tree 12 := .close 60 0xa152218052b6a27332a0b2a8b5979573a27382735273ba81b781b5719571a03132a097409140b7a8b1a8b19897a387a375a390a3ba93b193a973a273914387a15371a341a031403132a0a940984097409140b3a843a775a381a390a380a38493a27384715371a341403132a043a787a375a3a273703132a0
private theorem box27686_28_gram2499_checked : box27686_28_gram2499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2497_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2499_run (by decide +kernel)

def box27686_28_gram2497 : Tree 12 := .split 33 0x97409140a27387a1a341a031403132a0a940b3a843a795a381a390a370a3a273a341a031403132a0a940984043a790a3a2735371a3414031a94084a743a775a3a471 3 7 (32717475763326) box27686_28_gram2498 box27686_28_gram2499
private theorem box27686_28_gram2497_checked : box27686_28_gram2497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2493_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2497_run box27686_28_gram2497_left_eq box27686_28_gram2497_right_eq box27686_28_gram2498_checked box27686_28_gram2499_checked

def box27686_28_gram2493 : Tree 12 := .split 14 0x97a3a940a983a3419840321084a743a787a380a387a1a471a051a031 1 7 (-103107932132076) box27686_28_gram2494 box27686_28_gram2497
private theorem box27686_28_gram2493_checked : box27686_28_gram2493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2492_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2493_run box27686_28_gram2493_left_eq box27686_28_gram2493_right_eq box27686_28_gram2494_checked box27686_28_gram2497_checked

private def box27686_28_gram2500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2492_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram2500_run0 : Option (Grid 12) := box27686_28_gram2500_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2500_run0_eq : (box27686_28_gram2492_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram2500_run0 := by decide +kernel

private theorem box27686_28_gram2500_run : box27686_28_gram2492_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram2500_run0 :=
  box27686_28_gram2500_run0_eq

def box27686_28_gram2500 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram2500_checked : box27686_28_gram2500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2492_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2500_run (by decide +kernel)

def box27686_28_gram2492 : Tree 12 := .split 2 0x50737031 1 10 (181831780391347) box27686_28_gram2493 box27686_28_gram2500
private theorem box27686_28_gram2492_checked : box27686_28_gram2492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2491_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2492_run box27686_28_gram2492_left_eq box27686_28_gram2492_right_eq box27686_28_gram2493_checked box27686_28_gram2500_checked

private def box27686_28_gram2501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2491_right.bind (run row27686Orientation.signs 3 0x507370319240))).map Grid.toRows)
private def box27686_28_gram2501_run0 : Option (Grid 12) := box27686_28_gram2501_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2501_run0_eq : (box27686_28_gram2491_right.bind (run row27686Orientation.signs 3 0x507370319240)) = box27686_28_gram2501_run0 := by decide +kernel

private theorem box27686_28_gram2501_run : box27686_28_gram2491_right.bind (run row27686Orientation.signs 3 0x507370319240) = box27686_28_gram2501_run0 :=
  box27686_28_gram2501_run0_eq

private def box27686_28_gram2501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2501_run0 0 0 1 10 (180402663863130) false).map Grid.toRows)
private def box27686_28_gram2501_left : Option (Grid 12) := box27686_28_gram2501_leftRows.map Grid.ofRows
private theorem box27686_28_gram2501_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2501_run0 0 0 1 10 (180402663863130) false = box27686_28_gram2501_left := by decide +kernel

private def box27686_28_gram2501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2501_run0 0 0 1 10 (180402663863130) true).map Grid.toRows)
private def box27686_28_gram2501_right : Option (Grid 12) := box27686_28_gram2501_rightRows.map Grid.ofRows
private theorem box27686_28_gram2501_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2501_run0 0 0 1 10 (180402663863130) true = box27686_28_gram2501_right := by decide +kernel

private def box27686_28_gram2502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2501_left.bind (run row27686Orientation.signs 2 0xa0513210))).map Grid.toRows)
private def box27686_28_gram2502_run0 : Option (Grid 12) := box27686_28_gram2502_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2502_run0_eq : (box27686_28_gram2501_left.bind (run row27686Orientation.signs 2 0xa0513210)) = box27686_28_gram2502_run0 := by decide +kernel

private theorem box27686_28_gram2502_run : box27686_28_gram2501_left.bind (run row27686Orientation.signs 2 0xa0513210) = box27686_28_gram2502_run0 :=
  box27686_28_gram2502_run0_eq

private def box27686_28_gram2502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2502_run0 0 0 1 7 (-103107932132076) false).map Grid.toRows)
private def box27686_28_gram2502_left : Option (Grid 12) := box27686_28_gram2502_leftRows.map Grid.ofRows
private theorem box27686_28_gram2502_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2502_run0 0 0 1 7 (-103107932132076) false = box27686_28_gram2502_left := by decide +kernel

private def box27686_28_gram2502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2502_run0 0 0 1 7 (-103107932132076) true).map Grid.toRows)
private def box27686_28_gram2502_right : Option (Grid 12) := box27686_28_gram2502_rightRows.map Grid.ofRows
private theorem box27686_28_gram2502_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2502_run0 0 0 1 7 (-103107932132076) true = box27686_28_gram2502_right := by decide +kernel

private def box27686_28_gram2503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2502_left.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_28_gram2503_run0 : Option (Grid 12) := box27686_28_gram2503_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2503_run0_eq : (box27686_28_gram2502_left.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_28_gram2503_run0 := by decide +kernel

private theorem box27686_28_gram2503_run : box27686_28_gram2502_left.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_28_gram2503_run0 :=
  box27686_28_gram2503_run0_eq

def box27686_28_gram2503 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_28_gram2503_checked : box27686_28_gram2503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2502_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2503_run (by decide +kernel)

private def box27686_28_gram2504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2502_right.bind (run row27686Orientation.signs 21 0x43a775a3a2735371a451a341543132a043a775a3a2735371a451543132a043a7a273a34143a7a4716371))).map Grid.toRows)
private def box27686_28_gram2504_run0 : Option (Grid 12) := box27686_28_gram2504_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2504_run0_eq : (box27686_28_gram2502_right.bind (run row27686Orientation.signs 21 0x43a775a3a2735371a451a341543132a043a775a3a2735371a451543132a043a7a273a34143a7a4716371)) = box27686_28_gram2504_run0 := by decide +kernel

private theorem box27686_28_gram2504_run : box27686_28_gram2502_right.bind (run row27686Orientation.signs 21 0x43a775a3a2735371a451a341543132a043a775a3a2735371a451543132a043a7a273a34143a7a4716371) = box27686_28_gram2504_run0 :=
  box27686_28_gram2504_run0_eq

private def box27686_28_gram2504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2504_run0 0 0 3 7 (55861337368629) false).map Grid.toRows)
private def box27686_28_gram2504_left : Option (Grid 12) := box27686_28_gram2504_leftRows.map Grid.ofRows
private theorem box27686_28_gram2504_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2504_run0 0 0 3 7 (55861337368629) false = box27686_28_gram2504_left := by decide +kernel

private def box27686_28_gram2504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2504_run0 0 0 3 7 (55861337368629) true).map Grid.toRows)
private def box27686_28_gram2504_right : Option (Grid 12) := box27686_28_gram2504_rightRows.map Grid.ofRows
private theorem box27686_28_gram2504_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2504_run0 0 0 3 7 (55861337368629) true = box27686_28_gram2504_right := by decide +kernel

private def box27686_28_gram2505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2504_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051a3415431a031403132a0a9409740b3a843a797a375a390a3a273a4517051a3415431a0315031403132a0a94043a7a2735371a451a3415431a0317031403132a0))).map Grid.toRows)
private def box27686_28_gram2505_run0 : Option (Grid 12) := box27686_28_gram2505_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2505_run0_eq : (box27686_28_gram2504_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051a3415431a031403132a0a9409740b3a843a797a375a390a3a273a4517051a3415431a0315031403132a0a94043a7a2735371a451a3415431a0317031403132a0)) = box27686_28_gram2505_run0 := by decide +kernel

private def box27686_28_gram2505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2505_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051))).map Grid.toRows)
private def box27686_28_gram2505_run32 : Option (Grid 12) := box27686_28_gram2505_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2505_run32_eq : (box27686_28_gram2505_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051)) = box27686_28_gram2505_run32 := by decide +kernel

private def box27686_28_gram2505_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2505_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173))).map Grid.toRows)
private def box27686_28_gram2505_run64 : Option (Grid 12) := box27686_28_gram2505_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2505_run64_eq : (box27686_28_gram2505_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173)) = box27686_28_gram2505_run64 := by decide +kernel

private def box27686_28_gram2505_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2505_run64.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873))).map Grid.toRows)
private def box27686_28_gram2505_run96 : Option (Grid 12) := box27686_28_gram2505_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2505_run96_eq : (box27686_28_gram2505_run64.bind (run row27686Orientation.signs 32 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873)) = box27686_28_gram2505_run96 := by decide +kernel

private def box27686_28_gram2505_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2505_run96.bind (run row27686Orientation.signs 17 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b197))).map Grid.toRows)
private def box27686_28_gram2505_run128 : Option (Grid 12) := box27686_28_gram2505_run128Rows.map Grid.ofRows
private theorem box27686_28_gram2505_run128_eq : (box27686_28_gram2505_run96.bind (run row27686Orientation.signs 17 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b197)) = box27686_28_gram2505_run128 := by decide +kernel

private theorem box27686_28_gram2505_run : box27686_28_gram2504_left.bind (run row27686Orientation.signs 145 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051a3415431a031403132a0a9409740b3a843a797a375a390a3a273a4517051a3415431a0315031403132a0a94043a7a2735371a451a3415431a0317031403132a0) = box27686_28_gram2505_run128 :=
  run_from_eq row27686Orientation.signs 32 113 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051a3415431a031403132a0a9409740b3a843a797a375a390a3a273a4517051a3415431a0315031403132a0a94043a7a2735371a451a3415431a0317031403132a0 box27686_28_gram2505_run0_eq (run_from_eq row27686Orientation.signs 32 81 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051 box27686_28_gram2505_run32_eq (run_from_eq row27686Orientation.signs 32 49 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173 box27686_28_gram2505_run64_eq (run_from_eq row27686Orientation.signs 32 17 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873 box27686_28_gram2505_run96_eq (box27686_28_gram2505_run128_eq))))

def box27686_28_gram2505 : Tree 12 := .close 145 0x61b8b19898b661a581a39873b16286b19671a62186217621974086b996b8b2a8b19761a5a67597a375a39873a27382732173ba81b781967153717051a34150314031a6218621762132a0a9409740914086b9b7a8b198b19761a596a390a3a9739873a2738273217391437692635287a1ba81a62132a0a94098409740b7a8b1a884a743a761a5a67597a387a375a392a352a381a390a380a3b193a973a27352732173a6539143635287a1ba815371a4517051a3415431a0315031403132a0a94097409140b3a843a775a352a381a390a3b193a973a2735273914363725371a4517051a3415431a031403132a0a9409740b3a843a797a375a390a3a273a4517051a3415431a0315031403132a0a94043a7a2735371a451a3415431a0317031403132a0
private theorem box27686_28_gram2505_checked : box27686_28_gram2505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2504_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2505_run (by decide +kernel)

private def box27686_28_gram2506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2504_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3417531))).map Grid.toRows)
private def box27686_28_gram2506_run0 : Option (Grid 12) := box27686_28_gram2506_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2506_run0_eq : (box27686_28_gram2504_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3417531)) = box27686_28_gram2506_run0 := by decide +kernel

private theorem box27686_28_gram2506_run : box27686_28_gram2504_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3417531) = box27686_28_gram2506_run0 :=
  box27686_28_gram2506_run0_eq

def box27686_28_gram2506 : Tree 12 := .close 7 0x753171a5a17575a35371a3417531
private theorem box27686_28_gram2506_checked : box27686_28_gram2506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2504_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2506_run (by decide +kernel)

def box27686_28_gram2504 : Tree 12 := .split 21 0x43a775a3a2735371a451a341543132a043a775a3a2735371a451543132a043a7a273a34143a7a4716371 3 7 (55861337368629) box27686_28_gram2505 box27686_28_gram2506
private theorem box27686_28_gram2504_checked : box27686_28_gram2504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2502_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2504_run box27686_28_gram2504_left_eq box27686_28_gram2504_right_eq box27686_28_gram2505_checked box27686_28_gram2506_checked

def box27686_28_gram2502 : Tree 12 := .split 2 0xa0513210 1 7 (-103107932132076) box27686_28_gram2503 box27686_28_gram2504
private theorem box27686_28_gram2502_checked : box27686_28_gram2502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2501_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2502_run box27686_28_gram2502_left_eq box27686_28_gram2502_right_eq box27686_28_gram2503_checked box27686_28_gram2504_checked

private def box27686_28_gram2507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2501_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram2507_run0 : Option (Grid 12) := box27686_28_gram2507_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2507_run0_eq : (box27686_28_gram2501_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram2507_run0 := by decide +kernel

private theorem box27686_28_gram2507_run : box27686_28_gram2501_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram2507_run0 :=
  box27686_28_gram2507_run0_eq

def box27686_28_gram2507 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram2507_checked : box27686_28_gram2507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2501_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2507_run (by decide +kernel)

def box27686_28_gram2501 : Tree 12 := .split 3 0x507370319240 1 10 (180402663863130) box27686_28_gram2502 box27686_28_gram2507
private theorem box27686_28_gram2501_checked : box27686_28_gram2501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2491_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2501_run box27686_28_gram2501_left_eq box27686_28_gram2501_right_eq box27686_28_gram2502_checked box27686_28_gram2507_checked

def box27686_28_gram2491 : Tree 12 := .split 1 0x75a3 3 7 (44479290965040) box27686_28_gram2492 box27686_28_gram2501
theorem box27686_28_gram2491_checked : box27686_28_gram2491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2490_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2491_run box27686_28_gram2491_left_eq box27686_28_gram2491_right_eq box27686_28_gram2492_checked box27686_28_gram2501_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
