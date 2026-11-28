module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.Bounds

/-! # Gram checks for row 27823 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram22_left.bind (run row27823Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box27823_14_gram23_run0 : Option (Grid 12) := box27823_14_gram23_run0Rows.map Grid.ofRows
private theorem box27823_14_gram23_run0_eq : (box27823_14_gram22_left.bind (run row27823Orientation.signs 1 0x21b5)) = box27823_14_gram23_run0 := by decide +kernel

private theorem box27823_14_gram23_run : box27823_14_gram22_left.bind (run row27823Orientation.signs 1 0x21b5) = box27823_14_gram23_run0 :=
  box27823_14_gram23_run0_eq

private def box27823_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram23_run0 0 0 3 11 (-62301049663311) false).map Grid.toRows)
private def box27823_14_gram23_left : Option (Grid 12) := box27823_14_gram23_leftRows.map Grid.ofRows
private theorem box27823_14_gram23_left_eq : splitChild? row27823Orientation.signs box27823_14_gram23_run0 0 0 3 11 (-62301049663311) false = box27823_14_gram23_left := by decide +kernel

private def box27823_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram23_run0 0 0 3 11 (-62301049663311) true).map Grid.toRows)
private def box27823_14_gram23_right : Option (Grid 12) := box27823_14_gram23_rightRows.map Grid.ofRows
private theorem box27823_14_gram23_right_eq : splitChild? row27823Orientation.signs box27823_14_gram23_run0 0 0 3 11 (-62301049663311) true = box27823_14_gram23_right := by decide +kernel

private theorem box27823_14_gram24_run : box27823_14_gram23_left.bind (run row27823Orientation.signs 0 0x0) = box27823_14_gram23_left :=
  run_from_zero row27823Orientation.signs 0 box27823_14_gram23_left

private def box27823_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram23_left 0 0 1 11 (76148034573042) false).map Grid.toRows)
private def box27823_14_gram24_left : Option (Grid 12) := box27823_14_gram24_leftRows.map Grid.ofRows
private theorem box27823_14_gram24_left_eq : splitChild? row27823Orientation.signs box27823_14_gram23_left 0 0 1 11 (76148034573042) false = box27823_14_gram24_left := by decide +kernel

private def box27823_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram23_left 0 0 1 11 (76148034573042) true).map Grid.toRows)
private def box27823_14_gram24_right : Option (Grid 12) := box27823_14_gram24_rightRows.map Grid.ofRows
private theorem box27823_14_gram24_right_eq : splitChild? row27823Orientation.signs box27823_14_gram23_left 0 0 1 11 (76148034573042) true = box27823_14_gram24_right := by decide +kernel

private def box27823_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram24_left.bind (run row27823Orientation.signs 19 0x502121b03210b251b051502121b0b051502121b0b251b051502121b0b051502121b0b251b031))).map Grid.toRows)
private def box27823_14_gram25_run0 : Option (Grid 12) := box27823_14_gram25_run0Rows.map Grid.ofRows
private theorem box27823_14_gram25_run0_eq : (box27823_14_gram24_left.bind (run row27823Orientation.signs 19 0x502121b03210b251b051502121b0b051502121b0b251b051502121b0b051502121b0b251b031)) = box27823_14_gram25_run0 := by decide +kernel

private theorem box27823_14_gram25_run : box27823_14_gram24_left.bind (run row27823Orientation.signs 19 0x502121b03210b251b051502121b0b051502121b0b251b051502121b0b051502121b0b251b031) = box27823_14_gram25_run0 :=
  box27823_14_gram25_run0_eq

private def box27823_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram25_run0 0 0 3 11 (-79062393365612) false).map Grid.toRows)
private def box27823_14_gram25_left : Option (Grid 12) := box27823_14_gram25_leftRows.map Grid.ofRows
private theorem box27823_14_gram25_left_eq : splitChild? row27823Orientation.signs box27823_14_gram25_run0 0 0 3 11 (-79062393365612) false = box27823_14_gram25_left := by decide +kernel

private def box27823_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram25_run0 0 0 3 11 (-79062393365612) true).map Grid.toRows)
private def box27823_14_gram25_right : Option (Grid 12) := box27823_14_gram25_rightRows.map Grid.ofRows
private theorem box27823_14_gram25_right_eq : splitChild? row27823Orientation.signs box27823_14_gram25_run0 0 0 3 11 (-79062393365612) true = box27823_14_gram25_right := by decide +kernel

private def box27823_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram25_left.bind (run row27823Orientation.signs 5 0x73b891b898b381b3b753))).map Grid.toRows)
private def box27823_14_gram26_run0 : Option (Grid 12) := box27823_14_gram26_run0Rows.map Grid.ofRows
private theorem box27823_14_gram26_run0_eq : (box27823_14_gram25_left.bind (run row27823Orientation.signs 5 0x73b891b898b381b3b753)) = box27823_14_gram26_run0 := by decide +kernel

private theorem box27823_14_gram26_run : box27823_14_gram25_left.bind (run row27823Orientation.signs 5 0x73b891b898b381b3b753) = box27823_14_gram26_run0 :=
  box27823_14_gram26_run0_eq

private def box27823_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram26_run0 0 0 1 11 (61490112663009) false).map Grid.toRows)
private def box27823_14_gram26_left : Option (Grid 12) := box27823_14_gram26_leftRows.map Grid.ofRows
private theorem box27823_14_gram26_left_eq : splitChild? row27823Orientation.signs box27823_14_gram26_run0 0 0 1 11 (61490112663009) false = box27823_14_gram26_left := by decide +kernel

private def box27823_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram26_run0 0 0 1 11 (61490112663009) true).map Grid.toRows)
private def box27823_14_gram26_right : Option (Grid 12) := box27823_14_gram26_rightRows.map Grid.ofRows
private theorem box27823_14_gram26_right_eq : splitChild? row27823Orientation.signs box27823_14_gram26_run0 0 0 1 11 (61490112663009) true = box27823_14_gram26_right := by decide +kernel

private def box27823_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram26_left.bind (run row27823Orientation.signs 32 0xba53a54354b2a3b243b2b4a2a582ba72ba42b73285b154b143b182b142b132b1a2818261b2514251b231532161b021b0b4907320b410b310b2105210321073b8a18661b521b570b5a19482b391b381b390b365b260b2a372b752b152615254b152b132b150b1b251b051b231b031))).map Grid.toRows)
private def box27823_14_gram27_run0 : Option (Grid 12) := box27823_14_gram27_run0Rows.map Grid.ofRows
private theorem box27823_14_gram27_run0_eq : (box27823_14_gram26_left.bind (run row27823Orientation.signs 32 0xba53a54354b2a3b243b2b4a2a582ba72ba42b73285b154b143b182b142b132b1a2818261b2514251b231532161b021b0b4907320b410b310b2105210321073b8a18661b521b570b5a19482b391b381b390b365b260b2a372b752b152615254b152b132b150b1b251b051b231b031)) = box27823_14_gram27_run0 := by decide +kernel

private def box27823_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram27_run0.bind (run row27823Orientation.signs 23 0xba53a54354b2a3b243b2b4a2a582ba72ba42b73285b154b143b182b142b132b1a2818261b2514251b231532161b0))).map Grid.toRows)
private def box27823_14_gram27_run32 : Option (Grid 12) := box27823_14_gram27_run32Rows.map Grid.ofRows
private theorem box27823_14_gram27_run32_eq : (box27823_14_gram27_run0.bind (run row27823Orientation.signs 23 0xba53a54354b2a3b243b2b4a2a582ba72ba42b73285b154b143b182b142b132b1a2818261b2514251b231532161b0)) = box27823_14_gram27_run32 := by decide +kernel

private theorem box27823_14_gram27_run : box27823_14_gram26_left.bind (run row27823Orientation.signs 55 0xba53a54354b2a3b243b2b4a2a582ba72ba42b73285b154b143b182b142b132b1a2818261b2514251b231532161b021b0b4907320b410b310b2105210321073b8a18661b521b570b5a19482b391b381b390b365b260b2a372b752b152615254b152b132b150b1b251b051b231b031) = box27823_14_gram27_run32 :=
  run_from_eq row27823Orientation.signs 32 23 0xba53a54354b2a3b243b2b4a2a582ba72ba42b73285b154b143b182b142b132b1a2818261b2514251b231532161b021b0b4907320b410b310b2105210321073b8a18661b521b570b5a19482b391b381b390b365b260b2a372b752b152615254b152b132b150b1b251b051b231b031 box27823_14_gram27_run0_eq (box27823_14_gram27_run32_eq)

def box27823_14_gram27 : Tree 12 := .close 55 0xba53a54354b2a3b243b2b4a2a582ba72ba42b73285b154b143b182b142b132b1a2818261b2514251b231532161b021b0b4907320b410b310b2105210321073b8a18661b521b570b5a19482b391b381b390b365b260b2a372b752b152615254b152b132b150b1b251b051b231b031
private theorem box27823_14_gram27_checked : box27823_14_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram27_run (by decide +kernel)

private def box27823_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram26_right.bind (run row27823Orientation.signs 10 0x21b03210a2b381b384b1a3b1ba81b251b03121b0))).map Grid.toRows)
private def box27823_14_gram28_run0 : Option (Grid 12) := box27823_14_gram28_run0Rows.map Grid.ofRows
private theorem box27823_14_gram28_run0_eq : (box27823_14_gram26_right.bind (run row27823Orientation.signs 10 0x21b03210a2b381b384b1a3b1ba81b251b03121b0)) = box27823_14_gram28_run0 := by decide +kernel

private theorem box27823_14_gram28_run : box27823_14_gram26_right.bind (run row27823Orientation.signs 10 0x21b03210a2b381b384b1a3b1ba81b251b03121b0) = box27823_14_gram28_run0 :=
  box27823_14_gram28_run0_eq

private def box27823_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram28_run0 0 0 3 11 (-87443065216762) false).map Grid.toRows)
private def box27823_14_gram28_left : Option (Grid 12) := box27823_14_gram28_leftRows.map Grid.ofRows
private theorem box27823_14_gram28_left_eq : splitChild? row27823Orientation.signs box27823_14_gram28_run0 0 0 3 11 (-87443065216762) false = box27823_14_gram28_left := by decide +kernel

private def box27823_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram28_run0 0 0 3 11 (-87443065216762) true).map Grid.toRows)
private def box27823_14_gram28_right : Option (Grid 12) := box27823_14_gram28_rightRows.map Grid.ofRows
private theorem box27823_14_gram28_right_eq : splitChild? row27823Orientation.signs box27823_14_gram28_run0 0 0 3 11 (-87443065216762) true = box27823_14_gram28_right := by decide +kernel

private def box27823_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram28_left.bind (run row27823Orientation.signs 18 0xa094a06260b1a981a2814031a82161a8a1848493819382b1439161b8a19498b391b381b3))).map Grid.toRows)
private def box27823_14_gram29_run0 : Option (Grid 12) := box27823_14_gram29_run0Rows.map Grid.ofRows
private theorem box27823_14_gram29_run0_eq : (box27823_14_gram28_left.bind (run row27823Orientation.signs 18 0xa094a06260b1a981a2814031a82161a8a1848493819382b1439161b8a19498b391b381b3)) = box27823_14_gram29_run0 := by decide +kernel

private theorem box27823_14_gram29_run : box27823_14_gram28_left.bind (run row27823Orientation.signs 18 0xa094a06260b1a981a2814031a82161a8a1848493819382b1439161b8a19498b391b381b3) = box27823_14_gram29_run0 :=
  box27823_14_gram29_run0_eq

def box27823_14_gram29 : Tree 12 := .close 18 0xa094a06260b1a981a2814031a82161a8a1848493819382b1439161b8a19498b391b381b3
private theorem box27823_14_gram29_checked : box27823_14_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram29_run (by decide +kernel)

private def box27823_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram28_right.bind (run row27823Orientation.signs 32 0xa094a9b3ba83a983a362a062a9414031632161b0321063b9a3b4a2b3b4939653605365b2a3b260b2a18282b132b14391ba81b251903121306320b2105210a3b863b861b895b3a2b391b381b3a182a372605253b182b132b150b1b231b031))).map Grid.toRows)
private def box27823_14_gram30_run0 : Option (Grid 12) := box27823_14_gram30_run0Rows.map Grid.ofRows
private theorem box27823_14_gram30_run0_eq : (box27823_14_gram28_right.bind (run row27823Orientation.signs 32 0xa094a9b3ba83a983a362a062a9414031632161b0321063b9a3b4a2b3b4939653605365b2a3b260b2a18282b132b14391ba81b251903121306320b2105210a3b863b861b895b3a2b391b381b3a182a372605253b182b132b150b1b231b031)) = box27823_14_gram30_run0 := by decide +kernel

private def box27823_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram30_run0.bind (run row27823Orientation.signs 15 0xa094a9b3ba83a983a362a062a9414031632161b0321063b9a3b4a2b3b493))).map Grid.toRows)
private def box27823_14_gram30_run32 : Option (Grid 12) := box27823_14_gram30_run32Rows.map Grid.ofRows
private theorem box27823_14_gram30_run32_eq : (box27823_14_gram30_run0.bind (run row27823Orientation.signs 15 0xa094a9b3ba83a983a362a062a9414031632161b0321063b9a3b4a2b3b493)) = box27823_14_gram30_run32 := by decide +kernel

private theorem box27823_14_gram30_run : box27823_14_gram28_right.bind (run row27823Orientation.signs 47 0xa094a9b3ba83a983a362a062a9414031632161b0321063b9a3b4a2b3b4939653605365b2a3b260b2a18282b132b14391ba81b251903121306320b2105210a3b863b861b895b3a2b391b381b3a182a372605253b182b132b150b1b231b031) = box27823_14_gram30_run32 :=
  run_from_eq row27823Orientation.signs 32 15 0xa094a9b3ba83a983a362a062a9414031632161b0321063b9a3b4a2b3b4939653605365b2a3b260b2a18282b132b14391ba81b251903121306320b2105210a3b863b861b895b3a2b391b381b3a182a372605253b182b132b150b1b231b031 box27823_14_gram30_run0_eq (box27823_14_gram30_run32_eq)

def box27823_14_gram30 : Tree 12 := .close 47 0xa094a9b3ba83a983a362a062a9414031632161b0321063b9a3b4a2b3b4939653605365b2a3b260b2a18282b132b14391ba81b251903121306320b2105210a3b863b861b895b3a2b391b381b3a182a372605253b182b132b150b1b231b031
private theorem box27823_14_gram30_checked : box27823_14_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram30_run (by decide +kernel)

def box27823_14_gram28 : Tree 12 := .split 10 0x21b03210a2b381b384b1a3b1ba81b251b03121b0 3 11 (-87443065216762) box27823_14_gram29 box27823_14_gram30
private theorem box27823_14_gram28_checked : box27823_14_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram28_run box27823_14_gram28_left_eq box27823_14_gram28_right_eq box27823_14_gram29_checked box27823_14_gram30_checked

def box27823_14_gram26 : Tree 12 := .split 5 0x73b891b898b381b3b753 1 11 (61490112663009) box27823_14_gram27 box27823_14_gram28
private theorem box27823_14_gram26_checked : box27823_14_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram26_run box27823_14_gram26_left_eq box27823_14_gram26_right_eq box27823_14_gram27_checked box27823_14_gram28_checked

private def box27823_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram25_right.bind (run row27823Orientation.signs 32 0x92419231423143502130321042ba42a6a2b391b3ba63b26363b2a3727352b15254b152b132b1b4816481a2818261b251b231632161b0849021306320321084b9a3b863b891b898b382b381b321b380b360b2b152615232b1b231b031))).map Grid.toRows)
private def box27823_14_gram31_run0 : Option (Grid 12) := box27823_14_gram31_run0Rows.map Grid.ofRows
private theorem box27823_14_gram31_run0_eq : (box27823_14_gram25_right.bind (run row27823Orientation.signs 32 0x92419231423143502130321042ba42a6a2b391b3ba63b26363b2a3727352b15254b152b132b1b4816481a2818261b251b231632161b0849021306320321084b9a3b863b891b898b382b381b321b380b360b2b152615232b1b231b031)) = box27823_14_gram31_run0 := by decide +kernel

private def box27823_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram31_run0.bind (run row27823Orientation.signs 14 0x92419231423143502130321042ba42a6a2b391b3ba63b26363b2a372))).map Grid.toRows)
private def box27823_14_gram31_run32 : Option (Grid 12) := box27823_14_gram31_run32Rows.map Grid.ofRows
private theorem box27823_14_gram31_run32_eq : (box27823_14_gram31_run0.bind (run row27823Orientation.signs 14 0x92419231423143502130321042ba42a6a2b391b3ba63b26363b2a372)) = box27823_14_gram31_run32 := by decide +kernel

private theorem box27823_14_gram31_run : box27823_14_gram25_right.bind (run row27823Orientation.signs 46 0x92419231423143502130321042ba42a6a2b391b3ba63b26363b2a3727352b15254b152b132b1b4816481a2818261b251b231632161b0849021306320321084b9a3b863b891b898b382b381b321b380b360b2b152615232b1b231b031) = box27823_14_gram31_run32 :=
  run_from_eq row27823Orientation.signs 32 14 0x92419231423143502130321042ba42a6a2b391b3ba63b26363b2a3727352b15254b152b132b1b4816481a2818261b251b231632161b0849021306320321084b9a3b863b891b898b382b381b321b380b360b2b152615232b1b231b031 box27823_14_gram31_run0_eq (box27823_14_gram31_run32_eq)

def box27823_14_gram31 : Tree 12 := .close 46 0x92419231423143502130321042ba42a6a2b391b3ba63b26363b2a3727352b15254b152b132b1b4816481a2818261b251b231632161b0849021306320321084b9a3b863b891b898b382b381b321b380b360b2b152615232b1b231b031
private theorem box27823_14_gram31_checked : box27823_14_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram31_run (by decide +kernel)

def box27823_14_gram25 : Tree 12 := .split 19 0x502121b03210b251b051502121b0b051502121b0b251b051502121b0b051502121b0b251b031 3 11 (-79062393365612) box27823_14_gram26 box27823_14_gram31
private theorem box27823_14_gram25_checked : box27823_14_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram25_run box27823_14_gram25_left_eq box27823_14_gram25_right_eq box27823_14_gram26_checked box27823_14_gram31_checked

private def box27823_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041))).map Grid.toRows)
private def box27823_14_gram32_run0 : Option (Grid 12) := box27823_14_gram32_run0Rows.map Grid.ofRows
private theorem box27823_14_gram32_run0_eq : (box27823_14_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041)) = box27823_14_gram32_run0 := by decide +kernel

private theorem box27823_14_gram32_run : box27823_14_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041) = box27823_14_gram32_run0 :=
  box27823_14_gram32_run0_eq

private def box27823_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram32_run0 0 0 3 11 (-79062393365612) false).map Grid.toRows)
private def box27823_14_gram32_left : Option (Grid 12) := box27823_14_gram32_leftRows.map Grid.ofRows
private theorem box27823_14_gram32_left_eq : splitChild? row27823Orientation.signs box27823_14_gram32_run0 0 0 3 11 (-79062393365612) false = box27823_14_gram32_left := by decide +kernel

private def box27823_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram32_run0 0 0 3 11 (-79062393365612) true).map Grid.toRows)
private def box27823_14_gram32_right : Option (Grid 12) := box27823_14_gram32_rightRows.map Grid.ofRows
private theorem box27823_14_gram32_right_eq : splitChild? row27823Orientation.signs box27823_14_gram32_run0 0 0 3 11 (-79062393365612) true = box27823_14_gram32_right := by decide +kernel

private theorem box27823_14_gram33_run : box27823_14_gram32_left.bind (run row27823Orientation.signs 0 0x0) = box27823_14_gram32_left :=
  run_from_zero row27823Orientation.signs 0 box27823_14_gram32_left

private def box27823_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram32_left 0 0 1 11 (90805956483075) false).map Grid.toRows)
private def box27823_14_gram33_left : Option (Grid 12) := box27823_14_gram33_leftRows.map Grid.ofRows
private theorem box27823_14_gram33_left_eq : splitChild? row27823Orientation.signs box27823_14_gram32_left 0 0 1 11 (90805956483075) false = box27823_14_gram33_left := by decide +kernel

private def box27823_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram32_left 0 0 1 11 (90805956483075) true).map Grid.toRows)
private def box27823_14_gram33_right : Option (Grid 12) := box27823_14_gram33_rightRows.map Grid.ofRows
private theorem box27823_14_gram33_right_eq : splitChild? row27823Orientation.signs box27823_14_gram32_left 0 0 1 11 (90805956483075) true = box27823_14_gram33_right := by decide +kernel

private def box27823_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram33_left.bind (run row27823Orientation.signs 4 0x9140859384b153b1))).map Grid.toRows)
private def box27823_14_gram34_run0 : Option (Grid 12) := box27823_14_gram34_run0Rows.map Grid.ofRows
private theorem box27823_14_gram34_run0_eq : (box27823_14_gram33_left.bind (run row27823Orientation.signs 4 0x9140859384b153b1)) = box27823_14_gram34_run0 := by decide +kernel

private theorem box27823_14_gram34_run : box27823_14_gram33_left.bind (run row27823Orientation.signs 4 0x9140859384b153b1) = box27823_14_gram34_run0 :=
  box27823_14_gram34_run0_eq

private def box27823_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram34_run0 0 0 3 11 (-87443065216762) false).map Grid.toRows)
private def box27823_14_gram34_left : Option (Grid 12) := box27823_14_gram34_leftRows.map Grid.ofRows
private theorem box27823_14_gram34_left_eq : splitChild? row27823Orientation.signs box27823_14_gram34_run0 0 0 3 11 (-87443065216762) false = box27823_14_gram34_left := by decide +kernel

private def box27823_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram34_run0 0 0 3 11 (-87443065216762) true).map Grid.toRows)
private def box27823_14_gram34_right : Option (Grid 12) := box27823_14_gram34_rightRows.map Grid.ofRows
private theorem box27823_14_gram34_right_eq : splitChild? row27823Orientation.signs box27823_14_gram34_run0 0 0 3 11 (-87443065216762) true = box27823_14_gram34_right := by decide +kernel

private def box27823_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram34_left.bind (run row27823Orientation.signs 32 0xb1929142b2a1924142b021b0b24042ba92b6b2a6b0a4a194a9b39253a062a352a5b160b1a28182a0ba2061a85287a394a194a094a372a06282a1a981ba21a2b0a194a094a06282b160b1a981a2814231321061a8a184849381938091ba819031403121b073b861b898b395b385b391b381b380b3b493b753b25353b143b1b031))).map Grid.toRows)
private def box27823_14_gram35_run0 : Option (Grid 12) := box27823_14_gram35_run0Rows.map Grid.ofRows
private theorem box27823_14_gram35_run0_eq : (box27823_14_gram34_left.bind (run row27823Orientation.signs 32 0xb1929142b2a1924142b021b0b24042ba92b6b2a6b0a4a194a9b39253a062a352a5b160b1a28182a0ba2061a85287a394a194a094a372a06282a1a981ba21a2b0a194a094a06282b160b1a981a2814231321061a8a184849381938091ba819031403121b073b861b898b395b385b391b381b380b3b493b753b25353b143b1b031)) = box27823_14_gram35_run0 := by decide +kernel

private def box27823_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram35_run0.bind (run row27823Orientation.signs 32 0xb1929142b2a1924142b021b0b24042ba92b6b2a6b0a4a194a9b39253a062a352a5b160b1a28182a0ba2061a85287a394a194a094a372a06282a1a981ba21a2b0))).map Grid.toRows)
private def box27823_14_gram35_run32 : Option (Grid 12) := box27823_14_gram35_run32Rows.map Grid.ofRows
private theorem box27823_14_gram35_run32_eq : (box27823_14_gram35_run0.bind (run row27823Orientation.signs 32 0xb1929142b2a1924142b021b0b24042ba92b6b2a6b0a4a194a9b39253a062a352a5b160b1a28182a0ba2061a85287a394a194a094a372a06282a1a981ba21a2b0)) = box27823_14_gram35_run32 := by decide +kernel

private theorem box27823_14_gram35_run : box27823_14_gram34_left.bind (run row27823Orientation.signs 64 0xb1929142b2a1924142b021b0b24042ba92b6b2a6b0a4a194a9b39253a062a352a5b160b1a28182a0ba2061a85287a394a194a094a372a06282a1a981ba21a2b0a194a094a06282b160b1a981a2814231321061a8a184849381938091ba819031403121b073b861b898b395b385b391b381b380b3b493b753b25353b143b1b031) = box27823_14_gram35_run32 :=
  run_from_eq row27823Orientation.signs 32 32 0xb1929142b2a1924142b021b0b24042ba92b6b2a6b0a4a194a9b39253a062a352a5b160b1a28182a0ba2061a85287a394a194a094a372a06282a1a981ba21a2b0a194a094a06282b160b1a981a2814231321061a8a184849381938091ba819031403121b073b861b898b395b385b391b381b380b3b493b753b25353b143b1b031 box27823_14_gram35_run0_eq (box27823_14_gram35_run32_eq)

def box27823_14_gram35 : Tree 12 := .close 64 0xb1929142b2a1924142b021b0b24042ba92b6b2a6b0a4a194a9b39253a062a352a5b160b1a28182a0ba2061a85287a394a194a094a372a06282a1a981ba21a2b0a194a094a06282b160b1a981a2814231321061a8a184849381938091ba819031403121b073b861b898b395b385b391b381b380b3b493b753b25353b143b1b031
private theorem box27823_14_gram35_checked : box27823_14_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram35_run (by decide +kernel)

private def box27823_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram34_right.bind (run row27823Orientation.signs 32 0xa253a372a253a372a253a3723210a5b332b1a281b25121b073b8a3b4b493b75382b14391ba818271b25121b073b871b5b78598b385b391b381b3b25353b1b031))).map Grid.toRows)
private def box27823_14_gram36_run0 : Option (Grid 12) := box27823_14_gram36_run0Rows.map Grid.ofRows
private theorem box27823_14_gram36_run0_eq : (box27823_14_gram34_right.bind (run row27823Orientation.signs 32 0xa253a372a253a372a253a3723210a5b332b1a281b25121b073b8a3b4b493b75382b14391ba818271b25121b073b871b5b78598b385b391b381b3b25353b1b031)) = box27823_14_gram36_run0 := by decide +kernel

private theorem box27823_14_gram36_run : box27823_14_gram34_right.bind (run row27823Orientation.signs 32 0xa253a372a253a372a253a3723210a5b332b1a281b25121b073b8a3b4b493b75382b14391ba818271b25121b073b871b5b78598b385b391b381b3b25353b1b031) = box27823_14_gram36_run0 :=
  box27823_14_gram36_run0_eq

private def box27823_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram36_run0 0 0 1 11 (83476995528058) false).map Grid.toRows)
private def box27823_14_gram36_left : Option (Grid 12) := box27823_14_gram36_leftRows.map Grid.ofRows
private theorem box27823_14_gram36_left_eq : splitChild? row27823Orientation.signs box27823_14_gram36_run0 0 0 1 11 (83476995528058) false = box27823_14_gram36_left := by decide +kernel

private def box27823_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram36_run0 0 0 1 11 (83476995528058) true).map Grid.toRows)
private def box27823_14_gram36_right : Option (Grid 12) := box27823_14_gram36_rightRows.map Grid.ofRows
private theorem box27823_14_gram36_right_eq : splitChild? row27823Orientation.signs box27823_14_gram36_run0 0 0 1 11 (83476995528058) true = box27823_14_gram36_right := by decide +kernel

private def box27823_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram36_left.bind (run row27823Orientation.signs 22 0xa1848493a18282b182a14391a281a82121b0b210a184a2b391b381b38493a37243b182b132b1b251b03121b0))).map Grid.toRows)
private def box27823_14_gram37_run0 : Option (Grid 12) := box27823_14_gram37_run0Rows.map Grid.ofRows
private theorem box27823_14_gram37_run0_eq : (box27823_14_gram36_left.bind (run row27823Orientation.signs 22 0xa1848493a18282b182a14391a281a82121b0b210a184a2b391b381b38493a37243b182b132b1b251b03121b0)) = box27823_14_gram37_run0 := by decide +kernel

private theorem box27823_14_gram37_run : box27823_14_gram36_left.bind (run row27823Orientation.signs 22 0xa1848493a18282b182a14391a281a82121b0b210a184a2b391b381b38493a37243b182b132b1b251b03121b0) = box27823_14_gram37_run0 :=
  box27823_14_gram37_run0_eq

def box27823_14_gram37 : Tree 12 := .close 22 0xa1848493a18282b182a14391a281a82121b0b210a184a2b391b381b38493a37243b182b132b1b251b03121b0
private theorem box27823_14_gram37_checked : box27823_14_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram37_run (by decide +kernel)

private def box27823_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram36_right.bind (run row27823Orientation.signs 32 0xb420b21042ba21a7b2a671b5b785b0a4a194a9b3b493a182a062a352a5b185b1a3b182b160b182a14391ba81a981b781a28142314031ba2161b021b0325061b871b5b785a3b4a18485b391b381b3b493849384b153b143b182b150b1ba81b031))).map Grid.toRows)
private def box27823_14_gram38_run0 : Option (Grid 12) := box27823_14_gram38_run0Rows.map Grid.ofRows
private theorem box27823_14_gram38_run0_eq : (box27823_14_gram36_right.bind (run row27823Orientation.signs 32 0xb420b21042ba21a7b2a671b5b785b0a4a194a9b3b493a182a062a352a5b185b1a3b182b160b182a14391ba81a981b781a28142314031ba2161b021b0325061b871b5b785a3b4a18485b391b381b3b493849384b153b143b182b150b1ba81b031)) = box27823_14_gram38_run0 := by decide +kernel

private def box27823_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram38_run0.bind (run row27823Orientation.signs 16 0xb420b21042ba21a7b2a671b5b785b0a4a194a9b3b493a182a062a352a5b185b1))).map Grid.toRows)
private def box27823_14_gram38_run32 : Option (Grid 12) := box27823_14_gram38_run32Rows.map Grid.ofRows
private theorem box27823_14_gram38_run32_eq : (box27823_14_gram38_run0.bind (run row27823Orientation.signs 16 0xb420b21042ba21a7b2a671b5b785b0a4a194a9b3b493a182a062a352a5b185b1)) = box27823_14_gram38_run32 := by decide +kernel

private theorem box27823_14_gram38_run : box27823_14_gram36_right.bind (run row27823Orientation.signs 48 0xb420b21042ba21a7b2a671b5b785b0a4a194a9b3b493a182a062a352a5b185b1a3b182b160b182a14391ba81a981b781a28142314031ba2161b021b0325061b871b5b785a3b4a18485b391b381b3b493849384b153b143b182b150b1ba81b031) = box27823_14_gram38_run32 :=
  run_from_eq row27823Orientation.signs 32 16 0xb420b21042ba21a7b2a671b5b785b0a4a194a9b3b493a182a062a352a5b185b1a3b182b160b182a14391ba81a981b781a28142314031ba2161b021b0325061b871b5b785a3b4a18485b391b381b3b493849384b153b143b182b150b1ba81b031 box27823_14_gram38_run0_eq (box27823_14_gram38_run32_eq)

def box27823_14_gram38 : Tree 12 := .close 48 0xb420b21042ba21a7b2a671b5b785b0a4a194a9b3b493a182a062a352a5b185b1a3b182b160b182a14391ba81a981b781a28142314031ba2161b021b0325061b871b5b785a3b4a18485b391b381b3b493849384b153b143b182b150b1ba81b031
private theorem box27823_14_gram38_checked : box27823_14_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram38_run (by decide +kernel)

def box27823_14_gram36 : Tree 12 := .split 32 0xa253a372a253a372a253a3723210a5b332b1a281b25121b073b8a3b4b493b75382b14391ba818271b25121b073b871b5b78598b385b391b381b3b25353b1b031 1 11 (83476995528058) box27823_14_gram37 box27823_14_gram38
private theorem box27823_14_gram36_checked : box27823_14_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram36_run box27823_14_gram36_left_eq box27823_14_gram36_right_eq box27823_14_gram37_checked box27823_14_gram38_checked

def box27823_14_gram34 : Tree 12 := .split 4 0x9140859384b153b1 3 11 (-87443065216762) box27823_14_gram35 box27823_14_gram36
private theorem box27823_14_gram34_checked : box27823_14_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram34_run box27823_14_gram34_left_eq box27823_14_gram34_right_eq box27823_14_gram35_checked box27823_14_gram36_checked

private def box27823_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram33_right.bind (run row27823Orientation.signs 9 0xa0419140a184a1b8849384b143b1ba81b041))).map Grid.toRows)
private def box27823_14_gram39_run0 : Option (Grid 12) := box27823_14_gram39_run0Rows.map Grid.ofRows
private theorem box27823_14_gram39_run0_eq : (box27823_14_gram33_right.bind (run row27823Orientation.signs 9 0xa0419140a184a1b8849384b143b1ba81b041)) = box27823_14_gram39_run0 := by decide +kernel

private theorem box27823_14_gram39_run : box27823_14_gram33_right.bind (run row27823Orientation.signs 9 0xa0419140a184a1b8849384b143b1ba81b041) = box27823_14_gram39_run0 :=
  box27823_14_gram39_run0_eq

private def box27823_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram39_run0 0 0 3 11 (-87443065216762) false).map Grid.toRows)
private def box27823_14_gram39_left : Option (Grid 12) := box27823_14_gram39_leftRows.map Grid.ofRows
private theorem box27823_14_gram39_left_eq : splitChild? row27823Orientation.signs box27823_14_gram39_run0 0 0 3 11 (-87443065216762) false = box27823_14_gram39_left := by decide +kernel

private def box27823_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram39_run0 0 0 3 11 (-87443065216762) true).map Grid.toRows)
private def box27823_14_gram39_right : Option (Grid 12) := box27823_14_gram39_rightRows.map Grid.ofRows
private theorem box27823_14_gram39_right_eq : splitChild? row27823Orientation.signs box27823_14_gram39_run0 0 0 3 11 (-87443065216762) true = box27823_14_gram39_right := by decide +kernel

private def box27823_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram39_left.bind (run row27823Orientation.signs 29 0x61b3a2b063b9b253a0629681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091403198b391b380b3b493b25343b150b1b031))).map Grid.toRows)
private def box27823_14_gram40_run0 : Option (Grid 12) := box27823_14_gram40_run0Rows.map Grid.ofRows
private theorem box27823_14_gram40_run0_eq : (box27823_14_gram39_left.bind (run row27823Orientation.signs 29 0x61b3a2b063b9b253a0629681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091403198b391b380b3b493b25343b150b1b031)) = box27823_14_gram40_run0 := by decide +kernel

private theorem box27823_14_gram40_run : box27823_14_gram39_left.bind (run row27823Orientation.signs 29 0x61b3a2b063b9b253a0629681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091403198b391b380b3b493b25343b150b1b031) = box27823_14_gram40_run0 :=
  box27823_14_gram40_run0_eq

private def box27823_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram40_run0 0 0 1 11 (98134917438092) false).map Grid.toRows)
private def box27823_14_gram40_left : Option (Grid 12) := box27823_14_gram40_leftRows.map Grid.ofRows
private theorem box27823_14_gram40_left_eq : splitChild? row27823Orientation.signs box27823_14_gram40_run0 0 0 1 11 (98134917438092) false = box27823_14_gram40_left := by decide +kernel

private def box27823_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram40_run0 0 0 1 11 (98134917438092) true).map Grid.toRows)
private def box27823_14_gram40_right : Option (Grid 12) := box27823_14_gram40_rightRows.map Grid.ofRows
private theorem box27823_14_gram40_right_eq : splitChild? row27823Orientation.signs box27823_14_gram40_run0 0 0 1 11 (98134917438092) true = box27823_14_gram40_right := by decide +kernel

private def box27823_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram40_left.bind (run row27823Orientation.signs 18 0xba40ba20b42042ba42a6a094a062ba81a981a2b042b0421081b3b253a06253b160b1b031))).map Grid.toRows)
private def box27823_14_gram41_run0 : Option (Grid 12) := box27823_14_gram41_run0Rows.map Grid.ofRows
private theorem box27823_14_gram41_run0_eq : (box27823_14_gram40_left.bind (run row27823Orientation.signs 18 0xba40ba20b42042ba42a6a094a062ba81a981a2b042b0421081b3b253a06253b160b1b031)) = box27823_14_gram41_run0 := by decide +kernel

private theorem box27823_14_gram41_run : box27823_14_gram40_left.bind (run row27823Orientation.signs 18 0xba40ba20b42042ba42a6a094a062ba81a981a2b042b0421081b3b253a06253b160b1b031) = box27823_14_gram41_run0 :=
  box27823_14_gram41_run0_eq

def box27823_14_gram41 : Tree 12 := .close 18 0xba40ba20b42042ba42a6a094a062ba81a981a2b042b0421081b3b253a06253b160b1b031
private theorem box27823_14_gram41_checked : box27823_14_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram41_run (by decide +kernel)

private def box27823_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram40_right.bind (run row27823Orientation.signs 14 0xba20b21021a771b5b0a4b493a0b2a06243b160b1ba81b781b041b031))).map Grid.toRows)
private def box27823_14_gram42_run0 : Option (Grid 12) := box27823_14_gram42_run0Rows.map Grid.ofRows
private theorem box27823_14_gram42_run0_eq : (box27823_14_gram40_right.bind (run row27823Orientation.signs 14 0xba20b21021a771b5b0a4b493a0b2a06243b160b1ba81b781b041b031)) = box27823_14_gram42_run0 := by decide +kernel

private theorem box27823_14_gram42_run : box27823_14_gram40_right.bind (run row27823Orientation.signs 14 0xba20b21021a771b5b0a4b493a0b2a06243b160b1ba81b781b041b031) = box27823_14_gram42_run0 :=
  box27823_14_gram42_run0_eq

def box27823_14_gram42 : Tree 12 := .close 14 0xba20b21021a771b5b0a4b493a0b2a06243b160b1ba81b781b041b031
private theorem box27823_14_gram42_checked : box27823_14_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram42_run (by decide +kernel)

def box27823_14_gram40 : Tree 12 := .split 29 0x61b3a2b063b9b253a0629681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091403198b391b380b3b493b25343b150b1b031 1 11 (98134917438092) box27823_14_gram41 box27823_14_gram42
private theorem box27823_14_gram40_checked : box27823_14_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram40_run box27823_14_gram40_left_eq box27823_14_gram40_right_eq box27823_14_gram41_checked box27823_14_gram42_checked

private def box27823_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram39_right.bind (run row27823Orientation.signs 13 0x97b8b78161b8a2b121b0b78598b395b385b38593b25353b1b031))).map Grid.toRows)
private def box27823_14_gram43_run0 : Option (Grid 12) := box27823_14_gram43_run0Rows.map Grid.ofRows
private theorem box27823_14_gram43_run0_eq : (box27823_14_gram39_right.bind (run row27823Orientation.signs 13 0x97b8b78161b8a2b121b0b78598b395b385b38593b25353b1b031)) = box27823_14_gram43_run0 := by decide +kernel

private theorem box27823_14_gram43_run : box27823_14_gram39_right.bind (run row27823Orientation.signs 13 0x97b8b78161b8a2b121b0b78598b395b385b38593b25353b1b031) = box27823_14_gram43_run0 :=
  box27823_14_gram43_run0_eq

private def box27823_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram43_run0 0 0 1 11 (98134917438092) false).map Grid.toRows)
private def box27823_14_gram43_left : Option (Grid 12) := box27823_14_gram43_leftRows.map Grid.ofRows
private theorem box27823_14_gram43_left_eq : splitChild? row27823Orientation.signs box27823_14_gram43_run0 0 0 1 11 (98134917438092) false = box27823_14_gram43_left := by decide +kernel

private def box27823_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram43_run0 0 0 1 11 (98134917438092) true).map Grid.toRows)
private def box27823_14_gram43_right : Option (Grid 12) := box27823_14_gram43_rightRows.map Grid.ofRows
private theorem box27823_14_gram43_right_eq : splitChild? row27823Orientation.signs box27823_14_gram43_run0 0 0 1 11 (98134917438092) true = box27823_14_gram43_right := by decide +kernel

private def box27823_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram43_left.bind (run row27823Orientation.signs 19 0xba40ba20a094b493b2539053a072a98140317095a18495b391b381b38493905353b150b1b031))).map Grid.toRows)
private def box27823_14_gram44_run0 : Option (Grid 12) := box27823_14_gram44_run0Rows.map Grid.ofRows
private theorem box27823_14_gram44_run0_eq : (box27823_14_gram43_left.bind (run row27823Orientation.signs 19 0xba40ba20a094b493b2539053a072a98140317095a18495b391b381b38493905353b150b1b031)) = box27823_14_gram44_run0 := by decide +kernel

private theorem box27823_14_gram44_run : box27823_14_gram43_left.bind (run row27823Orientation.signs 19 0xba40ba20a094b493b2539053a072a98140317095a18495b391b381b38493905353b150b1b031) = box27823_14_gram44_run0 :=
  box27823_14_gram44_run0_eq

def box27823_14_gram44 : Tree 12 := .close 19 0xba40ba20a094b493b2539053a072a98140317095a18495b391b381b38493905353b150b1b031
private theorem box27823_14_gram44_checked : box27823_14_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram44_run (by decide +kernel)

private def box27823_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram43_right.bind (run row27823Orientation.signs 18 0xba40ba20b0a4a072a2b07095a0b495b3b493b2539053a06253b143b160b150b1ba81b031))).map Grid.toRows)
private def box27823_14_gram45_run0 : Option (Grid 12) := box27823_14_gram45_run0Rows.map Grid.ofRows
private theorem box27823_14_gram45_run0_eq : (box27823_14_gram43_right.bind (run row27823Orientation.signs 18 0xba40ba20b0a4a072a2b07095a0b495b3b493b2539053a06253b143b160b150b1ba81b031)) = box27823_14_gram45_run0 := by decide +kernel

private theorem box27823_14_gram45_run : box27823_14_gram43_right.bind (run row27823Orientation.signs 18 0xba40ba20b0a4a072a2b07095a0b495b3b493b2539053a06253b143b160b150b1ba81b031) = box27823_14_gram45_run0 :=
  box27823_14_gram45_run0_eq

def box27823_14_gram45 : Tree 12 := .close 18 0xba40ba20b0a4a072a2b07095a0b495b3b493b2539053a06253b143b160b150b1ba81b031
private theorem box27823_14_gram45_checked : box27823_14_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram45_run (by decide +kernel)

def box27823_14_gram43 : Tree 12 := .split 13 0x97b8b78161b8a2b121b0b78598b395b385b38593b25353b1b031 1 11 (98134917438092) box27823_14_gram44 box27823_14_gram45
private theorem box27823_14_gram43_checked : box27823_14_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram43_run box27823_14_gram43_left_eq box27823_14_gram43_right_eq box27823_14_gram44_checked box27823_14_gram45_checked

def box27823_14_gram39 : Tree 12 := .split 9 0xa0419140a184a1b8849384b143b1ba81b041 3 11 (-87443065216762) box27823_14_gram40 box27823_14_gram43
private theorem box27823_14_gram39_checked : box27823_14_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram39_run box27823_14_gram39_left_eq box27823_14_gram39_right_eq box27823_14_gram40_checked box27823_14_gram43_checked

def box27823_14_gram33 : Tree 12 := .split 0 0x0 1 11 (90805956483075) box27823_14_gram34 box27823_14_gram39
private theorem box27823_14_gram33_checked : box27823_14_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram33_run box27823_14_gram33_left_eq box27823_14_gram33_right_eq box27823_14_gram34_checked box27823_14_gram39_checked

private def box27823_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram32_right.bind (run row27823Orientation.signs 2 0xa3b898b3))).map Grid.toRows)
private def box27823_14_gram46_run0 : Option (Grid 12) := box27823_14_gram46_run0Rows.map Grid.ofRows
private theorem box27823_14_gram46_run0_eq : (box27823_14_gram32_right.bind (run row27823Orientation.signs 2 0xa3b898b3)) = box27823_14_gram46_run0 := by decide +kernel

private theorem box27823_14_gram46_run : box27823_14_gram32_right.bind (run row27823Orientation.signs 2 0xa3b898b3) = box27823_14_gram46_run0 :=
  box27823_14_gram46_run0_eq

private def box27823_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram46_run0 0 0 1 11 (90805956483075) false).map Grid.toRows)
private def box27823_14_gram46_left : Option (Grid 12) := box27823_14_gram46_leftRows.map Grid.ofRows
private theorem box27823_14_gram46_left_eq : splitChild? row27823Orientation.signs box27823_14_gram46_run0 0 0 1 11 (90805956483075) false = box27823_14_gram46_left := by decide +kernel

private def box27823_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram46_run0 0 0 1 11 (90805956483075) true).map Grid.toRows)
private def box27823_14_gram46_right : Option (Grid 12) := box27823_14_gram46_rightRows.map Grid.ofRows
private theorem box27823_14_gram46_right_eq : splitChild? row27823Orientation.signs box27823_14_gram46_run0 0 0 1 11 (90805956483075) true = box27823_14_gram46_right := by decide +kernel

private def box27823_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram46_left.bind (run row27823Orientation.signs 17 0x321061b8b251502161b021b032b1ba81b25121b0b21091b881b3859350b1b251b031))).map Grid.toRows)
private def box27823_14_gram47_run0 : Option (Grid 12) := box27823_14_gram47_run0Rows.map Grid.ofRows
private theorem box27823_14_gram47_run0_eq : (box27823_14_gram46_left.bind (run row27823Orientation.signs 17 0x321061b8b251502161b021b032b1ba81b25121b0b21091b881b3859350b1b251b031)) = box27823_14_gram47_run0 := by decide +kernel

private theorem box27823_14_gram47_run : box27823_14_gram46_left.bind (run row27823Orientation.signs 17 0x321061b8b251502161b021b032b1ba81b25121b0b21091b881b3859350b1b251b031) = box27823_14_gram47_run0 :=
  box27823_14_gram47_run0_eq

private def box27823_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram47_run0 0 0 3 11 (-70681721514462) false).map Grid.toRows)
private def box27823_14_gram47_left : Option (Grid 12) := box27823_14_gram47_leftRows.map Grid.ofRows
private theorem box27823_14_gram47_left_eq : splitChild? row27823Orientation.signs box27823_14_gram47_run0 0 0 3 11 (-70681721514462) false = box27823_14_gram47_left := by decide +kernel

private def box27823_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram47_run0 0 0 3 11 (-70681721514462) true).map Grid.toRows)
private def box27823_14_gram47_right : Option (Grid 12) := box27823_14_gram47_rightRows.map Grid.ofRows
private theorem box27823_14_gram47_right_eq : splitChild? row27823Orientation.signs box27823_14_gram47_run0 0 0 3 11 (-70681721514462) true = box27823_14_gram47_right := by decide +kernel

private def box27823_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram47_left.bind (run row27823Orientation.signs 32 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b384938193b753a18232b143918091ba81b4818261b2514251903161b021b0849097b873b861b8b78598b395b385b3a2b382b391b381b380b39053a3b153b160b1b031))).map Grid.toRows)
private def box27823_14_gram48_run0 : Option (Grid 12) := box27823_14_gram48_run0Rows.map Grid.ofRows
private theorem box27823_14_gram48_run0_eq : (box27823_14_gram47_left.bind (run row27823Orientation.signs 32 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b384938193b753a18232b143918091ba81b4818261b2514251903161b021b0849097b873b861b8b78598b395b385b3a2b382b391b381b380b39053a3b153b160b1b031)) = box27823_14_gram48_run0 := by decide +kernel

private def box27823_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram48_run0.bind (run row27823Orientation.signs 32 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b38493))).map Grid.toRows)
private def box27823_14_gram48_run32 : Option (Grid 12) := box27823_14_gram48_run32Rows.map Grid.ofRows
private theorem box27823_14_gram48_run32_eq : (box27823_14_gram48_run0.bind (run row27823Orientation.signs 32 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b38493)) = box27823_14_gram48_run32 := by decide +kernel

private def box27823_14_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram48_run32.bind (run row27823Orientation.signs 7 0x92a1a9419241a1b021b0ba4042ba))).map Grid.toRows)
private def box27823_14_gram48_run64 : Option (Grid 12) := box27823_14_gram48_run64Rows.map Grid.ofRows
private theorem box27823_14_gram48_run64_eq : (box27823_14_gram48_run32.bind (run row27823Orientation.signs 7 0x92a1a9419241a1b021b0ba4042ba)) = box27823_14_gram48_run64 := by decide +kernel

private theorem box27823_14_gram48_run : box27823_14_gram47_left.bind (run row27823Orientation.signs 71 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b384938193b753a18232b143918091ba81b4818261b2514251903161b021b0849097b873b861b8b78598b395b385b3a2b382b391b381b380b39053a3b153b160b1b031) = box27823_14_gram48_run64 :=
  run_from_eq row27823Orientation.signs 32 39 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b384938193b753a18232b143918091ba81b4818261b2514251903161b021b0849097b873b861b8b78598b395b385b3a2b382b391b381b380b39053a3b153b160b1b031 box27823_14_gram48_run0_eq (run_from_eq row27823Orientation.signs 32 7 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b38493 box27823_14_gram48_run32_eq (box27823_14_gram48_run64_eq))

def box27823_14_gram48 : Tree 12 := .close 71 0x92a1a9419241a1b021b0ba4042ba42a792b6b2a6a194a094a9b3a3b2a372a06260b1ba81a981b481a2818261b251923142314031ba2121b084907490321097b861a87095a3b4a184a2b382b384938193b753a18232b143918091ba81b4818261b2514251903161b021b0849097b873b861b8b78598b395b385b3a2b382b391b381b380b39053a3b153b160b1b031
private theorem box27823_14_gram48_checked : box27823_14_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram48_run (by decide +kernel)

private def box27823_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram47_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_14_gram49_run0 : Option (Grid 12) := box27823_14_gram49_run0Rows.map Grid.ofRows
private theorem box27823_14_gram49_run0_eq : (box27823_14_gram47_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_14_gram49_run0 := by decide +kernel

private theorem box27823_14_gram49_run : box27823_14_gram47_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_14_gram49_run0 :=
  box27823_14_gram49_run0_eq

def box27823_14_gram49 : Tree 12 := .close 1 0x98b3
private theorem box27823_14_gram49_checked : box27823_14_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram49_run (by decide +kernel)

def box27823_14_gram47 : Tree 12 := .split 17 0x321061b8b251502161b021b032b1ba81b25121b0b21091b881b3859350b1b251b031 3 11 (-70681721514462) box27823_14_gram48 box27823_14_gram49
private theorem box27823_14_gram47_checked : box27823_14_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram47_run box27823_14_gram47_left_eq box27823_14_gram47_right_eq box27823_14_gram48_checked box27823_14_gram49_checked

private def box27823_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram46_right.bind (run row27823Orientation.signs 4 0x9140859384b1b781))).map Grid.toRows)
private def box27823_14_gram50_run0 : Option (Grid 12) := box27823_14_gram50_run0Rows.map Grid.ofRows
private theorem box27823_14_gram50_run0_eq : (box27823_14_gram46_right.bind (run row27823Orientation.signs 4 0x9140859384b1b781)) = box27823_14_gram50_run0 := by decide +kernel

private theorem box27823_14_gram50_run : box27823_14_gram46_right.bind (run row27823Orientation.signs 4 0x9140859384b1b781) = box27823_14_gram50_run0 :=
  box27823_14_gram50_run0_eq

private def box27823_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram50_run0 0 0 3 11 (-70681721514462) false).map Grid.toRows)
private def box27823_14_gram50_left : Option (Grid 12) := box27823_14_gram50_leftRows.map Grid.ofRows
private theorem box27823_14_gram50_left_eq : splitChild? row27823Orientation.signs box27823_14_gram50_run0 0 0 3 11 (-70681721514462) false = box27823_14_gram50_left := by decide +kernel

private def box27823_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram50_run0 0 0 3 11 (-70681721514462) true).map Grid.toRows)
private def box27823_14_gram50_right : Option (Grid 12) := box27823_14_gram50_rightRows.map Grid.ofRows
private theorem box27823_14_gram50_right_eq : splitChild? row27823Orientation.signs box27823_14_gram50_run0 0 0 3 11 (-70681721514462) true = box27823_14_gram50_right := by decide +kernel

private def box27823_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram50_left.bind (run row27823Orientation.signs 32 0xa06260b1ba81a094a981a2b0a180a062a2b061b0a094a1848493a06260b143918091ba81a981a2819031403121b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031))).map Grid.toRows)
private def box27823_14_gram51_run0 : Option (Grid 12) := box27823_14_gram51_run0Rows.map Grid.ofRows
private theorem box27823_14_gram51_run0_eq : (box27823_14_gram50_left.bind (run row27823Orientation.signs 32 0xa06260b1ba81a094a981a2b0a180a062a2b061b0a094a1848493a06260b143918091ba81a981a2819031403121b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031)) = box27823_14_gram51_run0 := by decide +kernel

private def box27823_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram51_run0.bind (run row27823Orientation.signs 6 0xa06260b1ba81a094a981a2b0))).map Grid.toRows)
private def box27823_14_gram51_run32 : Option (Grid 12) := box27823_14_gram51_run32Rows.map Grid.ofRows
private theorem box27823_14_gram51_run32_eq : (box27823_14_gram51_run0.bind (run row27823Orientation.signs 6 0xa06260b1ba81a094a981a2b0)) = box27823_14_gram51_run32 := by decide +kernel

private theorem box27823_14_gram51_run : box27823_14_gram50_left.bind (run row27823Orientation.signs 38 0xa06260b1ba81a094a981a2b0a180a062a2b061b0a094a1848493a06260b143918091ba81a981a2819031403121b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031) = box27823_14_gram51_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0xa06260b1ba81a094a981a2b0a180a062a2b061b0a094a1848493a06260b143918091ba81a981a2819031403121b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031 box27823_14_gram51_run0_eq (box27823_14_gram51_run32_eq)

private def box27823_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram51_run32 0 0 1 11 (98134917438092) false).map Grid.toRows)
private def box27823_14_gram51_left : Option (Grid 12) := box27823_14_gram51_leftRows.map Grid.ofRows
private theorem box27823_14_gram51_left_eq : splitChild? row27823Orientation.signs box27823_14_gram51_run32 0 0 1 11 (98134917438092) false = box27823_14_gram51_left := by decide +kernel

private def box27823_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram51_run32 0 0 1 11 (98134917438092) true).map Grid.toRows)
private def box27823_14_gram51_right : Option (Grid 12) := box27823_14_gram51_rightRows.map Grid.ofRows
private theorem box27823_14_gram51_right_eq : splitChild? row27823Orientation.signs box27823_14_gram51_run32 0 0 1 11 (98134917438092) true = box27823_14_gram51_right := by decide +kernel

private def box27823_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram51_left.bind (run row27823Orientation.signs 32 0x8120821021a771b5b78580a4a094a184a172a07285b182a18491a981b781a281826161b021b084a0a18071b57095b785a19495b385b391b381b380b3b2539053a06253b182b160b150b1a981b031a2b021b0a180))).map Grid.toRows)
private def box27823_14_gram52_run0 : Option (Grid 12) := box27823_14_gram52_run0Rows.map Grid.ofRows
private theorem box27823_14_gram52_run0_eq : (box27823_14_gram51_left.bind (run row27823Orientation.signs 32 0x8120821021a771b5b78580a4a094a184a172a07285b182a18491a981b781a281826161b021b084a0a18071b57095b785a19495b385b391b381b380b3b2539053a06253b182b160b150b1a981b031a2b021b0a180)) = box27823_14_gram52_run0 := by decide +kernel

private def box27823_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram52_run0.bind (run row27823Orientation.signs 10 0x8120821021a771b5b78580a4a094a184a172a072))).map Grid.toRows)
private def box27823_14_gram52_run32 : Option (Grid 12) := box27823_14_gram52_run32Rows.map Grid.ofRows
private theorem box27823_14_gram52_run32_eq : (box27823_14_gram52_run0.bind (run row27823Orientation.signs 10 0x8120821021a771b5b78580a4a094a184a172a072)) = box27823_14_gram52_run32 := by decide +kernel

private theorem box27823_14_gram52_run : box27823_14_gram51_left.bind (run row27823Orientation.signs 42 0x8120821021a771b5b78580a4a094a184a172a07285b182a18491a981b781a281826161b021b084a0a18071b57095b785a19495b385b391b381b380b3b2539053a06253b182b160b150b1a981b031a2b021b0a180) = box27823_14_gram52_run32 :=
  run_from_eq row27823Orientation.signs 32 10 0x8120821021a771b5b78580a4a094a184a172a07285b182a18491a981b781a281826161b021b084a0a18071b57095b785a19495b385b391b381b380b3b2539053a06253b182b160b150b1a981b031a2b021b0a180 box27823_14_gram52_run0_eq (box27823_14_gram52_run32_eq)

def box27823_14_gram52 : Tree 12 := .close 42 0x8120821021a771b5b78580a4a094a184a172a07285b182a18491a981b781a281826161b021b084a0a18071b57095b785a19495b385b391b381b380b3b2539053a06253b182b160b150b1a981b031a2b021b0a180
private theorem box27823_14_gram52_checked : box27823_14_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram52_run (by decide +kernel)

private def box27823_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram51_right.bind (run row27823Orientation.signs 29 0xa81080a4a094a1848493a07284b143b1a981a2b0a1b0b4a0ba407095a09495b380b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180))).map Grid.toRows)
private def box27823_14_gram53_run0 : Option (Grid 12) := box27823_14_gram53_run0Rows.map Grid.ofRows
private theorem box27823_14_gram53_run0_eq : (box27823_14_gram51_right.bind (run row27823Orientation.signs 29 0xa81080a4a094a1848493a07284b143b1a981a2b0a1b0b4a0ba407095a09495b380b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180)) = box27823_14_gram53_run0 := by decide +kernel

private theorem box27823_14_gram53_run : box27823_14_gram51_right.bind (run row27823Orientation.signs 29 0xa81080a4a094a1848493a07284b143b1a981a2b0a1b0b4a0ba407095a09495b380b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180) = box27823_14_gram53_run0 :=
  box27823_14_gram53_run0_eq

def box27823_14_gram53 : Tree 12 := .close 29 0xa81080a4a094a1848493a07284b143b1a981a2b0a1b0b4a0ba407095a09495b380b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180
private theorem box27823_14_gram53_checked : box27823_14_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram53_run (by decide +kernel)

def box27823_14_gram51 : Tree 12 := .split 38 0xa06260b1ba81a094a981a2b0a180a062a2b061b0a094a1848493a06260b143918091ba81a981a2819031403121b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031 1 11 (98134917438092) box27823_14_gram52 box27823_14_gram53
private theorem box27823_14_gram51_checked : box27823_14_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram51_run box27823_14_gram51_left_eq box27823_14_gram51_right_eq box27823_14_gram52_checked box27823_14_gram53_checked

private def box27823_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram50_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_14_gram54_run0 : Option (Grid 12) := box27823_14_gram54_run0Rows.map Grid.ofRows
private theorem box27823_14_gram54_run0_eq : (box27823_14_gram50_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_14_gram54_run0 := by decide +kernel

private theorem box27823_14_gram54_run : box27823_14_gram50_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_14_gram54_run0 :=
  box27823_14_gram54_run0_eq

def box27823_14_gram54 : Tree 12 := .close 1 0x98b3
private theorem box27823_14_gram54_checked : box27823_14_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram54_run (by decide +kernel)

def box27823_14_gram50 : Tree 12 := .split 4 0x9140859384b1b781 3 11 (-70681721514462) box27823_14_gram51 box27823_14_gram54
private theorem box27823_14_gram50_checked : box27823_14_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram50_run box27823_14_gram50_left_eq box27823_14_gram50_right_eq box27823_14_gram51_checked box27823_14_gram54_checked

def box27823_14_gram46 : Tree 12 := .split 2 0xa3b898b3 1 11 (90805956483075) box27823_14_gram47 box27823_14_gram50
private theorem box27823_14_gram46_checked : box27823_14_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram46_run box27823_14_gram46_left_eq box27823_14_gram46_right_eq box27823_14_gram47_checked box27823_14_gram50_checked

def box27823_14_gram32 : Tree 12 := .split 2 0xa1b8b041 3 11 (-79062393365612) box27823_14_gram33 box27823_14_gram46
private theorem box27823_14_gram32_checked : box27823_14_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram32_run box27823_14_gram32_left_eq box27823_14_gram32_right_eq box27823_14_gram33_checked box27823_14_gram46_checked

def box27823_14_gram24 : Tree 12 := .split 0 0x0 1 11 (76148034573042) box27823_14_gram25 box27823_14_gram32
private theorem box27823_14_gram24_checked : box27823_14_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram24_run box27823_14_gram24_left_eq box27823_14_gram24_right_eq box27823_14_gram25_checked box27823_14_gram32_checked

private def box27823_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram23_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_14_gram55_run0 : Option (Grid 12) := box27823_14_gram55_run0Rows.map Grid.ofRows
private theorem box27823_14_gram55_run0_eq : (box27823_14_gram23_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_14_gram55_run0 := by decide +kernel

private theorem box27823_14_gram55_run : box27823_14_gram23_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_14_gram55_run0 :=
  box27823_14_gram55_run0_eq

def box27823_14_gram55 : Tree 12 := .close 1 0x98b3
private theorem box27823_14_gram55_checked : box27823_14_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram55_run (by decide +kernel)

def box27823_14_gram23 : Tree 12 := .split 1 0x21b5 3 11 (-62301049663311) box27823_14_gram24 box27823_14_gram55
theorem box27823_14_gram23_checked : box27823_14_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram23_run box27823_14_gram23_left_eq box27823_14_gram23_right_eq box27823_14_gram24_checked box27823_14_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
