module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.Bounds

/-! # Gram checks for row 27823 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram22_left.bind (run row27823Orientation.signs 3 0x4210321021b5))).map Grid.toRows)
private def box27823_15_gram23_run0 : Option (Grid 12) := box27823_15_gram23_run0Rows.map Grid.ofRows
private theorem box27823_15_gram23_run0_eq : (box27823_15_gram22_left.bind (run row27823Orientation.signs 3 0x4210321021b5)) = box27823_15_gram23_run0 := by decide +kernel

private theorem box27823_15_gram23_run : box27823_15_gram22_left.bind (run row27823Orientation.signs 3 0x4210321021b5) = box27823_15_gram23_run0 :=
  box27823_15_gram23_run0_eq

private def box27823_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram23_run0 0 0 3 11 (-62516761348956) false).map Grid.toRows)
private def box27823_15_gram23_left : Option (Grid 12) := box27823_15_gram23_leftRows.map Grid.ofRows
private theorem box27823_15_gram23_left_eq : splitChild? row27823Orientation.signs box27823_15_gram23_run0 0 0 3 11 (-62516761348956) false = box27823_15_gram23_left := by decide +kernel

private def box27823_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram23_run0 0 0 3 11 (-62516761348956) true).map Grid.toRows)
private def box27823_15_gram23_right : Option (Grid 12) := box27823_15_gram23_rightRows.map Grid.ofRows
private theorem box27823_15_gram23_right_eq : splitChild? row27823Orientation.signs box27823_15_gram23_run0 0 0 3 11 (-62516761348956) true = box27823_15_gram23_right := by decide +kernel

private theorem box27823_15_gram24_run : box27823_15_gram23_left.bind (run row27823Orientation.signs 0 0x0) = box27823_15_gram23_left :=
  run_from_zero row27823Orientation.signs 0 box27823_15_gram23_left

private def box27823_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram23_left 0 0 1 11 (77467396590255) false).map Grid.toRows)
private def box27823_15_gram24_left : Option (Grid 12) := box27823_15_gram24_leftRows.map Grid.ofRows
private theorem box27823_15_gram24_left_eq : splitChild? row27823Orientation.signs box27823_15_gram23_left 0 0 1 11 (77467396590255) false = box27823_15_gram24_left := by decide +kernel

private def box27823_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram23_left 0 0 1 11 (77467396590255) true).map Grid.toRows)
private def box27823_15_gram24_right : Option (Grid 12) := box27823_15_gram24_rightRows.map Grid.ofRows
private theorem box27823_15_gram24_right_eq : splitChild? row27823Orientation.signs box27823_15_gram23_left 0 0 1 11 (77467396590255) true = box27823_15_gram24_right := by decide +kernel

private def box27823_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram24_left.bind (run row27823Orientation.signs 14 0x321032b1b251b051502121b0b251b051502121b0b0515021b251b031))).map Grid.toRows)
private def box27823_15_gram25_run0 : Option (Grid 12) := box27823_15_gram25_run0Rows.map Grid.ofRows
private theorem box27823_15_gram25_run0_eq : (box27823_15_gram24_left.bind (run row27823Orientation.signs 14 0x321032b1b251b051502121b0b251b051502121b0b0515021b251b031)) = box27823_15_gram25_run0 := by decide +kernel

private theorem box27823_15_gram25_run : box27823_15_gram24_left.bind (run row27823Orientation.signs 14 0x321032b1b251b051502121b0b251b051502121b0b0515021b251b031) = box27823_15_gram25_run0 :=
  box27823_15_gram25_run0_eq

private def box27823_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram25_run0 0 0 3 11 (-78836956046633) false).map Grid.toRows)
private def box27823_15_gram25_left : Option (Grid 12) := box27823_15_gram25_leftRows.map Grid.ofRows
private theorem box27823_15_gram25_left_eq : splitChild? row27823Orientation.signs box27823_15_gram25_run0 0 0 3 11 (-78836956046633) false = box27823_15_gram25_left := by decide +kernel

private def box27823_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram25_run0 0 0 3 11 (-78836956046633) true).map Grid.toRows)
private def box27823_15_gram25_right : Option (Grid 12) := box27823_15_gram25_rightRows.map Grid.ofRows
private theorem box27823_15_gram25_right_eq : splitChild? row27823Orientation.signs box27823_15_gram25_run0 0 0 3 11 (-78836956046633) true = box27823_15_gram25_right := by decide +kernel

private def box27823_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram25_left.bind (run row27823Orientation.signs 12 0xa2b3a372a2b3a372a2b3ba8173b891b898b381b3b753a3b1))).map Grid.toRows)
private def box27823_15_gram26_run0 : Option (Grid 12) := box27823_15_gram26_run0Rows.map Grid.ofRows
private theorem box27823_15_gram26_run0_eq : (box27823_15_gram25_left.bind (run row27823Orientation.signs 12 0xa2b3a372a2b3a372a2b3ba8173b891b898b381b3b753a3b1)) = box27823_15_gram26_run0 := by decide +kernel

private theorem box27823_15_gram26_run : box27823_15_gram25_left.bind (run row27823Orientation.signs 12 0xa2b3a372a2b3a372a2b3ba8173b891b898b381b3b753a3b1) = box27823_15_gram26_run0 :=
  box27823_15_gram26_run0_eq

private def box27823_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram26_run0 0 0 1 11 (63423438405346) false).map Grid.toRows)
private def box27823_15_gram26_left : Option (Grid 12) := box27823_15_gram26_leftRows.map Grid.ofRows
private theorem box27823_15_gram26_left_eq : splitChild? row27823Orientation.signs box27823_15_gram26_run0 0 0 1 11 (63423438405346) false = box27823_15_gram26_left := by decide +kernel

private def box27823_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram26_run0 0 0 1 11 (63423438405346) true).map Grid.toRows)
private def box27823_15_gram26_right : Option (Grid 12) := box27823_15_gram26_rightRows.map Grid.ofRows
private theorem box27823_15_gram26_right_eq : splitChild? row27823Orientation.signs box27823_15_gram26_run0 0 0 1 11 (63423438405346) true = box27823_15_gram26_right := by decide +kernel

private def box27823_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram26_left.bind (run row27823Orientation.signs 5 0x10b3b0515021213032b1))).map Grid.toRows)
private def box27823_15_gram27_run0 : Option (Grid 12) := box27823_15_gram27_run0Rows.map Grid.ofRows
private theorem box27823_15_gram27_run0_eq : (box27823_15_gram26_left.bind (run row27823Orientation.signs 5 0x10b3b0515021213032b1)) = box27823_15_gram27_run0 := by decide +kernel

private theorem box27823_15_gram27_run : box27823_15_gram26_left.bind (run row27823Orientation.signs 5 0x10b3b0515021213032b1) = box27823_15_gram27_run0 :=
  box27823_15_gram27_run0_eq

def box27823_15_gram27 : Tree 12 := .close 5 0x10b3b0515021213032b1
private theorem box27823_15_gram27_checked : box27823_15_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram27_run (by decide +kernel)

private def box27823_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram26_right.bind (run row27823Orientation.signs 32 0xa2b3a1b2ba81a2b3a1b2ba81a2b3a1b2ba813210a2b3a1b2ba81b25121b03210a2b3a1b2ba81b251b051502121b0a2b3b051502121b032108193a37232b1b251b051502121b03210a1b8a2b391b3a37284b132b1ba81b251b051b031502121b0))).map Grid.toRows)
private def box27823_15_gram28_run0 : Option (Grid 12) := box27823_15_gram28_run0Rows.map Grid.ofRows
private theorem box27823_15_gram28_run0_eq : (box27823_15_gram26_right.bind (run row27823Orientation.signs 32 0xa2b3a1b2ba81a2b3a1b2ba81a2b3a1b2ba813210a2b3a1b2ba81b25121b03210a2b3a1b2ba81b251b051502121b0a2b3b051502121b032108193a37232b1b251b051502121b03210a1b8a2b391b3a37284b132b1ba81b251b051b031502121b0)) = box27823_15_gram28_run0 := by decide +kernel

private def box27823_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram28_run0.bind (run row27823Orientation.signs 16 0xa2b3a1b2ba81a2b3a1b2ba81a2b3a1b2ba813210a2b3a1b2ba81b25121b03210))).map Grid.toRows)
private def box27823_15_gram28_run32 : Option (Grid 12) := box27823_15_gram28_run32Rows.map Grid.ofRows
private theorem box27823_15_gram28_run32_eq : (box27823_15_gram28_run0.bind (run row27823Orientation.signs 16 0xa2b3a1b2ba81a2b3a1b2ba81a2b3a1b2ba813210a2b3a1b2ba81b25121b03210)) = box27823_15_gram28_run32 := by decide +kernel

private theorem box27823_15_gram28_run : box27823_15_gram26_right.bind (run row27823Orientation.signs 48 0xa2b3a1b2ba81a2b3a1b2ba81a2b3a1b2ba813210a2b3a1b2ba81b25121b03210a2b3a1b2ba81b251b051502121b0a2b3b051502121b032108193a37232b1b251b051502121b03210a1b8a2b391b3a37284b132b1ba81b251b051b031502121b0) = box27823_15_gram28_run32 :=
  run_from_eq row27823Orientation.signs 32 16 0xa2b3a1b2ba81a2b3a1b2ba81a2b3a1b2ba813210a2b3a1b2ba81b25121b03210a2b3a1b2ba81b251b051502121b0a2b3b051502121b032108193a37232b1b251b051502121b03210a1b8a2b391b3a37284b132b1ba81b251b051b031502121b0 box27823_15_gram28_run0_eq (box27823_15_gram28_run32_eq)

private def box27823_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram28_run32 0 0 3 11 (-86997053395471) false).map Grid.toRows)
private def box27823_15_gram28_left : Option (Grid 12) := box27823_15_gram28_leftRows.map Grid.ofRows
private theorem box27823_15_gram28_left_eq : splitChild? row27823Orientation.signs box27823_15_gram28_run32 0 0 3 11 (-86997053395471) false = box27823_15_gram28_left := by decide +kernel

private def box27823_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram28_run32 0 0 3 11 (-86997053395471) true).map Grid.toRows)
private def box27823_15_gram28_right : Option (Grid 12) := box27823_15_gram28_rightRows.map Grid.ofRows
private theorem box27823_15_gram28_right_eq : splitChild? row27823Orientation.signs box27823_15_gram28_run32 0 0 3 11 (-86997053395471) true = box27823_15_gram28_right := by decide +kernel

private def box27823_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram28_left.bind (run row27823Orientation.signs 26 0xba83a3b2ba3232b1b2a1a281a341ba21a8213210a18484938193a3b2a1b282b14391ba81b25121b098b3a2b391b381b343b1b031))).map Grid.toRows)
private def box27823_15_gram29_run0 : Option (Grid 12) := box27823_15_gram29_run0Rows.map Grid.ofRows
private theorem box27823_15_gram29_run0_eq : (box27823_15_gram28_left.bind (run row27823Orientation.signs 26 0xba83a3b2ba3232b1b2a1a281a341ba21a8213210a18484938193a3b2a1b282b14391ba81b25121b098b3a2b391b381b343b1b031)) = box27823_15_gram29_run0 := by decide +kernel

private theorem box27823_15_gram29_run : box27823_15_gram28_left.bind (run row27823Orientation.signs 26 0xba83a3b2ba3232b1b2a1a281a341ba21a8213210a18484938193a3b2a1b282b14391ba81b25121b098b3a2b391b381b343b1b031) = box27823_15_gram29_run0 :=
  box27823_15_gram29_run0_eq

def box27823_15_gram29 : Tree 12 := .close 26 0xba83a3b2ba3232b1b2a1a281a341ba21a8213210a18484938193a3b2a1b282b14391ba81b25121b098b3a2b391b381b343b1b031
private theorem box27823_15_gram29_checked : box27823_15_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram29_run (by decide +kernel)

private def box27823_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram28_right.bind (run row27823Orientation.signs 32 0xa094a9b3a0b2a362ba81b051a94140315021a98021306320321063b9a3b4a0b4a2b3b4939653a053605365b2a3b260b2a582a182a062605282b132b180b14391ba81b2519031502121b063205310b2105210a3b863b8a5b395b385b365b3a2b391b381b380b3a1b2605253b150b1ba81b231b031))).map Grid.toRows)
private def box27823_15_gram30_run0 : Option (Grid 12) := box27823_15_gram30_run0Rows.map Grid.ofRows
private theorem box27823_15_gram30_run0_eq : (box27823_15_gram28_right.bind (run row27823Orientation.signs 32 0xa094a9b3a0b2a362ba81b051a94140315021a98021306320321063b9a3b4a0b4a2b3b4939653a053605365b2a3b260b2a582a182a062605282b132b180b14391ba81b2519031502121b063205310b2105210a3b863b8a5b395b385b365b3a2b391b381b380b3a1b2605253b150b1ba81b231b031)) = box27823_15_gram30_run0 := by decide +kernel

private def box27823_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram30_run0.bind (run row27823Orientation.signs 26 0xa094a9b3a0b2a362ba81b051a94140315021a98021306320321063b9a3b4a0b4a2b3b4939653a053605365b2a3b260b2a582a182))).map Grid.toRows)
private def box27823_15_gram30_run32 : Option (Grid 12) := box27823_15_gram30_run32Rows.map Grid.ofRows
private theorem box27823_15_gram30_run32_eq : (box27823_15_gram30_run0.bind (run row27823Orientation.signs 26 0xa094a9b3a0b2a362ba81b051a94140315021a98021306320321063b9a3b4a0b4a2b3b4939653a053605365b2a3b260b2a582a182)) = box27823_15_gram30_run32 := by decide +kernel

private theorem box27823_15_gram30_run : box27823_15_gram28_right.bind (run row27823Orientation.signs 58 0xa094a9b3a0b2a362ba81b051a94140315021a98021306320321063b9a3b4a0b4a2b3b4939653a053605365b2a3b260b2a582a182a062605282b132b180b14391ba81b2519031502121b063205310b2105210a3b863b8a5b395b385b365b3a2b391b381b380b3a1b2605253b150b1ba81b231b031) = box27823_15_gram30_run32 :=
  run_from_eq row27823Orientation.signs 32 26 0xa094a9b3a0b2a362ba81b051a94140315021a98021306320321063b9a3b4a0b4a2b3b4939653a053605365b2a3b260b2a582a182a062605282b132b180b14391ba81b2519031502121b063205310b2105210a3b863b8a5b395b385b365b3a2b391b381b380b3a1b2605253b150b1ba81b231b031 box27823_15_gram30_run0_eq (box27823_15_gram30_run32_eq)

def box27823_15_gram30 : Tree 12 := .close 58 0xa094a9b3a0b2a362ba81b051a94140315021a98021306320321063b9a3b4a0b4a2b3b4939653a053605365b2a3b260b2a582a182a062605282b132b180b14391ba81b2519031502121b063205310b2105210a3b863b8a5b395b385b365b3a2b391b381b380b3a1b2605253b150b1ba81b231b031
private theorem box27823_15_gram30_checked : box27823_15_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram30_run (by decide +kernel)

def box27823_15_gram28 : Tree 12 := .split 48 0xa2b3a1b2ba81a2b3a1b2ba81a2b3a1b2ba813210a2b3a1b2ba81b25121b03210a2b3a1b2ba81b251b051502121b0a2b3b051502121b032108193a37232b1b251b051502121b03210a1b8a2b391b3a37284b132b1ba81b251b051b031502121b0 3 11 (-86997053395471) box27823_15_gram29 box27823_15_gram30
private theorem box27823_15_gram28_checked : box27823_15_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram28_run box27823_15_gram28_left_eq box27823_15_gram28_right_eq box27823_15_gram29_checked box27823_15_gram30_checked

def box27823_15_gram26 : Tree 12 := .split 12 0xa2b3a372a2b3a372a2b3ba8173b891b898b381b3b753a3b1 1 11 (63423438405346) box27823_15_gram27 box27823_15_gram28
private theorem box27823_15_gram26_checked : box27823_15_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram26_run box27823_15_gram26_left_eq box27823_15_gram26_right_eq box27823_15_gram27_checked box27823_15_gram28_checked

private def box27823_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram25_right.bind (run row27823Orientation.signs 30 0xb062603232b1b261b051b231602150212130321061b2613232b1b251b23161b021306320321063b861b881b321b360b2b152605232b150b1b231b031))).map Grid.toRows)
private def box27823_15_gram31_run0 : Option (Grid 12) := box27823_15_gram31_run0Rows.map Grid.ofRows
private theorem box27823_15_gram31_run0_eq : (box27823_15_gram25_right.bind (run row27823Orientation.signs 30 0xb062603232b1b261b051b231602150212130321061b2613232b1b251b23161b021306320321063b861b881b321b360b2b152605232b150b1b231b031)) = box27823_15_gram31_run0 := by decide +kernel

private theorem box27823_15_gram31_run : box27823_15_gram25_right.bind (run row27823Orientation.signs 30 0xb062603232b1b261b051b231602150212130321061b2613232b1b251b23161b021306320321063b861b881b321b360b2b152605232b150b1b231b031) = box27823_15_gram31_run0 :=
  box27823_15_gram31_run0_eq

def box27823_15_gram31 : Tree 12 := .close 30 0xb062603232b1b261b051b231602150212130321061b2613232b1b251b23161b021306320321063b861b881b321b360b2b152605232b150b1b231b031
private theorem box27823_15_gram31_checked : box27823_15_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram31_run (by decide +kernel)

def box27823_15_gram25 : Tree 12 := .split 14 0x321032b1b251b051502121b0b251b051502121b0b0515021b251b031 3 11 (-78836956046633) box27823_15_gram26 box27823_15_gram31
private theorem box27823_15_gram25_checked : box27823_15_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram25_run box27823_15_gram25_left_eq box27823_15_gram25_right_eq box27823_15_gram26_checked box27823_15_gram31_checked

private def box27823_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041))).map Grid.toRows)
private def box27823_15_gram32_run0 : Option (Grid 12) := box27823_15_gram32_run0Rows.map Grid.ofRows
private theorem box27823_15_gram32_run0_eq : (box27823_15_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041)) = box27823_15_gram32_run0 := by decide +kernel

private theorem box27823_15_gram32_run : box27823_15_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041) = box27823_15_gram32_run0 :=
  box27823_15_gram32_run0_eq

private def box27823_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram32_run0 0 0 3 11 (-78836956046633) false).map Grid.toRows)
private def box27823_15_gram32_left : Option (Grid 12) := box27823_15_gram32_leftRows.map Grid.ofRows
private theorem box27823_15_gram32_left_eq : splitChild? row27823Orientation.signs box27823_15_gram32_run0 0 0 3 11 (-78836956046633) false = box27823_15_gram32_left := by decide +kernel

private def box27823_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram32_run0 0 0 3 11 (-78836956046633) true).map Grid.toRows)
private def box27823_15_gram32_right : Option (Grid 12) := box27823_15_gram32_rightRows.map Grid.ofRows
private theorem box27823_15_gram32_right_eq : splitChild? row27823Orientation.signs box27823_15_gram32_run0 0 0 3 11 (-78836956046633) true = box27823_15_gram32_right := by decide +kernel

private theorem box27823_15_gram33_run : box27823_15_gram32_left.bind (run row27823Orientation.signs 0 0x0) = box27823_15_gram32_left :=
  run_from_zero row27823Orientation.signs 0 box27823_15_gram32_left

private def box27823_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram32_left 0 0 1 11 (91511354775164) false).map Grid.toRows)
private def box27823_15_gram33_left : Option (Grid 12) := box27823_15_gram33_leftRows.map Grid.ofRows
private theorem box27823_15_gram33_left_eq : splitChild? row27823Orientation.signs box27823_15_gram32_left 0 0 1 11 (91511354775164) false = box27823_15_gram33_left := by decide +kernel

private def box27823_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram32_left 0 0 1 11 (91511354775164) true).map Grid.toRows)
private def box27823_15_gram33_right : Option (Grid 12) := box27823_15_gram33_rightRows.map Grid.ofRows
private theorem box27823_15_gram33_right_eq : splitChild? row27823Orientation.signs box27823_15_gram32_left 0 0 1 11 (91511354775164) true = box27823_15_gram33_right := by decide +kernel

private def box27823_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram33_left.bind (run row27823Orientation.signs 6 0x91408593849384b153b143b1))).map Grid.toRows)
private def box27823_15_gram34_run0 : Option (Grid 12) := box27823_15_gram34_run0Rows.map Grid.ofRows
private theorem box27823_15_gram34_run0_eq : (box27823_15_gram33_left.bind (run row27823Orientation.signs 6 0x91408593849384b153b143b1)) = box27823_15_gram34_run0 := by decide +kernel

private theorem box27823_15_gram34_run : box27823_15_gram33_left.bind (run row27823Orientation.signs 6 0x91408593849384b153b143b1) = box27823_15_gram34_run0 :=
  box27823_15_gram34_run0_eq

private def box27823_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram34_run0 0 0 3 11 (-86997053395471) false).map Grid.toRows)
private def box27823_15_gram34_left : Option (Grid 12) := box27823_15_gram34_leftRows.map Grid.ofRows
private theorem box27823_15_gram34_left_eq : splitChild? row27823Orientation.signs box27823_15_gram34_run0 0 0 3 11 (-86997053395471) false = box27823_15_gram34_left := by decide +kernel

private def box27823_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram34_run0 0 0 3 11 (-86997053395471) true).map Grid.toRows)
private def box27823_15_gram34_right : Option (Grid 12) := box27823_15_gram34_rightRows.map Grid.ofRows
private theorem box27823_15_gram34_right_eq : splitChild? row27823Orientation.signs box27823_15_gram34_run0 0 0 3 11 (-86997053395471) true = box27823_15_gram34_right := by decide +kernel

private def box27823_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram34_left.bind (run row27823Orientation.signs 15 0xa981a281a184849382b1ba81403121b061b898b391b381b3b25343b1b031))).map Grid.toRows)
private def box27823_15_gram35_run0 : Option (Grid 12) := box27823_15_gram35_run0Rows.map Grid.ofRows
private theorem box27823_15_gram35_run0_eq : (box27823_15_gram34_left.bind (run row27823Orientation.signs 15 0xa981a281a184849382b1ba81403121b061b898b391b381b3b25343b1b031)) = box27823_15_gram35_run0 := by decide +kernel

private theorem box27823_15_gram35_run : box27823_15_gram34_left.bind (run row27823Orientation.signs 15 0xa981a281a184849382b1ba81403121b061b898b391b381b3b25343b1b031) = box27823_15_gram35_run0 :=
  box27823_15_gram35_run0_eq

private def box27823_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram35_run0 0 0 1 11 (84489375682709) false).map Grid.toRows)
private def box27823_15_gram35_left : Option (Grid 12) := box27823_15_gram35_leftRows.map Grid.ofRows
private theorem box27823_15_gram35_left_eq : splitChild? row27823Orientation.signs box27823_15_gram35_run0 0 0 1 11 (84489375682709) false = box27823_15_gram35_left := by decide +kernel

private def box27823_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram35_run0 0 0 1 11 (84489375682709) true).map Grid.toRows)
private def box27823_15_gram35_right : Option (Grid 12) := box27823_15_gram35_rightRows.map Grid.ofRows
private theorem box27823_15_gram35_right_eq : splitChild? row27823Orientation.signs box27823_15_gram35_run0 0 0 1 11 (84489375682709) true = box27823_15_gram35_right := by decide +kernel

private def box27823_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram35_left.bind (run row27823Orientation.signs 16 0x81a282b1b2a121b0b2a0ba20a194a09491b39053a06253b160b150b1b251b031))).map Grid.toRows)
private def box27823_15_gram36_run0 : Option (Grid 12) := box27823_15_gram36_run0Rows.map Grid.ofRows
private theorem box27823_15_gram36_run0_eq : (box27823_15_gram35_left.bind (run row27823Orientation.signs 16 0x81a282b1b2a121b0b2a0ba20a194a09491b39053a06253b160b150b1b251b031)) = box27823_15_gram36_run0 := by decide +kernel

private theorem box27823_15_gram36_run : box27823_15_gram35_left.bind (run row27823Orientation.signs 16 0x81a282b1b2a121b0b2a0ba20a194a09491b39053a06253b160b150b1b251b031) = box27823_15_gram36_run0 :=
  box27823_15_gram36_run0_eq

def box27823_15_gram36 : Tree 12 := .close 16 0x81a282b1b2a121b0b2a0ba20a194a09491b39053a06253b160b150b1b251b031
private theorem box27823_15_gram36_checked : box27823_15_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram36_run (by decide +kernel)

private def box27823_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram35_right.bind (run row27823Orientation.signs 25 0xb0a4a0949053a06260b1ba814031a9b0a2b0a1b0ba2061b8a09495b3b493b2539053a0b2a06253b143b160b150b1ba81b031))).map Grid.toRows)
private def box27823_15_gram37_run0 : Option (Grid 12) := box27823_15_gram37_run0Rows.map Grid.ofRows
private theorem box27823_15_gram37_run0_eq : (box27823_15_gram35_right.bind (run row27823Orientation.signs 25 0xb0a4a0949053a06260b1ba814031a9b0a2b0a1b0ba2061b8a09495b3b493b2539053a0b2a06253b143b160b150b1ba81b031)) = box27823_15_gram37_run0 := by decide +kernel

private theorem box27823_15_gram37_run : box27823_15_gram35_right.bind (run row27823Orientation.signs 25 0xb0a4a0949053a06260b1ba814031a9b0a2b0a1b0ba2061b8a09495b3b493b2539053a0b2a06253b143b160b150b1ba81b031) = box27823_15_gram37_run0 :=
  box27823_15_gram37_run0_eq

def box27823_15_gram37 : Tree 12 := .close 25 0xb0a4a0949053a06260b1ba814031a9b0a2b0a1b0ba2061b8a09495b3b493b2539053a0b2a06253b143b160b150b1ba81b031
private theorem box27823_15_gram37_checked : box27823_15_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram37_run (by decide +kernel)

def box27823_15_gram35 : Tree 12 := .split 15 0xa981a281a184849382b1ba81403121b061b898b391b381b3b25343b1b031 1 11 (84489375682709) box27823_15_gram36 box27823_15_gram37
private theorem box27823_15_gram35_checked : box27823_15_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram35_run box27823_15_gram35_left_eq box27823_15_gram35_right_eq box27823_15_gram36_checked box27823_15_gram37_checked

private def box27823_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram34_right.bind (run row27823Orientation.signs 32 0xa094a062ba81a981a281a1b0a094a184ba81a981a1b084a0a094a062ba81a981a281a1b021b0a094a18482b1ba81a981b251a1b021b084a0a094a06260b1ba81a981a281b25161b021b0a18482b160b1b25161b021b0b251403121b060b18491439180918271b251903161b871b5b78598b395b385b391b381b380b353b1b031))).map Grid.toRows)
private def box27823_15_gram38_run0 : Option (Grid 12) := box27823_15_gram38_run0Rows.map Grid.ofRows
private theorem box27823_15_gram38_run0_eq : (box27823_15_gram34_right.bind (run row27823Orientation.signs 32 0xa094a062ba81a981a281a1b0a094a184ba81a981a1b084a0a094a062ba81a981a281a1b021b0a094a18482b1ba81a981b251a1b021b084a0a094a06260b1ba81a981a281b25161b021b0a18482b160b1b25161b021b0b251403121b060b18491439180918271b251903161b871b5b78598b395b385b391b381b380b353b1b031)) = box27823_15_gram38_run0 := by decide +kernel

private def box27823_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram38_run0.bind (run row27823Orientation.signs 32 0xa094a062ba81a981a281a1b0a094a184ba81a981a1b084a0a094a062ba81a981a281a1b021b0a094a18482b1ba81a981b251a1b021b084a0a094a06260b1ba81))).map Grid.toRows)
private def box27823_15_gram38_run32 : Option (Grid 12) := box27823_15_gram38_run32Rows.map Grid.ofRows
private theorem box27823_15_gram38_run32_eq : (box27823_15_gram38_run0.bind (run row27823Orientation.signs 32 0xa094a062ba81a981a281a1b0a094a184ba81a981a1b084a0a094a062ba81a981a281a1b021b0a094a18482b1ba81a981b251a1b021b084a0a094a06260b1ba81)) = box27823_15_gram38_run32 := by decide +kernel

private theorem box27823_15_gram38_run : box27823_15_gram34_right.bind (run row27823Orientation.signs 64 0xa094a062ba81a981a281a1b0a094a184ba81a981a1b084a0a094a062ba81a981a281a1b021b0a094a18482b1ba81a981b251a1b021b084a0a094a06260b1ba81a981a281b25161b021b0a18482b160b1b25161b021b0b251403121b060b18491439180918271b251903161b871b5b78598b395b385b391b381b380b353b1b031) = box27823_15_gram38_run32 :=
  run_from_eq row27823Orientation.signs 32 32 0xa094a062ba81a981a281a1b0a094a184ba81a981a1b084a0a094a062ba81a981a281a1b021b0a094a18482b1ba81a981b251a1b021b084a0a094a06260b1ba81a981a281b25161b021b0a18482b160b1b25161b021b0b251403121b060b18491439180918271b251903161b871b5b78598b395b385b391b381b380b353b1b031 box27823_15_gram38_run0_eq (box27823_15_gram38_run32_eq)

private def box27823_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram38_run32 0 0 1 11 (84489375682709) false).map Grid.toRows)
private def box27823_15_gram38_left : Option (Grid 12) := box27823_15_gram38_leftRows.map Grid.ofRows
private theorem box27823_15_gram38_left_eq : splitChild? row27823Orientation.signs box27823_15_gram38_run32 0 0 1 11 (84489375682709) false = box27823_15_gram38_left := by decide +kernel

private def box27823_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram38_run32 0 0 1 11 (84489375682709) true).map Grid.toRows)
private def box27823_15_gram38_right : Option (Grid 12) := box27823_15_gram38_rightRows.map Grid.ofRows
private theorem box27823_15_gram38_right_eq : splitChild? row27823Orientation.signs box27823_15_gram38_run32 0 0 1 11 (84489375682709) true = box27823_15_gram38_right := by decide +kernel

private def box27823_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram38_left.bind (run row27823Orientation.signs 32 0xb4a3ba93b493a3b243b1a2b132b1b2a14391ba81a941a341ba21a2b0a1b021b0b4a0b2103210a194a09491b381b39053a06253b160b150b1ba81a981a281b251b0315021a1b061b021b0))).map Grid.toRows)
private def box27823_15_gram39_run0 : Option (Grid 12) := box27823_15_gram39_run0Rows.map Grid.ofRows
private theorem box27823_15_gram39_run0_eq : (box27823_15_gram38_left.bind (run row27823Orientation.signs 32 0xb4a3ba93b493a3b243b1a2b132b1b2a14391ba81a941a341ba21a2b0a1b021b0b4a0b2103210a194a09491b381b39053a06253b160b150b1ba81a981a281b251b0315021a1b061b021b0)) = box27823_15_gram39_run0 := by decide +kernel

private def box27823_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram39_run0.bind (run row27823Orientation.signs 5 0xb4a3ba93b493a3b243b1))).map Grid.toRows)
private def box27823_15_gram39_run32 : Option (Grid 12) := box27823_15_gram39_run32Rows.map Grid.ofRows
private theorem box27823_15_gram39_run32_eq : (box27823_15_gram39_run0.bind (run row27823Orientation.signs 5 0xb4a3ba93b493a3b243b1)) = box27823_15_gram39_run32 := by decide +kernel

private theorem box27823_15_gram39_run : box27823_15_gram38_left.bind (run row27823Orientation.signs 37 0xb4a3ba93b493a3b243b1a2b132b1b2a14391ba81a941a341ba21a2b0a1b021b0b4a0b2103210a194a09491b381b39053a06253b160b150b1ba81a981a281b251b0315021a1b061b021b0) = box27823_15_gram39_run32 :=
  run_from_eq row27823Orientation.signs 32 5 0xb4a3ba93b493a3b243b1a2b132b1b2a14391ba81a941a341ba21a2b0a1b021b0b4a0b2103210a194a09491b381b39053a06253b160b150b1ba81a981a281b251b0315021a1b061b021b0 box27823_15_gram39_run0_eq (box27823_15_gram39_run32_eq)

def box27823_15_gram39 : Tree 12 := .close 37 0xb4a3ba93b493a3b243b1a2b132b1b2a14391ba81a941a341ba21a2b0a1b021b0b4a0b2103210a194a09491b381b39053a06253b160b150b1ba81a981a281b251b0315021a1b061b021b0
private theorem box27823_15_gram39_checked : box27823_15_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram39_run (by decide +kernel)

private def box27823_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram38_right.bind (run row27823Orientation.signs 24 0xba40ba20a094b493a06260b14391a981a2814031a1b061b8a18491b381b384939053a06253b143b160b150b1ba81b031))).map Grid.toRows)
private def box27823_15_gram40_run0 : Option (Grid 12) := box27823_15_gram40_run0Rows.map Grid.ofRows
private theorem box27823_15_gram40_run0_eq : (box27823_15_gram38_right.bind (run row27823Orientation.signs 24 0xba40ba20a094b493a06260b14391a981a2814031a1b061b8a18491b381b384939053a06253b143b160b150b1ba81b031)) = box27823_15_gram40_run0 := by decide +kernel

private theorem box27823_15_gram40_run : box27823_15_gram38_right.bind (run row27823Orientation.signs 24 0xba40ba20a094b493a06260b14391a981a2814031a1b061b8a18491b381b384939053a06253b143b160b150b1ba81b031) = box27823_15_gram40_run0 :=
  box27823_15_gram40_run0_eq

def box27823_15_gram40 : Tree 12 := .close 24 0xba40ba20a094b493a06260b14391a981a2814031a1b061b8a18491b381b384939053a06253b143b160b150b1ba81b031
private theorem box27823_15_gram40_checked : box27823_15_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram40_run (by decide +kernel)

def box27823_15_gram38 : Tree 12 := .split 64 0xa094a062ba81a981a281a1b0a094a184ba81a981a1b084a0a094a062ba81a981a281a1b021b0a094a18482b1ba81a981b251a1b021b084a0a094a06260b1ba81a981a281b25161b021b0a18482b160b1b25161b021b0b251403121b060b18491439180918271b251903161b871b5b78598b395b385b391b381b380b353b1b031 1 11 (84489375682709) box27823_15_gram39 box27823_15_gram40
private theorem box27823_15_gram38_checked : box27823_15_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram38_run box27823_15_gram38_left_eq box27823_15_gram38_right_eq box27823_15_gram39_checked box27823_15_gram40_checked

def box27823_15_gram34 : Tree 12 := .split 6 0x91408593849384b153b143b1 3 11 (-86997053395471) box27823_15_gram35 box27823_15_gram38
private theorem box27823_15_gram34_checked : box27823_15_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram34_run box27823_15_gram34_left_eq box27823_15_gram34_right_eq box27823_15_gram35_checked box27823_15_gram38_checked

private def box27823_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram33_right.bind (run row27823Orientation.signs 13 0xa0419140a1844031a1b871b5849384b154b143b1ba81b781b041))).map Grid.toRows)
private def box27823_15_gram41_run0 : Option (Grid 12) := box27823_15_gram41_run0Rows.map Grid.ofRows
private theorem box27823_15_gram41_run0_eq : (box27823_15_gram33_right.bind (run row27823Orientation.signs 13 0xa0419140a1844031a1b871b5849384b154b143b1ba81b781b041)) = box27823_15_gram41_run0 := by decide +kernel

private theorem box27823_15_gram41_run : box27823_15_gram33_right.bind (run row27823Orientation.signs 13 0xa0419140a1844031a1b871b5849384b154b143b1ba81b781b041) = box27823_15_gram41_run0 :=
  box27823_15_gram41_run0_eq

private def box27823_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram41_run0 0 0 3 11 (-86997053395471) false).map Grid.toRows)
private def box27823_15_gram41_left : Option (Grid 12) := box27823_15_gram41_leftRows.map Grid.ofRows
private theorem box27823_15_gram41_left_eq : splitChild? row27823Orientation.signs box27823_15_gram41_run0 0 0 3 11 (-86997053395471) false = box27823_15_gram41_left := by decide +kernel

private def box27823_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram41_run0 0 0 3 11 (-86997053395471) true).map Grid.toRows)
private def box27823_15_gram41_right : Option (Grid 12) := box27823_15_gram41_rightRows.map Grid.ofRows
private theorem box27823_15_gram41_right_eq : splitChild? row27823Orientation.signs box27823_15_gram41_run0 0 0 3 11 (-86997053395471) true = box27823_15_gram41_right := by decide +kernel

private def box27823_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram41_left.bind (run row27823Orientation.signs 32 0xa2b0a0b2a062a2b4605365b242b063b9b2539681534142a661b354b1a2b0549064a8a2b384939083a0626052a2b180915041423140313250a3b4a0b4a18498b391b380b3b4938493b253a3b163b143b150b1b031))).map Grid.toRows)
private def box27823_15_gram42_run0 : Option (Grid 12) := box27823_15_gram42_run0Rows.map Grid.ofRows
private theorem box27823_15_gram42_run0_eq : (box27823_15_gram41_left.bind (run row27823Orientation.signs 32 0xa2b0a0b2a062a2b4605365b242b063b9b2539681534142a661b354b1a2b0549064a8a2b384939083a0626052a2b180915041423140313250a3b4a0b4a18498b391b380b3b4938493b253a3b163b143b150b1b031)) = box27823_15_gram42_run0 := by decide +kernel

private def box27823_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram42_run0.bind (run row27823Orientation.signs 10 0xa2b0a0b2a062a2b4605365b242b063b9b2539681))).map Grid.toRows)
private def box27823_15_gram42_run32 : Option (Grid 12) := box27823_15_gram42_run32Rows.map Grid.ofRows
private theorem box27823_15_gram42_run32_eq : (box27823_15_gram42_run0.bind (run row27823Orientation.signs 10 0xa2b0a0b2a062a2b4605365b242b063b9b2539681)) = box27823_15_gram42_run32 := by decide +kernel

private theorem box27823_15_gram42_run : box27823_15_gram41_left.bind (run row27823Orientation.signs 42 0xa2b0a0b2a062a2b4605365b242b063b9b2539681534142a661b354b1a2b0549064a8a2b384939083a0626052a2b180915041423140313250a3b4a0b4a18498b391b380b3b4938493b253a3b163b143b150b1b031) = box27823_15_gram42_run32 :=
  run_from_eq row27823Orientation.signs 32 10 0xa2b0a0b2a062a2b4605365b242b063b9b2539681534142a661b354b1a2b0549064a8a2b384939083a0626052a2b180915041423140313250a3b4a0b4a18498b391b380b3b4938493b253a3b163b143b150b1b031 box27823_15_gram42_run0_eq (box27823_15_gram42_run32_eq)

private def box27823_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram42_run32 0 0 1 11 (98533333867619) false).map Grid.toRows)
private def box27823_15_gram42_left : Option (Grid 12) := box27823_15_gram42_leftRows.map Grid.ofRows
private theorem box27823_15_gram42_left_eq : splitChild? row27823Orientation.signs box27823_15_gram42_run32 0 0 1 11 (98533333867619) false = box27823_15_gram42_left := by decide +kernel

private def box27823_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram42_run32 0 0 1 11 (98533333867619) true).map Grid.toRows)
private def box27823_15_gram42_right : Option (Grid 12) := box27823_15_gram42_rightRows.map Grid.ofRows
private theorem box27823_15_gram42_right_eq : splitChild? row27823Orientation.signs box27823_15_gram42_run32 0 0 1 11 (98533333867619) true = box27823_15_gram42_right := by decide +kernel

private def box27823_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram42_left.bind (run row27823Orientation.signs 10 0xba42ba8142b0b240b42042ba81b3b25353b1b031))).map Grid.toRows)
private def box27823_15_gram43_run0 : Option (Grid 12) := box27823_15_gram43_run0Rows.map Grid.ofRows
private theorem box27823_15_gram43_run0_eq : (box27823_15_gram42_left.bind (run row27823Orientation.signs 10 0xba42ba8142b0b240b42042ba81b3b25353b1b031)) = box27823_15_gram43_run0 := by decide +kernel

private theorem box27823_15_gram43_run : box27823_15_gram42_left.bind (run row27823Orientation.signs 10 0xba42ba8142b0b240b42042ba81b3b25353b1b031) = box27823_15_gram43_run0 :=
  box27823_15_gram43_run0_eq

def box27823_15_gram43 : Tree 12 := .close 10 0xba42ba8142b0b240b42042ba81b3b25353b1b031
private theorem box27823_15_gram43_checked : box27823_15_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram43_run (by decide +kernel)

private def box27823_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram42_right.bind (run row27823Orientation.signs 7 0xb0a4b493a0b243b1ba81b041b031))).map Grid.toRows)
private def box27823_15_gram44_run0 : Option (Grid 12) := box27823_15_gram44_run0Rows.map Grid.ofRows
private theorem box27823_15_gram44_run0_eq : (box27823_15_gram42_right.bind (run row27823Orientation.signs 7 0xb0a4b493a0b243b1ba81b041b031)) = box27823_15_gram44_run0 := by decide +kernel

private theorem box27823_15_gram44_run : box27823_15_gram42_right.bind (run row27823Orientation.signs 7 0xb0a4b493a0b243b1ba81b041b031) = box27823_15_gram44_run0 :=
  box27823_15_gram44_run0_eq

def box27823_15_gram44 : Tree 12 := .close 7 0xb0a4b493a0b243b1ba81b041b031
private theorem box27823_15_gram44_checked : box27823_15_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram44_run (by decide +kernel)

def box27823_15_gram42 : Tree 12 := .split 42 0xa2b0a0b2a062a2b4605365b242b063b9b2539681534142a661b354b1a2b0549064a8a2b384939083a0626052a2b180915041423140313250a3b4a0b4a18498b391b380b3b4938493b253a3b163b143b150b1b031 1 11 (98533333867619) box27823_15_gram43 box27823_15_gram44
private theorem box27823_15_gram42_checked : box27823_15_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram42_run box27823_15_gram42_left_eq box27823_15_gram42_right_eq box27823_15_gram43_checked box27823_15_gram44_checked

private def box27823_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram41_right.bind (run row27823Orientation.signs 23 0xa2b0a0b2a2b097b8a094a06260b1ba81a981b78161b8a18481b38193a2b1903121b098b395b391b3b25353b1b031))).map Grid.toRows)
private def box27823_15_gram45_run0 : Option (Grid 12) := box27823_15_gram45_run0Rows.map Grid.ofRows
private theorem box27823_15_gram45_run0_eq : (box27823_15_gram41_right.bind (run row27823Orientation.signs 23 0xa2b0a0b2a2b097b8a094a06260b1ba81a981b78161b8a18481b38193a2b1903121b098b395b391b3b25353b1b031)) = box27823_15_gram45_run0 := by decide +kernel

private theorem box27823_15_gram45_run : box27823_15_gram41_right.bind (run row27823Orientation.signs 23 0xa2b0a0b2a2b097b8a094a06260b1ba81a981b78161b8a18481b38193a2b1903121b098b395b391b3b25353b1b031) = box27823_15_gram45_run0 :=
  box27823_15_gram45_run0_eq

private def box27823_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram45_run0 0 0 1 11 (98533333867619) false).map Grid.toRows)
private def box27823_15_gram45_left : Option (Grid 12) := box27823_15_gram45_leftRows.map Grid.ofRows
private theorem box27823_15_gram45_left_eq : splitChild? row27823Orientation.signs box27823_15_gram45_run0 0 0 1 11 (98533333867619) false = box27823_15_gram45_left := by decide +kernel

private def box27823_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram45_run0 0 0 1 11 (98533333867619) true).map Grid.toRows)
private def box27823_15_gram45_right : Option (Grid 12) := box27823_15_gram45_rightRows.map Grid.ofRows
private theorem box27823_15_gram45_right_eq : splitChild? row27823Orientation.signs box27823_15_gram45_run0 0 0 1 11 (98533333867619) true = box27823_15_gram45_right := by decide +kernel

private def box27823_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram45_left.bind (run row27823Orientation.signs 18 0xba40ba20a094b253a072a981a1b0709595b391b381b3b4939053a06253b160b150b1b031))).map Grid.toRows)
private def box27823_15_gram46_run0 : Option (Grid 12) := box27823_15_gram46_run0Rows.map Grid.ofRows
private theorem box27823_15_gram46_run0_eq : (box27823_15_gram45_left.bind (run row27823Orientation.signs 18 0xba40ba20a094b253a072a981a1b0709595b391b381b3b4939053a06253b160b150b1b031)) = box27823_15_gram46_run0 := by decide +kernel

private theorem box27823_15_gram46_run : box27823_15_gram45_left.bind (run row27823Orientation.signs 18 0xba40ba20a094b253a072a981a1b0709595b391b381b3b4939053a06253b160b150b1b031) = box27823_15_gram46_run0 :=
  box27823_15_gram46_run0_eq

def box27823_15_gram46 : Tree 12 := .close 18 0xba40ba20a094b253a072a981a1b0709595b391b381b3b4939053a06253b160b150b1b031
private theorem box27823_15_gram46_checked : box27823_15_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram46_run (by decide +kernel)

private def box27823_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram45_right.bind (run row27823Orientation.signs 32 0xb240b21042ba40ba21a771b5b0a4a184b4938493a07284b143b1ba81b7814281a2b0a1b0b4a071b57095a0b495b381b3b493b2539053a0b253b143b150b1ba81b781b031))).map Grid.toRows)
private def box27823_15_gram47_run0 : Option (Grid 12) := box27823_15_gram47_run0Rows.map Grid.ofRows
private theorem box27823_15_gram47_run0_eq : (box27823_15_gram45_right.bind (run row27823Orientation.signs 32 0xb240b21042ba40ba21a771b5b0a4a184b4938493a07284b143b1ba81b7814281a2b0a1b0b4a071b57095a0b495b381b3b493b2539053a0b253b143b150b1ba81b781b031)) = box27823_15_gram47_run0 := by decide +kernel

private def box27823_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram47_run0.bind (run row27823Orientation.signs 2 0xb240b210))).map Grid.toRows)
private def box27823_15_gram47_run32 : Option (Grid 12) := box27823_15_gram47_run32Rows.map Grid.ofRows
private theorem box27823_15_gram47_run32_eq : (box27823_15_gram47_run0.bind (run row27823Orientation.signs 2 0xb240b210)) = box27823_15_gram47_run32 := by decide +kernel

private theorem box27823_15_gram47_run : box27823_15_gram45_right.bind (run row27823Orientation.signs 34 0xb240b21042ba40ba21a771b5b0a4a184b4938493a07284b143b1ba81b7814281a2b0a1b0b4a071b57095a0b495b381b3b493b2539053a0b253b143b150b1ba81b781b031) = box27823_15_gram47_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0xb240b21042ba40ba21a771b5b0a4a184b4938493a07284b143b1ba81b7814281a2b0a1b0b4a071b57095a0b495b381b3b493b2539053a0b253b143b150b1ba81b781b031 box27823_15_gram47_run0_eq (box27823_15_gram47_run32_eq)

def box27823_15_gram47 : Tree 12 := .close 34 0xb240b21042ba40ba21a771b5b0a4a184b4938493a07284b143b1ba81b7814281a2b0a1b0b4a071b57095a0b495b381b3b493b2539053a0b253b143b150b1ba81b781b031
private theorem box27823_15_gram47_checked : box27823_15_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram47_run (by decide +kernel)

def box27823_15_gram45 : Tree 12 := .split 23 0xa2b0a0b2a2b097b8a094a06260b1ba81a981b78161b8a18481b38193a2b1903121b098b395b391b3b25353b1b031 1 11 (98533333867619) box27823_15_gram46 box27823_15_gram47
private theorem box27823_15_gram45_checked : box27823_15_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram45_run box27823_15_gram45_left_eq box27823_15_gram45_right_eq box27823_15_gram46_checked box27823_15_gram47_checked

def box27823_15_gram41 : Tree 12 := .split 13 0xa0419140a1844031a1b871b5849384b154b143b1ba81b781b041 3 11 (-86997053395471) box27823_15_gram42 box27823_15_gram45
private theorem box27823_15_gram41_checked : box27823_15_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram41_run box27823_15_gram41_left_eq box27823_15_gram41_right_eq box27823_15_gram42_checked box27823_15_gram45_checked

def box27823_15_gram33 : Tree 12 := .split 0 0x0 1 11 (91511354775164) box27823_15_gram34 box27823_15_gram41
private theorem box27823_15_gram33_checked : box27823_15_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram33_run box27823_15_gram33_left_eq box27823_15_gram33_right_eq box27823_15_gram34_checked box27823_15_gram41_checked

private def box27823_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram32_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_15_gram48_run0 : Option (Grid 12) := box27823_15_gram48_run0Rows.map Grid.ofRows
private theorem box27823_15_gram48_run0_eq : (box27823_15_gram32_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_15_gram48_run0 := by decide +kernel

private theorem box27823_15_gram48_run : box27823_15_gram32_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_15_gram48_run0 :=
  box27823_15_gram48_run0_eq

private def box27823_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram48_run0 0 0 1 11 (91511354775164) false).map Grid.toRows)
private def box27823_15_gram48_left : Option (Grid 12) := box27823_15_gram48_leftRows.map Grid.ofRows
private theorem box27823_15_gram48_left_eq : splitChild? row27823Orientation.signs box27823_15_gram48_run0 0 0 1 11 (91511354775164) false = box27823_15_gram48_left := by decide +kernel

private def box27823_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram48_run0 0 0 1 11 (91511354775164) true).map Grid.toRows)
private def box27823_15_gram48_right : Option (Grid 12) := box27823_15_gram48_rightRows.map Grid.ofRows
private theorem box27823_15_gram48_right_eq : splitChild? row27823Orientation.signs box27823_15_gram48_run0 0 0 1 11 (91511354775164) true = box27823_15_gram48_right := by decide +kernel

private def box27823_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram48_left.bind (run row27823Orientation.signs 8 0x3210b25121b0b21091b881b3b251b031))).map Grid.toRows)
private def box27823_15_gram49_run0 : Option (Grid 12) := box27823_15_gram49_run0Rows.map Grid.ofRows
private theorem box27823_15_gram49_run0_eq : (box27823_15_gram48_left.bind (run row27823Orientation.signs 8 0x3210b25121b0b21091b881b3b251b031)) = box27823_15_gram49_run0 := by decide +kernel

private theorem box27823_15_gram49_run : box27823_15_gram48_left.bind (run row27823Orientation.signs 8 0x3210b25121b0b21091b881b3b251b031) = box27823_15_gram49_run0 :=
  box27823_15_gram49_run0_eq

private def box27823_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram49_run0 0 0 3 11 (-70676858697795) false).map Grid.toRows)
private def box27823_15_gram49_left : Option (Grid 12) := box27823_15_gram49_leftRows.map Grid.ofRows
private theorem box27823_15_gram49_left_eq : splitChild? row27823Orientation.signs box27823_15_gram49_run0 0 0 3 11 (-70676858697795) false = box27823_15_gram49_left := by decide +kernel

private def box27823_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram49_run0 0 0 3 11 (-70676858697795) true).map Grid.toRows)
private def box27823_15_gram49_right : Option (Grid 12) := box27823_15_gram49_rightRows.map Grid.ofRows
private theorem box27823_15_gram49_right_eq : splitChild? row27823Orientation.signs box27823_15_gram49_run0 0 0 3 11 (-70676858697795) true = box27823_15_gram49_right := by decide +kernel

private def box27823_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram49_left.bind (run row27823Orientation.signs 32 0xa094a9b3a3b2b2a1ba81b281a281a941a341ba21a821a180a094a18482b3a372a06260b182a1a981a281403161b021b08490321073b861b8a18482b384938193b75332b18491439180918271b251903121b098b391b381b380b3b031))).map Grid.toRows)
private def box27823_15_gram50_run0 : Option (Grid 12) := box27823_15_gram50_run0Rows.map Grid.ofRows
private theorem box27823_15_gram50_run0_eq : (box27823_15_gram49_left.bind (run row27823Orientation.signs 32 0xa094a9b3a3b2b2a1ba81b281a281a941a341ba21a821a180a094a18482b3a372a06260b182a1a981a281403161b021b08490321073b861b8a18482b384938193b75332b18491439180918271b251903121b098b391b381b380b3b031)) = box27823_15_gram50_run0 := by decide +kernel

private def box27823_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram50_run0.bind (run row27823Orientation.signs 14 0xa094a9b3a3b2b2a1ba81b281a281a941a341ba21a821a180a094a184))).map Grid.toRows)
private def box27823_15_gram50_run32 : Option (Grid 12) := box27823_15_gram50_run32Rows.map Grid.ofRows
private theorem box27823_15_gram50_run32_eq : (box27823_15_gram50_run0.bind (run row27823Orientation.signs 14 0xa094a9b3a3b2b2a1ba81b281a281a941a341ba21a821a180a094a184)) = box27823_15_gram50_run32 := by decide +kernel

private theorem box27823_15_gram50_run : box27823_15_gram49_left.bind (run row27823Orientation.signs 46 0xa094a9b3a3b2b2a1ba81b281a281a941a341ba21a821a180a094a18482b3a372a06260b182a1a981a281403161b021b08490321073b861b8a18482b384938193b75332b18491439180918271b251903121b098b391b381b380b3b031) = box27823_15_gram50_run32 :=
  run_from_eq row27823Orientation.signs 32 14 0xa094a9b3a3b2b2a1ba81b281a281a941a341ba21a821a180a094a18482b3a372a06260b182a1a981a281403161b021b08490321073b861b8a18482b384938193b75332b18491439180918271b251903121b098b391b381b380b3b031 box27823_15_gram50_run0_eq (box27823_15_gram50_run32_eq)

def box27823_15_gram50 : Tree 12 := .close 46 0xa094a9b3a3b2b2a1ba81b281a281a941a341ba21a821a180a094a18482b3a372a06260b182a1a981a281403161b021b08490321073b861b8a18482b384938193b75332b18491439180918271b251903121b098b391b381b380b3b031
private theorem box27823_15_gram50_checked : box27823_15_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram50_run (by decide +kernel)

private def box27823_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram49_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_15_gram51_run0 : Option (Grid 12) := box27823_15_gram51_run0Rows.map Grid.ofRows
private theorem box27823_15_gram51_run0_eq : (box27823_15_gram49_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_15_gram51_run0 := by decide +kernel

private theorem box27823_15_gram51_run : box27823_15_gram49_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_15_gram51_run0 :=
  box27823_15_gram51_run0_eq

def box27823_15_gram51 : Tree 12 := .close 1 0x98b3
private theorem box27823_15_gram51_checked : box27823_15_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram51_run (by decide +kernel)

def box27823_15_gram49 : Tree 12 := .split 8 0x3210b25121b0b21091b881b3b251b031 3 11 (-70676858697795) box27823_15_gram50 box27823_15_gram51
private theorem box27823_15_gram49_checked : box27823_15_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram49_run box27823_15_gram49_left_eq box27823_15_gram49_right_eq box27823_15_gram50_checked box27823_15_gram51_checked

private def box27823_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram48_right.bind (run row27823Orientation.signs 3 0x91408593b781))).map Grid.toRows)
private def box27823_15_gram52_run0 : Option (Grid 12) := box27823_15_gram52_run0Rows.map Grid.ofRows
private theorem box27823_15_gram52_run0_eq : (box27823_15_gram48_right.bind (run row27823Orientation.signs 3 0x91408593b781)) = box27823_15_gram52_run0 := by decide +kernel

private theorem box27823_15_gram52_run : box27823_15_gram48_right.bind (run row27823Orientation.signs 3 0x91408593b781) = box27823_15_gram52_run0 :=
  box27823_15_gram52_run0_eq

private def box27823_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram52_run0 0 0 3 11 (-70676858697795) false).map Grid.toRows)
private def box27823_15_gram52_left : Option (Grid 12) := box27823_15_gram52_leftRows.map Grid.ofRows
private theorem box27823_15_gram52_left_eq : splitChild? row27823Orientation.signs box27823_15_gram52_run0 0 0 3 11 (-70676858697795) false = box27823_15_gram52_left := by decide +kernel

private def box27823_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram52_run0 0 0 3 11 (-70676858697795) true).map Grid.toRows)
private def box27823_15_gram52_right : Option (Grid 12) := box27823_15_gram52_rightRows.map Grid.ofRows
private theorem box27823_15_gram52_right_eq : splitChild? row27823Orientation.signs box27823_15_gram52_run0 0 0 3 11 (-70676858697795) true = box27823_15_gram52_right := by decide +kernel

private def box27823_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram52_left.bind (run row27823Orientation.signs 32 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a062ba81a981a2814031a184849382b160b143918091903121b097b861b8b78598b395b385b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_15_gram53_run0 : Option (Grid 12) := box27823_15_gram53_run0Rows.map Grid.ofRows
private theorem box27823_15_gram53_run0_eq : (box27823_15_gram52_left.bind (run row27823Orientation.signs 32 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a062ba81a981a2814031a184849382b160b143918091903121b097b861b8b78598b395b385b391b381b380b3b25353b1b031)) = box27823_15_gram53_run0 := by decide +kernel

private def box27823_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram53_run0.bind (run row27823Orientation.signs 32 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8))).map Grid.toRows)
private def box27823_15_gram53_run32 : Option (Grid 12) := box27823_15_gram53_run32Rows.map Grid.ofRows
private theorem box27823_15_gram53_run32_eq : (box27823_15_gram53_run0.bind (run row27823Orientation.signs 32 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8)) = box27823_15_gram53_run32 := by decide +kernel

private def box27823_15_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram53_run32.bind (run row27823Orientation.signs 20 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81))).map Grid.toRows)
private def box27823_15_gram53_run64 : Option (Grid 12) := box27823_15_gram53_run64Rows.map Grid.ofRows
private theorem box27823_15_gram53_run64_eq : (box27823_15_gram53_run32.bind (run row27823Orientation.signs 20 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81)) = box27823_15_gram53_run64 := by decide +kernel

private theorem box27823_15_gram53_run : box27823_15_gram52_left.bind (run row27823Orientation.signs 84 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a062ba81a981a2814031a184849382b160b143918091903121b097b861b8b78598b395b385b391b381b380b3b25353b1b031) = box27823_15_gram53_run64 :=
  run_from_eq row27823Orientation.signs 32 52 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a062ba81a981a2814031a184849382b160b143918091903121b097b861b8b78598b395b385b391b381b380b3b25353b1b031 box27823_15_gram53_run0_eq (run_from_eq row27823Orientation.signs 32 20 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8 box27823_15_gram53_run32_eq (box27823_15_gram53_run64_eq))

private def box27823_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram53_run64 0 0 1 11 (98533333867619) false).map Grid.toRows)
private def box27823_15_gram53_left : Option (Grid 12) := box27823_15_gram53_leftRows.map Grid.ofRows
private theorem box27823_15_gram53_left_eq : splitChild? row27823Orientation.signs box27823_15_gram53_run64 0 0 1 11 (98533333867619) false = box27823_15_gram53_left := by decide +kernel

private def box27823_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram53_run64 0 0 1 11 (98533333867619) true).map Grid.toRows)
private def box27823_15_gram53_right : Option (Grid 12) := box27823_15_gram53_rightRows.map Grid.ofRows
private theorem box27823_15_gram53_right_eq : splitChild? row27823Orientation.signs box27823_15_gram53_run64 0 0 1 11 (98533333867619) true = box27823_15_gram53_right := by decide +kernel

private def box27823_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram53_left.bind (run row27823Orientation.signs 27 0xba20b21021a771b5a194a094a981b781a1b0ba4071b5b785a09485b391b381b39053a06253b160b150b1ba81a981b481b031a2b0a180))).map Grid.toRows)
private def box27823_15_gram54_run0 : Option (Grid 12) := box27823_15_gram54_run0Rows.map Grid.ofRows
private theorem box27823_15_gram54_run0_eq : (box27823_15_gram53_left.bind (run row27823Orientation.signs 27 0xba20b21021a771b5a194a094a981b781a1b0ba4071b5b785a09485b391b381b39053a06253b160b150b1ba81a981b481b031a2b0a180)) = box27823_15_gram54_run0 := by decide +kernel

private theorem box27823_15_gram54_run : box27823_15_gram53_left.bind (run row27823Orientation.signs 27 0xba20b21021a771b5a194a094a981b781a1b0ba4071b5b785a09485b391b381b39053a06253b160b150b1ba81a981b481b031a2b0a180) = box27823_15_gram54_run0 :=
  box27823_15_gram54_run0_eq

def box27823_15_gram54 : Tree 12 := .close 27 0xba20b21021a771b5a194a094a981b781a1b0ba4071b5b785a09485b391b381b39053a06253b160b150b1ba81a981b481b031a2b0a180
private theorem box27823_15_gram54_checked : box27823_15_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram54_run (by decide +kernel)

private def box27823_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram53_right.bind (run row27823Orientation.signs 32 0x8120821021a782a671b580a4a094a1848493a07284b143b1a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b381b380b3b2539053a06285b153b160b150b1ba81b781b481b031a2b0))).map Grid.toRows)
private def box27823_15_gram55_run0 : Option (Grid 12) := box27823_15_gram55_run0Rows.map Grid.ofRows
private theorem box27823_15_gram55_run0_eq : (box27823_15_gram53_right.bind (run row27823Orientation.signs 32 0x8120821021a782a671b580a4a094a1848493a07284b143b1a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b381b380b3b2539053a06285b153b160b150b1ba81b781b481b031a2b0)) = box27823_15_gram55_run0 := by decide +kernel

private def box27823_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram55_run0.bind (run row27823Orientation.signs 6 0x8120821021a782a671b580a4))).map Grid.toRows)
private def box27823_15_gram55_run32 : Option (Grid 12) := box27823_15_gram55_run32Rows.map Grid.ofRows
private theorem box27823_15_gram55_run32_eq : (box27823_15_gram55_run0.bind (run row27823Orientation.signs 6 0x8120821021a782a671b580a4)) = box27823_15_gram55_run32 := by decide +kernel

private theorem box27823_15_gram55_run : box27823_15_gram53_right.bind (run row27823Orientation.signs 38 0x8120821021a782a671b580a4a094a1848493a07284b143b1a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b381b380b3b2539053a06285b153b160b150b1ba81b781b481b031a2b0) = box27823_15_gram55_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0x8120821021a782a671b580a4a094a1848493a07284b143b1a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b381b380b3b2539053a06285b153b160b150b1ba81b781b481b031a2b0 box27823_15_gram55_run0_eq (box27823_15_gram55_run32_eq)

def box27823_15_gram55 : Tree 12 := .close 38 0x8120821021a782a671b580a4a094a1848493a07284b143b1a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b381b380b3b2539053a06285b153b160b150b1ba81b781b481b031a2b0
private theorem box27823_15_gram55_checked : box27823_15_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram55_run (by decide +kernel)

def box27823_15_gram53 : Tree 12 := .split 84 0xa094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a06260b1ba81a981a2b0a18061a8a094a062ba81a981a2b0a180a094a062ba81a981a2814031a184849382b160b143918091903121b097b861b8b78598b395b385b391b381b380b3b25353b1b031 1 11 (98533333867619) box27823_15_gram54 box27823_15_gram55
private theorem box27823_15_gram53_checked : box27823_15_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram53_run box27823_15_gram53_left_eq box27823_15_gram53_right_eq box27823_15_gram54_checked box27823_15_gram55_checked

private def box27823_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram52_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_15_gram56_run0 : Option (Grid 12) := box27823_15_gram56_run0Rows.map Grid.ofRows
private theorem box27823_15_gram56_run0_eq : (box27823_15_gram52_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_15_gram56_run0 := by decide +kernel

private theorem box27823_15_gram56_run : box27823_15_gram52_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_15_gram56_run0 :=
  box27823_15_gram56_run0_eq

def box27823_15_gram56 : Tree 12 := .close 1 0x98b3
private theorem box27823_15_gram56_checked : box27823_15_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram56_run (by decide +kernel)

def box27823_15_gram52 : Tree 12 := .split 3 0x91408593b781 3 11 (-70676858697795) box27823_15_gram53 box27823_15_gram56
private theorem box27823_15_gram52_checked : box27823_15_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram52_run box27823_15_gram52_left_eq box27823_15_gram52_right_eq box27823_15_gram53_checked box27823_15_gram56_checked

def box27823_15_gram48 : Tree 12 := .split 1 0x98b3 1 11 (91511354775164) box27823_15_gram49 box27823_15_gram52
private theorem box27823_15_gram48_checked : box27823_15_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram48_run box27823_15_gram48_left_eq box27823_15_gram48_right_eq box27823_15_gram49_checked box27823_15_gram52_checked

def box27823_15_gram32 : Tree 12 := .split 2 0xa1b8b041 3 11 (-78836956046633) box27823_15_gram33 box27823_15_gram48
private theorem box27823_15_gram32_checked : box27823_15_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram32_run box27823_15_gram32_left_eq box27823_15_gram32_right_eq box27823_15_gram33_checked box27823_15_gram48_checked

def box27823_15_gram24 : Tree 12 := .split 0 0x0 1 11 (77467396590255) box27823_15_gram25 box27823_15_gram32
private theorem box27823_15_gram24_checked : box27823_15_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram24_run box27823_15_gram24_left_eq box27823_15_gram24_right_eq box27823_15_gram25_checked box27823_15_gram32_checked

private def box27823_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram23_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_15_gram57_run0 : Option (Grid 12) := box27823_15_gram57_run0Rows.map Grid.ofRows
private theorem box27823_15_gram57_run0_eq : (box27823_15_gram23_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_15_gram57_run0 := by decide +kernel

private theorem box27823_15_gram57_run : box27823_15_gram23_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_15_gram57_run0 :=
  box27823_15_gram57_run0_eq

def box27823_15_gram57 : Tree 12 := .close 1 0x98b3
private theorem box27823_15_gram57_checked : box27823_15_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram57_run (by decide +kernel)

def box27823_15_gram23 : Tree 12 := .split 3 0x4210321021b5 3 11 (-62516761348956) box27823_15_gram24 box27823_15_gram57
theorem box27823_15_gram23_checked : box27823_15_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram23_run box27823_15_gram23_left_eq box27823_15_gram23_right_eq box27823_15_gram24_checked box27823_15_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
