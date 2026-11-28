module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box04.Bounds

/-! # Gram checks for row 27823 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093))).map Grid.toRows)
private def box27823_4_gram20_run0 : Option (Grid 12) := box27823_4_gram20_run0Rows.map Grid.ofRows
private theorem box27823_4_gram20_run0_eq : (box27823_4_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093)) = box27823_4_gram20_run0 := by decide +kernel

private theorem box27823_4_gram20_run : box27823_4_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093) = box27823_4_gram20_run0 :=
  box27823_4_gram20_run0_eq

private def box27823_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram20_run0 0 0 1 11 (104424416747320) false).map Grid.toRows)
private def box27823_4_gram20_left : Option (Grid 12) := box27823_4_gram20_leftRows.map Grid.ofRows
private theorem box27823_4_gram20_left_eq : splitChild? row27823Orientation.signs box27823_4_gram20_run0 0 0 1 11 (104424416747320) false = box27823_4_gram20_left := by decide +kernel

private def box27823_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram20_run0 0 0 1 11 (104424416747320) true).map Grid.toRows)
private def box27823_4_gram20_right : Option (Grid 12) := box27823_4_gram20_rightRows.map Grid.ofRows
private theorem box27823_4_gram20_right_eq : splitChild? row27823Orientation.signs box27823_4_gram20_run0 0 0 1 11 (104424416747320) true = box27823_4_gram20_right := by decide +kernel

private theorem box27823_4_gram21_run : box27823_4_gram20_left.bind (run row27823Orientation.signs 0 0x0) = box27823_4_gram20_left :=
  run_from_zero row27823Orientation.signs 0 box27823_4_gram20_left

private def box27823_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram20_left 0 0 3 11 (-59295569200859) false).map Grid.toRows)
private def box27823_4_gram21_left : Option (Grid 12) := box27823_4_gram21_leftRows.map Grid.ofRows
private theorem box27823_4_gram21_left_eq : splitChild? row27823Orientation.signs box27823_4_gram20_left 0 0 3 11 (-59295569200859) false = box27823_4_gram21_left := by decide +kernel

private def box27823_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram20_left 0 0 3 11 (-59295569200859) true).map Grid.toRows)
private def box27823_4_gram21_right : Option (Grid 12) := box27823_4_gram21_rightRows.map Grid.ofRows
private theorem box27823_4_gram21_right_eq : splitChild? row27823Orientation.signs box27823_4_gram20_left 0 0 3 11 (-59295569200859) true = box27823_4_gram21_right := by decide +kernel

private def box27823_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram21_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_4_gram22_run0 : Option (Grid 12) := box27823_4_gram22_run0Rows.map Grid.ofRows
private theorem box27823_4_gram22_run0_eq : (box27823_4_gram21_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_4_gram22_run0 := by decide +kernel

private theorem box27823_4_gram22_run : box27823_4_gram21_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_4_gram22_run0 :=
  box27823_4_gram22_run0_eq

private def box27823_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram22_run0 0 0 1 11 (64584334151507) false).map Grid.toRows)
private def box27823_4_gram22_left : Option (Grid 12) := box27823_4_gram22_leftRows.map Grid.ofRows
private theorem box27823_4_gram22_left_eq : splitChild? row27823Orientation.signs box27823_4_gram22_run0 0 0 1 11 (64584334151507) false = box27823_4_gram22_left := by decide +kernel

private def box27823_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram22_run0 0 0 1 11 (64584334151507) true).map Grid.toRows)
private def box27823_4_gram22_right : Option (Grid 12) := box27823_4_gram22_rightRows.map Grid.ofRows
private theorem box27823_4_gram22_right_eq : splitChild? row27823Orientation.signs box27823_4_gram22_run0 0 0 1 11 (64584334151507) true = box27823_4_gram22_right := by decide +kernel

private def box27823_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram22_left.bind (run row27823Orientation.signs 32 0x32b150b1b251b0315021213032109253b152605232b150b1b251b2312130321032b1b2512130321092b6b15232b1b2512130b210321032b1b2512130321032b1b25121b0b251b051b031))).map Grid.toRows)
private def box27823_4_gram23_run0 : Option (Grid 12) := box27823_4_gram23_run0Rows.map Grid.ofRows
private theorem box27823_4_gram23_run0_eq : (box27823_4_gram22_left.bind (run row27823Orientation.signs 32 0x32b150b1b251b0315021213032109253b152605232b150b1b251b2312130321032b1b2512130321092b6b15232b1b2512130b210321032b1b2512130321032b1b25121b0b251b051b031)) = box27823_4_gram23_run0 := by decide +kernel

private def box27823_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram23_run0.bind (run row27823Orientation.signs 5 0x32b150b1b251b0315021))).map Grid.toRows)
private def box27823_4_gram23_run32 : Option (Grid 12) := box27823_4_gram23_run32Rows.map Grid.ofRows
private theorem box27823_4_gram23_run32_eq : (box27823_4_gram23_run0.bind (run row27823Orientation.signs 5 0x32b150b1b251b0315021)) = box27823_4_gram23_run32 := by decide +kernel

private theorem box27823_4_gram23_run : box27823_4_gram22_left.bind (run row27823Orientation.signs 37 0x32b150b1b251b0315021213032109253b152605232b150b1b251b2312130321032b1b2512130321092b6b15232b1b2512130b210321032b1b2512130321032b1b25121b0b251b051b031) = box27823_4_gram23_run32 :=
  run_from_eq row27823Orientation.signs 32 5 0x32b150b1b251b0315021213032109253b152605232b150b1b251b2312130321032b1b2512130321092b6b15232b1b2512130b210321032b1b2512130321032b1b25121b0b251b051b031 box27823_4_gram23_run0_eq (box27823_4_gram23_run32_eq)

private def box27823_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram23_run32 0 0 3 11 (-79990883837333) false).map Grid.toRows)
private def box27823_4_gram23_left : Option (Grid 12) := box27823_4_gram23_leftRows.map Grid.ofRows
private theorem box27823_4_gram23_left_eq : splitChild? row27823Orientation.signs box27823_4_gram23_run32 0 0 3 11 (-79990883837333) false = box27823_4_gram23_left := by decide +kernel

private def box27823_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram23_run32 0 0 3 11 (-79990883837333) true).map Grid.toRows)
private def box27823_4_gram23_right : Option (Grid 12) := box27823_4_gram23_rightRows.map Grid.ofRows
private theorem box27823_4_gram23_right_eq : splitChild? row27823Orientation.signs box27823_4_gram23_run32 0 0 3 11 (-79990883837333) true = box27823_4_gram23_right := by decide +kernel

private def box27823_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram23_left.bind (run row27823Orientation.signs 32 0x502163b9968321306320321063b99683605232b150b1b251b051b231b031502121306320321063b9a19491b39683b1529152605232b150b1b251b231b03121306320321091b898b38493b152605243b132b1b251b23121303210))).map Grid.toRows)
private def box27823_4_gram24_run0 : Option (Grid 12) := box27823_4_gram24_run0Rows.map Grid.ofRows
private theorem box27823_4_gram24_run0_eq : (box27823_4_gram23_left.bind (run row27823Orientation.signs 32 0x502163b9968321306320321063b99683605232b150b1b251b051b231b031502121306320321063b9a19491b39683b1529152605232b150b1b251b231b03121306320321091b898b38493b152605243b132b1b251b23121303210)) = box27823_4_gram24_run0 := by decide +kernel

private def box27823_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram24_run0.bind (run row27823Orientation.signs 13 0x502163b9968321306320321063b99683605232b150b1b251b051))).map Grid.toRows)
private def box27823_4_gram24_run32 : Option (Grid 12) := box27823_4_gram24_run32Rows.map Grid.ofRows
private theorem box27823_4_gram24_run32_eq : (box27823_4_gram24_run0.bind (run row27823Orientation.signs 13 0x502163b9968321306320321063b99683605232b150b1b251b051)) = box27823_4_gram24_run32 := by decide +kernel

private theorem box27823_4_gram24_run : box27823_4_gram23_left.bind (run row27823Orientation.signs 45 0x502163b9968321306320321063b99683605232b150b1b251b051b231b031502121306320321063b9a19491b39683b1529152605232b150b1b251b231b03121306320321091b898b38493b152605243b132b1b251b23121303210) = box27823_4_gram24_run32 :=
  run_from_eq row27823Orientation.signs 32 13 0x502163b9968321306320321063b99683605232b150b1b251b051b231b031502121306320321063b9a19491b39683b1529152605232b150b1b251b231b03121306320321091b898b38493b152605243b132b1b251b23121303210 box27823_4_gram24_run0_eq (box27823_4_gram24_run32_eq)

private def box27823_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram24_run32 0 0 1 11 (46371641051889) false).map Grid.toRows)
private def box27823_4_gram24_left : Option (Grid 12) := box27823_4_gram24_leftRows.map Grid.ofRows
private theorem box27823_4_gram24_left_eq : splitChild? row27823Orientation.signs box27823_4_gram24_run32 0 0 1 11 (46371641051889) false = box27823_4_gram24_left := by decide +kernel

private def box27823_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram24_run32 0 0 1 11 (46371641051889) true).map Grid.toRows)
private def box27823_4_gram24_right : Option (Grid 12) := box27823_4_gram24_rightRows.map Grid.ofRows
private theorem box27823_4_gram24_right_eq : splitChild? row27823Orientation.signs box27823_4_gram24_run32 0 0 1 11 (46371641051889) true = box27823_4_gram24_right := by decide +kernel

private def box27823_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box27823_4_gram25_run0 : Option (Grid 12) := box27823_4_gram25_run0Rows.map Grid.ofRows
private theorem box27823_4_gram25_run0_eq : (box27823_4_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051)) = box27823_4_gram25_run0 := by decide +kernel

private theorem box27823_4_gram25_run : box27823_4_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051) = box27823_4_gram25_run0 :=
  box27823_4_gram25_run0_eq

def box27823_4_gram25 : Tree 12 := .close 2 0x10b3b051
private theorem box27823_4_gram25_checked : box27823_4_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram25_run (by decide +kernel)

private def box27823_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram24_right.bind (run row27823Orientation.signs 32 0x321032b921a892b6a18481939683b263913282b1a281b2519231849021306320321063b932b992b6819396839053605365b2a18282b180b1b251b0519231502121b063205310b210321063b991b381939653605365b2915284b153b132b150b1b251b2319231b031213063203210))).map Grid.toRows)
private def box27823_4_gram26_run0 : Option (Grid 12) := box27823_4_gram26_run0Rows.map Grid.ofRows
private theorem box27823_4_gram26_run0_eq : (box27823_4_gram24_right.bind (run row27823Orientation.signs 32 0x321032b921a892b6a18481939683b263913282b1a281b2519231849021306320321063b932b992b6819396839053605365b2a18282b180b1b251b0519231502121b063205310b210321063b991b381939653605365b2915284b153b132b150b1b251b2319231b031213063203210)) = box27823_4_gram26_run0 := by decide +kernel

private def box27823_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram26_run0.bind (run row27823Orientation.signs 23 0x321032b921a892b6a18481939683b263913282b1a281b2519231849021306320321063b932b992b6819396839053))).map Grid.toRows)
private def box27823_4_gram26_run32 : Option (Grid 12) := box27823_4_gram26_run32Rows.map Grid.ofRows
private theorem box27823_4_gram26_run32_eq : (box27823_4_gram26_run0.bind (run row27823Orientation.signs 23 0x321032b921a892b6a18481939683b263913282b1a281b2519231849021306320321063b932b992b6819396839053)) = box27823_4_gram26_run32 := by decide +kernel

private theorem box27823_4_gram26_run : box27823_4_gram24_right.bind (run row27823Orientation.signs 55 0x321032b921a892b6a18481939683b263913282b1a281b2519231849021306320321063b932b992b6819396839053605365b2a18282b180b1b251b0519231502121b063205310b210321063b991b381939653605365b2915284b153b132b150b1b251b2319231b031213063203210) = box27823_4_gram26_run32 :=
  run_from_eq row27823Orientation.signs 32 23 0x321032b921a892b6a18481939683b263913282b1a281b2519231849021306320321063b932b992b6819396839053605365b2a18282b180b1b251b0519231502121b063205310b210321063b991b381939653605365b2915284b153b132b150b1b251b2319231b031213063203210 box27823_4_gram26_run0_eq (box27823_4_gram26_run32_eq)

def box27823_4_gram26 : Tree 12 := .close 55 0x321032b921a892b6a18481939683b263913282b1a281b2519231849021306320321063b932b992b6819396839053605365b2a18282b180b1b251b0519231502121b063205310b210321063b991b381939653605365b2915284b153b132b150b1b251b2319231b031213063203210
private theorem box27823_4_gram26_checked : box27823_4_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram26_run (by decide +kernel)

def box27823_4_gram24 : Tree 12 := .split 45 0x502163b9968321306320321063b99683605232b150b1b251b051b231b031502121306320321063b9a19491b39683b1529152605232b150b1b251b231b03121306320321091b898b38493b152605243b132b1b251b23121303210 1 11 (46371641051889) box27823_4_gram25 box27823_4_gram26
private theorem box27823_4_gram24_checked : box27823_4_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram24_run box27823_4_gram24_left_eq box27823_4_gram24_right_eq box27823_4_gram25_checked box27823_4_gram26_checked

private def box27823_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram23_right.bind (run row27823Orientation.signs 30 0x913232b1b261923161b02130321032b961a892b661b5a19492b391b381b321b3965365b291b260b2a182b15282b152b1b251b2312130632053103210))).map Grid.toRows)
private def box27823_4_gram27_run0 : Option (Grid 12) := box27823_4_gram27_run0Rows.map Grid.ofRows
private theorem box27823_4_gram27_run0_eq : (box27823_4_gram23_right.bind (run row27823Orientation.signs 30 0x913232b1b261923161b02130321032b961a892b661b5a19492b391b381b321b3965365b291b260b2a182b15282b152b1b251b2312130632053103210)) = box27823_4_gram27_run0 := by decide +kernel

private theorem box27823_4_gram27_run : box27823_4_gram23_right.bind (run row27823Orientation.signs 30 0x913232b1b261923161b02130321032b961a892b661b5a19492b391b381b321b3965365b291b260b2a182b15282b152b1b251b2312130632053103210) = box27823_4_gram27_run0 :=
  box27823_4_gram27_run0_eq

def box27823_4_gram27 : Tree 12 := .close 30 0x913232b1b261923161b02130321032b961a892b661b5a19492b391b381b321b3965365b291b260b2a182b15282b152b1b251b2312130632053103210
private theorem box27823_4_gram27_checked : box27823_4_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram27_run (by decide +kernel)

def box27823_4_gram23 : Tree 12 := .split 37 0x32b150b1b251b0315021213032109253b152605232b150b1b251b2312130321032b1b2512130321092b6b15232b1b2512130b210321032b1b2512130321032b1b25121b0b251b051b031 3 11 (-79990883837333) box27823_4_gram24 box27823_4_gram27
private theorem box27823_4_gram23_checked : box27823_4_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram23_run box27823_4_gram23_left_eq box27823_4_gram23_right_eq box27823_4_gram24_checked box27823_4_gram27_checked

private def box27823_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram22_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_4_gram28_run0 : Option (Grid 12) := box27823_4_gram28_run0Rows.map Grid.ofRows
private theorem box27823_4_gram28_run0_eq : (box27823_4_gram22_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_4_gram28_run0 := by decide +kernel

private theorem box27823_4_gram28_run : box27823_4_gram22_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_4_gram28_run0 :=
  box27823_4_gram28_run0_eq

private def box27823_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram28_run0 0 0 3 11 (-79990883837333) false).map Grid.toRows)
private def box27823_4_gram28_left : Option (Grid 12) := box27823_4_gram28_leftRows.map Grid.ofRows
private theorem box27823_4_gram28_left_eq : splitChild? row27823Orientation.signs box27823_4_gram28_run0 0 0 3 11 (-79990883837333) false = box27823_4_gram28_left := by decide +kernel

private def box27823_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram28_run0 0 0 3 11 (-79990883837333) true).map Grid.toRows)
private def box27823_4_gram28_right : Option (Grid 12) := box27823_4_gram28_rightRows.map Grid.ofRows
private theorem box27823_4_gram28_right_eq : splitChild? row27823Orientation.signs box27823_4_gram28_run0 0 0 3 11 (-79990883837333) true = box27823_4_gram28_right := by decide +kernel

private def box27823_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram28_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_4_gram29_run0 : Option (Grid 12) := box27823_4_gram29_run0Rows.map Grid.ofRows
private theorem box27823_4_gram29_run0_eq : (box27823_4_gram28_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_4_gram29_run0 := by decide +kernel

private theorem box27823_4_gram29_run : box27823_4_gram28_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_4_gram29_run0 :=
  box27823_4_gram29_run0_eq

private def box27823_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram29_run0 0 0 1 11 (84504375449413) false).map Grid.toRows)
private def box27823_4_gram29_left : Option (Grid 12) := box27823_4_gram29_leftRows.map Grid.ofRows
private theorem box27823_4_gram29_left_eq : splitChild? row27823Orientation.signs box27823_4_gram29_run0 0 0 1 11 (84504375449413) false = box27823_4_gram29_left := by decide +kernel

private def box27823_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram29_run0 0 0 1 11 (84504375449413) true).map Grid.toRows)
private def box27823_4_gram29_right : Option (Grid 12) := box27823_4_gram29_rightRows.map Grid.ofRows
private theorem box27823_4_gram29_right_eq : splitChild? row27823Orientation.signs box27823_4_gram29_run0 0 0 1 11 (84504375449413) true = box27823_4_gram29_right := by decide +kernel

private def box27823_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram29_left.bind (run row27823Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27823_4_gram30_run0 : Option (Grid 12) := box27823_4_gram30_run0Rows.map Grid.ofRows
private theorem box27823_4_gram30_run0_eq : (box27823_4_gram29_left.bind (run row27823Orientation.signs 2 0x91b881b3)) = box27823_4_gram30_run0 := by decide +kernel

private theorem box27823_4_gram30_run : box27823_4_gram29_left.bind (run row27823Orientation.signs 2 0x91b881b3) = box27823_4_gram30_run0 :=
  box27823_4_gram30_run0_eq

private def box27823_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram30_run0 0 0 3 11 (-90338541155570) false).map Grid.toRows)
private def box27823_4_gram30_left : Option (Grid 12) := box27823_4_gram30_leftRows.map Grid.ofRows
private theorem box27823_4_gram30_left_eq : splitChild? row27823Orientation.signs box27823_4_gram30_run0 0 0 3 11 (-90338541155570) false = box27823_4_gram30_left := by decide +kernel

private def box27823_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram30_run0 0 0 3 11 (-90338541155570) true).map Grid.toRows)
private def box27823_4_gram30_right : Option (Grid 12) := box27823_4_gram30_rightRows.map Grid.ofRows
private theorem box27823_4_gram30_right_eq : splitChild? row27823Orientation.signs box27823_4_gram30_run0 0 0 3 11 (-90338541155570) true = box27823_4_gram30_right := by decide +kernel

private def box27823_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram30_left.bind (run row27823Orientation.signs 18 0xa094a062a981a281608161a8a1848493819361b021b061b898b391b380b3b25343b1b031))).map Grid.toRows)
private def box27823_4_gram31_run0 : Option (Grid 12) := box27823_4_gram31_run0Rows.map Grid.ofRows
private theorem box27823_4_gram31_run0_eq : (box27823_4_gram30_left.bind (run row27823Orientation.signs 18 0xa094a062a981a281608161a8a1848493819361b021b061b898b391b380b3b25343b1b031)) = box27823_4_gram31_run0 := by decide +kernel

private theorem box27823_4_gram31_run : box27823_4_gram30_left.bind (run row27823Orientation.signs 18 0xa094a062a981a281608161a8a1848493819361b021b061b898b391b380b3b25343b1b031) = box27823_4_gram31_run0 :=
  box27823_4_gram31_run0_eq

def box27823_4_gram31 : Tree 12 := .close 18 0xa094a062a981a281608161a8a1848493819361b021b061b898b391b380b3b25343b1b031
private theorem box27823_4_gram31_checked : box27823_4_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram31_run (by decide +kernel)

private def box27823_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram30_right.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484934391903121b061b8a19498b391b381b3b031))).map Grid.toRows)
private def box27823_4_gram32_run0 : Option (Grid 12) := box27823_4_gram32_run0Rows.map Grid.ofRows
private theorem box27823_4_gram32_run0_eq : (box27823_4_gram30_right.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484934391903121b061b8a19498b391b381b3b031)) = box27823_4_gram32_run0 := by decide +kernel

private theorem box27823_4_gram32_run : box27823_4_gram30_right.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484934391903121b061b8a19498b391b381b3b031) = box27823_4_gram32_run0 :=
  box27823_4_gram32_run0_eq

def box27823_4_gram32 : Tree 12 := .close 17 0xa094a06260b1a981a28161a8a18484934391903121b061b8a19498b391b381b3b031
private theorem box27823_4_gram32_checked : box27823_4_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram32_run (by decide +kernel)

def box27823_4_gram30 : Tree 12 := .split 2 0x91b881b3 3 11 (-90338541155570) box27823_4_gram31 box27823_4_gram32
private theorem box27823_4_gram30_checked : box27823_4_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram30_run box27823_4_gram30_left_eq box27823_4_gram30_right_eq box27823_4_gram31_checked box27823_4_gram32_checked

private def box27823_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram29_right.bind (run row27823Orientation.signs 8 0xa186618461b864a8849384b143b1b041))).map Grid.toRows)
private def box27823_4_gram33_run0 : Option (Grid 12) := box27823_4_gram33_run0Rows.map Grid.ofRows
private theorem box27823_4_gram33_run0_eq : (box27823_4_gram29_right.bind (run row27823Orientation.signs 8 0xa186618461b864a8849384b143b1b041)) = box27823_4_gram33_run0 := by decide +kernel

private theorem box27823_4_gram33_run : box27823_4_gram29_right.bind (run row27823Orientation.signs 8 0xa186618461b864a8849384b143b1b041) = box27823_4_gram33_run0 :=
  box27823_4_gram33_run0_eq

private def box27823_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram33_run0 0 0 3 11 (-90338541155570) false).map Grid.toRows)
private def box27823_4_gram33_left : Option (Grid 12) := box27823_4_gram33_leftRows.map Grid.ofRows
private theorem box27823_4_gram33_left_eq : splitChild? row27823Orientation.signs box27823_4_gram33_run0 0 0 3 11 (-90338541155570) false = box27823_4_gram33_left := by decide +kernel

private def box27823_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram33_run0 0 0 3 11 (-90338541155570) true).map Grid.toRows)
private def box27823_4_gram33_right : Option (Grid 12) := box27823_4_gram33_rightRows.map Grid.ofRows
private theorem box27823_4_gram33_right_eq : splitChild? row27823Orientation.signs box27823_4_gram33_run0 0 0 3 11 (-90338541155570) true = box27823_4_gram33_right := by decide +kernel

private def box27823_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram33_left.bind (run row27823Orientation.signs 21 0x94a0a94090a4a0949083a06260b48091a981a28164a8a18484934031215098b391b3b49343b150b1b031))).map Grid.toRows)
private def box27823_4_gram34_run0 : Option (Grid 12) := box27823_4_gram34_run0Rows.map Grid.ofRows
private theorem box27823_4_gram34_run0_eq : (box27823_4_gram33_left.bind (run row27823Orientation.signs 21 0x94a0a94090a4a0949083a06260b48091a981a28164a8a18484934031215098b391b3b49343b150b1b031)) = box27823_4_gram34_run0 := by decide +kernel

private theorem box27823_4_gram34_run : box27823_4_gram33_left.bind (run row27823Orientation.signs 21 0x94a0a94090a4a0949083a06260b48091a981a28164a8a18484934031215098b391b3b49343b150b1b031) = box27823_4_gram34_run0 :=
  box27823_4_gram34_run0_eq

def box27823_4_gram34 : Tree 12 := .close 21 0x94a0a94090a4a0949083a06260b48091a981a28164a8a18484934031215098b391b3b49343b150b1b031
private theorem box27823_4_gram34_checked : box27823_4_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram34_run (by decide +kernel)

private def box27823_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram33_right.bind (run row27823Orientation.signs 17 0x913090a49053a062a981a28121b0a184608498b391b381b380b3b25353b150b1b031))).map Grid.toRows)
private def box27823_4_gram35_run0 : Option (Grid 12) := box27823_4_gram35_run0Rows.map Grid.ofRows
private theorem box27823_4_gram35_run0_eq : (box27823_4_gram33_right.bind (run row27823Orientation.signs 17 0x913090a49053a062a981a28121b0a184608498b391b381b380b3b25353b150b1b031)) = box27823_4_gram35_run0 := by decide +kernel

private theorem box27823_4_gram35_run : box27823_4_gram33_right.bind (run row27823Orientation.signs 17 0x913090a49053a062a981a28121b0a184608498b391b381b380b3b25353b150b1b031) = box27823_4_gram35_run0 :=
  box27823_4_gram35_run0_eq

def box27823_4_gram35 : Tree 12 := .close 17 0x913090a49053a062a981a28121b0a184608498b391b381b380b3b25353b150b1b031
private theorem box27823_4_gram35_checked : box27823_4_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram35_run (by decide +kernel)

def box27823_4_gram33 : Tree 12 := .split 8 0xa186618461b864a8849384b143b1b041 3 11 (-90338541155570) box27823_4_gram34 box27823_4_gram35
private theorem box27823_4_gram33_checked : box27823_4_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram33_run box27823_4_gram33_left_eq box27823_4_gram33_right_eq box27823_4_gram34_checked box27823_4_gram35_checked

def box27823_4_gram29 : Tree 12 := .split 1 0x98b3 1 11 (84504375449413) box27823_4_gram30 box27823_4_gram33
private theorem box27823_4_gram29_checked : box27823_4_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram29_run box27823_4_gram29_left_eq box27823_4_gram29_right_eq box27823_4_gram30_checked box27823_4_gram33_checked

private theorem box27823_4_gram36_run : box27823_4_gram28_right.bind (run row27823Orientation.signs 0 0x0) = box27823_4_gram28_right :=
  run_from_zero row27823Orientation.signs 0 box27823_4_gram28_right

private def box27823_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram28_right 0 0 1 11 (84504375449413) false).map Grid.toRows)
private def box27823_4_gram36_left : Option (Grid 12) := box27823_4_gram36_leftRows.map Grid.ofRows
private theorem box27823_4_gram36_left_eq : splitChild? row27823Orientation.signs box27823_4_gram28_right 0 0 1 11 (84504375449413) false = box27823_4_gram36_left := by decide +kernel

private def box27823_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram28_right 0 0 1 11 (84504375449413) true).map Grid.toRows)
private def box27823_4_gram36_right : Option (Grid 12) := box27823_4_gram36_rightRows.map Grid.ofRows
private theorem box27823_4_gram36_right_eq : splitChild? row27823Orientation.signs box27823_4_gram28_right 0 0 1 11 (84504375449413) true = box27823_4_gram36_right := by decide +kernel

private def box27823_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram36_left.bind (run row27823Orientation.signs 11 0xb251502121b0b210321061b88493b25353b150b1b031))).map Grid.toRows)
private def box27823_4_gram37_run0 : Option (Grid 12) := box27823_4_gram37_run0Rows.map Grid.ofRows
private theorem box27823_4_gram37_run0_eq : (box27823_4_gram36_left.bind (run row27823Orientation.signs 11 0xb251502121b0b210321061b88493b25353b150b1b031)) = box27823_4_gram37_run0 := by decide +kernel

private theorem box27823_4_gram37_run : box27823_4_gram36_left.bind (run row27823Orientation.signs 11 0xb251502121b0b210321061b88493b25353b150b1b031) = box27823_4_gram37_run0 :=
  box27823_4_gram37_run0_eq

private def box27823_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram37_run0 0 0 3 11 (-69643226519096) false).map Grid.toRows)
private def box27823_4_gram37_left : Option (Grid 12) := box27823_4_gram37_leftRows.map Grid.ofRows
private theorem box27823_4_gram37_left_eq : splitChild? row27823Orientation.signs box27823_4_gram37_run0 0 0 3 11 (-69643226519096) false = box27823_4_gram37_left := by decide +kernel

private def box27823_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram37_run0 0 0 3 11 (-69643226519096) true).map Grid.toRows)
private def box27823_4_gram37_right : Option (Grid 12) := box27823_4_gram37_rightRows.map Grid.ofRows
private theorem box27823_4_gram37_right_eq : splitChild? row27823Orientation.signs box27823_4_gram37_run0 0 0 3 11 (-69643226519096) true = box27823_4_gram37_right := by decide +kernel

private def box27823_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram37_left.bind (run row27823Orientation.signs 22 0xa062a281a08160818261a041a82161a8a184819382b161b021b08490a19498b391b381b380b3905353b1b031))).map Grid.toRows)
private def box27823_4_gram38_run0 : Option (Grid 12) := box27823_4_gram38_run0Rows.map Grid.ofRows
private theorem box27823_4_gram38_run0_eq : (box27823_4_gram37_left.bind (run row27823Orientation.signs 22 0xa062a281a08160818261a041a82161a8a184819382b161b021b08490a19498b391b381b380b3905353b1b031)) = box27823_4_gram38_run0 := by decide +kernel

private theorem box27823_4_gram38_run : box27823_4_gram37_left.bind (run row27823Orientation.signs 22 0xa062a281a08160818261a041a82161a8a184819382b161b021b08490a19498b391b381b380b3905353b1b031) = box27823_4_gram38_run0 :=
  box27823_4_gram38_run0_eq

def box27823_4_gram38 : Tree 12 := .close 22 0xa062a281a08160818261a041a82161a8a184819382b161b021b08490a19498b391b381b380b3905353b1b031
private theorem box27823_4_gram38_checked : box27823_4_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram38_run (by decide +kernel)

private def box27823_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram37_right.bind (run row27823Orientation.signs 23 0x321021a8a18482b132b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031))).map Grid.toRows)
private def box27823_4_gram39_run0 : Option (Grid 12) := box27823_4_gram39_run0Rows.map Grid.ofRows
private theorem box27823_4_gram39_run0_eq : (box27823_4_gram37_right.bind (run row27823Orientation.signs 23 0x321021a8a18482b132b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031)) = box27823_4_gram39_run0 := by decide +kernel

private theorem box27823_4_gram39_run : box27823_4_gram37_right.bind (run row27823Orientation.signs 23 0x321021a8a18482b132b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031) = box27823_4_gram39_run0 :=
  box27823_4_gram39_run0_eq

def box27823_4_gram39 : Tree 12 := .close 23 0x321021a8a18482b132b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031
private theorem box27823_4_gram39_checked : box27823_4_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram39_run (by decide +kernel)

def box27823_4_gram37 : Tree 12 := .split 11 0xb251502121b0b210321061b88493b25353b150b1b031 3 11 (-69643226519096) box27823_4_gram38 box27823_4_gram39
private theorem box27823_4_gram37_checked : box27823_4_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram37_run box27823_4_gram37_left_eq box27823_4_gram37_right_eq box27823_4_gram38_checked box27823_4_gram39_checked

private def box27823_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram36_right.bind (run row27823Orientation.signs 5 0x425121b05490b253b031))).map Grid.toRows)
private def box27823_4_gram40_run0 : Option (Grid 12) := box27823_4_gram40_run0Rows.map Grid.ofRows
private theorem box27823_4_gram40_run0_eq : (box27823_4_gram36_right.bind (run row27823Orientation.signs 5 0x425121b05490b253b031)) = box27823_4_gram40_run0 := by decide +kernel

private theorem box27823_4_gram40_run : box27823_4_gram36_right.bind (run row27823Orientation.signs 5 0x425121b05490b253b031) = box27823_4_gram40_run0 :=
  box27823_4_gram40_run0_eq

private def box27823_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram40_run0 0 0 3 11 (-69643226519096) false).map Grid.toRows)
private def box27823_4_gram40_left : Option (Grid 12) := box27823_4_gram40_leftRows.map Grid.ofRows
private theorem box27823_4_gram40_left_eq : splitChild? row27823Orientation.signs box27823_4_gram40_run0 0 0 3 11 (-69643226519096) false = box27823_4_gram40_left := by decide +kernel

private def box27823_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram40_run0 0 0 3 11 (-69643226519096) true).map Grid.toRows)
private def box27823_4_gram40_right : Option (Grid 12) := box27823_4_gram40_rightRows.map Grid.ofRows
private theorem box27823_4_gram40_right_eq : splitChild? row27823Orientation.signs box27823_4_gram40_run0 0 0 3 11 (-69643226519096) true = box27823_4_gram40_right := by decide +kernel

private def box27823_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram40_left.bind (run row27823Orientation.signs 27 0xa940a91090a4a094a06260b1a981a28161a8a18482b384903210a194849343918091a981903121b061b898b391b381b380b3b253b031))).map Grid.toRows)
private def box27823_4_gram41_run0 : Option (Grid 12) := box27823_4_gram41_run0Rows.map Grid.ofRows
private theorem box27823_4_gram41_run0_eq : (box27823_4_gram40_left.bind (run row27823Orientation.signs 27 0xa940a91090a4a094a06260b1a981a28161a8a18482b384903210a194849343918091a981903121b061b898b391b381b380b3b253b031)) = box27823_4_gram41_run0 := by decide +kernel

private theorem box27823_4_gram41_run : box27823_4_gram40_left.bind (run row27823Orientation.signs 27 0xa940a91090a4a094a06260b1a981a28161a8a18482b384903210a194849343918091a981903121b061b898b391b381b380b3b253b031) = box27823_4_gram41_run0 :=
  box27823_4_gram41_run0_eq

def box27823_4_gram41 : Tree 12 := .close 27 0xa940a91090a4a094a06260b1a981a28161a8a18482b384903210a194849343918091a981903121b061b898b391b381b380b3b253b031
private theorem box27823_4_gram41_checked : box27823_4_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram41_run (by decide +kernel)

private def box27823_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram40_right.bind (run row27823Orientation.signs 27 0x4290924092b642b6b25392539681b4816481b26142314031321061b864a84391903161b021b0849098b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_4_gram42_run0 : Option (Grid 12) := box27823_4_gram42_run0Rows.map Grid.ofRows
private theorem box27823_4_gram42_run0_eq : (box27823_4_gram40_right.bind (run row27823Orientation.signs 27 0x4290924092b642b6b25392539681b4816481b26142314031321061b864a84391903161b021b0849098b391b381b380b3b25353b1b031)) = box27823_4_gram42_run0 := by decide +kernel

private theorem box27823_4_gram42_run : box27823_4_gram40_right.bind (run row27823Orientation.signs 27 0x4290924092b642b6b25392539681b4816481b26142314031321061b864a84391903161b021b0849098b391b381b380b3b25353b1b031) = box27823_4_gram42_run0 :=
  box27823_4_gram42_run0_eq

def box27823_4_gram42 : Tree 12 := .close 27 0x4290924092b642b6b25392539681b4816481b26142314031321061b864a84391903161b021b0849098b391b381b380b3b25353b1b031
private theorem box27823_4_gram42_checked : box27823_4_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram42_run (by decide +kernel)

def box27823_4_gram40 : Tree 12 := .split 5 0x425121b05490b253b031 3 11 (-69643226519096) box27823_4_gram41 box27823_4_gram42
private theorem box27823_4_gram40_checked : box27823_4_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram40_run box27823_4_gram40_left_eq box27823_4_gram40_right_eq box27823_4_gram41_checked box27823_4_gram42_checked

def box27823_4_gram36 : Tree 12 := .split 0 0x0 1 11 (84504375449413) box27823_4_gram37 box27823_4_gram40
private theorem box27823_4_gram36_checked : box27823_4_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram36_run box27823_4_gram36_left_eq box27823_4_gram36_right_eq box27823_4_gram37_checked box27823_4_gram40_checked

def box27823_4_gram28 : Tree 12 := .split 1 0xb041 3 11 (-79990883837333) box27823_4_gram29 box27823_4_gram36
private theorem box27823_4_gram28_checked : box27823_4_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram28_run box27823_4_gram28_left_eq box27823_4_gram28_right_eq box27823_4_gram29_checked box27823_4_gram36_checked

def box27823_4_gram22 : Tree 12 := .split 1 0x98b3 1 11 (64584334151507) box27823_4_gram23 box27823_4_gram28
private theorem box27823_4_gram22_checked : box27823_4_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram22_run box27823_4_gram22_left_eq box27823_4_gram22_right_eq box27823_4_gram23_checked box27823_4_gram28_checked

private def box27823_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram21_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_4_gram43_run0 : Option (Grid 12) := box27823_4_gram43_run0Rows.map Grid.ofRows
private theorem box27823_4_gram43_run0_eq : (box27823_4_gram21_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_4_gram43_run0 := by decide +kernel

private theorem box27823_4_gram43_run : box27823_4_gram21_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_4_gram43_run0 :=
  box27823_4_gram43_run0_eq

def box27823_4_gram43 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_4_gram43_checked : box27823_4_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram43_run (by decide +kernel)

def box27823_4_gram21 : Tree 12 := .split 0 0x0 3 11 (-59295569200859) box27823_4_gram22 box27823_4_gram43
private theorem box27823_4_gram21_checked : box27823_4_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram21_run box27823_4_gram21_left_eq box27823_4_gram21_right_eq box27823_4_gram22_checked box27823_4_gram43_checked

private def box27823_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram20_right.bind (run row27823Orientation.signs 5 0xa1b871b5ba81b781b041))).map Grid.toRows)
private def box27823_4_gram44_run0 : Option (Grid 12) := box27823_4_gram44_run0Rows.map Grid.ofRows
private theorem box27823_4_gram44_run0_eq : (box27823_4_gram20_right.bind (run row27823Orientation.signs 5 0xa1b871b5ba81b781b041)) = box27823_4_gram44_run0 := by decide +kernel

private theorem box27823_4_gram44_run : box27823_4_gram20_right.bind (run row27823Orientation.signs 5 0xa1b871b5ba81b781b041) = box27823_4_gram44_run0 :=
  box27823_4_gram44_run0_eq

private def box27823_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram44_run0 0 0 3 11 (-59295569200859) false).map Grid.toRows)
private def box27823_4_gram44_left : Option (Grid 12) := box27823_4_gram44_leftRows.map Grid.ofRows
private theorem box27823_4_gram44_left_eq : splitChild? row27823Orientation.signs box27823_4_gram44_run0 0 0 3 11 (-59295569200859) false = box27823_4_gram44_left := by decide +kernel

private def box27823_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram44_run0 0 0 3 11 (-59295569200859) true).map Grid.toRows)
private def box27823_4_gram44_right : Option (Grid 12) := box27823_4_gram44_rightRows.map Grid.ofRows
private theorem box27823_4_gram44_right_eq : splitChild? row27823Orientation.signs box27823_4_gram44_run0 0 0 3 11 (-59295569200859) true = box27823_4_gram44_right := by decide +kernel

private def box27823_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram44_left.bind (run row27823Orientation.signs 2 0x73b898b3))).map Grid.toRows)
private def box27823_4_gram45_run0 : Option (Grid 12) := box27823_4_gram45_run0Rows.map Grid.ofRows
private theorem box27823_4_gram45_run0_eq : (box27823_4_gram44_left.bind (run row27823Orientation.signs 2 0x73b898b3)) = box27823_4_gram45_run0 := by decide +kernel

private theorem box27823_4_gram45_run : box27823_4_gram44_left.bind (run row27823Orientation.signs 2 0x73b898b3) = box27823_4_gram45_run0 :=
  box27823_4_gram45_run0_eq

private def box27823_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram45_run0 0 0 1 11 (140587620980033) false).map Grid.toRows)
private def box27823_4_gram45_left : Option (Grid 12) := box27823_4_gram45_leftRows.map Grid.ofRows
private theorem box27823_4_gram45_left_eq : splitChild? row27823Orientation.signs box27823_4_gram45_run0 0 0 1 11 (140587620980033) false = box27823_4_gram45_left := by decide +kernel

private def box27823_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram45_run0 0 0 1 11 (140587620980033) true).map Grid.toRows)
private def box27823_4_gram45_right : Option (Grid 12) := box27823_4_gram45_rightRows.map Grid.ofRows
private theorem box27823_4_gram45_right_eq : splitChild? row27823Orientation.signs box27823_4_gram45_run0 0 0 1 11 (140587620980033) true = box27823_4_gram45_right := by decide +kernel

private def box27823_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram45_left.bind (run row27823Orientation.signs 7 0x3210a281a041a184849384b143b1))).map Grid.toRows)
private def box27823_4_gram46_run0 : Option (Grid 12) := box27823_4_gram46_run0Rows.map Grid.ofRows
private theorem box27823_4_gram46_run0_eq : (box27823_4_gram45_left.bind (run row27823Orientation.signs 7 0x3210a281a041a184849384b143b1)) = box27823_4_gram46_run0 := by decide +kernel

private theorem box27823_4_gram46_run : box27823_4_gram45_left.bind (run row27823Orientation.signs 7 0x3210a281a041a184849384b143b1) = box27823_4_gram46_run0 :=
  box27823_4_gram46_run0_eq

private def box27823_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram46_run0 0 0 3 11 (-79990883837333) false).map Grid.toRows)
private def box27823_4_gram46_left : Option (Grid 12) := box27823_4_gram46_leftRows.map Grid.ofRows
private theorem box27823_4_gram46_left_eq : splitChild? row27823Orientation.signs box27823_4_gram46_run0 0 0 3 11 (-79990883837333) false = box27823_4_gram46_left := by decide +kernel

private def box27823_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram46_run0 0 0 3 11 (-79990883837333) true).map Grid.toRows)
private def box27823_4_gram46_right : Option (Grid 12) := box27823_4_gram46_rightRows.map Grid.ofRows
private theorem box27823_4_gram46_right_eq : splitChild? row27823Orientation.signs box27823_4_gram46_run0 0 0 3 11 (-79990883837333) true = box27823_4_gram46_right := by decide +kernel

private def box27823_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram46_left.bind (run row27823Orientation.signs 32 0xa820821080b921a7b0a490a480a4a09482b3a0628091a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031))).map Grid.toRows)
private def box27823_4_gram47_run0 : Option (Grid 12) := box27823_4_gram47_run0Rows.map Grid.ofRows
private theorem box27823_4_gram47_run0_eq : (box27823_4_gram46_left.bind (run row27823Orientation.signs 32 0xa820821080b921a7b0a490a480a4a09482b3a0628091a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031)) = box27823_4_gram47_run0 := by decide +kernel

private theorem box27823_4_gram47_run : box27823_4_gram46_left.bind (run row27823Orientation.signs 32 0xa820821080b921a7b0a490a480a4a09482b3a0628091a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031) = box27823_4_gram47_run0 :=
  box27823_4_gram47_run0_eq

def box27823_4_gram47 : Tree 12 := .close 32 0xa820821080b921a7b0a490a480a4a09482b3a0628091a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031
private theorem box27823_4_gram47_checked : box27823_4_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram47_run (by decide +kernel)

private def box27823_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram46_right.bind (run row27823Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box27823_4_gram48_run0 : Option (Grid 12) := box27823_4_gram48_run0Rows.map Grid.ofRows
private theorem box27823_4_gram48_run0_eq : (box27823_4_gram46_right.bind (run row27823Orientation.signs 1 0x63b8)) = box27823_4_gram48_run0 := by decide +kernel

private theorem box27823_4_gram48_run : box27823_4_gram46_right.bind (run row27823Orientation.signs 1 0x63b8) = box27823_4_gram48_run0 :=
  box27823_4_gram48_run0_eq

private def box27823_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram48_run0 0 0 1 11 (122506018863676) false).map Grid.toRows)
private def box27823_4_gram48_left : Option (Grid 12) := box27823_4_gram48_leftRows.map Grid.ofRows
private theorem box27823_4_gram48_left_eq : splitChild? row27823Orientation.signs box27823_4_gram48_run0 0 0 1 11 (122506018863676) false = box27823_4_gram48_left := by decide +kernel

private def box27823_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_4_gram48_run0 0 0 1 11 (122506018863676) true).map Grid.toRows)
private def box27823_4_gram48_right : Option (Grid 12) := box27823_4_gram48_rightRows.map Grid.ofRows
private theorem box27823_4_gram48_right_eq : splitChild? row27823Orientation.signs box27823_4_gram48_run0 0 0 1 11 (122506018863676) true = box27823_4_gram48_right := by decide +kernel

private def box27823_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram48_left.bind (run row27823Orientation.signs 32 0xb062b042b432b2614231b0212130b210321042b621b661b5b0a4b283a062653260b1a2812130b210321021a782a661b582b3b25363726532a281827121306320321021a782b3a281827121304210321021a782b3a2812130321021a782b3a2818271321021a7a28182b33250215064a861a8a184849384b143b150b1b481b031))).map Grid.toRows)
private def box27823_4_gram49_run0 : Option (Grid 12) := box27823_4_gram49_run0Rows.map Grid.ofRows
private theorem box27823_4_gram49_run0_eq : (box27823_4_gram48_left.bind (run row27823Orientation.signs 32 0xb062b042b432b2614231b0212130b210321042b621b661b5b0a4b283a062653260b1a2812130b210321021a782a661b582b3b25363726532a281827121306320321021a782b3a281827121304210321021a782b3a2812130321021a782b3a2818271321021a7a28182b33250215064a861a8a184849384b143b150b1b481b031)) = box27823_4_gram49_run0 := by decide +kernel

private def box27823_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram49_run0.bind (run row27823Orientation.signs 32 0xb062b042b432b2614231b0212130b210321042b621b661b5b0a4b283a062653260b1a2812130b210321021a782a661b582b3b25363726532a281827121306320))).map Grid.toRows)
private def box27823_4_gram49_run32 : Option (Grid 12) := box27823_4_gram49_run32Rows.map Grid.ofRows
private theorem box27823_4_gram49_run32_eq : (box27823_4_gram49_run0.bind (run row27823Orientation.signs 32 0xb062b042b432b2614231b0212130b210321042b621b661b5b0a4b283a062653260b1a2812130b210321021a782a661b582b3b25363726532a281827121306320)) = box27823_4_gram49_run32 := by decide +kernel

private theorem box27823_4_gram49_run : box27823_4_gram48_left.bind (run row27823Orientation.signs 64 0xb062b042b432b2614231b0212130b210321042b621b661b5b0a4b283a062653260b1a2812130b210321021a782a661b582b3b25363726532a281827121306320321021a782b3a281827121304210321021a782b3a2812130321021a782b3a2818271321021a7a28182b33250215064a861a8a184849384b143b150b1b481b031) = box27823_4_gram49_run32 :=
  run_from_eq row27823Orientation.signs 32 32 0xb062b042b432b2614231b0212130b210321042b621b661b5b0a4b283a062653260b1a2812130b210321021a782a661b582b3b25363726532a281827121306320321021a782b3a281827121304210321021a782b3a2812130321021a782b3a2818271321021a7a28182b33250215064a861a8a184849384b143b150b1b481b031 box27823_4_gram49_run0_eq (box27823_4_gram49_run32_eq)

def box27823_4_gram49 : Tree 12 := .close 64 0xb062b042b432b2614231b0212130b210321042b621b661b5b0a4b283a062653260b1a2812130b210321021a782a661b582b3b25363726532a281827121306320321021a782b3a281827121304210321021a782b3a2812130321021a782b3a2818271321021a7a28182b33250215064a861a8a184849384b143b150b1b481b031
private theorem box27823_4_gram49_checked : box27823_4_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box27823_4_gram49_run (by decide +kernel)

private def box27823_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram48_right.bind (run row27823Orientation.signs 20 0xa094a0727091a9819781a281827140312130321097b821a771b581b4a18491b3b493849343b1b781))).map Grid.toRows)
private def box27823_4_gram50_run0 : Option (Grid 12) := box27823_4_gram50_run0Rows.map Grid.ofRows
private theorem box27823_4_gram50_run0_eq : (box27823_4_gram48_right.bind (run row27823Orientation.signs 20 0xa094a0727091a9819781a281827140312130321097b821a771b581b4a18491b3b493849343b1b781)) = box27823_4_gram50_run0 := by decide +kernel

private theorem box27823_4_gram50_run : box27823_4_gram48_right.bind (run row27823Orientation.signs 20 0xa094a0727091a9819781a281827140312130321097b821a771b581b4a18491b3b493849343b1b781) = box27823_4_gram50_run0 :=
  box27823_4_gram50_run0_eq

def box27823_4_gram50 : Tree 12 := .close 20 0xa094a0727091a9819781a281827140312130321097b821a771b581b4a18491b3b493849343b1b781
private theorem box27823_4_gram50_checked : box27823_4_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram50_run (by decide +kernel)

def box27823_4_gram48 : Tree 12 := .split 1 0x63b8 1 11 (122506018863676) box27823_4_gram49 box27823_4_gram50
private theorem box27823_4_gram48_checked : box27823_4_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram48_run box27823_4_gram48_left_eq box27823_4_gram48_right_eq box27823_4_gram49_checked box27823_4_gram50_checked

def box27823_4_gram46 : Tree 12 := .split 7 0x3210a281a041a184849384b143b1 3 11 (-79990883837333) box27823_4_gram47 box27823_4_gram48
private theorem box27823_4_gram46_checked : box27823_4_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram46_run box27823_4_gram46_left_eq box27823_4_gram46_right_eq box27823_4_gram47_checked box27823_4_gram48_checked

private def box27823_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram45_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_4_gram51_run0 : Option (Grid 12) := box27823_4_gram51_run0Rows.map Grid.ofRows
private theorem box27823_4_gram51_run0_eq : (box27823_4_gram45_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_4_gram51_run0 := by decide +kernel

private theorem box27823_4_gram51_run : box27823_4_gram45_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_4_gram51_run0 :=
  box27823_4_gram51_run0_eq

def box27823_4_gram51 : Tree 12 := .close 1 0x43b1
private theorem box27823_4_gram51_checked : box27823_4_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram51_run (by decide +kernel)

def box27823_4_gram45 : Tree 12 := .split 2 0x73b898b3 1 11 (140587620980033) box27823_4_gram46 box27823_4_gram51
private theorem box27823_4_gram45_checked : box27823_4_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box27823_4_gram45_run box27823_4_gram45_left_eq box27823_4_gram45_right_eq box27823_4_gram46_checked box27823_4_gram51_checked

private def box27823_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_4_gram44_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_4_gram52_run0 : Option (Grid 12) := box27823_4_gram52_run0Rows.map Grid.ofRows
private theorem box27823_4_gram52_run0_eq : (box27823_4_gram44_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_4_gram52_run0 := by decide +kernel

private theorem box27823_4_gram52_run : box27823_4_gram44_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_4_gram52_run0 :=
  box27823_4_gram52_run0_eq

def box27823_4_gram52 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_4_gram52_checked : box27823_4_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box27823_4_gram52_run (by decide +kernel)

def box27823_4_gram44 : Tree 12 := .split 5 0xa1b871b5ba81b781b041 3 11 (-59295569200859) box27823_4_gram45 box27823_4_gram52
private theorem box27823_4_gram44_checked : box27823_4_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram44_run box27823_4_gram44_left_eq box27823_4_gram44_right_eq box27823_4_gram45_checked box27823_4_gram52_checked

def box27823_4_gram20 : Tree 12 := .split 2 0x63b8b093 1 11 (104424416747320) box27823_4_gram21 box27823_4_gram44
theorem box27823_4_gram20_checked : box27823_4_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_4_gram20_run box27823_4_gram20_left_eq box27823_4_gram20_right_eq box27823_4_gram21_checked box27823_4_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
