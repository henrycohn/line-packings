module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02.Bounds

/-! # Gram checks for row 27823 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093))).map Grid.toRows)
private def box27823_2_gram18_run0 : Option (Grid 12) := box27823_2_gram18_run0Rows.map Grid.ofRows
private theorem box27823_2_gram18_run0_eq : (box27823_2_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093)) = box27823_2_gram18_run0 := by decide +kernel

private theorem box27823_2_gram18_run : box27823_2_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093) = box27823_2_gram18_run0 :=
  box27823_2_gram18_run0_eq

private def box27823_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram18_run0 0 0 1 11 (104203303537462) false).map Grid.toRows)
private def box27823_2_gram18_left : Option (Grid 12) := box27823_2_gram18_leftRows.map Grid.ofRows
private theorem box27823_2_gram18_left_eq : splitChild? row27823Orientation.signs box27823_2_gram18_run0 0 0 1 11 (104203303537462) false = box27823_2_gram18_left := by decide +kernel

private def box27823_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram18_run0 0 0 1 11 (104203303537462) true).map Grid.toRows)
private def box27823_2_gram18_right : Option (Grid 12) := box27823_2_gram18_rightRows.map Grid.ofRows
private theorem box27823_2_gram18_right_eq : splitChild? row27823Orientation.signs box27823_2_gram18_run0 0 0 1 11 (104203303537462) true = box27823_2_gram18_right := by decide +kernel

private theorem box27823_2_gram19_run : box27823_2_gram18_left.bind (run row27823Orientation.signs 0 0x0) = box27823_2_gram18_left :=
  run_from_zero row27823Orientation.signs 0 box27823_2_gram18_left

private def box27823_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram18_left 0 0 3 11 (-58525716357348) false).map Grid.toRows)
private def box27823_2_gram19_left : Option (Grid 12) := box27823_2_gram19_leftRows.map Grid.ofRows
private theorem box27823_2_gram19_left_eq : splitChild? row27823Orientation.signs box27823_2_gram18_left 0 0 3 11 (-58525716357348) false = box27823_2_gram19_left := by decide +kernel

private def box27823_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram18_left 0 0 3 11 (-58525716357348) true).map Grid.toRows)
private def box27823_2_gram19_right : Option (Grid 12) := box27823_2_gram19_rightRows.map Grid.ofRows
private theorem box27823_2_gram19_right_eq : splitChild? row27823Orientation.signs box27823_2_gram18_left 0 0 3 11 (-58525716357348) true = box27823_2_gram19_right := by decide +kernel

private def box27823_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram19_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_2_gram20_run0 : Option (Grid 12) := box27823_2_gram20_run0Rows.map Grid.ofRows
private theorem box27823_2_gram20_run0_eq : (box27823_2_gram19_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_2_gram20_run0 := by decide +kernel

private theorem box27823_2_gram20_run : box27823_2_gram19_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_2_gram20_run0 :=
  box27823_2_gram20_run0_eq

private def box27823_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram20_run0 0 0 1 11 (62615200629803) false).map Grid.toRows)
private def box27823_2_gram20_left : Option (Grid 12) := box27823_2_gram20_leftRows.map Grid.ofRows
private theorem box27823_2_gram20_left_eq : splitChild? row27823Orientation.signs box27823_2_gram20_run0 0 0 1 11 (62615200629803) false = box27823_2_gram20_left := by decide +kernel

private def box27823_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram20_run0 0 0 1 11 (62615200629803) true).map Grid.toRows)
private def box27823_2_gram20_right : Option (Grid 12) := box27823_2_gram20_rightRows.map Grid.ofRows
private theorem box27823_2_gram20_right_eq : splitChild? row27823Orientation.signs box27823_2_gram20_run0 0 0 1 11 (62615200629803) true = box27823_2_gram20_right := by decide +kernel

private def box27823_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram20_left.bind (run row27823Orientation.signs 32 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b150b1b251b231b03121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121303210b15232b1b25121b0b210b251b051b031))).map Grid.toRows)
private def box27823_2_gram21_run0 : Option (Grid 12) := box27823_2_gram21_run0Rows.map Grid.ofRows
private theorem box27823_2_gram21_run0_eq : (box27823_2_gram20_left.bind (run row27823Orientation.signs 32 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b150b1b251b231b03121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121303210b15232b1b25121b0b210b251b051b031)) = box27823_2_gram21_run0 := by decide +kernel

private def box27823_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram21_run0.bind (run row27823Orientation.signs 32 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b1))).map Grid.toRows)
private def box27823_2_gram21_run32 : Option (Grid 12) := box27823_2_gram21_run32Rows.map Grid.ofRows
private theorem box27823_2_gram21_run32_eq : (box27823_2_gram21_run0.bind (run row27823Orientation.signs 32 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b1)) = box27823_2_gram21_run32 := by decide +kernel

private def box27823_2_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram21_run32.bind (run row27823Orientation.signs 23 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231))).map Grid.toRows)
private def box27823_2_gram21_run64 : Option (Grid 12) := box27823_2_gram21_run64Rows.map Grid.ofRows
private theorem box27823_2_gram21_run64_eq : (box27823_2_gram21_run32.bind (run row27823Orientation.signs 23 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231)) = box27823_2_gram21_run64 := by decide +kernel

private theorem box27823_2_gram21_run : box27823_2_gram20_left.bind (run row27823Orientation.signs 87 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b150b1b251b231b03121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121303210b15232b1b25121b0b210b251b051b031) = box27823_2_gram21_run64 :=
  run_from_eq row27823Orientation.signs 32 55 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b150b1b251b231b03121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121303210b15232b1b25121b0b210b251b051b031 box27823_2_gram21_run0_eq (run_from_eq row27823Orientation.signs 32 23 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b1 box27823_2_gram21_run32_eq (box27823_2_gram21_run64_eq))

private def box27823_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram21_run64 0 0 3 11 (-79911809574079) false).map Grid.toRows)
private def box27823_2_gram21_left : Option (Grid 12) := box27823_2_gram21_leftRows.map Grid.ofRows
private theorem box27823_2_gram21_left_eq : splitChild? row27823Orientation.signs box27823_2_gram21_run64 0 0 3 11 (-79911809574079) false = box27823_2_gram21_left := by decide +kernel

private def box27823_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram21_run64 0 0 3 11 (-79911809574079) true).map Grid.toRows)
private def box27823_2_gram21_right : Option (Grid 12) := box27823_2_gram21_rightRows.map Grid.ofRows
private theorem box27823_2_gram21_right_eq : splitChild? row27823Orientation.signs box27823_2_gram21_run64 0 0 3 11 (-79911809574079) true = box27823_2_gram21_right := by decide +kernel

private def box27823_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram21_left.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b160b150b1b251b051b2319231b031502161b021306320321063b961a8a19498b391b381b3965365b291b2b1529152605232b1b251b051b2312130632053103210))).map Grid.toRows)
private def box27823_2_gram22_run0 : Option (Grid 12) := box27823_2_gram22_run0Rows.map Grid.ofRows
private theorem box27823_2_gram22_run0_eq : (box27823_2_gram21_left.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b160b150b1b251b051b2319231b031502161b021306320321063b961a8a19498b391b381b3965365b291b2b1529152605232b1b251b051b2312130632053103210)) = box27823_2_gram22_run0 := by decide +kernel

private def box27823_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram22_run0.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b1))).map Grid.toRows)
private def box27823_2_gram22_run32 : Option (Grid 12) := box27823_2_gram22_run32Rows.map Grid.ofRows
private theorem box27823_2_gram22_run32_eq : (box27823_2_gram22_run0.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b1)) = box27823_2_gram22_run32 := by decide +kernel

private def box27823_2_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram22_run32.bind (run row27823Orientation.signs 15 0xb1626132b23121306320321063b932b961a892b681939683605365b29152))).map Grid.toRows)
private def box27823_2_gram22_run64 : Option (Grid 12) := box27823_2_gram22_run64Rows.map Grid.ofRows
private theorem box27823_2_gram22_run64_eq : (box27823_2_gram22_run32.bind (run row27823Orientation.signs 15 0xb1626132b23121306320321063b932b961a892b681939683605365b29152)) = box27823_2_gram22_run64 := by decide +kernel

private theorem box27823_2_gram22_run : box27823_2_gram21_left.bind (run row27823Orientation.signs 79 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b160b150b1b251b051b2319231b031502161b021306320321063b961a8a19498b391b381b3965365b291b2b1529152605232b1b251b051b2312130632053103210) = box27823_2_gram22_run64 :=
  run_from_eq row27823Orientation.signs 32 47 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b160b150b1b251b051b2319231b031502161b021306320321063b961a8a19498b391b381b3965365b291b2b1529152605232b1b251b051b2312130632053103210 box27823_2_gram22_run0_eq (run_from_eq row27823Orientation.signs 32 15 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b1 box27823_2_gram22_run32_eq (box27823_2_gram22_run64_eq))

def box27823_2_gram22 : Tree 12 := .close 79 0xb1626132b23121306320321063b932b961a892b681939683605365b29152b251b23192315321502121306320321063b932b992b69683605365b2b152915260b1b251b23192315021213063205310321063b961a881939683b152915232b160b150b1b251b051b2319231b031502161b021306320321063b961a8a19498b391b381b3965365b291b2b1529152605232b1b251b051b2312130632053103210
private theorem box27823_2_gram22_checked : box27823_2_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram22_run (by decide +kernel)

private def box27823_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram21_right.bind (run row27823Orientation.signs 6 0x312032b992b6965365b2b231))).map Grid.toRows)
private def box27823_2_gram23_run0 : Option (Grid 12) := box27823_2_gram23_run0Rows.map Grid.ofRows
private theorem box27823_2_gram23_run0_eq : (box27823_2_gram21_right.bind (run row27823Orientation.signs 6 0x312032b992b6965365b2b231)) = box27823_2_gram23_run0 := by decide +kernel

private theorem box27823_2_gram23_run : box27823_2_gram21_right.bind (run row27823Orientation.signs 6 0x312032b992b6965365b2b231) = box27823_2_gram23_run0 :=
  box27823_2_gram23_run0_eq

def box27823_2_gram23 : Tree 12 := .close 6 0x312032b992b6965365b2b231
private theorem box27823_2_gram23_checked : box27823_2_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram23_run (by decide +kernel)

def box27823_2_gram21 : Tree 12 := .split 87 0x63b992b6965332b150b1b251b231b0315021213063205310321063b99653925365b2b152605232b150b1b251b231b0315021213063205310321063b99683b15232b150b1b251b23121306320321063b99683b152605232b150b1b251b231b0315021213063203210b152605232b150b1b251b231b03121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121303210b15232b1b25121b0b210b251b051b031 3 11 (-79911809574079) box27823_2_gram22 box27823_2_gram23
private theorem box27823_2_gram21_checked : box27823_2_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram21_run box27823_2_gram21_left_eq box27823_2_gram21_right_eq box27823_2_gram22_checked box27823_2_gram23_checked

private def box27823_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram20_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_2_gram24_run0 : Option (Grid 12) := box27823_2_gram24_run0Rows.map Grid.ofRows
private theorem box27823_2_gram24_run0_eq : (box27823_2_gram20_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_2_gram24_run0 := by decide +kernel

private theorem box27823_2_gram24_run : box27823_2_gram20_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_2_gram24_run0 :=
  box27823_2_gram24_run0_eq

private def box27823_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram24_run0 0 0 3 11 (-79911809574079) false).map Grid.toRows)
private def box27823_2_gram24_left : Option (Grid 12) := box27823_2_gram24_leftRows.map Grid.ofRows
private theorem box27823_2_gram24_left_eq : splitChild? row27823Orientation.signs box27823_2_gram24_run0 0 0 3 11 (-79911809574079) false = box27823_2_gram24_left := by decide +kernel

private def box27823_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram24_run0 0 0 3 11 (-79911809574079) true).map Grid.toRows)
private def box27823_2_gram24_right : Option (Grid 12) := box27823_2_gram24_rightRows.map Grid.ofRows
private theorem box27823_2_gram24_right_eq : splitChild? row27823Orientation.signs box27823_2_gram24_run0 0 0 3 11 (-79911809574079) true = box27823_2_gram24_right := by decide +kernel

private def box27823_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram24_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_2_gram25_run0 : Option (Grid 12) := box27823_2_gram25_run0Rows.map Grid.ofRows
private theorem box27823_2_gram25_run0_eq : (box27823_2_gram24_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_2_gram25_run0 := by decide +kernel

private theorem box27823_2_gram25_run : box27823_2_gram24_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_2_gram25_run0 :=
  box27823_2_gram25_run0_eq

private def box27823_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram25_run0 0 0 1 11 (83409252083632) false).map Grid.toRows)
private def box27823_2_gram25_left : Option (Grid 12) := box27823_2_gram25_leftRows.map Grid.ofRows
private theorem box27823_2_gram25_left_eq : splitChild? row27823Orientation.signs box27823_2_gram25_run0 0 0 1 11 (83409252083632) false = box27823_2_gram25_left := by decide +kernel

private def box27823_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram25_run0 0 0 1 11 (83409252083632) true).map Grid.toRows)
private def box27823_2_gram25_right : Option (Grid 12) := box27823_2_gram25_rightRows.map Grid.ofRows
private theorem box27823_2_gram25_right_eq : splitChild? row27823Orientation.signs box27823_2_gram25_run0 0 0 1 11 (83409252083632) true = box27823_2_gram25_right := by decide +kernel

private def box27823_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram25_left.bind (run row27823Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27823_2_gram26_run0 : Option (Grid 12) := box27823_2_gram26_run0Rows.map Grid.ofRows
private theorem box27823_2_gram26_run0_eq : (box27823_2_gram25_left.bind (run row27823Orientation.signs 2 0x91b881b3)) = box27823_2_gram26_run0 := by decide +kernel

private theorem box27823_2_gram26_run : box27823_2_gram25_left.bind (run row27823Orientation.signs 2 0x91b881b3) = box27823_2_gram26_run0 :=
  box27823_2_gram26_run0_eq

private def box27823_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram26_run0 0 0 3 11 (-90604856182445) false).map Grid.toRows)
private def box27823_2_gram26_left : Option (Grid 12) := box27823_2_gram26_leftRows.map Grid.ofRows
private theorem box27823_2_gram26_left_eq : splitChild? row27823Orientation.signs box27823_2_gram26_run0 0 0 3 11 (-90604856182445) false = box27823_2_gram26_left := by decide +kernel

private def box27823_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram26_run0 0 0 3 11 (-90604856182445) true).map Grid.toRows)
private def box27823_2_gram26_right : Option (Grid 12) := box27823_2_gram26_rightRows.map Grid.ofRows
private theorem box27823_2_gram26_right_eq : splitChild? row27823Orientation.signs box27823_2_gram26_run0 0 0 3 11 (-90604856182445) true = box27823_2_gram26_right := by decide +kernel

private def box27823_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram26_left.bind (run row27823Orientation.signs 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031))).map Grid.toRows)
private def box27823_2_gram27_run0 : Option (Grid 12) := box27823_2_gram27_run0Rows.map Grid.ofRows
private theorem box27823_2_gram27_run0_eq : (box27823_2_gram26_left.bind (run row27823Orientation.signs 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031)) = box27823_2_gram27_run0 := by decide +kernel

private theorem box27823_2_gram27_run : box27823_2_gram26_left.bind (run row27823Orientation.signs 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031) = box27823_2_gram27_run0 :=
  box27823_2_gram27_run0_eq

def box27823_2_gram27 : Tree 12 := .close 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031
private theorem box27823_2_gram27_checked : box27823_2_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram27_run (by decide +kernel)

private def box27823_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram26_right.bind (run row27823Orientation.signs 21 0xa06260b1a281a08182618061a04161b061a8a1848493819382b1439121b0b21098b391b380b3b253b031))).map Grid.toRows)
private def box27823_2_gram28_run0 : Option (Grid 12) := box27823_2_gram28_run0Rows.map Grid.ofRows
private theorem box27823_2_gram28_run0_eq : (box27823_2_gram26_right.bind (run row27823Orientation.signs 21 0xa06260b1a281a08182618061a04161b061a8a1848493819382b1439121b0b21098b391b380b3b253b031)) = box27823_2_gram28_run0 := by decide +kernel

private theorem box27823_2_gram28_run : box27823_2_gram26_right.bind (run row27823Orientation.signs 21 0xa06260b1a281a08182618061a04161b061a8a1848493819382b1439121b0b21098b391b380b3b253b031) = box27823_2_gram28_run0 :=
  box27823_2_gram28_run0_eq

def box27823_2_gram28 : Tree 12 := .close 21 0xa06260b1a281a08182618061a04161b061a8a1848493819382b1439121b0b21098b391b380b3b253b031
private theorem box27823_2_gram28_checked : box27823_2_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram28_run (by decide +kernel)

def box27823_2_gram26 : Tree 12 := .split 2 0x91b881b3 3 11 (-90604856182445) box27823_2_gram27 box27823_2_gram28
private theorem box27823_2_gram26_checked : box27823_2_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram26_run box27823_2_gram26_left_eq box27823_2_gram26_right_eq box27823_2_gram27_checked box27823_2_gram28_checked

private def box27823_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041))).map Grid.toRows)
private def box27823_2_gram29_run0 : Option (Grid 12) := box27823_2_gram29_run0Rows.map Grid.ofRows
private theorem box27823_2_gram29_run0_eq : (box27823_2_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041)) = box27823_2_gram29_run0 := by decide +kernel

private theorem box27823_2_gram29_run : box27823_2_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041) = box27823_2_gram29_run0 :=
  box27823_2_gram29_run0_eq

private def box27823_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram29_run0 0 0 3 11 (-90604856182445) false).map Grid.toRows)
private def box27823_2_gram29_left : Option (Grid 12) := box27823_2_gram29_leftRows.map Grid.ofRows
private theorem box27823_2_gram29_left_eq : splitChild? row27823Orientation.signs box27823_2_gram29_run0 0 0 3 11 (-90604856182445) false = box27823_2_gram29_left := by decide +kernel

private def box27823_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram29_run0 0 0 3 11 (-90604856182445) true).map Grid.toRows)
private def box27823_2_gram29_right : Option (Grid 12) := box27823_2_gram29_rightRows.map Grid.ofRows
private theorem box27823_2_gram29_right_eq : splitChild? row27823Orientation.signs box27823_2_gram29_run0 0 0 3 11 (-90604856182445) true = box27823_2_gram29_right := by decide +kernel

private def box27823_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram29_left.bind (run row27823Orientation.signs 20 0x9140913090a49083a062a981a28160b4a18484938091215064a898b391b3b493849343b150b1b031))).map Grid.toRows)
private def box27823_2_gram30_run0 : Option (Grid 12) := box27823_2_gram30_run0Rows.map Grid.ofRows
private theorem box27823_2_gram30_run0_eq : (box27823_2_gram29_left.bind (run row27823Orientation.signs 20 0x9140913090a49083a062a981a28160b4a18484938091215064a898b391b3b493849343b150b1b031)) = box27823_2_gram30_run0 := by decide +kernel

private theorem box27823_2_gram30_run : box27823_2_gram29_left.bind (run row27823Orientation.signs 20 0x9140913090a49083a062a981a28160b4a18484938091215064a898b391b3b493849343b150b1b031) = box27823_2_gram30_run0 :=
  box27823_2_gram30_run0_eq

def box27823_2_gram30 : Tree 12 := .close 20 0x9140913090a49083a062a981a28160b4a18484938091215064a898b391b3b493849343b150b1b031
private theorem box27823_2_gram30_checked : box27823_2_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram30_run (by decide +kernel)

private def box27823_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram29_right.bind (run row27823Orientation.signs 13 0xa094a062a981a28121b060b4a18491b381b3b493b25353b1b031))).map Grid.toRows)
private def box27823_2_gram31_run0 : Option (Grid 12) := box27823_2_gram31_run0Rows.map Grid.ofRows
private theorem box27823_2_gram31_run0_eq : (box27823_2_gram29_right.bind (run row27823Orientation.signs 13 0xa094a062a981a28121b060b4a18491b381b3b493b25353b1b031)) = box27823_2_gram31_run0 := by decide +kernel

private theorem box27823_2_gram31_run : box27823_2_gram29_right.bind (run row27823Orientation.signs 13 0xa094a062a981a28121b060b4a18491b381b3b493b25353b1b031) = box27823_2_gram31_run0 :=
  box27823_2_gram31_run0_eq

def box27823_2_gram31 : Tree 12 := .close 13 0xa094a062a981a28121b060b4a18491b381b3b493b25353b1b031
private theorem box27823_2_gram31_checked : box27823_2_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram31_run (by decide +kernel)

def box27823_2_gram29 : Tree 12 := .split 7 0xa186618464a8849384b143b1b041 3 11 (-90604856182445) box27823_2_gram30 box27823_2_gram31
private theorem box27823_2_gram29_checked : box27823_2_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram29_run box27823_2_gram29_left_eq box27823_2_gram29_right_eq box27823_2_gram30_checked box27823_2_gram31_checked

def box27823_2_gram25 : Tree 12 := .split 1 0x98b3 1 11 (83409252083632) box27823_2_gram26 box27823_2_gram29
private theorem box27823_2_gram25_checked : box27823_2_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram25_run box27823_2_gram25_left_eq box27823_2_gram25_right_eq box27823_2_gram26_checked box27823_2_gram29_checked

private theorem box27823_2_gram32_run : box27823_2_gram24_right.bind (run row27823Orientation.signs 0 0x0) = box27823_2_gram24_right :=
  run_from_zero row27823Orientation.signs 0 box27823_2_gram24_right

private def box27823_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram24_right 0 0 1 11 (83409252083632) false).map Grid.toRows)
private def box27823_2_gram32_left : Option (Grid 12) := box27823_2_gram32_leftRows.map Grid.ofRows
private theorem box27823_2_gram32_left_eq : splitChild? row27823Orientation.signs box27823_2_gram24_right 0 0 1 11 (83409252083632) false = box27823_2_gram32_left := by decide +kernel

private def box27823_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram24_right 0 0 1 11 (83409252083632) true).map Grid.toRows)
private def box27823_2_gram32_right : Option (Grid 12) := box27823_2_gram32_rightRows.map Grid.ofRows
private theorem box27823_2_gram32_right_eq : splitChild? row27823Orientation.signs box27823_2_gram24_right 0 0 1 11 (83409252083632) true = box27823_2_gram32_right := by decide +kernel

private def box27823_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram32_left.bind (run row27823Orientation.signs 14 0x502161b021b0321061b832b1b25121b0b21081b38493b25350b1b031))).map Grid.toRows)
private def box27823_2_gram33_run0 : Option (Grid 12) := box27823_2_gram33_run0Rows.map Grid.ofRows
private theorem box27823_2_gram33_run0_eq : (box27823_2_gram32_left.bind (run row27823Orientation.signs 14 0x502161b021b0321061b832b1b25121b0b21081b38493b25350b1b031)) = box27823_2_gram33_run0 := by decide +kernel

private theorem box27823_2_gram33_run : box27823_2_gram32_left.bind (run row27823Orientation.signs 14 0x502161b021b0321061b832b1b25121b0b21081b38493b25350b1b031) = box27823_2_gram33_run0 :=
  box27823_2_gram33_run0_eq

private def box27823_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram33_run0 0 0 3 11 (-69218762965714) false).map Grid.toRows)
private def box27823_2_gram33_left : Option (Grid 12) := box27823_2_gram33_leftRows.map Grid.ofRows
private theorem box27823_2_gram33_left_eq : splitChild? row27823Orientation.signs box27823_2_gram33_run0 0 0 3 11 (-69218762965714) false = box27823_2_gram33_left := by decide +kernel

private def box27823_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram33_run0 0 0 3 11 (-69218762965714) true).map Grid.toRows)
private def box27823_2_gram33_right : Option (Grid 12) := box27823_2_gram33_rightRows.map Grid.ofRows
private theorem box27823_2_gram33_right_eq : splitChild? row27823Orientation.signs box27823_2_gram33_run0 0 0 3 11 (-69218762965714) true = box27823_2_gram33_right := by decide +kernel

private def box27823_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram33_left.bind (run row27823Orientation.signs 31 0x92a1a981a2818261a941a82121b061a892b6a186a1848193925382b19681b261826161b021b0849061b898b395b391b381b380b3b253905353b160b1b031))).map Grid.toRows)
private def box27823_2_gram34_run0 : Option (Grid 12) := box27823_2_gram34_run0Rows.map Grid.ofRows
private theorem box27823_2_gram34_run0_eq : (box27823_2_gram33_left.bind (run row27823Orientation.signs 31 0x92a1a981a2818261a941a82121b061a892b6a186a1848193925382b19681b261826161b021b0849061b898b395b391b381b380b3b253905353b160b1b031)) = box27823_2_gram34_run0 := by decide +kernel

private theorem box27823_2_gram34_run : box27823_2_gram33_left.bind (run row27823Orientation.signs 31 0x92a1a981a2818261a941a82121b061a892b6a186a1848193925382b19681b261826161b021b0849061b898b395b391b381b380b3b253905353b160b1b031) = box27823_2_gram34_run0 :=
  box27823_2_gram34_run0_eq

def box27823_2_gram34 : Tree 12 := .close 31 0x92a1a981a2818261a941a82121b061a892b6a186a1848193925382b19681b261826161b021b0849061b898b395b391b381b380b3b253905353b160b1b031
private theorem box27823_2_gram34_checked : box27823_2_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram34_run (by decide +kernel)

private def box27823_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram33_right.bind (run row27823Orientation.signs 22 0x321021a832b6a18432b1a281b261826161b021b084906320b21063b861b898b382b381b380b332b160b1b031))).map Grid.toRows)
private def box27823_2_gram35_run0 : Option (Grid 12) := box27823_2_gram35_run0Rows.map Grid.ofRows
private theorem box27823_2_gram35_run0_eq : (box27823_2_gram33_right.bind (run row27823Orientation.signs 22 0x321021a832b6a18432b1a281b261826161b021b084906320b21063b861b898b382b381b380b332b160b1b031)) = box27823_2_gram35_run0 := by decide +kernel

private theorem box27823_2_gram35_run : box27823_2_gram33_right.bind (run row27823Orientation.signs 22 0x321021a832b6a18432b1a281b261826161b021b084906320b21063b861b898b382b381b380b332b160b1b031) = box27823_2_gram35_run0 :=
  box27823_2_gram35_run0_eq

def box27823_2_gram35 : Tree 12 := .close 22 0x321021a832b6a18432b1a281b261826161b021b084906320b21063b861b898b382b381b380b332b160b1b031
private theorem box27823_2_gram35_checked : box27823_2_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram35_run (by decide +kernel)

def box27823_2_gram33 : Tree 12 := .split 14 0x502161b021b0321061b832b1b25121b0b21081b38493b25350b1b031 3 11 (-69218762965714) box27823_2_gram34 box27823_2_gram35
private theorem box27823_2_gram33_checked : box27823_2_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram33_run box27823_2_gram33_left_eq box27823_2_gram33_right_eq box27823_2_gram34_checked box27823_2_gram35_checked

private def box27823_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram32_right.bind (run row27823Orientation.signs 4 0x321021b0b253b031))).map Grid.toRows)
private def box27823_2_gram36_run0 : Option (Grid 12) := box27823_2_gram36_run0Rows.map Grid.ofRows
private theorem box27823_2_gram36_run0_eq : (box27823_2_gram32_right.bind (run row27823Orientation.signs 4 0x321021b0b253b031)) = box27823_2_gram36_run0 := by decide +kernel

private theorem box27823_2_gram36_run : box27823_2_gram32_right.bind (run row27823Orientation.signs 4 0x321021b0b253b031) = box27823_2_gram36_run0 :=
  box27823_2_gram36_run0_eq

private def box27823_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram36_run0 0 0 3 11 (-69218762965714) false).map Grid.toRows)
private def box27823_2_gram36_left : Option (Grid 12) := box27823_2_gram36_leftRows.map Grid.ofRows
private theorem box27823_2_gram36_left_eq : splitChild? row27823Orientation.signs box27823_2_gram36_run0 0 0 3 11 (-69218762965714) false = box27823_2_gram36_left := by decide +kernel

private def box27823_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram36_run0 0 0 3 11 (-69218762965714) true).map Grid.toRows)
private def box27823_2_gram36_right : Option (Grid 12) := box27823_2_gram36_rightRows.map Grid.ofRows
private theorem box27823_2_gram36_right_eq : splitChild? row27823Orientation.signs box27823_2_gram36_run0 0 0 3 11 (-69218762965714) true = box27823_2_gram36_right := by decide +kernel

private def box27823_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram36_left.bind (run row27823Orientation.signs 15 0xa094a06260b1a981a28161a8a184a19484934391a981903198b391b381b3))).map Grid.toRows)
private def box27823_2_gram37_run0 : Option (Grid 12) := box27823_2_gram37_run0Rows.map Grid.ofRows
private theorem box27823_2_gram37_run0_eq : (box27823_2_gram36_left.bind (run row27823Orientation.signs 15 0xa094a06260b1a981a28161a8a184a19484934391a981903198b391b381b3)) = box27823_2_gram37_run0 := by decide +kernel

private theorem box27823_2_gram37_run : box27823_2_gram36_left.bind (run row27823Orientation.signs 15 0xa094a06260b1a981a28161a8a184a19484934391a981903198b391b381b3) = box27823_2_gram37_run0 :=
  box27823_2_gram37_run0_eq

def box27823_2_gram37 : Tree 12 := .close 15 0xa094a06260b1a981a28161a8a184a19484934391a981903198b391b381b3
private theorem box27823_2_gram37_checked : box27823_2_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram37_run (by decide +kernel)

private def box27823_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram36_right.bind (run row27823Orientation.signs 24 0xa06260b1a281a0818261a04121b061a8a18481938091b26161b021b0849061b898b382b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_2_gram38_run0 : Option (Grid 12) := box27823_2_gram38_run0Rows.map Grid.ofRows
private theorem box27823_2_gram38_run0_eq : (box27823_2_gram36_right.bind (run row27823Orientation.signs 24 0xa06260b1a281a0818261a04121b061a8a18481938091b26161b021b0849061b898b382b391b381b380b3b25353b1b031)) = box27823_2_gram38_run0 := by decide +kernel

private theorem box27823_2_gram38_run : box27823_2_gram36_right.bind (run row27823Orientation.signs 24 0xa06260b1a281a0818261a04121b061a8a18481938091b26161b021b0849061b898b382b391b381b380b3b25353b1b031) = box27823_2_gram38_run0 :=
  box27823_2_gram38_run0_eq

def box27823_2_gram38 : Tree 12 := .close 24 0xa06260b1a281a0818261a04121b061a8a18481938091b26161b021b0849061b898b382b391b381b380b3b25353b1b031
private theorem box27823_2_gram38_checked : box27823_2_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram38_run (by decide +kernel)

def box27823_2_gram36 : Tree 12 := .split 4 0x321021b0b253b031 3 11 (-69218762965714) box27823_2_gram37 box27823_2_gram38
private theorem box27823_2_gram36_checked : box27823_2_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram36_run box27823_2_gram36_left_eq box27823_2_gram36_right_eq box27823_2_gram37_checked box27823_2_gram38_checked

def box27823_2_gram32 : Tree 12 := .split 0 0x0 1 11 (83409252083632) box27823_2_gram33 box27823_2_gram36
private theorem box27823_2_gram32_checked : box27823_2_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram32_run box27823_2_gram32_left_eq box27823_2_gram32_right_eq box27823_2_gram33_checked box27823_2_gram36_checked

def box27823_2_gram24 : Tree 12 := .split 1 0xb041 3 11 (-79911809574079) box27823_2_gram25 box27823_2_gram32
private theorem box27823_2_gram24_checked : box27823_2_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram24_run box27823_2_gram24_left_eq box27823_2_gram24_right_eq box27823_2_gram25_checked box27823_2_gram32_checked

def box27823_2_gram20 : Tree 12 := .split 1 0x98b3 1 11 (62615200629803) box27823_2_gram21 box27823_2_gram24
private theorem box27823_2_gram20_checked : box27823_2_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram20_run box27823_2_gram20_left_eq box27823_2_gram20_right_eq box27823_2_gram21_checked box27823_2_gram24_checked

private def box27823_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram19_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_2_gram39_run0 : Option (Grid 12) := box27823_2_gram39_run0Rows.map Grid.ofRows
private theorem box27823_2_gram39_run0_eq : (box27823_2_gram19_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_2_gram39_run0 := by decide +kernel

private theorem box27823_2_gram39_run : box27823_2_gram19_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_2_gram39_run0 :=
  box27823_2_gram39_run0_eq

def box27823_2_gram39 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_2_gram39_checked : box27823_2_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram39_run (by decide +kernel)

def box27823_2_gram19 : Tree 12 := .split 0 0x0 3 11 (-58525716357348) box27823_2_gram20 box27823_2_gram39
private theorem box27823_2_gram19_checked : box27823_2_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram19_run box27823_2_gram19_left_eq box27823_2_gram19_right_eq box27823_2_gram20_checked box27823_2_gram39_checked

private def box27823_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041))).map Grid.toRows)
private def box27823_2_gram40_run0 : Option (Grid 12) := box27823_2_gram40_run0Rows.map Grid.ofRows
private theorem box27823_2_gram40_run0_eq : (box27823_2_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041)) = box27823_2_gram40_run0 := by decide +kernel

private theorem box27823_2_gram40_run : box27823_2_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041) = box27823_2_gram40_run0 :=
  box27823_2_gram40_run0_eq

private def box27823_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram40_run0 0 0 3 11 (-58525716357348) false).map Grid.toRows)
private def box27823_2_gram40_left : Option (Grid 12) := box27823_2_gram40_leftRows.map Grid.ofRows
private theorem box27823_2_gram40_left_eq : splitChild? row27823Orientation.signs box27823_2_gram40_run0 0 0 3 11 (-58525716357348) false = box27823_2_gram40_left := by decide +kernel

private def box27823_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram40_run0 0 0 3 11 (-58525716357348) true).map Grid.toRows)
private def box27823_2_gram40_right : Option (Grid 12) := box27823_2_gram40_rightRows.map Grid.ofRows
private theorem box27823_2_gram40_right_eq : splitChild? row27823Orientation.signs box27823_2_gram40_run0 0 0 3 11 (-58525716357348) true = box27823_2_gram40_right := by decide +kernel

private def box27823_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram40_left.bind (run row27823Orientation.signs 11 0xa1866184849384b143b164a8b184849384b143b198b3))).map Grid.toRows)
private def box27823_2_gram41_run0 : Option (Grid 12) := box27823_2_gram41_run0Rows.map Grid.ofRows
private theorem box27823_2_gram41_run0_eq : (box27823_2_gram40_left.bind (run row27823Orientation.signs 11 0xa1866184849384b143b164a8b184849384b143b198b3)) = box27823_2_gram41_run0 := by decide +kernel

private theorem box27823_2_gram41_run : box27823_2_gram40_left.bind (run row27823Orientation.signs 11 0xa1866184849384b143b164a8b184849384b143b198b3) = box27823_2_gram41_run0 :=
  box27823_2_gram41_run0_eq

private def box27823_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram41_run0 0 0 1 11 (143400937211262) false).map Grid.toRows)
private def box27823_2_gram41_left : Option (Grid 12) := box27823_2_gram41_leftRows.map Grid.ofRows
private theorem box27823_2_gram41_left_eq : splitChild? row27823Orientation.signs box27823_2_gram41_run0 0 0 1 11 (143400937211262) false = box27823_2_gram41_left := by decide +kernel

private def box27823_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram41_run0 0 0 1 11 (143400937211262) true).map Grid.toRows)
private def box27823_2_gram41_right : Option (Grid 12) := box27823_2_gram41_rightRows.map Grid.ofRows
private theorem box27823_2_gram41_right_eq : splitChild? row27823Orientation.signs box27823_2_gram41_run0 0 0 1 11 (143400937211262) true = box27823_2_gram41_right := by decide +kernel

private def box27823_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram41_left.bind (run row27823Orientation.signs 7 0xa281a04164a8a184849384b143b1))).map Grid.toRows)
private def box27823_2_gram42_run0 : Option (Grid 12) := box27823_2_gram42_run0Rows.map Grid.ofRows
private theorem box27823_2_gram42_run0_eq : (box27823_2_gram41_left.bind (run row27823Orientation.signs 7 0xa281a04164a8a184849384b143b1)) = box27823_2_gram42_run0 := by decide +kernel

private theorem box27823_2_gram42_run : box27823_2_gram41_left.bind (run row27823Orientation.signs 7 0xa281a04164a8a184849384b143b1) = box27823_2_gram42_run0 :=
  box27823_2_gram42_run0_eq

private def box27823_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram42_run0 0 0 3 11 (-79911809574079) false).map Grid.toRows)
private def box27823_2_gram42_left : Option (Grid 12) := box27823_2_gram42_leftRows.map Grid.ofRows
private theorem box27823_2_gram42_left_eq : splitChild? row27823Orientation.signs box27823_2_gram42_run0 0 0 3 11 (-79911809574079) false = box27823_2_gram42_left := by decide +kernel

private def box27823_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram42_run0 0 0 3 11 (-79911809574079) true).map Grid.toRows)
private def box27823_2_gram42_right : Option (Grid 12) := box27823_2_gram42_rightRows.map Grid.ofRows
private theorem box27823_2_gram42_right_eq : splitChild? row27823Orientation.signs box27823_2_gram42_run0 0 0 3 11 (-79911809574079) true = box27823_2_gram42_right := by decide +kernel

private def box27823_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram42_left.bind (run row27823Orientation.signs 20 0xa062a231a310321021a7a394a094a1848493a062a981a28160b4a18498b391b3b493849343b1b031))).map Grid.toRows)
private def box27823_2_gram43_run0 : Option (Grid 12) := box27823_2_gram43_run0Rows.map Grid.ofRows
private theorem box27823_2_gram43_run0_eq : (box27823_2_gram42_left.bind (run row27823Orientation.signs 20 0xa062a231a310321021a7a394a094a1848493a062a981a28160b4a18498b391b3b493849343b1b031)) = box27823_2_gram43_run0 := by decide +kernel

private theorem box27823_2_gram43_run : box27823_2_gram42_left.bind (run row27823Orientation.signs 20 0xa062a231a310321021a7a394a094a1848493a062a981a28160b4a18498b391b3b493849343b1b031) = box27823_2_gram43_run0 :=
  box27823_2_gram43_run0_eq

def box27823_2_gram43 : Tree 12 := .close 20 0xa062a231a310321021a7a394a094a1848493a062a981a28160b4a18498b391b3b493849343b1b031
private theorem box27823_2_gram43_checked : box27823_2_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram43_run (by decide +kernel)

private def box27823_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram42_right.bind (run row27823Orientation.signs 3 0x809163b891b3))).map Grid.toRows)
private def box27823_2_gram44_run0 : Option (Grid 12) := box27823_2_gram44_run0Rows.map Grid.ofRows
private theorem box27823_2_gram44_run0_eq : (box27823_2_gram42_right.bind (run row27823Orientation.signs 3 0x809163b891b3)) = box27823_2_gram44_run0 := by decide +kernel

private theorem box27823_2_gram44_run : box27823_2_gram42_right.bind (run row27823Orientation.signs 3 0x809163b891b3) = box27823_2_gram44_run0 :=
  box27823_2_gram44_run0_eq

private def box27823_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram44_run0 0 0 1 11 (123802120374362) false).map Grid.toRows)
private def box27823_2_gram44_left : Option (Grid 12) := box27823_2_gram44_leftRows.map Grid.ofRows
private theorem box27823_2_gram44_left_eq : splitChild? row27823Orientation.signs box27823_2_gram44_run0 0 0 1 11 (123802120374362) false = box27823_2_gram44_left := by decide +kernel

private def box27823_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram44_run0 0 0 1 11 (123802120374362) true).map Grid.toRows)
private def box27823_2_gram44_right : Option (Grid 12) := box27823_2_gram44_rightRows.map Grid.ofRows
private theorem box27823_2_gram44_right_eq : splitChild? row27823Orientation.signs box27823_2_gram44_run0 0 0 1 11 (123802120374362) true = box27823_2_gram44_right := by decide +kernel

private def box27823_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram44_left.bind (run row27823Orientation.signs 32 0x8420821042b621b682a661b580a482b3b253a0626532a281423121306320321021a782a682b3b253a28182712130321021a782b3b253a281827142512130321021a782b3a2818271321021a760b4a09482b3a981b481a281827154903250215064a8a184608480b3849384b143b150b1b031))).map Grid.toRows)
private def box27823_2_gram45_run0 : Option (Grid 12) := box27823_2_gram45_run0Rows.map Grid.ofRows
private theorem box27823_2_gram45_run0_eq : (box27823_2_gram44_left.bind (run row27823Orientation.signs 32 0x8420821042b621b682a661b580a482b3b253a0626532a281423121306320321021a782a682b3b253a28182712130321021a782b3b253a281827142512130321021a782b3a2818271321021a760b4a09482b3a981b481a281827154903250215064a8a184608480b3849384b143b150b1b031)) = box27823_2_gram45_run0 := by decide +kernel

private def box27823_2_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram45_run0.bind (run row27823Orientation.signs 25 0x8420821042b621b682a661b580a482b3b253a0626532a281423121306320321021a782a682b3b253a28182712130321021a7))).map Grid.toRows)
private def box27823_2_gram45_run32 : Option (Grid 12) := box27823_2_gram45_run32Rows.map Grid.ofRows
private theorem box27823_2_gram45_run32_eq : (box27823_2_gram45_run0.bind (run row27823Orientation.signs 25 0x8420821042b621b682a661b580a482b3b253a0626532a281423121306320321021a782a682b3b253a28182712130321021a7)) = box27823_2_gram45_run32 := by decide +kernel

private theorem box27823_2_gram45_run : box27823_2_gram44_left.bind (run row27823Orientation.signs 57 0x8420821042b621b682a661b580a482b3b253a0626532a281423121306320321021a782a682b3b253a28182712130321021a782b3b253a281827142512130321021a782b3a2818271321021a760b4a09482b3a981b481a281827154903250215064a8a184608480b3849384b143b150b1b031) = box27823_2_gram45_run32 :=
  run_from_eq row27823Orientation.signs 32 25 0x8420821042b621b682a661b580a482b3b253a0626532a281423121306320321021a782a682b3b253a28182712130321021a782b3b253a281827142512130321021a782b3a2818271321021a760b4a09482b3a981b481a281827154903250215064a8a184608480b3849384b143b150b1b031 box27823_2_gram45_run0_eq (box27823_2_gram45_run32_eq)

def box27823_2_gram45 : Tree 12 := .close 57 0x8420821042b621b682a661b580a482b3b253a0626532a281423121306320321021a782a682b3b253a28182712130321021a782b3b253a281827142512130321021a782b3a2818271321021a760b4a09482b3a981b481a281827154903250215064a8a184608480b3849384b143b150b1b031
private theorem box27823_2_gram45_checked : box27823_2_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram44_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram45_run (by decide +kernel)

private def box27823_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram44_right.bind (run row27823Orientation.signs 16 0xb06260b16120b21061a821a771b560b4a184b493849384b143b1b781b041b031))).map Grid.toRows)
private def box27823_2_gram46_run0 : Option (Grid 12) := box27823_2_gram46_run0Rows.map Grid.ofRows
private theorem box27823_2_gram46_run0_eq : (box27823_2_gram44_right.bind (run row27823Orientation.signs 16 0xb06260b16120b21061a821a771b560b4a184b493849384b143b1b781b041b031)) = box27823_2_gram46_run0 := by decide +kernel

private theorem box27823_2_gram46_run : box27823_2_gram44_right.bind (run row27823Orientation.signs 16 0xb06260b16120b21061a821a771b560b4a184b493849384b143b1b781b041b031) = box27823_2_gram46_run0 :=
  box27823_2_gram46_run0_eq

def box27823_2_gram46 : Tree 12 := .close 16 0xb06260b16120b21061a821a771b560b4a184b493849384b143b1b781b041b031
private theorem box27823_2_gram46_checked : box27823_2_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram46_run (by decide +kernel)

def box27823_2_gram44 : Tree 12 := .split 3 0x809163b891b3 1 11 (123802120374362) box27823_2_gram45 box27823_2_gram46
private theorem box27823_2_gram44_checked : box27823_2_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram42_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram44_run box27823_2_gram44_left_eq box27823_2_gram44_right_eq box27823_2_gram45_checked box27823_2_gram46_checked

def box27823_2_gram42 : Tree 12 := .split 7 0xa281a04164a8a184849384b143b1 3 11 (-79911809574079) box27823_2_gram43 box27823_2_gram44
private theorem box27823_2_gram42_checked : box27823_2_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram42_run box27823_2_gram42_left_eq box27823_2_gram42_right_eq box27823_2_gram43_checked box27823_2_gram44_checked

private def box27823_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram41_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_2_gram47_run0 : Option (Grid 12) := box27823_2_gram47_run0Rows.map Grid.ofRows
private theorem box27823_2_gram47_run0_eq : (box27823_2_gram41_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_2_gram47_run0 := by decide +kernel

private theorem box27823_2_gram47_run : box27823_2_gram41_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_2_gram47_run0 :=
  box27823_2_gram47_run0_eq

def box27823_2_gram47 : Tree 12 := .close 1 0x43b1
private theorem box27823_2_gram47_checked : box27823_2_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram47_run (by decide +kernel)

def box27823_2_gram41 : Tree 12 := .split 11 0xa1866184849384b143b164a8b184849384b143b198b3 1 11 (143400937211262) box27823_2_gram42 box27823_2_gram47
private theorem box27823_2_gram41_checked : box27823_2_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram41_run box27823_2_gram41_left_eq box27823_2_gram41_right_eq box27823_2_gram42_checked box27823_2_gram47_checked

private def box27823_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram40_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_2_gram48_run0 : Option (Grid 12) := box27823_2_gram48_run0Rows.map Grid.ofRows
private theorem box27823_2_gram48_run0_eq : (box27823_2_gram40_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_2_gram48_run0 := by decide +kernel

private theorem box27823_2_gram48_run : box27823_2_gram40_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_2_gram48_run0 :=
  box27823_2_gram48_run0_eq

def box27823_2_gram48 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_2_gram48_checked : box27823_2_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram48_run (by decide +kernel)

def box27823_2_gram40 : Tree 12 := .split 3 0x71b5b781b041 3 11 (-58525716357348) box27823_2_gram41 box27823_2_gram48
private theorem box27823_2_gram40_checked : box27823_2_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram40_run box27823_2_gram40_left_eq box27823_2_gram40_right_eq box27823_2_gram41_checked box27823_2_gram48_checked

def box27823_2_gram18 : Tree 12 := .split 2 0x63b8b093 1 11 (104203303537462) box27823_2_gram19 box27823_2_gram40
theorem box27823_2_gram18_checked : box27823_2_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram18_run box27823_2_gram18_left_eq box27823_2_gram18_right_eq box27823_2_gram19_checked box27823_2_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
