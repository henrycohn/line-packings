module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03.Bounds

/-! # Gram checks for row 27823 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093))).map Grid.toRows)
private def box27823_3_gram18_run0 : Option (Grid 12) := box27823_3_gram18_run0Rows.map Grid.ofRows
private theorem box27823_3_gram18_run0_eq : (box27823_3_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093)) = box27823_3_gram18_run0 := by decide +kernel

private theorem box27823_3_gram18_run : box27823_3_gram0_right.bind (run row27823Orientation.signs 2 0x63b8b093) = box27823_3_gram18_run0 :=
  box27823_3_gram18_run0_eq

private def box27823_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram18_run0 0 0 1 11 (104313967404892) false).map Grid.toRows)
private def box27823_3_gram18_left : Option (Grid 12) := box27823_3_gram18_leftRows.map Grid.ofRows
private theorem box27823_3_gram18_left_eq : splitChild? row27823Orientation.signs box27823_3_gram18_run0 0 0 1 11 (104313967404892) false = box27823_3_gram18_left := by decide +kernel

private def box27823_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram18_run0 0 0 1 11 (104313967404892) true).map Grid.toRows)
private def box27823_3_gram18_right : Option (Grid 12) := box27823_3_gram18_rightRows.map Grid.ofRows
private theorem box27823_3_gram18_right_eq : splitChild? row27823Orientation.signs box27823_3_gram18_run0 0 0 1 11 (104313967404892) true = box27823_3_gram18_right := by decide +kernel

private theorem box27823_3_gram19_run : box27823_3_gram18_left.bind (run row27823Orientation.signs 0 0x0) = box27823_3_gram18_left :=
  run_from_zero row27823Orientation.signs 0 box27823_3_gram18_left

private def box27823_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram18_left 0 0 3 11 (-58917145544931) false).map Grid.toRows)
private def box27823_3_gram19_left : Option (Grid 12) := box27823_3_gram19_leftRows.map Grid.ofRows
private theorem box27823_3_gram19_left_eq : splitChild? row27823Orientation.signs box27823_3_gram18_left 0 0 3 11 (-58917145544931) false = box27823_3_gram19_left := by decide +kernel

private def box27823_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram18_left 0 0 3 11 (-58917145544931) true).map Grid.toRows)
private def box27823_3_gram19_right : Option (Grid 12) := box27823_3_gram19_rightRows.map Grid.ofRows
private theorem box27823_3_gram19_right_eq : splitChild? row27823Orientation.signs box27823_3_gram18_left 0 0 3 11 (-58917145544931) true = box27823_3_gram19_right := by decide +kernel

private def box27823_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram19_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_3_gram20_run0 : Option (Grid 12) := box27823_3_gram20_run0Rows.map Grid.ofRows
private theorem box27823_3_gram20_run0_eq : (box27823_3_gram19_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_3_gram20_run0 := by decide +kernel

private theorem box27823_3_gram20_run : box27823_3_gram19_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_3_gram20_run0 :=
  box27823_3_gram20_run0_eq

private def box27823_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram20_run0 0 0 1 11 (63585857711460) false).map Grid.toRows)
private def box27823_3_gram20_left : Option (Grid 12) := box27823_3_gram20_leftRows.map Grid.ofRows
private theorem box27823_3_gram20_left_eq : splitChild? row27823Orientation.signs box27823_3_gram20_run0 0 0 1 11 (63585857711460) false = box27823_3_gram20_left := by decide +kernel

private def box27823_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram20_run0 0 0 1 11 (63585857711460) true).map Grid.toRows)
private def box27823_3_gram20_right : Option (Grid 12) := box27823_3_gram20_rightRows.map Grid.ofRows
private theorem box27823_3_gram20_right_eq : splitChild? row27823Orientation.signs box27823_3_gram20_run0 0 0 1 11 (63585857711460) true = box27823_3_gram20_right := by decide +kernel

private def box27823_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram20_left.bind (run row27823Orientation.signs 32 0x21303210b152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b2512130321032b1b2512130b210321032b12130321032b1b25121b091b8b251b051b031))).map Grid.toRows)
private def box27823_3_gram21_run0 : Option (Grid 12) := box27823_3_gram21_run0Rows.map Grid.ofRows
private theorem box27823_3_gram21_run0_eq : (box27823_3_gram20_left.bind (run row27823Orientation.signs 32 0x21303210b152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b2512130321032b1b2512130b210321032b12130321032b1b25121b091b8b251b051b031)) = box27823_3_gram21_run0 := by decide +kernel

private def box27823_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram21_run0.bind (run row27823Orientation.signs 18 0x21303210b152605232b150b1b251b231b031502121303210b15232b1b251b23121303210))).map Grid.toRows)
private def box27823_3_gram21_run32 : Option (Grid 12) := box27823_3_gram21_run32Rows.map Grid.ofRows
private theorem box27823_3_gram21_run32_eq : (box27823_3_gram21_run0.bind (run row27823Orientation.signs 18 0x21303210b152605232b150b1b251b231b031502121303210b15232b1b251b23121303210)) = box27823_3_gram21_run32 := by decide +kernel

private theorem box27823_3_gram21_run : box27823_3_gram20_left.bind (run row27823Orientation.signs 50 0x21303210b152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b2512130321032b1b2512130b210321032b12130321032b1b25121b091b8b251b051b031) = box27823_3_gram21_run32 :=
  run_from_eq row27823Orientation.signs 32 18 0x21303210b152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b2512130321032b1b2512130b210321032b12130321032b1b25121b091b8b251b051b031 box27823_3_gram21_run0_eq (box27823_3_gram21_run32_eq)

private def box27823_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram21_run32 0 0 3 11 (-79961585739075) false).map Grid.toRows)
private def box27823_3_gram21_left : Option (Grid 12) := box27823_3_gram21_leftRows.map Grid.ofRows
private theorem box27823_3_gram21_left_eq : splitChild? row27823Orientation.signs box27823_3_gram21_run32 0 0 3 11 (-79961585739075) false = box27823_3_gram21_left := by decide +kernel

private def box27823_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram21_run32 0 0 3 11 (-79961585739075) true).map Grid.toRows)
private def box27823_3_gram21_right : Option (Grid 12) := box27823_3_gram21_rightRows.map Grid.ofRows
private theorem box27823_3_gram21_right_eq : splitChild? row27823Orientation.signs box27823_3_gram21_run32 0 0 3 11 (-79961585739075) true = box27823_3_gram21_right := by decide +kernel

private def box27823_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram21_left.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231b031502161b02130632063b961a881939683915232b163205310321063b9a19498b391b396839253b152605232b150b1b251b051b231b0312130632053103210))).map Grid.toRows)
private def box27823_3_gram22_run0 : Option (Grid 12) := box27823_3_gram22_run0Rows.map Grid.ofRows
private theorem box27823_3_gram22_run0_eq : (box27823_3_gram21_left.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231b031502161b02130632063b961a881939683915232b163205310321063b9a19498b391b396839253b152605232b150b1b251b051b231b0312130632053103210)) = box27823_3_gram22_run0 := by decide +kernel

private def box27823_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram22_run0.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231))).map Grid.toRows)
private def box27823_3_gram22_run32 : Option (Grid 12) := box27823_3_gram22_run32Rows.map Grid.ofRows
private theorem box27823_3_gram22_run32_eq : (box27823_3_gram22_run0.bind (run row27823Orientation.signs 32 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231)) = box27823_3_gram22_run32 := by decide +kernel

private def box27823_3_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram22_run32.bind (run row27823Orientation.signs 16 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320))).map Grid.toRows)
private def box27823_3_gram22_run64 : Option (Grid 12) := box27823_3_gram22_run64Rows.map Grid.ofRows
private theorem box27823_3_gram22_run64_eq : (box27823_3_gram22_run32.bind (run row27823Orientation.signs 16 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320)) = box27823_3_gram22_run64 := by decide +kernel

private theorem box27823_3_gram22_run : box27823_3_gram21_left.bind (run row27823Orientation.signs 80 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231b031502161b02130632063b961a881939683915232b163205310321063b9a19498b391b396839253b152605232b150b1b251b051b231b0312130632053103210) = box27823_3_gram22_run64 :=
  run_from_eq row27823Orientation.signs 32 48 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231b031502161b02130632063b961a881939683915232b163205310321063b9a19498b391b396839253b152605232b150b1b251b051b231b0312130632053103210 box27823_3_gram22_run0_eq (run_from_eq row27823Orientation.signs 32 16 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231 box27823_3_gram22_run32_eq (box27823_3_gram22_run64_eq))

def box27823_3_gram22 : Tree 12 := .close 80 0xb1626132b23121306320321063b932b961a892b681939683b263605321306320321063b932b992b665b39683605321306320321063b932b992b69683605365b2b251b2319231213063205310321063b99683605365b2915232b160b150b19231b031502161b02130632063b961a881939683915232b163205310321063b9a19498b391b396839253b152605232b150b1b251b051b231b0312130632053103210
private theorem box27823_3_gram22_checked : box27823_3_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram22_run (by decide +kernel)

private def box27823_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram21_right.bind (run row27823Orientation.signs 15 0x312032b992b692b39653925365b252b132b1b251b2312130632053103210))).map Grid.toRows)
private def box27823_3_gram23_run0 : Option (Grid 12) := box27823_3_gram23_run0Rows.map Grid.ofRows
private theorem box27823_3_gram23_run0_eq : (box27823_3_gram21_right.bind (run row27823Orientation.signs 15 0x312032b992b692b39653925365b252b132b1b251b2312130632053103210)) = box27823_3_gram23_run0 := by decide +kernel

private theorem box27823_3_gram23_run : box27823_3_gram21_right.bind (run row27823Orientation.signs 15 0x312032b992b692b39653925365b252b132b1b251b2312130632053103210) = box27823_3_gram23_run0 :=
  box27823_3_gram23_run0_eq

def box27823_3_gram23 : Tree 12 := .close 15 0x312032b992b692b39653925365b252b132b1b251b2312130632053103210
private theorem box27823_3_gram23_checked : box27823_3_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram23_run (by decide +kernel)

def box27823_3_gram21 : Tree 12 := .split 50 0x21303210b152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b2512130321032b1b2512130b210321032b12130321032b1b25121b091b8b251b051b031 3 11 (-79961585739075) box27823_3_gram22 box27823_3_gram23
private theorem box27823_3_gram21_checked : box27823_3_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram21_run box27823_3_gram21_left_eq box27823_3_gram21_right_eq box27823_3_gram22_checked box27823_3_gram23_checked

private def box27823_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram20_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_3_gram24_run0 : Option (Grid 12) := box27823_3_gram24_run0Rows.map Grid.ofRows
private theorem box27823_3_gram24_run0_eq : (box27823_3_gram20_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_3_gram24_run0 := by decide +kernel

private theorem box27823_3_gram24_run : box27823_3_gram20_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_3_gram24_run0 :=
  box27823_3_gram24_run0_eq

private def box27823_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram24_run0 0 0 3 11 (-79961585739075) false).map Grid.toRows)
private def box27823_3_gram24_left : Option (Grid 12) := box27823_3_gram24_leftRows.map Grid.ofRows
private theorem box27823_3_gram24_left_eq : splitChild? row27823Orientation.signs box27823_3_gram24_run0 0 0 3 11 (-79961585739075) false = box27823_3_gram24_left := by decide +kernel

private def box27823_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram24_run0 0 0 3 11 (-79961585739075) true).map Grid.toRows)
private def box27823_3_gram24_right : Option (Grid 12) := box27823_3_gram24_rightRows.map Grid.ofRows
private theorem box27823_3_gram24_right_eq : splitChild? row27823Orientation.signs box27823_3_gram24_run0 0 0 3 11 (-79961585739075) true = box27823_3_gram24_right := by decide +kernel

private def box27823_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram24_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_3_gram25_run0 : Option (Grid 12) := box27823_3_gram25_run0Rows.map Grid.ofRows
private theorem box27823_3_gram25_run0_eq : (box27823_3_gram24_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_3_gram25_run0 := by decide +kernel

private theorem box27823_3_gram25_run : box27823_3_gram24_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_3_gram25_run0 :=
  box27823_3_gram25_run0_eq

private def box27823_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram25_run0 0 0 1 11 (83949912558176) false).map Grid.toRows)
private def box27823_3_gram25_left : Option (Grid 12) := box27823_3_gram25_leftRows.map Grid.ofRows
private theorem box27823_3_gram25_left_eq : splitChild? row27823Orientation.signs box27823_3_gram25_run0 0 0 1 11 (83949912558176) false = box27823_3_gram25_left := by decide +kernel

private def box27823_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram25_run0 0 0 1 11 (83949912558176) true).map Grid.toRows)
private def box27823_3_gram25_right : Option (Grid 12) := box27823_3_gram25_rightRows.map Grid.ofRows
private theorem box27823_3_gram25_right_eq : splitChild? row27823Orientation.signs box27823_3_gram25_run0 0 0 1 11 (83949912558176) true = box27823_3_gram25_right := by decide +kernel

private def box27823_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram25_left.bind (run row27823Orientation.signs 4 0x91b881b3849384b1))).map Grid.toRows)
private def box27823_3_gram26_run0 : Option (Grid 12) := box27823_3_gram26_run0Rows.map Grid.ofRows
private theorem box27823_3_gram26_run0_eq : (box27823_3_gram25_left.bind (run row27823Orientation.signs 4 0x91b881b3849384b1)) = box27823_3_gram26_run0 := by decide +kernel

private theorem box27823_3_gram26_run : box27823_3_gram25_left.bind (run row27823Orientation.signs 4 0x91b881b3849384b1) = box27823_3_gram26_run0 :=
  box27823_3_gram26_run0_eq

private def box27823_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram26_run0 0 0 3 11 (-90483805836147) false).map Grid.toRows)
private def box27823_3_gram26_left : Option (Grid 12) := box27823_3_gram26_leftRows.map Grid.ofRows
private theorem box27823_3_gram26_left_eq : splitChild? row27823Orientation.signs box27823_3_gram26_run0 0 0 3 11 (-90483805836147) false = box27823_3_gram26_left := by decide +kernel

private def box27823_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram26_run0 0 0 3 11 (-90483805836147) true).map Grid.toRows)
private def box27823_3_gram26_right : Option (Grid 12) := box27823_3_gram26_rightRows.map Grid.ofRows
private theorem box27823_3_gram26_right_eq : splitChild? row27823Orientation.signs box27823_3_gram26_run0 0 0 3 11 (-90483805836147) true = box27823_3_gram26_right := by decide +kernel

private def box27823_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram26_left.bind (run row27823Orientation.signs 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031))).map Grid.toRows)
private def box27823_3_gram27_run0 : Option (Grid 12) := box27823_3_gram27_run0Rows.map Grid.ofRows
private theorem box27823_3_gram27_run0_eq : (box27823_3_gram26_left.bind (run row27823Orientation.signs 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031)) = box27823_3_gram27_run0 := by decide +kernel

private theorem box27823_3_gram27_run : box27823_3_gram26_left.bind (run row27823Orientation.signs 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031) = box27823_3_gram27_run0 :=
  box27823_3_gram27_run0_eq

def box27823_3_gram27 : Tree 12 := .close 24 0xa094a953a062a352a5b1a3b1a2b160b1ba8161a8a394a184849381934391a981903121b098b395b391b3b25353b1b031
private theorem box27823_3_gram27_checked : box27823_3_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram27_run (by decide +kernel)

private def box27823_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram26_right.bind (run row27823Orientation.signs 23 0xa06260b1a281a08182618061a04161b061a8a184819382b1849121b08490b21098b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_3_gram28_run0 : Option (Grid 12) := box27823_3_gram28_run0Rows.map Grid.ofRows
private theorem box27823_3_gram28_run0_eq : (box27823_3_gram26_right.bind (run row27823Orientation.signs 23 0xa06260b1a281a08182618061a04161b061a8a184819382b1849121b08490b21098b391b381b380b3b25353b1b031)) = box27823_3_gram28_run0 := by decide +kernel

private theorem box27823_3_gram28_run : box27823_3_gram26_right.bind (run row27823Orientation.signs 23 0xa06260b1a281a08182618061a04161b061a8a184819382b1849121b08490b21098b391b381b380b3b25353b1b031) = box27823_3_gram28_run0 :=
  box27823_3_gram28_run0_eq

def box27823_3_gram28 : Tree 12 := .close 23 0xa06260b1a281a08182618061a04161b061a8a184819382b1849121b08490b21098b391b381b380b3b25353b1b031
private theorem box27823_3_gram28_checked : box27823_3_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram28_run (by decide +kernel)

def box27823_3_gram26 : Tree 12 := .split 4 0x91b881b3849384b1 3 11 (-90483805836147) box27823_3_gram27 box27823_3_gram28
private theorem box27823_3_gram26_checked : box27823_3_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram26_run box27823_3_gram26_left_eq box27823_3_gram26_right_eq box27823_3_gram27_checked box27823_3_gram28_checked

private def box27823_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041))).map Grid.toRows)
private def box27823_3_gram29_run0 : Option (Grid 12) := box27823_3_gram29_run0Rows.map Grid.ofRows
private theorem box27823_3_gram29_run0_eq : (box27823_3_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041)) = box27823_3_gram29_run0 := by decide +kernel

private theorem box27823_3_gram29_run : box27823_3_gram25_right.bind (run row27823Orientation.signs 7 0xa186618464a8849384b143b1b041) = box27823_3_gram29_run0 :=
  box27823_3_gram29_run0_eq

private def box27823_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram29_run0 0 0 3 11 (-90483805836147) false).map Grid.toRows)
private def box27823_3_gram29_left : Option (Grid 12) := box27823_3_gram29_leftRows.map Grid.ofRows
private theorem box27823_3_gram29_left_eq : splitChild? row27823Orientation.signs box27823_3_gram29_run0 0 0 3 11 (-90483805836147) false = box27823_3_gram29_left := by decide +kernel

private def box27823_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram29_run0 0 0 3 11 (-90483805836147) true).map Grid.toRows)
private def box27823_3_gram29_right : Option (Grid 12) := box27823_3_gram29_rightRows.map Grid.ofRows
private theorem box27823_3_gram29_right_eq : splitChild? row27823Orientation.signs box27823_3_gram29_run0 0 0 3 11 (-90483805836147) true = box27823_3_gram29_right := by decide +kernel

private def box27823_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram29_left.bind (run row27823Orientation.signs 26 0xa0949083a06260b480a4a094a253a062a5b18091a28164a860b4a394a1848493a9813250a18498b391b3b493849343b150b1b031))).map Grid.toRows)
private def box27823_3_gram30_run0 : Option (Grid 12) := box27823_3_gram30_run0Rows.map Grid.ofRows
private theorem box27823_3_gram30_run0_eq : (box27823_3_gram29_left.bind (run row27823Orientation.signs 26 0xa0949083a06260b480a4a094a253a062a5b18091a28164a860b4a394a1848493a9813250a18498b391b3b493849343b150b1b031)) = box27823_3_gram30_run0 := by decide +kernel

private theorem box27823_3_gram30_run : box27823_3_gram29_left.bind (run row27823Orientation.signs 26 0xa0949083a06260b480a4a094a253a062a5b18091a28164a860b4a394a1848493a9813250a18498b391b3b493849343b150b1b031) = box27823_3_gram30_run0 :=
  box27823_3_gram30_run0_eq

def box27823_3_gram30 : Tree 12 := .close 26 0xa0949083a06260b480a4a094a253a062a5b18091a28164a860b4a394a1848493a9813250a18498b391b3b493849343b150b1b031
private theorem box27823_3_gram30_checked : box27823_3_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram30_run (by decide +kernel)

private def box27823_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram29_right.bind (run row27823Orientation.signs 16 0xa0949053a062a981a28121b060b4a18495b391b381b3b493b25353b150b1b031))).map Grid.toRows)
private def box27823_3_gram31_run0 : Option (Grid 12) := box27823_3_gram31_run0Rows.map Grid.ofRows
private theorem box27823_3_gram31_run0_eq : (box27823_3_gram29_right.bind (run row27823Orientation.signs 16 0xa0949053a062a981a28121b060b4a18495b391b381b3b493b25353b150b1b031)) = box27823_3_gram31_run0 := by decide +kernel

private theorem box27823_3_gram31_run : box27823_3_gram29_right.bind (run row27823Orientation.signs 16 0xa0949053a062a981a28121b060b4a18495b391b381b3b493b25353b150b1b031) = box27823_3_gram31_run0 :=
  box27823_3_gram31_run0_eq

def box27823_3_gram31 : Tree 12 := .close 16 0xa0949053a062a981a28121b060b4a18495b391b381b3b493b25353b150b1b031
private theorem box27823_3_gram31_checked : box27823_3_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram31_run (by decide +kernel)

def box27823_3_gram29 : Tree 12 := .split 7 0xa186618464a8849384b143b1b041 3 11 (-90483805836147) box27823_3_gram30 box27823_3_gram31
private theorem box27823_3_gram29_checked : box27823_3_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram29_run box27823_3_gram29_left_eq box27823_3_gram29_right_eq box27823_3_gram30_checked box27823_3_gram31_checked

def box27823_3_gram25 : Tree 12 := .split 1 0x98b3 1 11 (83949912558176) box27823_3_gram26 box27823_3_gram29
private theorem box27823_3_gram25_checked : box27823_3_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram25_run box27823_3_gram25_left_eq box27823_3_gram25_right_eq box27823_3_gram26_checked box27823_3_gram29_checked

private theorem box27823_3_gram32_run : box27823_3_gram24_right.bind (run row27823Orientation.signs 0 0x0) = box27823_3_gram24_right :=
  run_from_zero row27823Orientation.signs 0 box27823_3_gram24_right

private def box27823_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram24_right 0 0 1 11 (83949912558176) false).map Grid.toRows)
private def box27823_3_gram32_left : Option (Grid 12) := box27823_3_gram32_leftRows.map Grid.ofRows
private theorem box27823_3_gram32_left_eq : splitChild? row27823Orientation.signs box27823_3_gram24_right 0 0 1 11 (83949912558176) false = box27823_3_gram32_left := by decide +kernel

private def box27823_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram24_right 0 0 1 11 (83949912558176) true).map Grid.toRows)
private def box27823_3_gram32_right : Option (Grid 12) := box27823_3_gram32_rightRows.map Grid.ofRows
private theorem box27823_3_gram32_right_eq : splitChild? row27823Orientation.signs box27823_3_gram24_right 0 0 1 11 (83949912558176) true = box27823_3_gram32_right := by decide +kernel

private def box27823_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram32_left.bind (run row27823Orientation.signs 6 0xb21091b881b3849343b1b031))).map Grid.toRows)
private def box27823_3_gram33_run0 : Option (Grid 12) := box27823_3_gram33_run0Rows.map Grid.ofRows
private theorem box27823_3_gram33_run0_eq : (box27823_3_gram32_left.bind (run row27823Orientation.signs 6 0xb21091b881b3849343b1b031)) = box27823_3_gram33_run0 := by decide +kernel

private theorem box27823_3_gram33_run : box27823_3_gram32_left.bind (run row27823Orientation.signs 6 0xb21091b881b3849343b1b031) = box27823_3_gram33_run0 :=
  box27823_3_gram33_run0_eq

private def box27823_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram33_run0 0 0 3 11 (-69439365642003) false).map Grid.toRows)
private def box27823_3_gram33_left : Option (Grid 12) := box27823_3_gram33_leftRows.map Grid.ofRows
private theorem box27823_3_gram33_left_eq : splitChild? row27823Orientation.signs box27823_3_gram33_run0 0 0 3 11 (-69439365642003) false = box27823_3_gram33_left := by decide +kernel

private def box27823_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram33_run0 0 0 3 11 (-69439365642003) true).map Grid.toRows)
private def box27823_3_gram33_right : Option (Grid 12) := box27823_3_gram33_rightRows.map Grid.ofRows
private theorem box27823_3_gram33_right_eq : splitChild? row27823Orientation.signs box27823_3_gram33_run0 0 0 3 11 (-69439365642003) true = box27823_3_gram33_right := by decide +kernel

private def box27823_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram33_left.bind (run row27823Orientation.signs 18 0xa06260b1a281a081a05161a8a184819382b121b08490a19498b391b381b380b3b253b031))).map Grid.toRows)
private def box27823_3_gram34_run0 : Option (Grid 12) := box27823_3_gram34_run0Rows.map Grid.ofRows
private theorem box27823_3_gram34_run0_eq : (box27823_3_gram33_left.bind (run row27823Orientation.signs 18 0xa06260b1a281a081a05161a8a184819382b121b08490a19498b391b381b380b3b253b031)) = box27823_3_gram34_run0 := by decide +kernel

private theorem box27823_3_gram34_run : box27823_3_gram33_left.bind (run row27823Orientation.signs 18 0xa06260b1a281a081a05161a8a184819382b121b08490a19498b391b381b380b3b253b031) = box27823_3_gram34_run0 :=
  box27823_3_gram34_run0_eq

def box27823_3_gram34 : Tree 12 := .close 18 0xa06260b1a281a081a05161a8a184819382b121b08490a19498b391b381b380b3b253b031
private theorem box27823_3_gram34_checked : box27823_3_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram34_run (by decide +kernel)

private def box27823_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram33_right.bind (run row27823Orientation.signs 22 0x321021a8a18482b132b1a281b261826161b021b08490b21061b8a19498b382b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_3_gram35_run0 : Option (Grid 12) := box27823_3_gram35_run0Rows.map Grid.ofRows
private theorem box27823_3_gram35_run0_eq : (box27823_3_gram33_right.bind (run row27823Orientation.signs 22 0x321021a8a18482b132b1a281b261826161b021b08490b21061b8a19498b382b391b381b380b3b25353b1b031)) = box27823_3_gram35_run0 := by decide +kernel

private theorem box27823_3_gram35_run : box27823_3_gram33_right.bind (run row27823Orientation.signs 22 0x321021a8a18482b132b1a281b261826161b021b08490b21061b8a19498b382b391b381b380b3b25353b1b031) = box27823_3_gram35_run0 :=
  box27823_3_gram35_run0_eq

def box27823_3_gram35 : Tree 12 := .close 22 0x321021a8a18482b132b1a281b261826161b021b08490b21061b8a19498b382b391b381b380b3b25353b1b031
private theorem box27823_3_gram35_checked : box27823_3_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram35_run (by decide +kernel)

def box27823_3_gram33 : Tree 12 := .split 6 0xb21091b881b3849343b1b031 3 11 (-69439365642003) box27823_3_gram34 box27823_3_gram35
private theorem box27823_3_gram33_checked : box27823_3_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram33_run box27823_3_gram33_left_eq box27823_3_gram33_right_eq box27823_3_gram34_checked box27823_3_gram35_checked

private theorem box27823_3_gram36_run : box27823_3_gram32_right.bind (run row27823Orientation.signs 0 0x0) = box27823_3_gram32_right :=
  run_from_zero row27823Orientation.signs 0 box27823_3_gram32_right

private def box27823_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram32_right 0 0 3 11 (-69439365642003) false).map Grid.toRows)
private def box27823_3_gram36_left : Option (Grid 12) := box27823_3_gram36_leftRows.map Grid.ofRows
private theorem box27823_3_gram36_left_eq : splitChild? row27823Orientation.signs box27823_3_gram32_right 0 0 3 11 (-69439365642003) false = box27823_3_gram36_left := by decide +kernel

private def box27823_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram32_right 0 0 3 11 (-69439365642003) true).map Grid.toRows)
private def box27823_3_gram36_right : Option (Grid 12) := box27823_3_gram36_rightRows.map Grid.ofRows
private theorem box27823_3_gram36_right_eq : splitChild? row27823Orientation.signs box27823_3_gram32_right 0 0 3 11 (-69439365642003) true = box27823_3_gram36_right := by decide +kernel

private def box27823_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram36_left.bind (run row27823Orientation.signs 26 0xa094a06260b1a981a281826161b061a8a18482b384903210a1948493819343918091a981903121b098b391b381b380b3b253b031))).map Grid.toRows)
private def box27823_3_gram37_run0 : Option (Grid 12) := box27823_3_gram37_run0Rows.map Grid.ofRows
private theorem box27823_3_gram37_run0_eq : (box27823_3_gram36_left.bind (run row27823Orientation.signs 26 0xa094a06260b1a981a281826161b061a8a18482b384903210a1948493819343918091a981903121b098b391b381b380b3b253b031)) = box27823_3_gram37_run0 := by decide +kernel

private theorem box27823_3_gram37_run : box27823_3_gram36_left.bind (run row27823Orientation.signs 26 0xa094a06260b1a981a281826161b061a8a18482b384903210a1948493819343918091a981903121b098b391b381b380b3b253b031) = box27823_3_gram37_run0 :=
  box27823_3_gram37_run0_eq

def box27823_3_gram37 : Tree 12 := .close 26 0xa094a06260b1a981a281826161b061a8a18482b384903210a1948493819343918091a981903121b098b391b381b380b3b253b031
private theorem box27823_3_gram37_checked : box27823_3_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram37_run (by decide +kernel)

private def box27823_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram36_right.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a2818261a1848193903161b021b0849061b898b391b381b380b3b253b031))).map Grid.toRows)
private def box27823_3_gram38_run0 : Option (Grid 12) := box27823_3_gram38_run0Rows.map Grid.ofRows
private theorem box27823_3_gram38_run0_eq : (box27823_3_gram36_right.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a2818261a1848193903161b021b0849061b898b391b381b380b3b253b031)) = box27823_3_gram38_run0 := by decide +kernel

private theorem box27823_3_gram38_run : box27823_3_gram36_right.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a2818261a1848193903161b021b0849061b898b391b381b380b3b253b031) = box27823_3_gram38_run0 :=
  box27823_3_gram38_run0_eq

def box27823_3_gram38 : Tree 12 := .close 19 0xa094a06260b1a981a2818261a1848193903161b021b0849061b898b391b381b380b3b253b031
private theorem box27823_3_gram38_checked : box27823_3_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram38_run (by decide +kernel)

def box27823_3_gram36 : Tree 12 := .split 0 0x0 3 11 (-69439365642003) box27823_3_gram37 box27823_3_gram38
private theorem box27823_3_gram36_checked : box27823_3_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram36_run box27823_3_gram36_left_eq box27823_3_gram36_right_eq box27823_3_gram37_checked box27823_3_gram38_checked

def box27823_3_gram32 : Tree 12 := .split 0 0x0 1 11 (83949912558176) box27823_3_gram33 box27823_3_gram36
private theorem box27823_3_gram32_checked : box27823_3_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram32_run box27823_3_gram32_left_eq box27823_3_gram32_right_eq box27823_3_gram33_checked box27823_3_gram36_checked

def box27823_3_gram24 : Tree 12 := .split 1 0xb041 3 11 (-79961585739075) box27823_3_gram25 box27823_3_gram32
private theorem box27823_3_gram24_checked : box27823_3_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram24_run box27823_3_gram24_left_eq box27823_3_gram24_right_eq box27823_3_gram25_checked box27823_3_gram32_checked

def box27823_3_gram20 : Tree 12 := .split 1 0x98b3 1 11 (63585857711460) box27823_3_gram21 box27823_3_gram24
private theorem box27823_3_gram20_checked : box27823_3_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram20_run box27823_3_gram20_left_eq box27823_3_gram20_right_eq box27823_3_gram21_checked box27823_3_gram24_checked

private def box27823_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram19_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_3_gram39_run0 : Option (Grid 12) := box27823_3_gram39_run0Rows.map Grid.ofRows
private theorem box27823_3_gram39_run0_eq : (box27823_3_gram19_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_3_gram39_run0 := by decide +kernel

private theorem box27823_3_gram39_run : box27823_3_gram19_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_3_gram39_run0 :=
  box27823_3_gram39_run0_eq

def box27823_3_gram39 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_3_gram39_checked : box27823_3_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram39_run (by decide +kernel)

def box27823_3_gram19 : Tree 12 := .split 0 0x0 3 11 (-58917145544931) box27823_3_gram20 box27823_3_gram39
private theorem box27823_3_gram19_checked : box27823_3_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram19_run box27823_3_gram19_left_eq box27823_3_gram19_right_eq box27823_3_gram20_checked box27823_3_gram39_checked

private def box27823_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041))).map Grid.toRows)
private def box27823_3_gram40_run0 : Option (Grid 12) := box27823_3_gram40_run0Rows.map Grid.ofRows
private theorem box27823_3_gram40_run0_eq : (box27823_3_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041)) = box27823_3_gram40_run0 := by decide +kernel

private theorem box27823_3_gram40_run : box27823_3_gram18_right.bind (run row27823Orientation.signs 3 0x71b5b781b041) = box27823_3_gram40_run0 :=
  box27823_3_gram40_run0_eq

private def box27823_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram40_run0 0 0 3 11 (-58917145544931) false).map Grid.toRows)
private def box27823_3_gram40_left : Option (Grid 12) := box27823_3_gram40_leftRows.map Grid.ofRows
private theorem box27823_3_gram40_left_eq : splitChild? row27823Orientation.signs box27823_3_gram40_run0 0 0 3 11 (-58917145544931) false = box27823_3_gram40_left := by decide +kernel

private def box27823_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram40_run0 0 0 3 11 (-58917145544931) true).map Grid.toRows)
private def box27823_3_gram40_right : Option (Grid 12) := box27823_3_gram40_rightRows.map Grid.ofRows
private theorem box27823_3_gram40_right_eq : splitChild? row27823Orientation.signs box27823_3_gram40_run0 0 0 3 11 (-58917145544931) true = box27823_3_gram40_right := by decide +kernel

private def box27823_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram40_left.bind (run row27823Orientation.signs 11 0xa186618464a8849384b143b1b184849384b143b198b3))).map Grid.toRows)
private def box27823_3_gram41_run0 : Option (Grid 12) := box27823_3_gram41_run0Rows.map Grid.ofRows
private theorem box27823_3_gram41_run0_eq : (box27823_3_gram40_left.bind (run row27823Orientation.signs 11 0xa186618464a8849384b143b1b184849384b143b198b3)) = box27823_3_gram41_run0 := by decide +kernel

private theorem box27823_3_gram41_run : box27823_3_gram40_left.bind (run row27823Orientation.signs 11 0xa186618464a8849384b143b1b184849384b143b198b3) = box27823_3_gram41_run0 :=
  box27823_3_gram41_run0_eq

private def box27823_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram41_run0 0 0 1 11 (141964935338028) false).map Grid.toRows)
private def box27823_3_gram41_left : Option (Grid 12) := box27823_3_gram41_leftRows.map Grid.ofRows
private theorem box27823_3_gram41_left_eq : splitChild? row27823Orientation.signs box27823_3_gram41_run0 0 0 1 11 (141964935338028) false = box27823_3_gram41_left := by decide +kernel

private def box27823_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram41_run0 0 0 1 11 (141964935338028) true).map Grid.toRows)
private def box27823_3_gram41_right : Option (Grid 12) := box27823_3_gram41_rightRows.map Grid.ofRows
private theorem box27823_3_gram41_right_eq : splitChild? row27823Orientation.signs box27823_3_gram41_run0 0 0 1 11 (141964935338028) true = box27823_3_gram41_right := by decide +kernel

private def box27823_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram41_left.bind (run row27823Orientation.signs 10 0xa281a041215064a8a184849384b143b150b1b031))).map Grid.toRows)
private def box27823_3_gram42_run0 : Option (Grid 12) := box27823_3_gram42_run0Rows.map Grid.ofRows
private theorem box27823_3_gram42_run0_eq : (box27823_3_gram41_left.bind (run row27823Orientation.signs 10 0xa281a041215064a8a184849384b143b150b1b031)) = box27823_3_gram42_run0 := by decide +kernel

private theorem box27823_3_gram42_run : box27823_3_gram41_left.bind (run row27823Orientation.signs 10 0xa281a041215064a8a184849384b143b150b1b031) = box27823_3_gram42_run0 :=
  box27823_3_gram42_run0_eq

private def box27823_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram42_run0 0 0 3 11 (-79961585739075) false).map Grid.toRows)
private def box27823_3_gram42_left : Option (Grid 12) := box27823_3_gram42_leftRows.map Grid.ofRows
private theorem box27823_3_gram42_left_eq : splitChild? row27823Orientation.signs box27823_3_gram42_run0 0 0 3 11 (-79961585739075) false = box27823_3_gram42_left := by decide +kernel

private def box27823_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram42_run0 0 0 3 11 (-79961585739075) true).map Grid.toRows)
private def box27823_3_gram42_right : Option (Grid 12) := box27823_3_gram42_rightRows.map Grid.ofRows
private theorem box27823_3_gram42_right_eq : splitChild? row27823Orientation.signs box27823_3_gram42_run0 0 0 3 11 (-79961585739075) true = box27823_3_gram42_right := by decide +kernel

private def box27823_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram42_left.bind (run row27823Orientation.signs 23 0x90a4a062a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031))).map Grid.toRows)
private def box27823_3_gram43_run0 : Option (Grid 12) := box27823_3_gram43_run0Rows.map Grid.ofRows
private theorem box27823_3_gram43_run0_eq : (box27823_3_gram42_left.bind (run row27823Orientation.signs 23 0x90a4a062a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031)) = box27823_3_gram43_run0 := by decide +kernel

private theorem box27823_3_gram43_run : box27823_3_gram42_left.bind (run row27823Orientation.signs 23 0x90a4a062a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031) = box27823_3_gram43_run0 :=
  box27823_3_gram43_run0_eq

def box27823_3_gram43 : Tree 12 := .close 23 0x90a4a062a981a28182712130321021a760b4a1848493a2814031215064a8a18498b391b3b493849343b150b1b031
private theorem box27823_3_gram43_checked : box27823_3_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram43_run (by decide +kernel)

private def box27823_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram42_right.bind (run row27823Orientation.signs 4 0xa094a98163b891b3))).map Grid.toRows)
private def box27823_3_gram44_run0 : Option (Grid 12) := box27823_3_gram44_run0Rows.map Grid.ofRows
private theorem box27823_3_gram44_run0_eq : (box27823_3_gram42_right.bind (run row27823Orientation.signs 4 0xa094a98163b891b3)) = box27823_3_gram44_run0 := by decide +kernel

private theorem box27823_3_gram44_run : box27823_3_gram42_right.bind (run row27823Orientation.signs 4 0xa094a98163b891b3) = box27823_3_gram44_run0 :=
  box27823_3_gram44_run0_eq

private def box27823_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram44_run0 0 0 1 11 (123139451371460) false).map Grid.toRows)
private def box27823_3_gram44_left : Option (Grid 12) := box27823_3_gram44_leftRows.map Grid.ofRows
private theorem box27823_3_gram44_left_eq : splitChild? row27823Orientation.signs box27823_3_gram44_run0 0 0 1 11 (123139451371460) false = box27823_3_gram44_left := by decide +kernel

private def box27823_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_3_gram44_run0 0 0 1 11 (123139451371460) true).map Grid.toRows)
private def box27823_3_gram44_right : Option (Grid 12) := box27823_3_gram44_rightRows.map Grid.ofRows
private theorem box27823_3_gram44_right_eq : splitChild? row27823Orientation.signs box27823_3_gram44_run0 0 0 1 11 (123139451371460) true = box27823_3_gram44_right := by decide +kernel

private def box27823_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram44_left.bind (run row27823Orientation.signs 32 0x8420821042b621b682a661b580a4b253a062653260b1a28142312130321021a782a661b582b3b25363726532a281827121306320321021a782b3a28142512130321021a782b3a28182712130321021a78091a28182b37681b48154903250215061a8a18480b3849384b143b150b1b031))).map Grid.toRows)
private def box27823_3_gram45_run0 : Option (Grid 12) := box27823_3_gram45_run0Rows.map Grid.ofRows
private theorem box27823_3_gram45_run0_eq : (box27823_3_gram44_left.bind (run row27823Orientation.signs 32 0x8420821042b621b682a661b580a4b253a062653260b1a28142312130321021a782a661b582b3b25363726532a281827121306320321021a782b3a28142512130321021a782b3a28182712130321021a78091a28182b37681b48154903250215061a8a18480b3849384b143b150b1b031)) = box27823_3_gram45_run0 := by decide +kernel

private def box27823_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram45_run0.bind (run row27823Orientation.signs 24 0x8420821042b621b682a661b580a4b253a062653260b1a28142312130321021a782a661b582b3b25363726532a2818271))).map Grid.toRows)
private def box27823_3_gram45_run32 : Option (Grid 12) := box27823_3_gram45_run32Rows.map Grid.ofRows
private theorem box27823_3_gram45_run32_eq : (box27823_3_gram45_run0.bind (run row27823Orientation.signs 24 0x8420821042b621b682a661b580a4b253a062653260b1a28142312130321021a782a661b582b3b25363726532a2818271)) = box27823_3_gram45_run32 := by decide +kernel

private theorem box27823_3_gram45_run : box27823_3_gram44_left.bind (run row27823Orientation.signs 56 0x8420821042b621b682a661b580a4b253a062653260b1a28142312130321021a782a661b582b3b25363726532a281827121306320321021a782b3a28142512130321021a782b3a28182712130321021a78091a28182b37681b48154903250215061a8a18480b3849384b143b150b1b031) = box27823_3_gram45_run32 :=
  run_from_eq row27823Orientation.signs 32 24 0x8420821042b621b682a661b580a4b253a062653260b1a28142312130321021a782a661b582b3b25363726532a281827121306320321021a782b3a28142512130321021a782b3a28182712130321021a78091a28182b37681b48154903250215061a8a18480b3849384b143b150b1b031 box27823_3_gram45_run0_eq (box27823_3_gram45_run32_eq)

def box27823_3_gram45 : Tree 12 := .close 56 0x8420821042b621b682a661b580a4b253a062653260b1a28142312130321021a782a661b582b3b25363726532a281827121306320321021a782b3a28142512130321021a782b3a28182712130321021a78091a28182b37681b48154903250215061a8a18480b3849384b143b150b1b031
private theorem box27823_3_gram45_checked : box27823_3_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box27823_3_gram45_run (by decide +kernel)

private def box27823_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram44_right.bind (run row27823Orientation.signs 26 0xb08380a2b062a062803260b182a1a281827121306120b210321061a821a771b581b460b4a184b493849384b143b1b781b041b031))).map Grid.toRows)
private def box27823_3_gram46_run0 : Option (Grid 12) := box27823_3_gram46_run0Rows.map Grid.ofRows
private theorem box27823_3_gram46_run0_eq : (box27823_3_gram44_right.bind (run row27823Orientation.signs 26 0xb08380a2b062a062803260b182a1a281827121306120b210321061a821a771b581b460b4a184b493849384b143b1b781b041b031)) = box27823_3_gram46_run0 := by decide +kernel

private theorem box27823_3_gram46_run : box27823_3_gram44_right.bind (run row27823Orientation.signs 26 0xb08380a2b062a062803260b182a1a281827121306120b210321061a821a771b581b460b4a184b493849384b143b1b781b041b031) = box27823_3_gram46_run0 :=
  box27823_3_gram46_run0_eq

def box27823_3_gram46 : Tree 12 := .close 26 0xb08380a2b062a062803260b182a1a281827121306120b210321061a821a771b581b460b4a184b493849384b143b1b781b041b031
private theorem box27823_3_gram46_checked : box27823_3_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram46_run (by decide +kernel)

def box27823_3_gram44 : Tree 12 := .split 4 0xa094a98163b891b3 1 11 (123139451371460) box27823_3_gram45 box27823_3_gram46
private theorem box27823_3_gram44_checked : box27823_3_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram44_run box27823_3_gram44_left_eq box27823_3_gram44_right_eq box27823_3_gram45_checked box27823_3_gram46_checked

def box27823_3_gram42 : Tree 12 := .split 10 0xa281a041215064a8a184849384b143b150b1b031 3 11 (-79961585739075) box27823_3_gram43 box27823_3_gram44
private theorem box27823_3_gram42_checked : box27823_3_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram42_run box27823_3_gram42_left_eq box27823_3_gram42_right_eq box27823_3_gram43_checked box27823_3_gram44_checked

private def box27823_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram41_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_3_gram47_run0 : Option (Grid 12) := box27823_3_gram47_run0Rows.map Grid.ofRows
private theorem box27823_3_gram47_run0_eq : (box27823_3_gram41_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_3_gram47_run0 := by decide +kernel

private theorem box27823_3_gram47_run : box27823_3_gram41_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_3_gram47_run0 :=
  box27823_3_gram47_run0_eq

def box27823_3_gram47 : Tree 12 := .close 1 0x43b1
private theorem box27823_3_gram47_checked : box27823_3_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram47_run (by decide +kernel)

def box27823_3_gram41 : Tree 12 := .split 11 0xa186618464a8849384b143b1b184849384b143b198b3 1 11 (141964935338028) box27823_3_gram42 box27823_3_gram47
private theorem box27823_3_gram41_checked : box27823_3_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box27823_3_gram41_run box27823_3_gram41_left_eq box27823_3_gram41_right_eq box27823_3_gram42_checked box27823_3_gram47_checked

private def box27823_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_3_gram40_right.bind (run row27823Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27823_3_gram48_run0 : Option (Grid 12) := box27823_3_gram48_run0Rows.map Grid.ofRows
private theorem box27823_3_gram48_run0_eq : (box27823_3_gram40_right.bind (run row27823Orientation.signs 2 0xb39898b3)) = box27823_3_gram48_run0 := by decide +kernel

private theorem box27823_3_gram48_run : box27823_3_gram40_right.bind (run row27823Orientation.signs 2 0xb39898b3) = box27823_3_gram48_run0 :=
  box27823_3_gram48_run0_eq

def box27823_3_gram48 : Tree 12 := .close 2 0xb39898b3
private theorem box27823_3_gram48_checked : box27823_3_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_3_gram48_run (by decide +kernel)

def box27823_3_gram40 : Tree 12 := .split 3 0x71b5b781b041 3 11 (-58917145544931) box27823_3_gram41 box27823_3_gram48
private theorem box27823_3_gram40_checked : box27823_3_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram40_run box27823_3_gram40_left_eq box27823_3_gram40_right_eq box27823_3_gram41_checked box27823_3_gram48_checked

def box27823_3_gram18 : Tree 12 := .split 2 0x63b8b093 1 11 (104313967404892) box27823_3_gram19 box27823_3_gram40
theorem box27823_3_gram18_checked : box27823_3_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_3_gram18_run box27823_3_gram18_left_eq box27823_3_gram18_right_eq box27823_3_gram19_checked box27823_3_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
