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
private theorem box27686_30_gram36_run : box27686_30_gram35_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram35_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram35_left

private def box27686_30_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram35_left 0 0 1 7 (-164604697760380) false).map Grid.toRows)
private def box27686_30_gram36_left : Option (Grid 12) := box27686_30_gram36_leftRows.map Grid.ofRows
private theorem box27686_30_gram36_left_eq : splitChild? row27686Orientation.signs box27686_30_gram35_left 0 0 1 7 (-164604697760380) false = box27686_30_gram36_left := by decide +kernel

private def box27686_30_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram35_left 0 0 1 7 (-164604697760380) true).map Grid.toRows)
private def box27686_30_gram36_right : Option (Grid 12) := box27686_30_gram36_rightRows.map Grid.ofRows
private theorem box27686_30_gram36_right_eq : splitChild? row27686Orientation.signs box27686_30_gram35_left 0 0 1 7 (-164604697760380) true = box27686_30_gram36_right := by decide +kernel

private def box27686_30_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram36_left.bind (run row27686Orientation.signs 32 0xa097a9839073a3723271a071a251a051a3417341503198217321532170215021a970a470917021709740713073103210a172a07292713271a0714071a25173419231702143709170217097407130731032104375a9749073a4715471752170219270217097407130827132717041))).map Grid.toRows)
private def box27686_30_gram37_run0 : Option (Grid 12) := box27686_30_gram37_run0Rows.map Grid.ofRows
private theorem box27686_30_gram37_run0_eq : (box27686_30_gram36_left.bind (run row27686Orientation.signs 32 0xa097a9839073a3723271a071a251a051a3417341503198217321532170215021a970a470917021709740713073103210a172a07292713271a0714071a25173419231702143709170217097407130731032104375a9749073a4715471752170219270217097407130827132717041)) = box27686_30_gram37_run0 := by decide +kernel

private def box27686_30_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram37_run0.bind (run row27686Orientation.signs 23 0xa097a9839073a3723271a071a251a051a3417341503198217321532170215021a970a47091702170974071307310))).map Grid.toRows)
private def box27686_30_gram37_run32 : Option (Grid 12) := box27686_30_gram37_run32Rows.map Grid.ofRows
private theorem box27686_30_gram37_run32_eq : (box27686_30_gram37_run0.bind (run row27686Orientation.signs 23 0xa097a9839073a3723271a071a251a051a3417341503198217321532170215021a970a47091702170974071307310)) = box27686_30_gram37_run32 := by decide +kernel

private theorem box27686_30_gram37_run : box27686_30_gram36_left.bind (run row27686Orientation.signs 55 0xa097a9839073a3723271a071a251a051a3417341503198217321532170215021a970a470917021709740713073103210a172a07292713271a0714071a25173419231702143709170217097407130731032104375a9749073a4715471752170219270217097407130827132717041) = box27686_30_gram37_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa097a9839073a3723271a071a251a051a3417341503198217321532170215021a970a470917021709740713073103210a172a07292713271a0714071a25173419231702143709170217097407130731032104375a9749073a4715471752170219270217097407130827132717041 box27686_30_gram37_run0_eq (box27686_30_gram37_run32_eq)

def box27686_30_gram37 : Tree 12 := .close 55 0xa097a9839073a3723271a071a251a051a3417341503198217321532170215021a970a470917021709740713073103210a172a07292713271a0714071a25173419231702143709170217097407130731032104375a9749073a4715471752170219270217097407130827132717041
private theorem box27686_30_gram37_checked : box27686_30_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram36_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram37_run (by decide +kernel)

private theorem box27686_30_gram38_run : box27686_30_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram36_right

private def box27686_30_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram36_right 0 0 1 10 (74785813889194) false).map Grid.toRows)
private def box27686_30_gram38_left : Option (Grid 12) := box27686_30_gram38_leftRows.map Grid.ofRows
private theorem box27686_30_gram38_left_eq : splitChild? row27686Orientation.signs box27686_30_gram36_right 0 0 1 10 (74785813889194) false = box27686_30_gram38_left := by decide +kernel

private def box27686_30_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram36_right 0 0 1 10 (74785813889194) true).map Grid.toRows)
private def box27686_30_gram38_right : Option (Grid 12) := box27686_30_gram38_rightRows.map Grid.ofRows
private theorem box27686_30_gram38_right_eq : splitChild? row27686Orientation.signs box27686_30_gram36_right 0 0 1 10 (74785813889194) true = box27686_30_gram38_right := by decide +kernel

private theorem box27686_30_gram39_run : box27686_30_gram38_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram38_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram38_left

private def box27686_30_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram38_left 0 0 3 7 (-48581038289651) false).map Grid.toRows)
private def box27686_30_gram39_left : Option (Grid 12) := box27686_30_gram39_leftRows.map Grid.ofRows
private theorem box27686_30_gram39_left_eq : splitChild? row27686Orientation.signs box27686_30_gram38_left 0 0 3 7 (-48581038289651) false = box27686_30_gram39_left := by decide +kernel

private def box27686_30_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram38_left 0 0 3 7 (-48581038289651) true).map Grid.toRows)
private def box27686_30_gram39_right : Option (Grid 12) := box27686_30_gram39_rightRows.map Grid.ofRows
private theorem box27686_30_gram39_right_eq : splitChild? row27686Orientation.signs box27686_30_gram38_left 0 0 3 7 (-48581038289651) true = box27686_30_gram39_right := by decide +kernel

private theorem box27686_30_gram40_run : box27686_30_gram39_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram39_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram39_left

private def box27686_30_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram39_left 0 0 1 7 (-142149976792584) false).map Grid.toRows)
private def box27686_30_gram40_left : Option (Grid 12) := box27686_30_gram40_leftRows.map Grid.ofRows
private theorem box27686_30_gram40_left_eq : splitChild? row27686Orientation.signs box27686_30_gram39_left 0 0 1 7 (-142149976792584) false = box27686_30_gram40_left := by decide +kernel

private def box27686_30_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram39_left 0 0 1 7 (-142149976792584) true).map Grid.toRows)
private def box27686_30_gram40_right : Option (Grid 12) := box27686_30_gram40_rightRows.map Grid.ofRows
private theorem box27686_30_gram40_right_eq : splitChild? row27686Orientation.signs box27686_30_gram39_left 0 0 1 7 (-142149976792584) true = box27686_30_gram40_right := by decide +kernel

private def box27686_30_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram40_left.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371))).map Grid.toRows)
private def box27686_30_gram41_run0 : Option (Grid 12) := box27686_30_gram41_run0Rows.map Grid.ofRows
private theorem box27686_30_gram41_run0_eq : (box27686_30_gram40_left.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371)) = box27686_30_gram41_run0 := by decide +kernel

private theorem box27686_30_gram41_run : box27686_30_gram40_left.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371) = box27686_30_gram41_run0 :=
  box27686_30_gram41_run0_eq

def box27686_30_gram41 : Tree 12 := .close 6 0x41737341437143a7a471a371
private theorem box27686_30_gram41_checked : box27686_30_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram41_run (by decide +kernel)

private def box27686_30_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram40_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371))).map Grid.toRows)
private def box27686_30_gram42_run0 : Option (Grid 12) := box27686_30_gram42_run0Rows.map Grid.ofRows
private theorem box27686_30_gram42_run0_eq : (box27686_30_gram40_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371)) = box27686_30_gram42_run0 := by decide +kernel

private theorem box27686_30_gram42_run : box27686_30_gram40_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371) = box27686_30_gram42_run0 :=
  box27686_30_gram42_run0_eq

def box27686_30_gram42 : Tree 12 := .close 5 0x7143437143a7a471a371
private theorem box27686_30_gram42_checked : box27686_30_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram42_run (by decide +kernel)

def box27686_30_gram40 : Tree 12 := .split 0 0x0 1 7 (-142149976792584) box27686_30_gram41 box27686_30_gram42
private theorem box27686_30_gram40_checked : box27686_30_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram39_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram40_run box27686_30_gram40_left_eq box27686_30_gram40_right_eq box27686_30_gram41_checked box27686_30_gram42_checked

private theorem box27686_30_gram43_run : box27686_30_gram39_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram39_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram39_right

private def box27686_30_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram39_right 0 0 1 7 (-142149976792584) false).map Grid.toRows)
private def box27686_30_gram43_left : Option (Grid 12) := box27686_30_gram43_leftRows.map Grid.ofRows
private theorem box27686_30_gram43_left_eq : splitChild? row27686Orientation.signs box27686_30_gram39_right 0 0 1 7 (-142149976792584) false = box27686_30_gram43_left := by decide +kernel

private def box27686_30_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram39_right 0 0 1 7 (-142149976792584) true).map Grid.toRows)
private def box27686_30_gram43_right : Option (Grid 12) := box27686_30_gram43_rightRows.map Grid.ofRows
private theorem box27686_30_gram43_right_eq : splitChild? row27686Orientation.signs box27686_30_gram39_right 0 0 1 7 (-142149976792584) true = box27686_30_gram43_right := by decide +kernel

private def box27686_30_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram43_left.bind (run row27686Orientation.signs 26 0x21a7a251974021a7a2519831403121a791734371a251974021a743918091a25121a7a97491739073a251974021a7a47197417031))).map Grid.toRows)
private def box27686_30_gram44_run0 : Option (Grid 12) := box27686_30_gram44_run0Rows.map Grid.ofRows
private theorem box27686_30_gram44_run0_eq : (box27686_30_gram43_left.bind (run row27686Orientation.signs 26 0x21a7a251974021a7a2519831403121a791734371a251974021a743918091a25121a7a97491739073a251974021a7a47197417031)) = box27686_30_gram44_run0 := by decide +kernel

private theorem box27686_30_gram44_run : box27686_30_gram43_left.bind (run row27686Orientation.signs 26 0x21a7a251974021a7a2519831403121a791734371a251974021a743918091a25121a7a97491739073a251974021a7a47197417031) = box27686_30_gram44_run0 :=
  box27686_30_gram44_run0_eq

private def box27686_30_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram44_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram44_left : Option (Grid 12) := box27686_30_gram44_leftRows.map Grid.ofRows
private theorem box27686_30_gram44_left_eq : splitChild? row27686Orientation.signs box27686_30_gram44_run0 0 0 1 10 (52331092921398) false = box27686_30_gram44_left := by decide +kernel

private def box27686_30_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram44_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram44_right : Option (Grid 12) := box27686_30_gram44_rightRows.map Grid.ofRows
private theorem box27686_30_gram44_right_eq : splitChild? row27686Orientation.signs box27686_30_gram44_run0 0 0 1 10 (52331092921398) true = box27686_30_gram44_right := by decide +kernel

private def box27686_30_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_30_gram45_run0 : Option (Grid 12) := box27686_30_gram45_run0Rows.map Grid.ofRows
private theorem box27686_30_gram45_run0_eq : (box27686_30_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_30_gram45_run0 := by decide +kernel

private theorem box27686_30_gram45_run : box27686_30_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_30_gram45_run0 :=
  box27686_30_gram45_run0_eq

def box27686_30_gram45 : Tree 12 := .close 2 0x705275a1
private theorem box27686_30_gram45_checked : box27686_30_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram45_run (by decide +kernel)

private def box27686_30_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram44_right.bind (run row27686Orientation.signs 18 0x10a5a094a98398a150219870a94021a787a380a3a983a083a251a341a04121a7a471a251))).map Grid.toRows)
private def box27686_30_gram46_run0 : Option (Grid 12) := box27686_30_gram46_run0Rows.map Grid.ofRows
private theorem box27686_30_gram46_run0_eq : (box27686_30_gram44_right.bind (run row27686Orientation.signs 18 0x10a5a094a98398a150219870a94021a787a380a3a983a083a251a341a04121a7a471a251)) = box27686_30_gram46_run0 := by decide +kernel

private theorem box27686_30_gram46_run : box27686_30_gram44_right.bind (run row27686Orientation.signs 18 0x10a5a094a98398a150219870a94021a787a380a3a983a083a251a341a04121a7a471a251) = box27686_30_gram46_run0 :=
  box27686_30_gram46_run0_eq

def box27686_30_gram46 : Tree 12 := .close 18 0x10a5a094a98398a150219870a94021a787a380a3a983a083a251a341a04121a7a471a251
private theorem box27686_30_gram46_checked : box27686_30_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram46_run (by decide +kernel)

def box27686_30_gram44 : Tree 12 := .split 26 0x21a7a251974021a7a2519831403121a791734371a251974021a743918091a25121a7a97491739073a251974021a7a47197417031 1 10 (52331092921398) box27686_30_gram45 box27686_30_gram46
private theorem box27686_30_gram44_checked : box27686_30_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram44_run box27686_30_gram44_left_eq box27686_30_gram44_right_eq box27686_30_gram45_checked box27686_30_gram46_checked

private def box27686_30_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram43_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram47_run0 : Option (Grid 12) := box27686_30_gram47_run0Rows.map Grid.ofRows
private theorem box27686_30_gram47_run0_eq : (box27686_30_gram43_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram47_run0 := by decide +kernel

private theorem box27686_30_gram47_run : box27686_30_gram43_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram47_run0 :=
  box27686_30_gram47_run0_eq

private def box27686_30_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram47_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram47_left : Option (Grid 12) := box27686_30_gram47_leftRows.map Grid.ofRows
private theorem box27686_30_gram47_left_eq : splitChild? row27686Orientation.signs box27686_30_gram47_run0 0 0 1 10 (52331092921398) false = box27686_30_gram47_left := by decide +kernel

private def box27686_30_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram47_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram47_right : Option (Grid 12) := box27686_30_gram47_rightRows.map Grid.ofRows
private theorem box27686_30_gram47_right_eq : splitChild? row27686Orientation.signs box27686_30_gram47_run0 0 0 1 10 (52331092921398) true = box27686_30_gram47_right := by decide +kernel

private def box27686_30_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram47_left.bind (run row27686Orientation.signs 14 0x907497839810807387a187a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram48_run0 : Option (Grid 12) := box27686_30_gram48_run0Rows.map Grid.ofRows
private theorem box27686_30_gram48_run0_eq : (box27686_30_gram47_left.bind (run row27686Orientation.signs 14 0x907497839810807387a187a39741a34191434371437575a154a1a471)) = box27686_30_gram48_run0 := by decide +kernel

private theorem box27686_30_gram48_run : box27686_30_gram47_left.bind (run row27686Orientation.signs 14 0x907497839810807387a187a39741a34191434371437575a154a1a471) = box27686_30_gram48_run0 :=
  box27686_30_gram48_run0_eq

def box27686_30_gram48 : Tree 12 := .close 14 0x907497839810807387a187a39741a34191434371437575a154a1a471
private theorem box27686_30_gram48_checked : box27686_30_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram48_run (by decide +kernel)

private def box27686_30_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram47_right.bind (run row27686Orientation.signs 13 0x817484939810807387a187a3a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram49_run0 : Option (Grid 12) := box27686_30_gram49_run0Rows.map Grid.ofRows
private theorem box27686_30_gram49_run0_eq : (box27686_30_gram47_right.bind (run row27686Orientation.signs 13 0x817484939810807387a187a3a34191434371437575a154a1a471)) = box27686_30_gram49_run0 := by decide +kernel

private theorem box27686_30_gram49_run : box27686_30_gram47_right.bind (run row27686Orientation.signs 13 0x817484939810807387a187a3a34191434371437575a154a1a471) = box27686_30_gram49_run0 :=
  box27686_30_gram49_run0_eq

def box27686_30_gram49 : Tree 12 := .close 13 0x817484939810807387a187a3a34191434371437575a154a1a471
private theorem box27686_30_gram49_checked : box27686_30_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram49_run (by decide +kernel)

def box27686_30_gram47 : Tree 12 := .split 1 0x7031 1 10 (52331092921398) box27686_30_gram48 box27686_30_gram49
private theorem box27686_30_gram47_checked : box27686_30_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram47_run box27686_30_gram47_left_eq box27686_30_gram47_right_eq box27686_30_gram48_checked box27686_30_gram49_checked

def box27686_30_gram43 : Tree 12 := .split 0 0x0 1 7 (-142149976792584) box27686_30_gram44 box27686_30_gram47
private theorem box27686_30_gram43_checked : box27686_30_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram39_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram43_run box27686_30_gram43_left_eq box27686_30_gram43_right_eq box27686_30_gram44_checked box27686_30_gram47_checked

def box27686_30_gram39 : Tree 12 := .split 0 0x0 3 7 (-48581038289651) box27686_30_gram40 box27686_30_gram43
private theorem box27686_30_gram39_checked : box27686_30_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram38_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram39_run box27686_30_gram39_left_eq box27686_30_gram39_right_eq box27686_30_gram40_checked box27686_30_gram43_checked

private theorem box27686_30_gram50_run : box27686_30_gram38_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram38_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram38_right

private def box27686_30_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram38_right 0 0 3 7 (-48581038289651) false).map Grid.toRows)
private def box27686_30_gram50_left : Option (Grid 12) := box27686_30_gram50_leftRows.map Grid.ofRows
private theorem box27686_30_gram50_left_eq : splitChild? row27686Orientation.signs box27686_30_gram38_right 0 0 3 7 (-48581038289651) false = box27686_30_gram50_left := by decide +kernel

private def box27686_30_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram38_right 0 0 3 7 (-48581038289651) true).map Grid.toRows)
private def box27686_30_gram50_right : Option (Grid 12) := box27686_30_gram50_rightRows.map Grid.ofRows
private theorem box27686_30_gram50_right_eq : splitChild? row27686Orientation.signs box27686_30_gram38_right 0 0 3 7 (-48581038289651) true = box27686_30_gram50_right := by decide +kernel

private theorem box27686_30_gram51_run : box27686_30_gram50_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram50_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram50_left

private def box27686_30_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram50_left 0 0 1 7 (-142149976792584) false).map Grid.toRows)
private def box27686_30_gram51_left : Option (Grid 12) := box27686_30_gram51_leftRows.map Grid.ofRows
private theorem box27686_30_gram51_left_eq : splitChild? row27686Orientation.signs box27686_30_gram50_left 0 0 1 7 (-142149976792584) false = box27686_30_gram51_left := by decide +kernel

private def box27686_30_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram50_left 0 0 1 7 (-142149976792584) true).map Grid.toRows)
private def box27686_30_gram51_right : Option (Grid 12) := box27686_30_gram51_rightRows.map Grid.ofRows
private theorem box27686_30_gram51_right_eq : splitChild? row27686Orientation.signs box27686_30_gram50_left 0 0 1 7 (-142149976792584) true = box27686_30_gram51_right := by decide +kernel

private def box27686_30_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471))).map Grid.toRows)
private def box27686_30_gram52_run0 : Option (Grid 12) := box27686_30_gram52_run0Rows.map Grid.ofRows
private theorem box27686_30_gram52_run0_eq : (box27686_30_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471)) = box27686_30_gram52_run0 := by decide +kernel

private theorem box27686_30_gram52_run : box27686_30_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471) = box27686_30_gram52_run0 :=
  box27686_30_gram52_run0_eq

def box27686_30_gram52 : Tree 12 := .close 6 0x417373414371435154a1a471
private theorem box27686_30_gram52_checked : box27686_30_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram52_run (by decide +kernel)

private def box27686_30_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram53_run0 : Option (Grid 12) := box27686_30_gram53_run0Rows.map Grid.ofRows
private theorem box27686_30_gram53_run0_eq : (box27686_30_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471)) = box27686_30_gram53_run0 := by decide +kernel

private theorem box27686_30_gram53_run : box27686_30_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471) = box27686_30_gram53_run0 :=
  box27686_30_gram53_run0_eq

def box27686_30_gram53 : Tree 12 := .close 6 0x71434371437575a154a1a471
private theorem box27686_30_gram53_checked : box27686_30_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram53_run (by decide +kernel)

def box27686_30_gram51 : Tree 12 := .split 0 0x0 1 7 (-142149976792584) box27686_30_gram52 box27686_30_gram53
private theorem box27686_30_gram51_checked : box27686_30_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram51_run box27686_30_gram51_left_eq box27686_30_gram51_right_eq box27686_30_gram52_checked box27686_30_gram53_checked

private theorem box27686_30_gram54_run : box27686_30_gram50_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram50_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram50_right

private def box27686_30_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram50_right 0 0 1 7 (-142149976792584) false).map Grid.toRows)
private def box27686_30_gram54_left : Option (Grid 12) := box27686_30_gram54_leftRows.map Grid.ofRows
private theorem box27686_30_gram54_left_eq : splitChild? row27686Orientation.signs box27686_30_gram50_right 0 0 1 7 (-142149976792584) false = box27686_30_gram54_left := by decide +kernel

private def box27686_30_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram50_right 0 0 1 7 (-142149976792584) true).map Grid.toRows)
private def box27686_30_gram54_right : Option (Grid 12) := box27686_30_gram54_rightRows.map Grid.ofRows
private theorem box27686_30_gram54_right_eq : splitChild? row27686Orientation.signs box27686_30_gram50_right 0 0 1 7 (-142149976792584) true = box27686_30_gram54_right := by decide +kernel

private def box27686_30_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram54_left.bind (run row27686Orientation.signs 14 0x97409140907380914031917343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_30_gram55_run0 : Option (Grid 12) := box27686_30_gram55_run0Rows.map Grid.ofRows
private theorem box27686_30_gram55_run0_eq : (box27686_30_gram54_left.bind (run row27686Orientation.signs 14 0x97409140907380914031917343714351a941974054a1a47197417031)) = box27686_30_gram55_run0 := by decide +kernel

private theorem box27686_30_gram55_run : box27686_30_gram54_left.bind (run row27686Orientation.signs 14 0x97409140907380914031917343714351a941974054a1a47197417031) = box27686_30_gram55_run0 :=
  box27686_30_gram55_run0_eq

private def box27686_30_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram55_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram55_left : Option (Grid 12) := box27686_30_gram55_leftRows.map Grid.ofRows
private theorem box27686_30_gram55_left_eq : splitChild? row27686Orientation.signs box27686_30_gram55_run0 0 0 1 10 (97240534856990) false = box27686_30_gram55_left := by decide +kernel

private def box27686_30_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram55_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram55_right : Option (Grid 12) := box27686_30_gram55_rightRows.map Grid.ofRows
private theorem box27686_30_gram55_right_eq : splitChild? row27686Orientation.signs box27686_30_gram55_run0 0 0 1 10 (97240534856990) true = box27686_30_gram55_right := by decide +kernel

private def box27686_30_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram55_left.bind (run row27686Orientation.signs 11 0xa19791a4a983987087a380a3a083a341a041a971a471))).map Grid.toRows)
private def box27686_30_gram56_run0 : Option (Grid 12) := box27686_30_gram56_run0Rows.map Grid.ofRows
private theorem box27686_30_gram56_run0_eq : (box27686_30_gram55_left.bind (run row27686Orientation.signs 11 0xa19791a4a983987087a380a3a083a341a041a971a471)) = box27686_30_gram56_run0 := by decide +kernel

private theorem box27686_30_gram56_run : box27686_30_gram55_left.bind (run row27686Orientation.signs 11 0xa19791a4a983987087a380a3a083a341a041a971a471) = box27686_30_gram56_run0 :=
  box27686_30_gram56_run0_eq

def box27686_30_gram56 : Tree 12 := .close 11 0xa19791a4a983987087a380a3a083a341a041a971a471
private theorem box27686_30_gram56_checked : box27686_30_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram55_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram56_run (by decide +kernel)

private def box27686_30_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram55_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471))).map Grid.toRows)
private def box27686_30_gram57_run0 : Option (Grid 12) := box27686_30_gram57_run0Rows.map Grid.ofRows
private theorem box27686_30_gram57_run0_eq : (box27686_30_gram55_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471)) = box27686_30_gram57_run0 := by decide +kernel

private theorem box27686_30_gram57_run : box27686_30_gram55_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471) = box27686_30_gram57_run0 :=
  box27686_30_gram57_run0_eq

private def box27686_30_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram57_run0 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram57_left : Option (Grid 12) := box27686_30_gram57_leftRows.map Grid.ofRows
private theorem box27686_30_gram57_left_eq : splitChild? row27686Orientation.signs box27686_30_gram57_run0 0 0 3 7 (-36849439290305) false = box27686_30_gram57_left := by decide +kernel

private def box27686_30_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram57_run0 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram57_right : Option (Grid 12) := box27686_30_gram57_rightRows.map Grid.ofRows
private theorem box27686_30_gram57_right_eq : splitChild? row27686Orientation.signs box27686_30_gram57_run0 0 0 3 7 (-36849439290305) true = box27686_30_gram57_right := by decide +kernel

private def box27686_30_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram57_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031))).map Grid.toRows)
private def box27686_30_gram58_run0 : Option (Grid 12) := box27686_30_gram58_run0Rows.map Grid.ofRows
private theorem box27686_30_gram58_run0_eq : (box27686_30_gram57_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031)) = box27686_30_gram58_run0 := by decide +kernel

private theorem box27686_30_gram58_run : box27686_30_gram57_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031) = box27686_30_gram58_run0 :=
  box27686_30_gram58_run0_eq

def box27686_30_gram58 : Tree 12 := .close 7 0x73a887939870974087a390737031
private theorem box27686_30_gram58_checked : box27686_30_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram58_run (by decide +kernel)

private def box27686_30_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram57_right.bind (run row27686Orientation.signs 27 0x73a88793a341a490987073a887a38793a9838091a341a4909870a983a0839173907380919870a9409740914087a39173a07390737031))).map Grid.toRows)
private def box27686_30_gram59_run0 : Option (Grid 12) := box27686_30_gram59_run0Rows.map Grid.ofRows
private theorem box27686_30_gram59_run0_eq : (box27686_30_gram57_right.bind (run row27686Orientation.signs 27 0x73a88793a341a490987073a887a38793a9838091a341a4909870a983a0839173907380919870a9409740914087a39173a07390737031)) = box27686_30_gram59_run0 := by decide +kernel

private theorem box27686_30_gram59_run : box27686_30_gram57_right.bind (run row27686Orientation.signs 27 0x73a88793a341a490987073a887a38793a9838091a341a4909870a983a0839173907380919870a9409740914087a39173a07390737031) = box27686_30_gram59_run0 :=
  box27686_30_gram59_run0_eq

def box27686_30_gram59 : Tree 12 := .close 27 0x73a88793a341a490987073a887a38793a9838091a341a4909870a983a0839173907380919870a9409740914087a39173a07390737031
private theorem box27686_30_gram59_checked : box27686_30_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram59_run (by decide +kernel)

def box27686_30_gram57 : Tree 12 := .split 4 0x80a3a341a041a471 3 7 (-36849439290305) box27686_30_gram58 box27686_30_gram59
private theorem box27686_30_gram57_checked : box27686_30_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram57_run box27686_30_gram57_left_eq box27686_30_gram57_right_eq box27686_30_gram58_checked box27686_30_gram59_checked

def box27686_30_gram55 : Tree 12 := .split 14 0x97409140907380914031917343714351a941974054a1a47197417031 1 10 (97240534856990) box27686_30_gram56 box27686_30_gram57
private theorem box27686_30_gram55_checked : box27686_30_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram54_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram55_run box27686_30_gram55_left_eq box27686_30_gram55_right_eq box27686_30_gram56_checked box27686_30_gram57_checked

private def box27686_30_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram54_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram60_run0 : Option (Grid 12) := box27686_30_gram60_run0Rows.map Grid.ofRows
private theorem box27686_30_gram60_run0_eq : (box27686_30_gram54_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram60_run0 := by decide +kernel

private theorem box27686_30_gram60_run : box27686_30_gram54_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram60_run0 :=
  box27686_30_gram60_run0_eq

private def box27686_30_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram60_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram60_left : Option (Grid 12) := box27686_30_gram60_leftRows.map Grid.ofRows
private theorem box27686_30_gram60_left_eq : splitChild? row27686Orientation.signs box27686_30_gram60_run0 0 0 1 10 (97240534856990) false = box27686_30_gram60_left := by decide +kernel

private def box27686_30_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram60_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram60_right : Option (Grid 12) := box27686_30_gram60_rightRows.map Grid.ofRows
private theorem box27686_30_gram60_right_eq : splitChild? row27686Orientation.signs box27686_30_gram60_run0 0 0 1 10 (97240534856990) true = box27686_30_gram60_right := by decide +kernel

private def box27686_30_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram60_left.bind (run row27686Orientation.signs 12 0x9831917397409741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram61_run0 : Option (Grid 12) := box27686_30_gram61_run0Rows.map Grid.ofRows
private theorem box27686_30_gram61_run0_eq : (box27686_30_gram60_left.bind (run row27686Orientation.signs 12 0x9831917397409741a341403191434371437575a154a1a471)) = box27686_30_gram61_run0 := by decide +kernel

private theorem box27686_30_gram61_run : box27686_30_gram60_left.bind (run row27686Orientation.signs 12 0x9831917397409741a341403191434371437575a154a1a471) = box27686_30_gram61_run0 :=
  box27686_30_gram61_run0_eq

private def box27686_30_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram61_run0 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram61_left : Option (Grid 12) := box27686_30_gram61_leftRows.map Grid.ofRows
private theorem box27686_30_gram61_left_eq : splitChild? row27686Orientation.signs box27686_30_gram61_run0 0 0 3 7 (-36849439290305) false = box27686_30_gram61_left := by decide +kernel

private def box27686_30_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram61_run0 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram61_right : Option (Grid 12) := box27686_30_gram61_rightRows.map Grid.ofRows
private theorem box27686_30_gram61_right_eq : splitChild? row27686Orientation.signs box27686_30_gram61_run0 0 0 3 7 (-36849439290305) true = box27686_30_gram61_right := by decide +kernel

private def box27686_30_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram61_left.bind (run row27686Orientation.signs 9 0x81748493987387a1983187a3917397434371))).map Grid.toRows)
private def box27686_30_gram62_run0 : Option (Grid 12) := box27686_30_gram62_run0Rows.map Grid.ofRows
private theorem box27686_30_gram62_run0_eq : (box27686_30_gram61_left.bind (run row27686Orientation.signs 9 0x81748493987387a1983187a3917397434371)) = box27686_30_gram62_run0 := by decide +kernel

private theorem box27686_30_gram62_run : box27686_30_gram61_left.bind (run row27686Orientation.signs 9 0x81748493987387a1983187a3917397434371) = box27686_30_gram62_run0 :=
  box27686_30_gram62_run0_eq

def box27686_30_gram62 : Tree 12 := .close 9 0x81748493987387a1983187a3917397434371
private theorem box27686_30_gram62_checked : box27686_30_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram62_run (by decide +kernel)

private def box27686_30_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram61_right.bind (run row27686Orientation.signs 18 0x90749783987387a1703173a887939783817387a198719740914087a38793917390737031))).map Grid.toRows)
private def box27686_30_gram63_run0 : Option (Grid 12) := box27686_30_gram63_run0Rows.map Grid.ofRows
private theorem box27686_30_gram63_run0_eq : (box27686_30_gram61_right.bind (run row27686Orientation.signs 18 0x90749783987387a1703173a887939783817387a198719740914087a38793917390737031)) = box27686_30_gram63_run0 := by decide +kernel

private theorem box27686_30_gram63_run : box27686_30_gram61_right.bind (run row27686Orientation.signs 18 0x90749783987387a1703173a887939783817387a198719740914087a38793917390737031) = box27686_30_gram63_run0 :=
  box27686_30_gram63_run0_eq

def box27686_30_gram63 : Tree 12 := .close 18 0x90749783987387a1703173a887939783817387a198719740914087a38793917390737031
private theorem box27686_30_gram63_checked : box27686_30_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram63_run (by decide +kernel)

def box27686_30_gram61 : Tree 12 := .split 12 0x9831917397409741a341403191434371437575a154a1a471 3 7 (-36849439290305) box27686_30_gram62 box27686_30_gram63
private theorem box27686_30_gram61_checked : box27686_30_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram60_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram61_run box27686_30_gram61_left_eq box27686_30_gram61_right_eq box27686_30_gram62_checked box27686_30_gram63_checked

private def box27686_30_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram60_right.bind (run row27686Orientation.signs 9 0x97409741403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram64_run0 : Option (Grid 12) := box27686_30_gram64_run0Rows.map Grid.ofRows
private theorem box27686_30_gram64_run0_eq : (box27686_30_gram60_right.bind (run row27686Orientation.signs 9 0x97409741403191434371437575a154a1a471)) = box27686_30_gram64_run0 := by decide +kernel

private theorem box27686_30_gram64_run : box27686_30_gram60_right.bind (run row27686Orientation.signs 9 0x97409741403191434371437575a154a1a471) = box27686_30_gram64_run0 :=
  box27686_30_gram64_run0_eq

private def box27686_30_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram64_run0 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram64_left : Option (Grid 12) := box27686_30_gram64_leftRows.map Grid.ofRows
private theorem box27686_30_gram64_left_eq : splitChild? row27686Orientation.signs box27686_30_gram64_run0 0 0 3 7 (-36849439290305) false = box27686_30_gram64_left := by decide +kernel

private def box27686_30_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram64_run0 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram64_right : Option (Grid 12) := box27686_30_gram64_rightRows.map Grid.ofRows
private theorem box27686_30_gram64_right_eq : splitChild? row27686Orientation.signs box27686_30_gram64_run0 0 0 3 7 (-36849439290305) true = box27686_30_gram64_right := by decide +kernel

private def box27686_30_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram64_left.bind (run row27686Orientation.signs 8 0x809198319140a0414031917397434371))).map Grid.toRows)
private def box27686_30_gram65_run0 : Option (Grid 12) := box27686_30_gram65_run0Rows.map Grid.ofRows
private theorem box27686_30_gram65_run0_eq : (box27686_30_gram64_left.bind (run row27686Orientation.signs 8 0x809198319140a0414031917397434371)) = box27686_30_gram65_run0 := by decide +kernel

private theorem box27686_30_gram65_run : box27686_30_gram64_left.bind (run row27686Orientation.signs 8 0x809198319140a0414031917397434371) = box27686_30_gram65_run0 :=
  box27686_30_gram65_run0_eq

private def box27686_30_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram65_run0 0 0 1 7 (-130922616308686) false).map Grid.toRows)
private def box27686_30_gram65_left : Option (Grid 12) := box27686_30_gram65_leftRows.map Grid.ofRows
private theorem box27686_30_gram65_left_eq : splitChild? row27686Orientation.signs box27686_30_gram65_run0 0 0 1 7 (-130922616308686) false = box27686_30_gram65_left := by decide +kernel

private def box27686_30_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram65_run0 0 0 1 7 (-130922616308686) true).map Grid.toRows)
private def box27686_30_gram65_right : Option (Grid 12) := box27686_30_gram65_rightRows.map Grid.ofRows
private theorem box27686_30_gram65_right_eq : splitChild? row27686Orientation.signs box27686_30_gram65_run0 0 0 1 7 (-130922616308686) true = box27686_30_gram65_right := by decide +kernel

private def box27686_30_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram65_left.bind (run row27686Orientation.signs 16 0xa08780a4a09487a380a387938493a983a08397439043a471a371437173417031))).map Grid.toRows)
private def box27686_30_gram66_run0 : Option (Grid 12) := box27686_30_gram66_run0Rows.map Grid.ofRows
private theorem box27686_30_gram66_run0_eq : (box27686_30_gram65_left.bind (run row27686Orientation.signs 16 0xa08780a4a09487a380a387938493a983a08397439043a471a371437173417031)) = box27686_30_gram66_run0 := by decide +kernel

private theorem box27686_30_gram66_run : box27686_30_gram65_left.bind (run row27686Orientation.signs 16 0xa08780a4a09487a380a387938493a983a08397439043a471a371437173417031) = box27686_30_gram66_run0 :=
  box27686_30_gram66_run0_eq

def box27686_30_gram66 : Tree 12 := .close 16 0xa08780a4a09487a380a387938493a983a08397439043a471a371437173417031
private theorem box27686_30_gram66_checked : box27686_30_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram66_run (by decide +kernel)

private def box27686_30_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram65_right.bind (run row27686Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27686_30_gram67_run0 : Option (Grid 12) := box27686_30_gram67_run0Rows.map Grid.ofRows
private theorem box27686_30_gram67_run0_eq : (box27686_30_gram65_right.bind (run row27686Orientation.signs 1 0x4173)) = box27686_30_gram67_run0 := by decide +kernel

private theorem box27686_30_gram67_run : box27686_30_gram65_right.bind (run row27686Orientation.signs 1 0x4173) = box27686_30_gram67_run0 :=
  box27686_30_gram67_run0_eq

def box27686_30_gram67 : Tree 12 := .close 1 0x4173
private theorem box27686_30_gram67_checked : box27686_30_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram67_run (by decide +kernel)

def box27686_30_gram65 : Tree 12 := .split 8 0x809198319140a0414031917397434371 1 7 (-130922616308686) box27686_30_gram66 box27686_30_gram67
private theorem box27686_30_gram65_checked : box27686_30_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram65_run box27686_30_gram65_left_eq box27686_30_gram65_right_eq box27686_30_gram66_checked box27686_30_gram67_checked

private theorem box27686_30_gram68_run : box27686_30_gram64_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram64_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram64_right

private def box27686_30_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram64_right 0 0 1 7 (-130922616308686) false).map Grid.toRows)
private def box27686_30_gram68_left : Option (Grid 12) := box27686_30_gram68_leftRows.map Grid.ofRows
private theorem box27686_30_gram68_left_eq : splitChild? row27686Orientation.signs box27686_30_gram64_right 0 0 1 7 (-130922616308686) false = box27686_30_gram68_left := by decide +kernel

private def box27686_30_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram64_right 0 0 1 7 (-130922616308686) true).map Grid.toRows)
private def box27686_30_gram68_right : Option (Grid 12) := box27686_30_gram68_rightRows.map Grid.ofRows
private theorem box27686_30_gram68_right_eq : splitChild? row27686Orientation.signs box27686_30_gram64_right 0 0 1 7 (-130922616308686) true = box27686_30_gram68_right := by decide +kernel

private def box27686_30_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram68_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a0419870974087a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_30_gram69_run0 : Option (Grid 12) := box27686_30_gram69_run0Rows.map Grid.ofRows
private theorem box27686_30_gram69_run0_eq : (box27686_30_gram68_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a0419870974087a380a3a073a471a37143717031)) = box27686_30_gram69_run0 := by decide +kernel

private theorem box27686_30_gram69_run : box27686_30_gram68_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983987380738091a0419870974087a380a3a073a471a37143717031) = box27686_30_gram69_run0 :=
  box27686_30_gram69_run0_eq

def box27686_30_gram69 : Tree 12 := .close 17 0xa094a0848493a983987380738091a0419870974087a380a3a073a471a37143717031
private theorem box27686_30_gram69_checked : box27686_30_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram68_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram69_run (by decide +kernel)

private def box27686_30_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram68_right.bind (run row27686Orientation.signs 16 0x40a880a4a0948493a983a083987380739871a041403187a3a471a37143717031))).map Grid.toRows)
private def box27686_30_gram70_run0 : Option (Grid 12) := box27686_30_gram70_run0Rows.map Grid.ofRows
private theorem box27686_30_gram70_run0_eq : (box27686_30_gram68_right.bind (run row27686Orientation.signs 16 0x40a880a4a0948493a983a083987380739871a041403187a3a471a37143717031)) = box27686_30_gram70_run0 := by decide +kernel

private theorem box27686_30_gram70_run : box27686_30_gram68_right.bind (run row27686Orientation.signs 16 0x40a880a4a0948493a983a083987380739871a041403187a3a471a37143717031) = box27686_30_gram70_run0 :=
  box27686_30_gram70_run0_eq

def box27686_30_gram70 : Tree 12 := .close 16 0x40a880a4a0948493a983a083987380739871a041403187a3a471a37143717031
private theorem box27686_30_gram70_checked : box27686_30_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram70_run (by decide +kernel)

def box27686_30_gram68 : Tree 12 := .split 0 0x0 1 7 (-130922616308686) box27686_30_gram69 box27686_30_gram70
private theorem box27686_30_gram68_checked : box27686_30_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram68_run box27686_30_gram68_left_eq box27686_30_gram68_right_eq box27686_30_gram69_checked box27686_30_gram70_checked

def box27686_30_gram64 : Tree 12 := .split 9 0x97409741403191434371437575a154a1a471 3 7 (-36849439290305) box27686_30_gram65 box27686_30_gram68
private theorem box27686_30_gram64_checked : box27686_30_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram64_run box27686_30_gram64_left_eq box27686_30_gram64_right_eq box27686_30_gram65_checked box27686_30_gram68_checked

def box27686_30_gram60 : Tree 12 := .split 1 0x7031 1 10 (97240534856990) box27686_30_gram61 box27686_30_gram64
private theorem box27686_30_gram60_checked : box27686_30_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram54_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram60_run box27686_30_gram60_left_eq box27686_30_gram60_right_eq box27686_30_gram61_checked box27686_30_gram64_checked

def box27686_30_gram54 : Tree 12 := .split 0 0x0 1 7 (-142149976792584) box27686_30_gram55 box27686_30_gram60
private theorem box27686_30_gram54_checked : box27686_30_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram54_run box27686_30_gram54_left_eq box27686_30_gram54_right_eq box27686_30_gram55_checked box27686_30_gram60_checked

def box27686_30_gram50 : Tree 12 := .split 0 0x0 3 7 (-48581038289651) box27686_30_gram51 box27686_30_gram54
private theorem box27686_30_gram50_checked : box27686_30_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram50_run box27686_30_gram50_left_eq box27686_30_gram50_right_eq box27686_30_gram51_checked box27686_30_gram54_checked

def box27686_30_gram38 : Tree 12 := .split 0 0x0 1 10 (74785813889194) box27686_30_gram39 box27686_30_gram50
private theorem box27686_30_gram38_checked : box27686_30_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram38_run box27686_30_gram38_left_eq box27686_30_gram38_right_eq box27686_30_gram39_checked box27686_30_gram50_checked

def box27686_30_gram36 : Tree 12 := .split 0 0x0 1 7 (-164604697760380) box27686_30_gram37 box27686_30_gram38
theorem box27686_30_gram36_checked : box27686_30_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram35_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram36_run box27686_30_gram36_left_eq box27686_30_gram36_right_eq box27686_30_gram37_checked box27686_30_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
