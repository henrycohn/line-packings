module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box04.Bounds

/-! # Gram checks for row 5620 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram0_right.bind (run row5620Orientation.signs 6 0x603232107230213032109362))).map Grid.toRows)
private def box5620_4_gram44_run0 : Option (Grid 12) := box5620_4_gram44_run0Rows.map Grid.ofRows
private theorem box5620_4_gram44_run0_eq : (box5620_4_gram0_right.bind (run row5620Orientation.signs 6 0x603232107230213032109362)) = box5620_4_gram44_run0 := by decide +kernel

private theorem box5620_4_gram44_run : box5620_4_gram0_right.bind (run row5620Orientation.signs 6 0x603232107230213032109362) = box5620_4_gram44_run0 :=
  box5620_4_gram44_run0_eq

private def box5620_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram44_run0 0 0 1 9 (105646123918880) false).map Grid.toRows)
private def box5620_4_gram44_left : Option (Grid 12) := box5620_4_gram44_leftRows.map Grid.ofRows
private theorem box5620_4_gram44_left_eq : splitChild? row5620Orientation.signs box5620_4_gram44_run0 0 0 1 9 (105646123918880) false = box5620_4_gram44_left := by decide +kernel

private def box5620_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram44_run0 0 0 1 9 (105646123918880) true).map Grid.toRows)
private def box5620_4_gram44_right : Option (Grid 12) := box5620_4_gram44_rightRows.map Grid.ofRows
private theorem box5620_4_gram44_right_eq : splitChild? row5620Orientation.signs box5620_4_gram44_run0 0 0 1 9 (105646123918880) true = box5620_4_gram44_right := by decide +kernel

private theorem box5620_4_gram45_run : box5620_4_gram44_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram44_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram44_left

private def box5620_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram44_left 0 0 3 9 (-129065248993155) false).map Grid.toRows)
private def box5620_4_gram45_left : Option (Grid 12) := box5620_4_gram45_leftRows.map Grid.ofRows
private theorem box5620_4_gram45_left_eq : splitChild? row5620Orientation.signs box5620_4_gram44_left 0 0 3 9 (-129065248993155) false = box5620_4_gram45_left := by decide +kernel

private def box5620_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram44_left 0 0 3 9 (-129065248993155) true).map Grid.toRows)
private def box5620_4_gram45_right : Option (Grid 12) := box5620_4_gram45_rightRows.map Grid.ofRows
private theorem box5620_4_gram45_right_eq : splitChild? row5620Orientation.signs box5620_4_gram44_left 0 0 3 9 (-129065248993155) true = box5620_4_gram45_right := by decide +kernel

private def box5620_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram45_left.bind (run row5620Orientation.signs 2 0x90739843))).map Grid.toRows)
private def box5620_4_gram46_run0 : Option (Grid 12) := box5620_4_gram46_run0Rows.map Grid.ofRows
private theorem box5620_4_gram46_run0_eq : (box5620_4_gram45_left.bind (run row5620Orientation.signs 2 0x90739843)) = box5620_4_gram46_run0 := by decide +kernel

private theorem box5620_4_gram46_run : box5620_4_gram45_left.bind (run row5620Orientation.signs 2 0x90739843) = box5620_4_gram46_run0 :=
  box5620_4_gram46_run0_eq

private def box5620_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram46_run0 0 0 7 9 (-64837470614227) false).map Grid.toRows)
private def box5620_4_gram46_left : Option (Grid 12) := box5620_4_gram46_leftRows.map Grid.ofRows
private theorem box5620_4_gram46_left_eq : splitChild? row5620Orientation.signs box5620_4_gram46_run0 0 0 7 9 (-64837470614227) false = box5620_4_gram46_left := by decide +kernel

private def box5620_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram46_run0 0 0 7 9 (-64837470614227) true).map Grid.toRows)
private def box5620_4_gram46_right : Option (Grid 12) := box5620_4_gram46_rightRows.map Grid.ofRows
private theorem box5620_4_gram46_right_eq : splitChild? row5620Orientation.signs box5620_4_gram46_run0 0 0 7 9 (-64837470614227) true = box5620_4_gram46_right := by decide +kernel

private theorem box5620_4_gram47_run : box5620_4_gram46_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram46_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram46_left

private def box5620_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram46_left 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5620_4_gram47_left : Option (Grid 12) := box5620_4_gram47_leftRows.map Grid.ofRows
private theorem box5620_4_gram47_left_eq : splitChild? row5620Orientation.signs box5620_4_gram46_left 0 0 1 9 (61775531923395) false = box5620_4_gram47_left := by decide +kernel

private def box5620_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram46_left 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5620_4_gram47_right : Option (Grid 12) := box5620_4_gram47_rightRows.map Grid.ofRows
private theorem box5620_4_gram47_right_eq : splitChild? row5620Orientation.signs box5620_4_gram46_left 0 0 1 9 (61775531923395) true = box5620_4_gram47_right := by decide +kernel

private theorem box5620_4_gram48_run : box5620_4_gram47_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram47_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram47_left

private def box5620_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram47_left 0 0 3 9 (-167350155833166) false).map Grid.toRows)
private def box5620_4_gram48_left : Option (Grid 12) := box5620_4_gram48_leftRows.map Grid.ofRows
private theorem box5620_4_gram48_left_eq : splitChild? row5620Orientation.signs box5620_4_gram47_left 0 0 3 9 (-167350155833166) false = box5620_4_gram48_left := by decide +kernel

private def box5620_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram47_left 0 0 3 9 (-167350155833166) true).map Grid.toRows)
private def box5620_4_gram48_right : Option (Grid 12) := box5620_4_gram48_rightRows.map Grid.ofRows
private theorem box5620_4_gram48_right_eq : splitChild? row5620Orientation.signs box5620_4_gram47_left 0 0 3 9 (-167350155833166) true = box5620_4_gram48_right := by decide +kernel

private def box5620_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram48_left.bind (run row5620Orientation.signs 8 0x9076a1735062a697a397609771967693907397639063))).map Grid.toRows)
private def box5620_4_gram49_run0 : Option (Grid 12) := box5620_4_gram49_run0Rows.map Grid.ofRows
private theorem box5620_4_gram49_run0_eq : (box5620_4_gram48_left.bind (run row5620Orientation.signs 8 0x9076a1735062a697a397609771967693907397639063)) = box5620_4_gram49_run0 := by decide +kernel

private def box5620_4_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram49_run0.bind (run row5620Orientation.signs 3 0x9076a1735062))).map Grid.toRows)
private def box5620_4_gram49_run8 : Option (Grid 12) := box5620_4_gram49_run8Rows.map Grid.ofRows
private theorem box5620_4_gram49_run8_eq : (box5620_4_gram49_run0.bind (run row5620Orientation.signs 3 0x9076a1735062)) = box5620_4_gram49_run8 := by decide +kernel

private theorem box5620_4_gram49_run : box5620_4_gram48_left.bind (run row5620Orientation.signs 11 0x9076a1735062a697a397609771967693907397639063) = box5620_4_gram49_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x9076a1735062a697a397609771967693907397639063 box5620_4_gram49_run0_eq (box5620_4_gram49_run8_eq)

private def box5620_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram49_run8 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram49_left : Option (Grid 12) := box5620_4_gram49_leftRows.map Grid.ofRows
private theorem box5620_4_gram49_left_eq : splitChild? row5620Orientation.signs box5620_4_gram49_run8 0 0 1 9 (39840235925652) false = box5620_4_gram49_left := by decide +kernel

private def box5620_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram49_run8 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram49_right : Option (Grid 12) := box5620_4_gram49_rightRows.map Grid.ofRows
private theorem box5620_4_gram49_right_eq : splitChild? row5620Orientation.signs box5620_4_gram49_run8 0 0 1 9 (39840235925652) true = box5620_4_gram49_right := by decide +kernel

private def box5620_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram49_left.bind (run row5620Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190))).map Grid.toRows)
private def box5620_4_gram50_run0 : Option (Grid 12) := box5620_4_gram50_run0Rows.map Grid.ofRows
private theorem box5620_4_gram50_run0_eq : (box5620_4_gram49_left.bind (run row5620Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190)) = box5620_4_gram50_run0 := by decide +kernel

private def box5620_4_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram50_run0.bind (run row5620Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076))).map Grid.toRows)
private def box5620_4_gram50_run8 : Option (Grid 12) := box5620_4_gram50_run8Rows.map Grid.ofRows
private theorem box5620_4_gram50_run8_eq : (box5620_4_gram50_run0.bind (run row5620Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076)) = box5620_4_gram50_run8 := by decide +kernel

private def box5620_4_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram50_run8.bind (run row5620Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691))).map Grid.toRows)
private def box5620_4_gram50_run16 : Option (Grid 12) := box5620_4_gram50_run16Rows.map Grid.ofRows
private theorem box5620_4_gram50_run16_eq : (box5620_4_gram50_run8.bind (run row5620Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691)) = box5620_4_gram50_run16 := by decide +kernel

private def box5620_4_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram50_run16.bind (run row5620Orientation.signs 8 0x9752926195a075a0759072902190927097209520))).map Grid.toRows)
private def box5620_4_gram50_run24 : Option (Grid 12) := box5620_4_gram50_run24Rows.map Grid.ofRows
private theorem box5620_4_gram50_run24_eq : (box5620_4_gram50_run16.bind (run row5620Orientation.signs 8 0x9752926195a075a0759072902190927097209520)) = box5620_4_gram50_run24 := by decide +kernel

private def box5620_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram50_run24.bind (run row5620Orientation.signs 2 0x97529261))).map Grid.toRows)
private def box5620_4_gram50_run32 : Option (Grid 12) := box5620_4_gram50_run32Rows.map Grid.ofRows
private theorem box5620_4_gram50_run32_eq : (box5620_4_gram50_run24.bind (run row5620Orientation.signs 2 0x97529261)) = box5620_4_gram50_run32 := by decide +kernel

private theorem box5620_4_gram50_run : box5620_4_gram49_left.bind (run row5620Orientation.signs 34 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190) = box5620_4_gram50_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190 box5620_4_gram50_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076 box5620_4_gram50_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691 box5620_4_gram50_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x9752926195a075a0759072902190927097209520 box5620_4_gram50_run24_eq (box5620_4_gram50_run32_eq))))

def box5620_4_gram50 : Tree 12 := .close 34 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190
private theorem box5620_4_gram50_checked : box5620_4_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram50_run (by decide +kernel)

private def box5620_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram49_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_4_gram51_run0 : Option (Grid 12) := box5620_4_gram51_run0Rows.map Grid.ofRows
private theorem box5620_4_gram51_run0_eq : (box5620_4_gram49_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_4_gram51_run0 := by decide +kernel

private theorem box5620_4_gram51_run : box5620_4_gram49_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_4_gram51_run0 :=
  box5620_4_gram51_run0_eq

def box5620_4_gram51 : Tree 12 := .close 1 0x9031
private theorem box5620_4_gram51_checked : box5620_4_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram51_run (by decide +kernel)

def box5620_4_gram49 : Tree 12 := .split 11 0x9076a1735062a697a397609771967693907397639063 1 9 (39840235925652) box5620_4_gram50 box5620_4_gram51
private theorem box5620_4_gram49_checked : box5620_4_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram49_run box5620_4_gram49_left_eq box5620_4_gram49_right_eq box5620_4_gram50_checked box5620_4_gram51_checked

private def box5620_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram48_right.bind (run row5620Orientation.signs 3 0x719676939063))).map Grid.toRows)
private def box5620_4_gram52_run0 : Option (Grid 12) := box5620_4_gram52_run0Rows.map Grid.ofRows
private theorem box5620_4_gram52_run0_eq : (box5620_4_gram48_right.bind (run row5620Orientation.signs 3 0x719676939063)) = box5620_4_gram52_run0 := by decide +kernel

private theorem box5620_4_gram52_run : box5620_4_gram48_right.bind (run row5620Orientation.signs 3 0x719676939063) = box5620_4_gram52_run0 :=
  box5620_4_gram52_run0_eq

private def box5620_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram52_run0 0 0 7 9 (-88303735957386) false).map Grid.toRows)
private def box5620_4_gram52_left : Option (Grid 12) := box5620_4_gram52_leftRows.map Grid.ofRows
private theorem box5620_4_gram52_left_eq : splitChild? row5620Orientation.signs box5620_4_gram52_run0 0 0 7 9 (-88303735957386) false = box5620_4_gram52_left := by decide +kernel

private def box5620_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram52_run0 0 0 7 9 (-88303735957386) true).map Grid.toRows)
private def box5620_4_gram52_right : Option (Grid 12) := box5620_4_gram52_rightRows.map Grid.ofRows
private theorem box5620_4_gram52_right_eq : splitChild? row5620Orientation.signs box5620_4_gram52_run0 0 0 7 9 (-88303735957386) true = box5620_4_gram52_right := by decide +kernel

private def box5620_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram52_left.bind (run row5620Orientation.signs 8 0xa295a173a06395a2a697a397a2977293))).map Grid.toRows)
private def box5620_4_gram53_run0 : Option (Grid 12) := box5620_4_gram53_run0Rows.map Grid.ofRows
private theorem box5620_4_gram53_run0_eq : (box5620_4_gram52_left.bind (run row5620Orientation.signs 8 0xa295a173a06395a2a697a397a2977293)) = box5620_4_gram53_run0 := by decide +kernel

private theorem box5620_4_gram53_run : box5620_4_gram52_left.bind (run row5620Orientation.signs 8 0xa295a173a06395a2a697a397a2977293) = box5620_4_gram53_run0 :=
  box5620_4_gram53_run0_eq

private def box5620_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram53_run0 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram53_left : Option (Grid 12) := box5620_4_gram53_leftRows.map Grid.ofRows
private theorem box5620_4_gram53_left_eq : splitChild? row5620Orientation.signs box5620_4_gram53_run0 0 0 1 9 (39840235925652) false = box5620_4_gram53_left := by decide +kernel

private def box5620_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram53_run0 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram53_right : Option (Grid 12) := box5620_4_gram53_rightRows.map Grid.ofRows
private theorem box5620_4_gram53_right_eq : splitChild? row5620Orientation.signs box5620_4_gram53_run0 0 0 1 9 (39840235925652) true = box5620_4_gram53_right := by decide +kernel

private def box5620_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram53_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190))).map Grid.toRows)
private def box5620_4_gram54_run0 : Option (Grid 12) := box5620_4_gram54_run0Rows.map Grid.ofRows
private theorem box5620_4_gram54_run0_eq : (box5620_4_gram53_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190)) = box5620_4_gram54_run0 := by decide +kernel

private def box5620_4_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram54_run0.bind (run row5620Orientation.signs 6 0x72a5a29595a2a29175907290))).map Grid.toRows)
private def box5620_4_gram54_run8 : Option (Grid 12) := box5620_4_gram54_run8Rows.map Grid.ofRows
private theorem box5620_4_gram54_run8_eq : (box5620_4_gram54_run0.bind (run row5620Orientation.signs 6 0x72a5a29595a2a29175907290)) = box5620_4_gram54_run8 := by decide +kernel

private theorem box5620_4_gram54_run : box5620_4_gram53_left.bind (run row5620Orientation.signs 14 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190) = box5620_4_gram54_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190 box5620_4_gram54_run0_eq (box5620_4_gram54_run8_eq)

def box5620_4_gram54 : Tree 12 := .close 14 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190
private theorem box5620_4_gram54_checked : box5620_4_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram54_run (by decide +kernel)

private def box5620_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram53_right.bind (run row5620Orientation.signs 8 0x8162829181949832829181949832829181949261))).map Grid.toRows)
private def box5620_4_gram55_run0 : Option (Grid 12) := box5620_4_gram55_run0Rows.map Grid.ofRows
private theorem box5620_4_gram55_run0_eq : (box5620_4_gram53_right.bind (run row5620Orientation.signs 8 0x8162829181949832829181949832829181949261)) = box5620_4_gram55_run0 := by decide +kernel

private def box5620_4_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram55_run0.bind (run row5620Orientation.signs 2 0x81628291))).map Grid.toRows)
private def box5620_4_gram55_run8 : Option (Grid 12) := box5620_4_gram55_run8Rows.map Grid.ofRows
private theorem box5620_4_gram55_run8_eq : (box5620_4_gram55_run0.bind (run row5620Orientation.signs 2 0x81628291)) = box5620_4_gram55_run8 := by decide +kernel

private theorem box5620_4_gram55_run : box5620_4_gram53_right.bind (run row5620Orientation.signs 10 0x8162829181949832829181949832829181949261) = box5620_4_gram55_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x8162829181949832829181949832829181949261 box5620_4_gram55_run0_eq (box5620_4_gram55_run8_eq)

private def box5620_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram55_run8 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5620_4_gram55_left : Option (Grid 12) := box5620_4_gram55_leftRows.map Grid.ofRows
private theorem box5620_4_gram55_left_eq : splitChild? row5620Orientation.signs box5620_4_gram55_run8 0 0 3 9 (-148207702413161) false = box5620_4_gram55_left := by decide +kernel

private def box5620_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram55_run8 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5620_4_gram55_right : Option (Grid 12) := box5620_4_gram55_rightRows.map Grid.ofRows
private theorem box5620_4_gram55_right_eq : splitChild? row5620Orientation.signs box5620_4_gram55_run8 0 0 3 9 (-148207702413161) true = box5620_4_gram55_right := by decide +kernel

private def box5620_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram55_left.bind (run row5620Orientation.signs 8 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396a1768194a69376939073906398434391))).map Grid.toRows)
private def box5620_4_gram56_run0 : Option (Grid 12) := box5620_4_gram56_run0Rows.map Grid.ofRows
private theorem box5620_4_gram56_run0_eq : (box5620_4_gram55_left.bind (run row5620Orientation.signs 8 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396a1768194a69376939073906398434391)) = box5620_4_gram56_run0 := by decide +kernel

private def box5620_4_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram56_run0.bind (run row5620Orientation.signs 8 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396))).map Grid.toRows)
private def box5620_4_gram56_run8 : Option (Grid 12) := box5620_4_gram56_run8Rows.map Grid.ofRows
private theorem box5620_4_gram56_run8_eq : (box5620_4_gram56_run0.bind (run row5620Orientation.signs 8 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396)) = box5620_4_gram56_run8 := by decide +kernel

private def box5620_4_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram56_run8.bind (run row5620Orientation.signs 8 0x321032a772a5a2952194428382914291984175907290429095a281625062))).map Grid.toRows)
private def box5620_4_gram56_run16 : Option (Grid 12) := box5620_4_gram56_run16Rows.map Grid.ofRows
private theorem box5620_4_gram56_run16_eq : (box5620_4_gram56_run8.bind (run row5620Orientation.signs 8 0x321032a772a5a2952194428382914291984175907290429095a281625062)) = box5620_4_gram56_run16 := by decide +kernel

private def box5620_4_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram56_run16.bind (run row5620Orientation.signs 7 0x321032a772a5a295219442838291))).map Grid.toRows)
private def box5620_4_gram56_run24 : Option (Grid 12) := box5620_4_gram56_run24Rows.map Grid.ofRows
private theorem box5620_4_gram56_run24_eq : (box5620_4_gram56_run16.bind (run row5620Orientation.signs 7 0x321032a772a5a295219442838291)) = box5620_4_gram56_run24 := by decide +kernel

private theorem box5620_4_gram56_run : box5620_4_gram55_left.bind (run row5620Orientation.signs 31 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396a1768194a69376939073906398434391) = box5620_4_gram56_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396a1768194a69376939073906398434391 box5620_4_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396 box5620_4_gram56_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x321032a772a5a2952194428382914291984175907290429095a281625062 box5620_4_gram56_run16_eq (box5620_4_gram56_run24_eq)))

def box5620_4_gram56 : Tree 12 := .close 31 0x321032a772a5a2952194428382914291984175907290429095a281625062a2918291409192612190a39760978396a1768194a69376939073906398434391
private theorem box5620_4_gram56_checked : box5620_4_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram56_run (by decide +kernel)

private def box5620_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram55_right.bind (run row5620Orientation.signs 8 0x8342829142914381928132819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632968194806298328291409192619841803121308396329681949832))).map Grid.toRows)
private def box5620_4_gram57_run0 : Option (Grid 12) := box5620_4_gram57_run0Rows.map Grid.ofRows
private theorem box5620_4_gram57_run0_eq : (box5620_4_gram55_right.bind (run row5620Orientation.signs 8 0x8342829142914381928132819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632968194806298328291409192619841803121308396329681949832)) = box5620_4_gram57_run0 := by decide +kernel

private def box5620_4_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram57_run0.bind (run row5620Orientation.signs 8 0x83428291429143819281328198419821423081302130321083963296928681944283408380629832829142914381984180318130213032108396329681948062983282914091))).map Grid.toRows)
private def box5620_4_gram57_run8 : Option (Grid 12) := box5620_4_gram57_run8Rows.map Grid.ofRows
private theorem box5620_4_gram57_run8_eq : (box5620_4_gram57_run0.bind (run row5620Orientation.signs 8 0x83428291429143819281328198419821423081302130321083963296928681944283408380629832829142914381984180318130213032108396329681948062983282914091)) = box5620_4_gram57_run8 := by decide +kernel

private def box5620_4_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram57_run8.bind (run row5620Orientation.signs 8 0x834282914291438192813281984198214230813021303210839632969286819442834083806298328291429143819841803181302130))).map Grid.toRows)
private def box5620_4_gram57_run16 : Option (Grid 12) := box5620_4_gram57_run16Rows.map Grid.ofRows
private theorem box5620_4_gram57_run16_eq : (box5620_4_gram57_run8.bind (run row5620Orientation.signs 8 0x834282914291438192813281984198214230813021303210839632969286819442834083806298328291429143819841803181302130)) = box5620_4_gram57_run16 := by decide +kernel

private def box5620_4_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram57_run16.bind (run row5620Orientation.signs 8 0x8342829142914381928132819841982142308130213032108396329692868194428340838062))).map Grid.toRows)
private def box5620_4_gram57_run24 : Option (Grid 12) := box5620_4_gram57_run24Rows.map Grid.ofRows
private theorem box5620_4_gram57_run24_eq : (box5620_4_gram57_run16.bind (run row5620Orientation.signs 8 0x8342829142914381928132819841982142308130213032108396329692868194428340838062)) = box5620_4_gram57_run24 := by decide +kernel

private def box5620_4_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram57_run24.bind (run row5620Orientation.signs 8 0x83428291429143819281328198419821423081302130))).map Grid.toRows)
private def box5620_4_gram57_run32 : Option (Grid 12) := box5620_4_gram57_run32Rows.map Grid.ofRows
private theorem box5620_4_gram57_run32_eq : (box5620_4_gram57_run24.bind (run row5620Orientation.signs 8 0x83428291429143819281328198419821423081302130)) = box5620_4_gram57_run32 := by decide +kernel

private def box5620_4_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram57_run32.bind (run row5620Orientation.signs 3 0x834282914291))).map Grid.toRows)
private def box5620_4_gram57_run40 : Option (Grid 12) := box5620_4_gram57_run40Rows.map Grid.ofRows
private theorem box5620_4_gram57_run40_eq : (box5620_4_gram57_run32.bind (run row5620Orientation.signs 3 0x834282914291)) = box5620_4_gram57_run40 := by decide +kernel

private theorem box5620_4_gram57_run : box5620_4_gram55_right.bind (run row5620Orientation.signs 43 0x8342829142914381928132819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632968194806298328291409192619841803121308396329681949832) = box5620_4_gram57_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x8342829142914381928132819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632968194806298328291409192619841803121308396329681949832 box5620_4_gram57_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x83428291429143819281328198419821423081302130321083963296928681944283408380629832829142914381984180318130213032108396329681948062983282914091 box5620_4_gram57_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x834282914291438192813281984198214230813021303210839632969286819442834083806298328291429143819841803181302130 box5620_4_gram57_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x8342829142914381928132819841982142308130213032108396329692868194428340838062 box5620_4_gram57_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x83428291429143819281328198419821423081302130 box5620_4_gram57_run32_eq (box5620_4_gram57_run40_eq)))))

def box5620_4_gram57 : Tree 12 := .close 43 0x8342829142914381928132819841982142308130213032108396329692868194428340838062983282914291438198418031813021303210839632968194806298328291409192619841803121308396329681949832
private theorem box5620_4_gram57_checked : box5620_4_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram57_run (by decide +kernel)

def box5620_4_gram55 : Tree 12 := .split 10 0x8162829181949832829181949832829181949261 3 9 (-148207702413161) box5620_4_gram56 box5620_4_gram57
private theorem box5620_4_gram55_checked : box5620_4_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram53_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram55_run box5620_4_gram55_left_eq box5620_4_gram55_right_eq box5620_4_gram56_checked box5620_4_gram57_checked

def box5620_4_gram53 : Tree 12 := .split 8 0xa295a173a06395a2a697a397a2977293 1 9 (39840235925652) box5620_4_gram54 box5620_4_gram55
private theorem box5620_4_gram53_checked : box5620_4_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram53_run box5620_4_gram53_left_eq box5620_4_gram53_right_eq box5620_4_gram54_checked box5620_4_gram55_checked

private def box5620_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram52_right.bind (run row5620Orientation.signs 8 0xa295826395a2a29132613210a0978396a173a063506298322190a697a3976097719690738263))).map Grid.toRows)
private def box5620_4_gram58_run0 : Option (Grid 12) := box5620_4_gram58_run0Rows.map Grid.ofRows
private theorem box5620_4_gram58_run0_eq : (box5620_4_gram52_right.bind (run row5620Orientation.signs 8 0xa295826395a2a29132613210a0978396a173a063506298322190a697a3976097719690738263)) = box5620_4_gram58_run0 := by decide +kernel

private def box5620_4_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram58_run0.bind (run row5620Orientation.signs 8 0xa295826395a2a29132613210a0978396a173a0635062))).map Grid.toRows)
private def box5620_4_gram58_run8 : Option (Grid 12) := box5620_4_gram58_run8Rows.map Grid.ofRows
private theorem box5620_4_gram58_run8_eq : (box5620_4_gram58_run0.bind (run row5620Orientation.signs 8 0xa295826395a2a29132613210a0978396a173a0635062)) = box5620_4_gram58_run8 := by decide +kernel

private def box5620_4_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram58_run8.bind (run row5620Orientation.signs 3 0xa295826395a2))).map Grid.toRows)
private def box5620_4_gram58_run16 : Option (Grid 12) := box5620_4_gram58_run16Rows.map Grid.ofRows
private theorem box5620_4_gram58_run16_eq : (box5620_4_gram58_run8.bind (run row5620Orientation.signs 3 0xa295826395a2)) = box5620_4_gram58_run16 := by decide +kernel

private theorem box5620_4_gram58_run : box5620_4_gram52_right.bind (run row5620Orientation.signs 19 0xa295826395a2a29132613210a0978396a173a063506298322190a697a3976097719690738263) = box5620_4_gram58_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0xa295826395a2a29132613210a0978396a173a063506298322190a697a3976097719690738263 box5620_4_gram58_run0_eq (run_from_eq row5620Orientation.signs 8 3 0xa295826395a2a29132613210a0978396a173a0635062 box5620_4_gram58_run8_eq (box5620_4_gram58_run16_eq))

private def box5620_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram58_run16 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram58_left : Option (Grid 12) := box5620_4_gram58_leftRows.map Grid.ofRows
private theorem box5620_4_gram58_left_eq : splitChild? row5620Orientation.signs box5620_4_gram58_run16 0 0 1 9 (39840235925652) false = box5620_4_gram58_left := by decide +kernel

private def box5620_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram58_run16 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram58_right : Option (Grid 12) := box5620_4_gram58_rightRows.map Grid.ofRows
private theorem box5620_4_gram58_right_eq : splitChild? row5620Orientation.signs box5620_4_gram58_run16 0 0 1 9 (39840235925652) true = box5620_4_gram58_right := by decide +kernel

private def box5620_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram58_left.bind (run row5620Orientation.signs 8 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a6917691a29192612190))).map Grid.toRows)
private def box5620_4_gram59_run0 : Option (Grid 12) := box5620_4_gram59_run0Rows.map Grid.ofRows
private theorem box5620_4_gram59_run0_eq : (box5620_4_gram58_left.bind (run row5620Orientation.signs 8 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a6917691a29192612190)) = box5620_4_gram59_run0 := by decide +kernel

private def box5620_4_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram59_run0.bind (run row5620Orientation.signs 8 0x605265a1a691603151905120619750977196a17690766073))).map Grid.toRows)
private def box5620_4_gram59_run8 : Option (Grid 12) := box5620_4_gram59_run8Rows.map Grid.ofRows
private theorem box5620_4_gram59_run8_eq : (box5620_4_gram59_run0.bind (run row5620Orientation.signs 8 0x605265a1a691603151905120619750977196a17690766073)) = box5620_4_gram59_run8 := by decide +kernel

private def box5620_4_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram59_run8.bind (run row5620Orientation.signs 4 0x605265a1a6916031))).map Grid.toRows)
private def box5620_4_gram59_run16 : Option (Grid 12) := box5620_4_gram59_run16Rows.map Grid.ofRows
private theorem box5620_4_gram59_run16_eq : (box5620_4_gram59_run8.bind (run row5620Orientation.signs 4 0x605265a1a6916031)) = box5620_4_gram59_run16 := by decide +kernel

private theorem box5620_4_gram59_run : box5620_4_gram58_left.bind (run row5620Orientation.signs 20 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a6917691a29192612190) = box5620_4_gram59_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a6917691a29192612190 box5620_4_gram59_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x605265a1a691603151905120619750977196a17690766073 box5620_4_gram59_run8_eq (box5620_4_gram59_run16_eq))

def box5620_4_gram59 : Tree 12 := .close 20 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a6917691a29192612190
private theorem box5620_4_gram59_checked : box5620_4_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram58_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram59_run (by decide +kernel)

private def box5620_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram58_right.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832a2918291926132612190819498329261))).map Grid.toRows)
private def box5620_4_gram60_run0 : Option (Grid 12) := box5620_4_gram60_run0Rows.map Grid.ofRows
private theorem box5620_4_gram60_run0_eq : (box5620_4_gram58_right.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832a2918291926132612190819498329261)) = box5620_4_gram60_run0 := by decide +kernel

private def box5620_4_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run0.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832))).map Grid.toRows)
private def box5620_4_gram60_run8 : Option (Grid 12) := box5620_4_gram60_run8Rows.map Grid.ofRows
private theorem box5620_4_gram60_run8_eq : (box5620_4_gram60_run0.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832)) = box5620_4_gram60_run8 := by decide +kernel

private def box5620_4_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run8.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a28162))).map Grid.toRows)
private def box5620_4_gram60_run16 : Option (Grid 12) := box5620_4_gram60_run16Rows.map Grid.ofRows
private theorem box5620_4_gram60_run16_eq : (box5620_4_gram60_run8.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a28162)) = box5620_4_gram60_run16 := by decide +kernel

private def box5620_4_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run16.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a2918291326198412190928681948162))).map Grid.toRows)
private def box5620_4_gram60_run24 : Option (Grid 12) := box5620_4_gram60_run24Rows.map Grid.ofRows
private theorem box5620_4_gram60_run24_eq : (box5620_4_gram60_run16.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a2918291326198412190928681948162)) = box5620_4_gram60_run24 := by decide +kernel

private def box5620_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run24.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832))).map Grid.toRows)
private def box5620_4_gram60_run32 : Option (Grid 12) := box5620_4_gram60_run32Rows.map Grid.ofRows
private theorem box5620_4_gram60_run32_eq : (box5620_4_gram60_run24.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832)) = box5620_4_gram60_run32 := by decide +kernel

private def box5620_4_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run32.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290))).map Grid.toRows)
private def box5620_4_gram60_run40 : Option (Grid 12) := box5620_4_gram60_run40Rows.map Grid.ofRows
private theorem box5620_4_gram60_run40_eq : (box5620_4_gram60_run32.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290)) = box5620_4_gram60_run40 := by decide +kernel

private def box5620_4_gram60_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run40.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a2958194))).map Grid.toRows)
private def box5620_4_gram60_run48 : Option (Grid 12) := box5620_4_gram60_run48Rows.map Grid.ofRows
private theorem box5620_4_gram60_run48_eq : (box5620_4_gram60_run40.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a2958194)) = box5620_4_gram60_run48 := by decide +kernel

private def box5620_4_gram60_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run48.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590))).map Grid.toRows)
private def box5620_4_gram60_run56 : Option (Grid 12) := box5620_4_gram60_run56Rows.map Grid.ofRows
private theorem box5620_4_gram60_run56_eq : (box5620_4_gram60_run48.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590)) = box5620_4_gram60_run56 := by decide +kernel

private def box5620_4_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run56.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295))).map Grid.toRows)
private def box5620_4_gram60_run64 : Option (Grid 12) := box5620_4_gram60_run64Rows.map Grid.ofRows
private theorem box5620_4_gram60_run64_eq : (box5620_4_gram60_run56.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295)) = box5620_4_gram60_run64 := by decide +kernel

private def box5620_4_gram60_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run64.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a27092907298328291))).map Grid.toRows)
private def box5620_4_gram60_run72 : Option (Grid 12) := box5620_4_gram60_run72Rows.map Grid.ofRows
private theorem box5620_4_gram60_run72_eq : (box5620_4_gram60_run64.bind (run row5620Orientation.signs 8 0x97637692729092709720928672a5a29595a27092907298328291)) = box5620_4_gram60_run72 := by decide +kernel

private def box5620_4_gram60_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram60_run72.bind (run row5620Orientation.signs 5 0x97637692729092709720))).map Grid.toRows)
private def box5620_4_gram60_run80 : Option (Grid 12) := box5620_4_gram60_run80Rows.map Grid.ofRows
private theorem box5620_4_gram60_run80_eq : (box5620_4_gram60_run72.bind (run row5620Orientation.signs 5 0x97637692729092709720)) = box5620_4_gram60_run80 := by decide +kernel

private theorem box5620_4_gram60_run : box5620_4_gram58_right.bind (run row5620Orientation.signs 85 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832a2918291926132612190819498329261) = box5620_4_gram60_run80 :=
  run_from_eq row5620Orientation.signs 8 77 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832a2918291926132612190819498329261 box5620_4_gram60_run0_eq (run_from_eq row5620Orientation.signs 8 69 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832 box5620_4_gram60_run8_eq (run_from_eq row5620Orientation.signs 8 61 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a28162 box5620_4_gram60_run16_eq (run_from_eq row5620Orientation.signs 8 53 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a2918291326198412190928681948162 box5620_4_gram60_run24_eq (run_from_eq row5620Orientation.signs 8 45 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832 box5620_4_gram60_run32_eq (run_from_eq row5620Orientation.signs 8 37 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290 box5620_4_gram60_run40_eq (run_from_eq row5620Orientation.signs 8 29 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a2958194 box5620_4_gram60_run48_eq (run_from_eq row5620Orientation.signs 8 21 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590 box5620_4_gram60_run56_eq (run_from_eq row5620Orientation.signs 8 13 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295 box5620_4_gram60_run64_eq (run_from_eq row5620Orientation.signs 8 5 0x97637692729092709720928672a5a29595a27092907298328291 box5620_4_gram60_run72_eq (box5620_4_gram60_run80_eq))))))))))

def box5620_4_gram60 : Tree 12 := .close 85 0x97637692729092709720928672a5a29595a270929072983282919841759021903210a297928672a5a295819495a2816298328291326198417590729021903210a297928672a5a295819495a281629832a2918291326198417290219032109286a295819495a281629832a29182913261984121909286819481629832829198413210a295819495a2816298328291984121903210819481629832a2918291926132612190819498329261
private theorem box5620_4_gram60_checked : box5620_4_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram60_run (by decide +kernel)

def box5620_4_gram58 : Tree 12 := .split 19 0xa295826395a2a29132613210a0978396a173a063506298322190a697a3976097719690738263 1 9 (39840235925652) box5620_4_gram59 box5620_4_gram60
private theorem box5620_4_gram58_checked : box5620_4_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram52_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram58_run box5620_4_gram58_left_eq box5620_4_gram58_right_eq box5620_4_gram59_checked box5620_4_gram60_checked

def box5620_4_gram52 : Tree 12 := .split 3 0x719676939063 7 9 (-88303735957386) box5620_4_gram53 box5620_4_gram58
private theorem box5620_4_gram52_checked : box5620_4_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram48_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram52_run box5620_4_gram52_left_eq box5620_4_gram52_right_eq box5620_4_gram53_checked box5620_4_gram58_checked

def box5620_4_gram48 : Tree 12 := .split 0 0x0 3 9 (-167350155833166) box5620_4_gram49 box5620_4_gram52
private theorem box5620_4_gram48_checked : box5620_4_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram47_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram48_run box5620_4_gram48_left_eq box5620_4_gram48_right_eq box5620_4_gram49_checked box5620_4_gram52_checked

private def box5620_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram47_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_4_gram61_run0 : Option (Grid 12) := box5620_4_gram61_run0Rows.map Grid.ofRows
private theorem box5620_4_gram61_run0_eq : (box5620_4_gram47_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_4_gram61_run0 := by decide +kernel

private theorem box5620_4_gram61_run : box5620_4_gram47_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_4_gram61_run0 :=
  box5620_4_gram61_run0_eq

def box5620_4_gram61 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_4_gram61_checked : box5620_4_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram61_run (by decide +kernel)

def box5620_4_gram47 : Tree 12 := .split 0 0x0 1 9 (61775531923395) box5620_4_gram48 box5620_4_gram61
private theorem box5620_4_gram47_checked : box5620_4_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram47_run box5620_4_gram47_left_eq box5620_4_gram47_right_eq box5620_4_gram48_checked box5620_4_gram61_checked

private def box5620_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram46_right.bind (run row5620Orientation.signs 8 0x93767693a173a3979376769390737192))).map Grid.toRows)
private def box5620_4_gram62_run0 : Option (Grid 12) := box5620_4_gram62_run0Rows.map Grid.ofRows
private theorem box5620_4_gram62_run0_eq : (box5620_4_gram46_right.bind (run row5620Orientation.signs 8 0x93767693a173a3979376769390737192)) = box5620_4_gram62_run0 := by decide +kernel

private theorem box5620_4_gram62_run : box5620_4_gram46_right.bind (run row5620Orientation.signs 8 0x93767693a173a3979376769390737192) = box5620_4_gram62_run0 :=
  box5620_4_gram62_run0_eq

private def box5620_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram62_run0 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5620_4_gram62_left : Option (Grid 12) := box5620_4_gram62_leftRows.map Grid.ofRows
private theorem box5620_4_gram62_left_eq : splitChild? row5620Orientation.signs box5620_4_gram62_run0 0 0 1 9 (61775531923395) false = box5620_4_gram62_left := by decide +kernel

private def box5620_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram62_run0 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5620_4_gram62_right : Option (Grid 12) := box5620_4_gram62_rightRows.map Grid.ofRows
private theorem box5620_4_gram62_right_eq : splitChild? row5620Orientation.signs box5620_4_gram62_run0 0 0 1 9 (61775531923395) true = box5620_4_gram62_right := by decide +kernel

private def box5620_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram62_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291))).map Grid.toRows)
private def box5620_4_gram63_run0 : Option (Grid 12) := box5620_4_gram63_run0Rows.map Grid.ofRows
private theorem box5620_4_gram63_run0_eq : (box5620_4_gram62_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291)) = box5620_4_gram63_run0 := by decide +kernel

private def box5620_4_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram63_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076))).map Grid.toRows)
private def box5620_4_gram63_run8 : Option (Grid 12) := box5620_4_gram63_run8Rows.map Grid.ofRows
private theorem box5620_4_gram63_run8_eq : (box5620_4_gram63_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076)) = box5620_4_gram63_run8 := by decide +kernel

private def box5620_4_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram63_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a291))).map Grid.toRows)
private def box5620_4_gram63_run16 : Option (Grid 12) := box5620_4_gram63_run16Rows.map Grid.ofRows
private theorem box5620_4_gram63_run16_eq : (box5620_4_gram63_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a291)) = box5620_4_gram63_run16 := by decide +kernel

private def box5620_4_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram63_run16.bind (run row5620Orientation.signs 7 0x72a5a29595a2a291926175907290))).map Grid.toRows)
private def box5620_4_gram63_run24 : Option (Grid 12) := box5620_4_gram63_run24Rows.map Grid.ofRows
private theorem box5620_4_gram63_run24_eq : (box5620_4_gram63_run16.bind (run row5620Orientation.signs 7 0x72a5a29595a2a291926175907290)) = box5620_4_gram63_run24 := by decide +kernel

private theorem box5620_4_gram63_run : box5620_4_gram62_left.bind (run row5620Orientation.signs 31 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291) = box5620_4_gram63_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291 box5620_4_gram63_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076 box5620_4_gram63_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a291 box5620_4_gram63_run16_eq (box5620_4_gram63_run24_eq)))

def box5620_4_gram63 : Tree 12 := .close 31 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291
private theorem box5620_4_gram63_checked : box5620_4_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram62_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram63_run (by decide +kernel)

private def box5620_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram62_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_4_gram64_run0 : Option (Grid 12) := box5620_4_gram64_run0Rows.map Grid.ofRows
private theorem box5620_4_gram64_run0_eq : (box5620_4_gram62_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_4_gram64_run0 := by decide +kernel

private theorem box5620_4_gram64_run : box5620_4_gram62_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_4_gram64_run0 :=
  box5620_4_gram64_run0_eq

def box5620_4_gram64 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_4_gram64_checked : box5620_4_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram64_run (by decide +kernel)

def box5620_4_gram62 : Tree 12 := .split 8 0x93767693a173a3979376769390737192 1 9 (61775531923395) box5620_4_gram63 box5620_4_gram64
private theorem box5620_4_gram62_checked : box5620_4_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram62_run box5620_4_gram62_left_eq box5620_4_gram62_right_eq box5620_4_gram63_checked box5620_4_gram64_checked

def box5620_4_gram46 : Tree 12 := .split 2 0x90739843 7 9 (-64837470614227) box5620_4_gram47 box5620_4_gram62
private theorem box5620_4_gram46_checked : box5620_4_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram46_run box5620_4_gram46_left_eq box5620_4_gram46_right_eq box5620_4_gram47_checked box5620_4_gram62_checked

private def box5620_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram45_right.bind (run row5620Orientation.signs 8 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293))).map Grid.toRows)
private def box5620_4_gram65_run0 : Option (Grid 12) := box5620_4_gram65_run0Rows.map Grid.ofRows
private theorem box5620_4_gram65_run0_eq : (box5620_4_gram45_right.bind (run row5620Orientation.signs 8 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293)) = box5620_4_gram65_run0 := by decide +kernel

private def box5620_4_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram65_run0.bind (run row5620Orientation.signs 8 0x936292313210218681949184829381629832913293212130321081949184))).map Grid.toRows)
private def box5620_4_gram65_run8 : Option (Grid 12) := box5620_4_gram65_run8Rows.map Grid.ofRows
private theorem box5620_4_gram65_run8_eq : (box5620_4_gram65_run0.bind (run row5620Orientation.signs 8 0x936292313210218681949184829381629832913293212130321081949184)) = box5620_4_gram65_run8 := by decide +kernel

private def box5620_4_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram65_run8.bind (run row5620Orientation.signs 7 0x9362923132102186819491848293))).map Grid.toRows)
private def box5620_4_gram65_run16 : Option (Grid 12) := box5620_4_gram65_run16Rows.map Grid.ofRows
private theorem box5620_4_gram65_run16_eq : (box5620_4_gram65_run8.bind (run row5620Orientation.signs 7 0x9362923132102186819491848293)) = box5620_4_gram65_run16 := by decide +kernel

private theorem box5620_4_gram65_run : box5620_4_gram45_right.bind (run row5620Orientation.signs 23 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293) = box5620_4_gram65_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293 box5620_4_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x936292313210218681949184829381629832913293212130321081949184 box5620_4_gram65_run8_eq (box5620_4_gram65_run16_eq))

def box5620_4_gram65 : Tree 12 := .close 23 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293
private theorem box5620_4_gram65_checked : box5620_4_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram65_run (by decide +kernel)

def box5620_4_gram45 : Tree 12 := .split 0 0x0 3 9 (-129065248993155) box5620_4_gram46 box5620_4_gram65
private theorem box5620_4_gram45_checked : box5620_4_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram45_run box5620_4_gram45_left_eq box5620_4_gram45_right_eq box5620_4_gram46_checked box5620_4_gram65_checked

private def box5620_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram44_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_4_gram66_run0 : Option (Grid 12) := box5620_4_gram66_run0Rows.map Grid.ofRows
private theorem box5620_4_gram66_run0_eq : (box5620_4_gram44_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_4_gram66_run0 := by decide +kernel

private theorem box5620_4_gram66_run : box5620_4_gram44_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_4_gram66_run0 :=
  box5620_4_gram66_run0_eq

def box5620_4_gram66 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_4_gram66_checked : box5620_4_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram66_run (by decide +kernel)

def box5620_4_gram44 : Tree 12 := .split 6 0x603232107230213032109362 1 9 (105646123918880) box5620_4_gram45 box5620_4_gram66
theorem box5620_4_gram44_checked : box5620_4_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram44_run box5620_4_gram44_left_eq box5620_4_gram44_right_eq box5620_4_gram45_checked box5620_4_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
