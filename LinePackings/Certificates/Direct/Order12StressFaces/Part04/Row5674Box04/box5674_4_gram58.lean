module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.Bounds

/-! # Gram checks for row 5674 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram0_right.bind (run row5674Orientation.signs 3 0x603272303210))).map Grid.toRows)
private def box5674_4_gram58_run0 : Option (Grid 12) := box5674_4_gram58_run0Rows.map Grid.ofRows
private theorem box5674_4_gram58_run0_eq : (box5674_4_gram0_right.bind (run row5674Orientation.signs 3 0x603272303210)) = box5674_4_gram58_run0 := by decide +kernel

private theorem box5674_4_gram58_run : box5674_4_gram0_right.bind (run row5674Orientation.signs 3 0x603272303210) = box5674_4_gram58_run0 :=
  box5674_4_gram58_run0_eq

private def box5674_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram58_run0 0 0 1 9 (105646123918880) false).map Grid.toRows)
private def box5674_4_gram58_left : Option (Grid 12) := box5674_4_gram58_leftRows.map Grid.ofRows
private theorem box5674_4_gram58_left_eq : splitChild? row5674Orientation.signs box5674_4_gram58_run0 0 0 1 9 (105646123918880) false = box5674_4_gram58_left := by decide +kernel

private def box5674_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram58_run0 0 0 1 9 (105646123918880) true).map Grid.toRows)
private def box5674_4_gram58_right : Option (Grid 12) := box5674_4_gram58_rightRows.map Grid.ofRows
private theorem box5674_4_gram58_right_eq : splitChild? row5674Orientation.signs box5674_4_gram58_run0 0 0 1 9 (105646123918880) true = box5674_4_gram58_right := by decide +kernel

private theorem box5674_4_gram59_run : box5674_4_gram58_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram58_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram58_left

private def box5674_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram58_left 0 0 3 9 (-129065248993155) false).map Grid.toRows)
private def box5674_4_gram59_left : Option (Grid 12) := box5674_4_gram59_leftRows.map Grid.ofRows
private theorem box5674_4_gram59_left_eq : splitChild? row5674Orientation.signs box5674_4_gram58_left 0 0 3 9 (-129065248993155) false = box5674_4_gram59_left := by decide +kernel

private def box5674_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram58_left 0 0 3 9 (-129065248993155) true).map Grid.toRows)
private def box5674_4_gram59_right : Option (Grid 12) := box5674_4_gram59_rightRows.map Grid.ofRows
private theorem box5674_4_gram59_right_eq : splitChild? row5674Orientation.signs box5674_4_gram58_left 0 0 3 9 (-129065248993155) true = box5674_4_gram59_right := by decide +kernel

private def box5674_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram59_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_4_gram60_run0 : Option (Grid 12) := box5674_4_gram60_run0Rows.map Grid.ofRows
private theorem box5674_4_gram60_run0_eq : (box5674_4_gram59_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_4_gram60_run0 := by decide +kernel

private theorem box5674_4_gram60_run : box5674_4_gram59_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_4_gram60_run0 :=
  box5674_4_gram60_run0_eq

private def box5674_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram60_run0 0 0 7 9 (-64837470614227) false).map Grid.toRows)
private def box5674_4_gram60_left : Option (Grid 12) := box5674_4_gram60_leftRows.map Grid.ofRows
private theorem box5674_4_gram60_left_eq : splitChild? row5674Orientation.signs box5674_4_gram60_run0 0 0 7 9 (-64837470614227) false = box5674_4_gram60_left := by decide +kernel

private def box5674_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram60_run0 0 0 7 9 (-64837470614227) true).map Grid.toRows)
private def box5674_4_gram60_right : Option (Grid 12) := box5674_4_gram60_rightRows.map Grid.ofRows
private theorem box5674_4_gram60_right_eq : splitChild? row5674Orientation.signs box5674_4_gram60_run0 0 0 7 9 (-64837470614227) true = box5674_4_gram60_right := by decide +kernel

private theorem box5674_4_gram61_run : box5674_4_gram60_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram60_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram60_left

private def box5674_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram60_left 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5674_4_gram61_left : Option (Grid 12) := box5674_4_gram61_leftRows.map Grid.ofRows
private theorem box5674_4_gram61_left_eq : splitChild? row5674Orientation.signs box5674_4_gram60_left 0 0 1 9 (61775531923395) false = box5674_4_gram61_left := by decide +kernel

private def box5674_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram60_left 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5674_4_gram61_right : Option (Grid 12) := box5674_4_gram61_rightRows.map Grid.ofRows
private theorem box5674_4_gram61_right_eq : splitChild? row5674Orientation.signs box5674_4_gram60_left 0 0 1 9 (61775531923395) true = box5674_4_gram61_right := by decide +kernel

private theorem box5674_4_gram62_run : box5674_4_gram61_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram61_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram61_left

private def box5674_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram61_left 0 0 3 9 (-167350155833166) false).map Grid.toRows)
private def box5674_4_gram62_left : Option (Grid 12) := box5674_4_gram62_leftRows.map Grid.ofRows
private theorem box5674_4_gram62_left_eq : splitChild? row5674Orientation.signs box5674_4_gram61_left 0 0 3 9 (-167350155833166) false = box5674_4_gram62_left := by decide +kernel

private def box5674_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram61_left 0 0 3 9 (-167350155833166) true).map Grid.toRows)
private def box5674_4_gram62_right : Option (Grid 12) := box5674_4_gram62_rightRows.map Grid.ofRows
private theorem box5674_4_gram62_right_eq : splitChild? row5674Orientation.signs box5674_4_gram61_left 0 0 3 9 (-167350155833166) true = box5674_4_gram62_right := by decide +kernel

private def box5674_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram62_left.bind (run row5674Orientation.signs 8 0x9076a1735062a697a397609771967693907397639063))).map Grid.toRows)
private def box5674_4_gram63_run0 : Option (Grid 12) := box5674_4_gram63_run0Rows.map Grid.ofRows
private theorem box5674_4_gram63_run0_eq : (box5674_4_gram62_left.bind (run row5674Orientation.signs 8 0x9076a1735062a697a397609771967693907397639063)) = box5674_4_gram63_run0 := by decide +kernel

private def box5674_4_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram63_run0.bind (run row5674Orientation.signs 3 0x9076a1735062))).map Grid.toRows)
private def box5674_4_gram63_run8 : Option (Grid 12) := box5674_4_gram63_run8Rows.map Grid.ofRows
private theorem box5674_4_gram63_run8_eq : (box5674_4_gram63_run0.bind (run row5674Orientation.signs 3 0x9076a1735062)) = box5674_4_gram63_run8 := by decide +kernel

private theorem box5674_4_gram63_run : box5674_4_gram62_left.bind (run row5674Orientation.signs 11 0x9076a1735062a697a397609771967693907397639063) = box5674_4_gram63_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x9076a1735062a697a397609771967693907397639063 box5674_4_gram63_run0_eq (box5674_4_gram63_run8_eq)

private def box5674_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram63_run8 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5674_4_gram63_left : Option (Grid 12) := box5674_4_gram63_leftRows.map Grid.ofRows
private theorem box5674_4_gram63_left_eq : splitChild? row5674Orientation.signs box5674_4_gram63_run8 0 0 1 9 (39840235925652) false = box5674_4_gram63_left := by decide +kernel

private def box5674_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram63_run8 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5674_4_gram63_right : Option (Grid 12) := box5674_4_gram63_rightRows.map Grid.ofRows
private theorem box5674_4_gram63_right_eq : splitChild? row5674Orientation.signs box5674_4_gram63_run8 0 0 1 9 (39840235925652) true = box5674_4_gram63_right := by decide +kernel

private def box5674_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram63_left.bind (run row5674Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190))).map Grid.toRows)
private def box5674_4_gram64_run0 : Option (Grid 12) := box5674_4_gram64_run0Rows.map Grid.ofRows
private theorem box5674_4_gram64_run0_eq : (box5674_4_gram63_left.bind (run row5674Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190)) = box5674_4_gram64_run0 := by decide +kernel

private def box5674_4_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram64_run0.bind (run row5674Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076))).map Grid.toRows)
private def box5674_4_gram64_run8 : Option (Grid 12) := box5674_4_gram64_run8Rows.map Grid.ofRows
private theorem box5674_4_gram64_run8_eq : (box5674_4_gram64_run0.bind (run row5674Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076)) = box5674_4_gram64_run8 := by decide +kernel

private def box5674_4_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram64_run8.bind (run row5674Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691))).map Grid.toRows)
private def box5674_4_gram64_run16 : Option (Grid 12) := box5674_4_gram64_run16Rows.map Grid.ofRows
private theorem box5674_4_gram64_run16_eq : (box5674_4_gram64_run8.bind (run row5674Orientation.signs 8 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691)) = box5674_4_gram64_run16 := by decide +kernel

private def box5674_4_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram64_run16.bind (run row5674Orientation.signs 8 0x9752926195a075a0759072902190927097209520))).map Grid.toRows)
private def box5674_4_gram64_run24 : Option (Grid 12) := box5674_4_gram64_run24Rows.map Grid.ofRows
private theorem box5674_4_gram64_run24_eq : (box5674_4_gram64_run16.bind (run row5674Orientation.signs 8 0x9752926195a075a0759072902190927097209520)) = box5674_4_gram64_run24 := by decide +kernel

private def box5674_4_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram64_run24.bind (run row5674Orientation.signs 2 0x97529261))).map Grid.toRows)
private def box5674_4_gram64_run32 : Option (Grid 12) := box5674_4_gram64_run32Rows.map Grid.ofRows
private theorem box5674_4_gram64_run32_eq : (box5674_4_gram64_run24.bind (run row5674Orientation.signs 2 0x97529261)) = box5674_4_gram64_run32 := by decide +kernel

private theorem box5674_4_gram64_run : box5674_4_gram63_left.bind (run row5674Orientation.signs 34 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190) = box5674_4_gram64_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190 box5674_4_gram64_run0_eq (run_from_eq row5674Orientation.signs 8 18 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076 box5674_4_gram64_run8_eq (run_from_eq row5674Orientation.signs 8 10 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691 box5674_4_gram64_run16_eq (run_from_eq row5674Orientation.signs 8 2 0x9752926195a075a0759072902190927097209520 box5674_4_gram64_run24_eq (box5674_4_gram64_run32_eq))))

def box5674_4_gram64 : Tree 12 := .close 34 0x9752926195a075a07590729021909270972095205097a07672a5a29595a250a2a092a691a291926175902190a0976097a1769076a29595a2a6917691a291a09192612190
private theorem box5674_4_gram64_checked : box5674_4_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram64_run (by decide +kernel)

private def box5674_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram63_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram65_run0 : Option (Grid 12) := box5674_4_gram65_run0Rows.map Grid.ofRows
private theorem box5674_4_gram65_run0_eq : (box5674_4_gram63_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram65_run0 := by decide +kernel

private theorem box5674_4_gram65_run : box5674_4_gram63_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram65_run0 :=
  box5674_4_gram65_run0_eq

def box5674_4_gram65 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram65_checked : box5674_4_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram65_run (by decide +kernel)

def box5674_4_gram63 : Tree 12 := .split 11 0x9076a1735062a697a397609771967693907397639063 1 9 (39840235925652) box5674_4_gram64 box5674_4_gram65
private theorem box5674_4_gram63_checked : box5674_4_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram63_run box5674_4_gram63_left_eq box5674_4_gram63_right_eq box5674_4_gram64_checked box5674_4_gram65_checked

private def box5674_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram62_right.bind (run row5674Orientation.signs 3 0x719676939063))).map Grid.toRows)
private def box5674_4_gram66_run0 : Option (Grid 12) := box5674_4_gram66_run0Rows.map Grid.ofRows
private theorem box5674_4_gram66_run0_eq : (box5674_4_gram62_right.bind (run row5674Orientation.signs 3 0x719676939063)) = box5674_4_gram66_run0 := by decide +kernel

private theorem box5674_4_gram66_run : box5674_4_gram62_right.bind (run row5674Orientation.signs 3 0x719676939063) = box5674_4_gram66_run0 :=
  box5674_4_gram66_run0_eq

private def box5674_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram66_run0 0 0 7 9 (-88303735957386) false).map Grid.toRows)
private def box5674_4_gram66_left : Option (Grid 12) := box5674_4_gram66_leftRows.map Grid.ofRows
private theorem box5674_4_gram66_left_eq : splitChild? row5674Orientation.signs box5674_4_gram66_run0 0 0 7 9 (-88303735957386) false = box5674_4_gram66_left := by decide +kernel

private def box5674_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram66_run0 0 0 7 9 (-88303735957386) true).map Grid.toRows)
private def box5674_4_gram66_right : Option (Grid 12) := box5674_4_gram66_rightRows.map Grid.ofRows
private theorem box5674_4_gram66_right_eq : splitChild? row5674Orientation.signs box5674_4_gram66_run0 0 0 7 9 (-88303735957386) true = box5674_4_gram66_right := by decide +kernel

private def box5674_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram66_left.bind (run row5674Orientation.signs 5 0xa097a173a063a697a397))).map Grid.toRows)
private def box5674_4_gram67_run0 : Option (Grid 12) := box5674_4_gram67_run0Rows.map Grid.ofRows
private theorem box5674_4_gram67_run0_eq : (box5674_4_gram66_left.bind (run row5674Orientation.signs 5 0xa097a173a063a697a397)) = box5674_4_gram67_run0 := by decide +kernel

private theorem box5674_4_gram67_run : box5674_4_gram66_left.bind (run row5674Orientation.signs 5 0xa097a173a063a697a397) = box5674_4_gram67_run0 :=
  box5674_4_gram67_run0_eq

private def box5674_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram67_run0 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5674_4_gram67_left : Option (Grid 12) := box5674_4_gram67_leftRows.map Grid.ofRows
private theorem box5674_4_gram67_left_eq : splitChild? row5674Orientation.signs box5674_4_gram67_run0 0 0 1 9 (39840235925652) false = box5674_4_gram67_left := by decide +kernel

private def box5674_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram67_run0 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5674_4_gram67_right : Option (Grid 12) := box5674_4_gram67_rightRows.map Grid.ofRows
private theorem box5674_4_gram67_right_eq : splitChild? row5674Orientation.signs box5674_4_gram67_run0 0 0 1 9 (39840235925652) true = box5674_4_gram67_right := by decide +kernel

private def box5674_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram67_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190))).map Grid.toRows)
private def box5674_4_gram68_run0 : Option (Grid 12) := box5674_4_gram68_run0Rows.map Grid.ofRows
private theorem box5674_4_gram68_run0_eq : (box5674_4_gram67_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190)) = box5674_4_gram68_run0 := by decide +kernel

private def box5674_4_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram68_run0.bind (run row5674Orientation.signs 6 0x72a5a29595a2a29175907290))).map Grid.toRows)
private def box5674_4_gram68_run8 : Option (Grid 12) := box5674_4_gram68_run8Rows.map Grid.ofRows
private theorem box5674_4_gram68_run8_eq : (box5674_4_gram68_run0.bind (run row5674Orientation.signs 6 0x72a5a29595a2a29175907290)) = box5674_4_gram68_run8 := by decide +kernel

private theorem box5674_4_gram68_run : box5674_4_gram67_left.bind (run row5674Orientation.signs 14 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190) = box5674_4_gram68_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190 box5674_4_gram68_run0_eq (box5674_4_gram68_run8_eq)

def box5674_4_gram68 : Tree 12 := .close 14 0x72a5a29595a2a29175907290a197719695a250a2a092a29192612190
private theorem box5674_4_gram68_checked : box5674_4_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram67_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram68_run (by decide +kernel)

private def box5674_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram67_right.bind (run row5674Orientation.signs 3 0xa29595a2a291))).map Grid.toRows)
private def box5674_4_gram69_run0 : Option (Grid 12) := box5674_4_gram69_run0Rows.map Grid.ofRows
private theorem box5674_4_gram69_run0_eq : (box5674_4_gram67_right.bind (run row5674Orientation.signs 3 0xa29595a2a291)) = box5674_4_gram69_run0 := by decide +kernel

private theorem box5674_4_gram69_run : box5674_4_gram67_right.bind (run row5674Orientation.signs 3 0xa29595a2a291) = box5674_4_gram69_run0 :=
  box5674_4_gram69_run0_eq

private def box5674_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram69_run0 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5674_4_gram69_left : Option (Grid 12) := box5674_4_gram69_leftRows.map Grid.ofRows
private theorem box5674_4_gram69_left_eq : splitChild? row5674Orientation.signs box5674_4_gram69_run0 0 0 3 9 (-148207702413161) false = box5674_4_gram69_left := by decide +kernel

private def box5674_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram69_run0 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5674_4_gram69_right : Option (Grid 12) := box5674_4_gram69_rightRows.map Grid.ofRows
private theorem box5674_4_gram69_right_eq : splitChild? row5674Orientation.signs box5674_4_gram69_run0 0 0 3 9 (-148207702413161) true = box5674_4_gram69_right := by decide +kernel

private def box5674_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram69_left.bind (run row5674Orientation.signs 8 0x97627290927072a5a29595a2a29175902190a17695a25062a29192612190a6976097a176a693769390739063))).map Grid.toRows)
private def box5674_4_gram70_run0 : Option (Grid 12) := box5674_4_gram70_run0Rows.map Grid.ofRows
private theorem box5674_4_gram70_run0_eq : (box5674_4_gram69_left.bind (run row5674Orientation.signs 8 0x97627290927072a5a29595a2a29175902190a17695a25062a29192612190a6976097a176a693769390739063)) = box5674_4_gram70_run0 := by decide +kernel

private def box5674_4_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram70_run0.bind (run row5674Orientation.signs 8 0x97627290927072a5a29595a2a29175902190a17695a25062a2919261))).map Grid.toRows)
private def box5674_4_gram70_run8 : Option (Grid 12) := box5674_4_gram70_run8Rows.map Grid.ofRows
private theorem box5674_4_gram70_run8_eq : (box5674_4_gram70_run0.bind (run row5674Orientation.signs 8 0x97627290927072a5a29595a2a29175902190a17695a25062a2919261)) = box5674_4_gram70_run8 := by decide +kernel

private def box5674_4_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram70_run8.bind (run row5674Orientation.signs 6 0x97627290927072a5a29595a2))).map Grid.toRows)
private def box5674_4_gram70_run16 : Option (Grid 12) := box5674_4_gram70_run16Rows.map Grid.ofRows
private theorem box5674_4_gram70_run16_eq : (box5674_4_gram70_run8.bind (run row5674Orientation.signs 6 0x97627290927072a5a29595a2)) = box5674_4_gram70_run16 := by decide +kernel

private theorem box5674_4_gram70_run : box5674_4_gram69_left.bind (run row5674Orientation.signs 22 0x97627290927072a5a29595a2a29175902190a17695a25062a29192612190a6976097a176a693769390739063) = box5674_4_gram70_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x97627290927072a5a29595a2a29175902190a17695a25062a29192612190a6976097a176a693769390739063 box5674_4_gram70_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x97627290927072a5a29595a2a29175902190a17695a25062a2919261 box5674_4_gram70_run8_eq (box5674_4_gram70_run16_eq))

def box5674_4_gram70 : Tree 12 := .close 22 0x97627290927072a5a29595a2a29175902190a17695a25062a29192612190a6976097a176a693769390739063
private theorem box5674_4_gram70_checked : box5674_4_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram69_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram70_run (by decide +kernel)

private def box5674_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram69_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a2919261213032103296a17392612130a39732969063))).map Grid.toRows)
private def box5674_4_gram71_run0 : Option (Grid 12) := box5674_4_gram71_run0Rows.map Grid.ofRows
private theorem box5674_4_gram71_run0_eq : (box5674_4_gram69_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a2919261213032103296a17392612130a39732969063)) = box5674_4_gram71_run0 := by decide +kernel

private def box5674_4_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram71_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a29192612130))).map Grid.toRows)
private def box5674_4_gram71_run8 : Option (Grid 12) := box5674_4_gram71_run8Rows.map Grid.ofRows
private theorem box5674_4_gram71_run8_eq : (box5674_4_gram71_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a29192612130)) = box5674_4_gram71_run8 := by decide +kernel

private def box5674_4_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram71_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296))).map Grid.toRows)
private def box5674_4_gram71_run16 : Option (Grid 12) := box5674_4_gram71_run16Rows.map Grid.ofRows
private theorem box5674_4_gram71_run16_eq : (box5674_4_gram71_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296)) = box5674_4_gram71_run16 := by decide +kernel

private def box5674_4_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram71_run16.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a57293))).map Grid.toRows)
private def box5674_4_gram71_run24 : Option (Grid 12) := box5674_4_gram71_run24Rows.map Grid.ofRows
private theorem box5674_4_gram71_run24_eq : (box5674_4_gram71_run16.bind (run row5674Orientation.signs 8 0x72a5a295729395a295729261759021303210a297329772a57293)) = box5674_4_gram71_run24 := by decide +kernel

private def box5674_4_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram71_run24.bind (run row5674Orientation.signs 5 0x72a5a295729395a29572))).map Grid.toRows)
private def box5674_4_gram71_run32 : Option (Grid 12) := box5674_4_gram71_run32Rows.map Grid.ofRows
private theorem box5674_4_gram71_run32_eq : (box5674_4_gram71_run24.bind (run row5674Orientation.signs 5 0x72a5a295729395a29572)) = box5674_4_gram71_run32 := by decide +kernel

private theorem box5674_4_gram71_run : box5674_4_gram69_right.bind (run row5674Orientation.signs 37 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a2919261213032103296a17392612130a39732969063) = box5674_4_gram71_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a2919261213032103296a17392612130a39732969063 box5674_4_gram71_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a29192612130 box5674_4_gram71_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296 box5674_4_gram71_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a295729395a295729261759021303210a297329772a57293 box5674_4_gram71_run24_eq (box5674_4_gram71_run32_eq))))

def box5674_4_gram71 : Tree 12 := .close 37 0x72a5a295729395a295729261759021303210a297329772a5729395a25062603292617590213032103296a295a29395a250626032a2919261213032103296a17392612130a39732969063
private theorem box5674_4_gram71_checked : box5674_4_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram71_run (by decide +kernel)

def box5674_4_gram69 : Tree 12 := .split 3 0xa29595a2a291 3 9 (-148207702413161) box5674_4_gram70 box5674_4_gram71
private theorem box5674_4_gram69_checked : box5674_4_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram67_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram69_run box5674_4_gram69_left_eq box5674_4_gram69_right_eq box5674_4_gram70_checked box5674_4_gram71_checked

def box5674_4_gram67 : Tree 12 := .split 5 0xa097a173a063a697a397 1 9 (39840235925652) box5674_4_gram68 box5674_4_gram69
private theorem box5674_4_gram67_checked : box5674_4_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram67_run box5674_4_gram67_left_eq box5674_4_gram67_right_eq box5674_4_gram68_checked box5674_4_gram69_checked

private def box5674_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram66_right.bind (run row5674Orientation.signs 8 0xa29595a2a291a097a173a0635062a697a3976097719676939073))).map Grid.toRows)
private def box5674_4_gram72_run0 : Option (Grid 12) := box5674_4_gram72_run0Rows.map Grid.ofRows
private theorem box5674_4_gram72_run0_eq : (box5674_4_gram66_right.bind (run row5674Orientation.signs 8 0xa29595a2a291a097a173a0635062a697a3976097719676939073)) = box5674_4_gram72_run0 := by decide +kernel

private def box5674_4_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram72_run0.bind (run row5674Orientation.signs 5 0xa29595a2a291a097a173))).map Grid.toRows)
private def box5674_4_gram72_run8 : Option (Grid 12) := box5674_4_gram72_run8Rows.map Grid.ofRows
private theorem box5674_4_gram72_run8_eq : (box5674_4_gram72_run0.bind (run row5674Orientation.signs 5 0xa29595a2a291a097a173)) = box5674_4_gram72_run8 := by decide +kernel

private theorem box5674_4_gram72_run : box5674_4_gram66_right.bind (run row5674Orientation.signs 13 0xa29595a2a291a097a173a0635062a697a3976097719676939073) = box5674_4_gram72_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xa29595a2a291a097a173a0635062a697a3976097719676939073 box5674_4_gram72_run0_eq (box5674_4_gram72_run8_eq)

private def box5674_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram72_run8 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5674_4_gram72_left : Option (Grid 12) := box5674_4_gram72_leftRows.map Grid.ofRows
private theorem box5674_4_gram72_left_eq : splitChild? row5674Orientation.signs box5674_4_gram72_run8 0 0 1 9 (39840235925652) false = box5674_4_gram72_left := by decide +kernel

private def box5674_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram72_run8 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5674_4_gram72_right : Option (Grid 12) := box5674_4_gram72_rightRows.map Grid.ofRows
private theorem box5674_4_gram72_right_eq : splitChild? row5674Orientation.signs box5674_4_gram72_run8 0 0 1 9 (39840235925652) true = box5674_4_gram72_right := by decide +kernel

private def box5674_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram72_left.bind (run row5674Orientation.signs 8 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a092a6917691a29192612190))).map Grid.toRows)
private def box5674_4_gram73_run0 : Option (Grid 12) := box5674_4_gram73_run0Rows.map Grid.ofRows
private theorem box5674_4_gram73_run0_eq : (box5674_4_gram72_left.bind (run row5674Orientation.signs 8 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a092a6917691a29192612190)) = box5674_4_gram73_run0 := by decide +kernel

private def box5674_4_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram73_run0.bind (run row5674Orientation.signs 8 0x605265a1a691603151905120619750977196a1769076607395a2))).map Grid.toRows)
private def box5674_4_gram73_run8 : Option (Grid 12) := box5674_4_gram73_run8Rows.map Grid.ofRows
private theorem box5674_4_gram73_run8_eq : (box5674_4_gram73_run0.bind (run row5674Orientation.signs 8 0x605265a1a691603151905120619750977196a1769076607395a2)) = box5674_4_gram73_run8 := by decide +kernel

private def box5674_4_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram73_run8.bind (run row5674Orientation.signs 5 0x605265a1a69160315190))).map Grid.toRows)
private def box5674_4_gram73_run16 : Option (Grid 12) := box5674_4_gram73_run16Rows.map Grid.ofRows
private theorem box5674_4_gram73_run16_eq : (box5674_4_gram73_run8.bind (run row5674Orientation.signs 5 0x605265a1a69160315190)) = box5674_4_gram73_run16 := by decide +kernel

private theorem box5674_4_gram73_run : box5674_4_gram72_left.bind (run row5674Orientation.signs 21 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a092a6917691a29192612190) = box5674_4_gram73_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a092a6917691a29192612190 box5674_4_gram73_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x605265a1a691603151905120619750977196a1769076607395a2 box5674_4_gram73_run8_eq (box5674_4_gram73_run16_eq))

def box5674_4_gram73 : Tree 12 := .close 21 0x605265a1a691603151905120619750977196a1769076607395a250a2a192a092a6917691a29192612190
private theorem box5674_4_gram73_checked : box5674_4_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram72_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram73_run (by decide +kernel)

private def box5674_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram72_right.bind (run row5674Orientation.signs 8 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b263926132612190b396b932a2919261219043914091))).map Grid.toRows)
private def box5674_4_gram74_run0 : Option (Grid 12) := box5674_4_gram74_run0Rows.map Grid.ofRows
private theorem box5674_4_gram74_run0_eq : (box5674_4_gram72_right.bind (run row5674Orientation.signs 8 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b263926132612190b396b932a2919261219043914091)) = box5674_4_gram74_run0 := by decide +kernel

private def box5674_4_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram74_run0.bind (run row5674Orientation.signs 8 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b26392613261))).map Grid.toRows)
private def box5674_4_gram74_run8 : Option (Grid 12) := box5674_4_gram74_run8Rows.map Grid.ofRows
private theorem box5674_4_gram74_run8_eq : (box5674_4_gram74_run0.bind (run row5674Orientation.signs 8 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b26392613261)) = box5674_4_gram74_run8 := by decide +kernel

private def box5674_4_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram74_run8.bind (run row5674Orientation.signs 8 0xb073b062b796b396b932b26395a2a297b39672a5))).map Grid.toRows)
private def box5674_4_gram74_run16 : Option (Grid 12) := box5674_4_gram74_run16Rows.map Grid.ofRows
private theorem box5674_4_gram74_run16_eq : (box5674_4_gram74_run8.bind (run row5674Orientation.signs 8 0xb073b062b796b396b932b26395a2a297b39672a5)) = box5674_4_gram74_run16 := by decide +kernel

private def box5674_4_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram74_run16.bind (run row5674Orientation.signs 2 0xb073b062))).map Grid.toRows)
private def box5674_4_gram74_run24 : Option (Grid 12) := box5674_4_gram74_run24Rows.map Grid.ofRows
private theorem box5674_4_gram74_run24_eq : (box5674_4_gram74_run16.bind (run row5674Orientation.signs 2 0xb073b062)) = box5674_4_gram74_run24 := by decide +kernel

private theorem box5674_4_gram74_run : box5674_4_gram72_right.bind (run row5674Orientation.signs 26 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b263926132612190b396b932a2919261219043914091) = box5674_4_gram74_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b263926132612190b396b932a2919261219043914091 box5674_4_gram74_run0_eq (run_from_eq row5674Orientation.signs 8 10 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b26392613261 box5674_4_gram74_run8_eq (run_from_eq row5674Orientation.signs 8 2 0xb073b062b796b396b932b26395a2a297b39672a5 box5674_4_gram74_run16_eq (box5674_4_gram74_run24_eq)))

private def box5674_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram74_run24 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5674_4_gram74_left : Option (Grid 12) := box5674_4_gram74_leftRows.map Grid.ofRows
private theorem box5674_4_gram74_left_eq : splitChild? row5674Orientation.signs box5674_4_gram74_run24 0 0 3 9 (-148207702413161) false = box5674_4_gram74_left := by decide +kernel

private def box5674_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram74_run24 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5674_4_gram74_right : Option (Grid 12) := box5674_4_gram74_rightRows.map Grid.ofRows
private theorem box5674_4_gram74_right_eq : splitChild? row5674Orientation.signs box5674_4_gram74_run24 0 0 3 9 (-148207702413161) true = box5674_4_gram74_right := by decide +kernel

private def box5674_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram74_left.bind (run row5674Orientation.signs 8 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190b43074b8b7967693907390634391b430))).map Grid.toRows)
private def box5674_4_gram75_run0 : Option (Grid 12) := box5674_4_gram75_run0Rows.map Grid.ofRows
private theorem box5674_4_gram75_run0_eq : (box5674_4_gram74_left.bind (run row5674Orientation.signs 8 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190b43074b8b7967693907390634391b430)) = box5674_4_gram75_run0 := by decide +kernel

private def box5674_4_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram75_run0.bind (run row5674Orientation.signs 8 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190))).map Grid.toRows)
private def box5674_4_gram75_run8 : Option (Grid 12) := box5674_4_gram75_run8Rows.map Grid.ofRows
private theorem box5674_4_gram75_run8_eq : (box5674_4_gram75_run0.bind (run row5674Orientation.signs 8 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190)) = box5674_4_gram75_run8 := by decide +kernel

private def box5674_4_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram75_run8.bind (run row5674Orientation.signs 7 0x92b1b9612190927072a5a295b184))).map Grid.toRows)
private def box5674_4_gram75_run16 : Option (Grid 12) := box5674_4_gram75_run16Rows.map Grid.ofRows
private theorem box5674_4_gram75_run16_eq : (box5674_4_gram75_run8.bind (run row5674Orientation.signs 7 0x92b1b9612190927072a5a295b184)) = box5674_4_gram75_run16 := by decide +kernel

private theorem box5674_4_gram75_run : box5674_4_gram74_left.bind (run row5674Orientation.signs 23 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190b43074b8b7967693907390634391b430) = box5674_4_gram75_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190b43074b8b7967693907390634391b430 box5674_4_gram75_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190 box5674_4_gram75_run8_eq (box5674_4_gram75_run16_eq))

def box5674_4_gram75 : Tree 12 := .close 23 0x92b1b9612190927072a5a295b184817495a2b162a2919261759074902190b43074b8b7967693907390634391b430
private theorem box5674_4_gram75_checked : box5674_4_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram74_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram75_run (by decide +kernel)

private def box5674_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram74_right.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397b796b39632967693b2939063b932b430))).map Grid.toRows)
private def box5674_4_gram76_run0 : Option (Grid 12) := box5674_4_gram76_run0Rows.map Grid.ofRows
private theorem box5674_4_gram76_run0_eq : (box5674_4_gram74_right.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397b796b39632967693b2939063b932b430)) = box5674_4_gram76_run0 := by decide +kernel

private def box5674_4_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram76_run0.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397))).map Grid.toRows)
private def box5674_4_gram76_run8 : Option (Grid 12) := box5674_4_gram76_run8Rows.map Grid.ofRows
private theorem box5674_4_gram76_run8_eq : (box5674_4_gram76_run0.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397)) = box5674_4_gram76_run8 := by decide +kernel

private def box5674_4_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram76_run8.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a2914291))).map Grid.toRows)
private def box5674_4_gram76_run16 : Option (Grid 12) := box5674_4_gram76_run16Rows.map Grid.ofRows
private theorem box5674_4_gram76_run16_eq : (box5674_4_gram76_run8.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a2914291)) = box5674_4_gram76_run16 := by decide +kernel

private def box5674_4_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram76_run16.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5))).map Grid.toRows)
private def box5674_4_gram76_run24 : Option (Grid 12) := box5674_4_gram76_run24Rows.map Grid.ofRows
private theorem box5674_4_gram76_run24_eq : (box5674_4_gram76_run16.bind (run row5674Orientation.signs 8 0x62b1b261b2312130321032a7a29772a5)) = box5674_4_gram76_run24 := by decide +kernel

private theorem box5674_4_gram76_run : box5674_4_gram74_right.bind (run row5674Orientation.signs 32 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397b796b39632967693b2939063b932b430) = box5674_4_gram76_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397b796b39632967693b2939063b932b430 box5674_4_gram76_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397 box5674_4_gram76_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a2914291 box5674_4_gram76_run16_eq (box5674_4_gram76_run24_eq)))

def box5674_4_gram76 : Tree 12 := .close 32 0x62b1b261b2312130321032a7a29772a5a295b184817495a2b162b432a291429192617590749072904290219074b8a397b796b39632967693b2939063b932b430
private theorem box5674_4_gram76_checked : box5674_4_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram74_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram76_run (by decide +kernel)

def box5674_4_gram74 : Tree 12 := .split 26 0xb073b062b796b396b932b26395a2a297b39672a5a29595a2b93272903210b263926132612190b396b932a2919261219043914091 3 9 (-148207702413161) box5674_4_gram75 box5674_4_gram76
private theorem box5674_4_gram74_checked : box5674_4_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram72_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram74_run box5674_4_gram74_left_eq box5674_4_gram74_right_eq box5674_4_gram75_checked box5674_4_gram76_checked

def box5674_4_gram72 : Tree 12 := .split 13 0xa29595a2a291a097a173a0635062a697a3976097719676939073 1 9 (39840235925652) box5674_4_gram73 box5674_4_gram74
private theorem box5674_4_gram72_checked : box5674_4_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram66_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram72_run box5674_4_gram72_left_eq box5674_4_gram72_right_eq box5674_4_gram73_checked box5674_4_gram74_checked

def box5674_4_gram66 : Tree 12 := .split 3 0x719676939063 7 9 (-88303735957386) box5674_4_gram67 box5674_4_gram72
private theorem box5674_4_gram66_checked : box5674_4_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram62_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram66_run box5674_4_gram66_left_eq box5674_4_gram66_right_eq box5674_4_gram67_checked box5674_4_gram72_checked

def box5674_4_gram62 : Tree 12 := .split 0 0x0 3 9 (-167350155833166) box5674_4_gram63 box5674_4_gram66
private theorem box5674_4_gram62_checked : box5674_4_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram61_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram62_run box5674_4_gram62_left_eq box5674_4_gram62_right_eq box5674_4_gram63_checked box5674_4_gram66_checked

private theorem box5674_4_gram77_run : box5674_4_gram61_right.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram61_right :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram61_right

private def box5674_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram61_right 0 0 3 9 (-158512719527784) false).map Grid.toRows)
private def box5674_4_gram77_left : Option (Grid 12) := box5674_4_gram77_leftRows.map Grid.ofRows
private theorem box5674_4_gram77_left_eq : splitChild? row5674Orientation.signs box5674_4_gram61_right 0 0 3 9 (-158512719527784) false = box5674_4_gram77_left := by decide +kernel

private def box5674_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram61_right 0 0 3 9 (-158512719527784) true).map Grid.toRows)
private def box5674_4_gram77_right : Option (Grid 12) := box5674_4_gram77_rightRows.map Grid.ofRows
private theorem box5674_4_gram77_right_eq : splitChild? row5674Orientation.signs box5674_4_gram61_right 0 0 3 9 (-158512719527784) true = box5674_4_gram77_right := by decide +kernel

private def box5674_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram77_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram78_run0 : Option (Grid 12) := box5674_4_gram78_run0Rows.map Grid.ofRows
private theorem box5674_4_gram78_run0_eq : (box5674_4_gram77_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram78_run0 := by decide +kernel

private theorem box5674_4_gram78_run : box5674_4_gram77_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram78_run0 :=
  box5674_4_gram78_run0_eq

def box5674_4_gram78 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram78_checked : box5674_4_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram78_run (by decide +kernel)

private def box5674_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram77_right.bind (run row5674Orientation.signs 7 0xb396b932b263b396b932b2939063))).map Grid.toRows)
private def box5674_4_gram79_run0 : Option (Grid 12) := box5674_4_gram79_run0Rows.map Grid.ofRows
private theorem box5674_4_gram79_run0_eq : (box5674_4_gram77_right.bind (run row5674Orientation.signs 7 0xb396b932b263b396b932b2939063)) = box5674_4_gram79_run0 := by decide +kernel

private theorem box5674_4_gram79_run : box5674_4_gram77_right.bind (run row5674Orientation.signs 7 0xb396b932b263b396b932b2939063) = box5674_4_gram79_run0 :=
  box5674_4_gram79_run0_eq

private def box5674_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram79_run0 0 0 7 9 (-88303735957386) false).map Grid.toRows)
private def box5674_4_gram79_left : Option (Grid 12) := box5674_4_gram79_leftRows.map Grid.ofRows
private theorem box5674_4_gram79_left_eq : splitChild? row5674Orientation.signs box5674_4_gram79_run0 0 0 7 9 (-88303735957386) false = box5674_4_gram79_left := by decide +kernel

private def box5674_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram79_run0 0 0 7 9 (-88303735957386) true).map Grid.toRows)
private def box5674_4_gram79_right : Option (Grid 12) := box5674_4_gram79_rightRows.map Grid.ofRows
private theorem box5674_4_gram79_right_eq : splitChild? row5674Orientation.signs box5674_4_gram79_run0 0 0 7 9 (-88303735957386) true = box5674_4_gram79_right := by decide +kernel

private def box5674_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram79_left.bind (run row5674Orientation.signs 3 0x7163a3977693))).map Grid.toRows)
private def box5674_4_gram80_run0 : Option (Grid 12) := box5674_4_gram80_run0Rows.map Grid.ofRows
private theorem box5674_4_gram80_run0_eq : (box5674_4_gram79_left.bind (run row5674Orientation.signs 3 0x7163a3977693)) = box5674_4_gram80_run0 := by decide +kernel

private theorem box5674_4_gram80_run : box5674_4_gram79_left.bind (run row5674Orientation.signs 3 0x7163a3977693) = box5674_4_gram80_run0 :=
  box5674_4_gram80_run0_eq

private def box5674_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram80_run0 0 0 3 9 (-143788984260470) false).map Grid.toRows)
private def box5674_4_gram80_left : Option (Grid 12) := box5674_4_gram80_leftRows.map Grid.ofRows
private theorem box5674_4_gram80_left_eq : splitChild? row5674Orientation.signs box5674_4_gram80_run0 0 0 3 9 (-143788984260470) false = box5674_4_gram80_left := by decide +kernel

private def box5674_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram80_run0 0 0 3 9 (-143788984260470) true).map Grid.toRows)
private def box5674_4_gram80_right : Option (Grid 12) := box5674_4_gram80_rightRows.map Grid.ofRows
private theorem box5674_4_gram80_right_eq : splitChild? row5674Orientation.signs box5674_4_gram80_run0 0 0 3 9 (-143788984260470) true = box5674_4_gram80_right := by decide +kernel

private def box5674_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram80_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram81_run0 : Option (Grid 12) := box5674_4_gram81_run0Rows.map Grid.ofRows
private theorem box5674_4_gram81_run0_eq : (box5674_4_gram80_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram81_run0 := by decide +kernel

private theorem box5674_4_gram81_run : box5674_4_gram80_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram81_run0 :=
  box5674_4_gram81_run0_eq

def box5674_4_gram81 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram81_checked : box5674_4_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram81_run (by decide +kernel)

private def box5674_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram80_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a29395a2506260323210a295a29395a290312130a3973296a29391739063))).map Grid.toRows)
private def box5674_4_gram82_run0 : Option (Grid 12) := box5674_4_gram82_run0Rows.map Grid.ofRows
private theorem box5674_4_gram82_run0_eq : (box5674_4_gram80_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a29395a2506260323210a295a29395a290312130a3973296a29391739063)) = box5674_4_gram82_run0 := by decide +kernel

private def box5674_4_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram82_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a29395a2506260323210a295a293))).map Grid.toRows)
private def box5674_4_gram82_run8 : Option (Grid 12) := box5674_4_gram82_run8Rows.map Grid.ofRows
private theorem box5674_4_gram82_run8_eq : (box5674_4_gram82_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a29395a2506260323210a295a293)) = box5674_4_gram82_run8 := by decide +kernel

private def box5674_4_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram82_run8.bind (run row5674Orientation.signs 4 0x72a5a295729395a2))).map Grid.toRows)
private def box5674_4_gram82_run16 : Option (Grid 12) := box5674_4_gram82_run16Rows.map Grid.ofRows
private theorem box5674_4_gram82_run16_eq : (box5674_4_gram82_run8.bind (run row5674Orientation.signs 4 0x72a5a295729395a2)) = box5674_4_gram82_run16 := by decide +kernel

private theorem box5674_4_gram82_run : box5674_4_gram80_right.bind (run row5674Orientation.signs 20 0x72a5a295729395a27590a29395a2506260323210a295a29395a290312130a3973296a29391739063) = box5674_4_gram82_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x72a5a295729395a27590a29395a2506260323210a295a29395a290312130a3973296a29391739063 box5674_4_gram82_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5a295729395a27590a29395a2506260323210a295a293 box5674_4_gram82_run8_eq (box5674_4_gram82_run16_eq))

def box5674_4_gram82 : Tree 12 := .close 20 0x72a5a295729395a27590a29395a2506260323210a295a29395a290312130a3973296a29391739063
private theorem box5674_4_gram82_checked : box5674_4_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram82_run (by decide +kernel)

def box5674_4_gram80 : Tree 12 := .split 3 0x7163a3977693 3 9 (-143788984260470) box5674_4_gram81 box5674_4_gram82
private theorem box5674_4_gram80_checked : box5674_4_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram79_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram80_run box5674_4_gram80_left_eq box5674_4_gram80_right_eq box5674_4_gram81_checked box5674_4_gram82_checked

private def box5674_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram79_right.bind (run row5674Orientation.signs 8 0x90414097907474b87490b430b073b06243914091b796769391739073b263))).map Grid.toRows)
private def box5674_4_gram83_run0 : Option (Grid 12) := box5674_4_gram83_run0Rows.map Grid.ofRows
private theorem box5674_4_gram83_run0_eq : (box5674_4_gram79_right.bind (run row5674Orientation.signs 8 0x90414097907474b87490b430b073b06243914091b796769391739073b263)) = box5674_4_gram83_run0 := by decide +kernel

private def box5674_4_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram83_run0.bind (run row5674Orientation.signs 7 0x90414097907474b87490b430b073))).map Grid.toRows)
private def box5674_4_gram83_run8 : Option (Grid 12) := box5674_4_gram83_run8Rows.map Grid.ofRows
private theorem box5674_4_gram83_run8_eq : (box5674_4_gram83_run0.bind (run row5674Orientation.signs 7 0x90414097907474b87490b430b073)) = box5674_4_gram83_run8 := by decide +kernel

private theorem box5674_4_gram83_run : box5674_4_gram79_right.bind (run row5674Orientation.signs 15 0x90414097907474b87490b430b073b06243914091b796769391739073b263) = box5674_4_gram83_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x90414097907474b87490b430b073b06243914091b796769391739073b263 box5674_4_gram83_run0_eq (box5674_4_gram83_run8_eq)

def box5674_4_gram83 : Tree 12 := .close 15 0x90414097907474b87490b430b073b06243914091b796769391739073b263
private theorem box5674_4_gram83_checked : box5674_4_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram79_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram83_run (by decide +kernel)

def box5674_4_gram79 : Tree 12 := .split 7 0xb396b932b263b396b932b2939063 7 9 (-88303735957386) box5674_4_gram80 box5674_4_gram83
private theorem box5674_4_gram79_checked : box5674_4_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram77_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram79_run box5674_4_gram79_left_eq box5674_4_gram79_right_eq box5674_4_gram80_checked box5674_4_gram83_checked

def box5674_4_gram77 : Tree 12 := .split 0 0x0 3 9 (-158512719527784) box5674_4_gram78 box5674_4_gram79
private theorem box5674_4_gram77_checked : box5674_4_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram61_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram77_run box5674_4_gram77_left_eq box5674_4_gram77_right_eq box5674_4_gram78_checked box5674_4_gram79_checked

def box5674_4_gram61 : Tree 12 := .split 0 0x0 1 9 (61775531923395) box5674_4_gram62 box5674_4_gram77
private theorem box5674_4_gram61_checked : box5674_4_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram60_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram61_run box5674_4_gram61_left_eq box5674_4_gram61_right_eq box5674_4_gram62_checked box5674_4_gram77_checked

private def box5674_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram60_right.bind (run row5674Orientation.signs 8 0x93767693a173a3979376769390737192))).map Grid.toRows)
private def box5674_4_gram84_run0 : Option (Grid 12) := box5674_4_gram84_run0Rows.map Grid.ofRows
private theorem box5674_4_gram84_run0_eq : (box5674_4_gram60_right.bind (run row5674Orientation.signs 8 0x93767693a173a3979376769390737192)) = box5674_4_gram84_run0 := by decide +kernel

private theorem box5674_4_gram84_run : box5674_4_gram60_right.bind (run row5674Orientation.signs 8 0x93767693a173a3979376769390737192) = box5674_4_gram84_run0 :=
  box5674_4_gram84_run0_eq

private def box5674_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram84_run0 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5674_4_gram84_left : Option (Grid 12) := box5674_4_gram84_leftRows.map Grid.ofRows
private theorem box5674_4_gram84_left_eq : splitChild? row5674Orientation.signs box5674_4_gram84_run0 0 0 1 9 (61775531923395) false = box5674_4_gram84_left := by decide +kernel

private def box5674_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram84_run0 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5674_4_gram84_right : Option (Grid 12) := box5674_4_gram84_rightRows.map Grid.ofRows
private theorem box5674_4_gram84_right_eq : splitChild? row5674Orientation.signs box5674_4_gram84_run0 0 0 1 9 (61775531923395) true = box5674_4_gram84_right := by decide +kernel

private def box5674_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram84_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291))).map Grid.toRows)
private def box5674_4_gram85_run0 : Option (Grid 12) := box5674_4_gram85_run0Rows.map Grid.ofRows
private theorem box5674_4_gram85_run0_eq : (box5674_4_gram84_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291)) = box5674_4_gram85_run0 := by decide +kernel

private def box5674_4_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram85_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076))).map Grid.toRows)
private def box5674_4_gram85_run8 : Option (Grid 12) := box5674_4_gram85_run8Rows.map Grid.ofRows
private theorem box5674_4_gram85_run8_eq : (box5674_4_gram85_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076)) = box5674_4_gram85_run8 := by decide +kernel

private def box5674_4_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram85_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a291))).map Grid.toRows)
private def box5674_4_gram85_run16 : Option (Grid 12) := box5674_4_gram85_run16Rows.map Grid.ofRows
private theorem box5674_4_gram85_run16_eq : (box5674_4_gram85_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a291)) = box5674_4_gram85_run16 := by decide +kernel

private def box5674_4_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram85_run16.bind (run row5674Orientation.signs 7 0x72a5a29595a2a291926175907290))).map Grid.toRows)
private def box5674_4_gram85_run24 : Option (Grid 12) := box5674_4_gram85_run24Rows.map Grid.ofRows
private theorem box5674_4_gram85_run24_eq : (box5674_4_gram85_run16.bind (run row5674Orientation.signs 7 0x72a5a29595a2a291926175907290)) = box5674_4_gram85_run24 := by decide +kernel

private theorem box5674_4_gram85_run : box5674_4_gram84_left.bind (run row5674Orientation.signs 31 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291) = box5674_4_gram85_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291 box5674_4_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076 box5674_4_gram85_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a291 box5674_4_gram85_run16_eq (box5674_4_gram85_run24_eq)))

def box5674_4_gram85 : Tree 12 := .close 31 0x72a5a29595a2a291926175907290219061977196a17695a25062a691a29197619261219065a7a697619791769076a295607395a27691976171967693a291
private theorem box5674_4_gram85_checked : box5674_4_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram84_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram85_run (by decide +kernel)

private def box5674_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram84_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_4_gram86_run0 : Option (Grid 12) := box5674_4_gram86_run0Rows.map Grid.ofRows
private theorem box5674_4_gram86_run0_eq : (box5674_4_gram84_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_4_gram86_run0 := by decide +kernel

private theorem box5674_4_gram86_run : box5674_4_gram84_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_4_gram86_run0 :=
  box5674_4_gram86_run0_eq

private def box5674_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram86_run0 0 0 3 9 (-158512719527784) false).map Grid.toRows)
private def box5674_4_gram86_left : Option (Grid 12) := box5674_4_gram86_leftRows.map Grid.ofRows
private theorem box5674_4_gram86_left_eq : splitChild? row5674Orientation.signs box5674_4_gram86_run0 0 0 3 9 (-158512719527784) false = box5674_4_gram86_left := by decide +kernel

private def box5674_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram86_run0 0 0 3 9 (-158512719527784) true).map Grid.toRows)
private def box5674_4_gram86_right : Option (Grid 12) := box5674_4_gram86_rightRows.map Grid.ofRows
private theorem box5674_4_gram86_right_eq : splitChild? row5674Orientation.signs box5674_4_gram86_run0 0 0 3 9 (-158512719527784) true = box5674_4_gram86_right := by decide +kernel

private def box5674_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram86_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram87_run0 : Option (Grid 12) := box5674_4_gram87_run0Rows.map Grid.ofRows
private theorem box5674_4_gram87_run0_eq : (box5674_4_gram86_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram87_run0 := by decide +kernel

private theorem box5674_4_gram87_run : box5674_4_gram86_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram87_run0 :=
  box5674_4_gram87_run0_eq

def box5674_4_gram87 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram87_checked : box5674_4_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram86_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram87_run (by decide +kernel)

private def box5674_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram86_right.bind (run row5674Orientation.signs 8 0x709474b8b796b430b073b062b9324091b796b3967693b2939063b932))).map Grid.toRows)
private def box5674_4_gram88_run0 : Option (Grid 12) := box5674_4_gram88_run0Rows.map Grid.ofRows
private theorem box5674_4_gram88_run0_eq : (box5674_4_gram86_right.bind (run row5674Orientation.signs 8 0x709474b8b796b430b073b062b9324091b796b3967693b2939063b932)) = box5674_4_gram88_run0 := by decide +kernel

private def box5674_4_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram88_run0.bind (run row5674Orientation.signs 6 0x709474b8b796b430b073b062))).map Grid.toRows)
private def box5674_4_gram88_run8 : Option (Grid 12) := box5674_4_gram88_run8Rows.map Grid.ofRows
private theorem box5674_4_gram88_run8_eq : (box5674_4_gram88_run0.bind (run row5674Orientation.signs 6 0x709474b8b796b430b073b062)) = box5674_4_gram88_run8 := by decide +kernel

private theorem box5674_4_gram88_run : box5674_4_gram86_right.bind (run row5674Orientation.signs 14 0x709474b8b796b430b073b062b9324091b796b3967693b2939063b932) = box5674_4_gram88_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x709474b8b796b430b073b062b9324091b796b3967693b2939063b932 box5674_4_gram88_run0_eq (box5674_4_gram88_run8_eq)

def box5674_4_gram88 : Tree 12 := .close 14 0x709474b8b796b430b073b062b9324091b796b3967693b2939063b932
private theorem box5674_4_gram88_checked : box5674_4_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram88_run (by decide +kernel)

def box5674_4_gram86 : Tree 12 := .split 1 0x4391 3 9 (-158512719527784) box5674_4_gram87 box5674_4_gram88
private theorem box5674_4_gram86_checked : box5674_4_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram84_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram86_run box5674_4_gram86_left_eq box5674_4_gram86_right_eq box5674_4_gram87_checked box5674_4_gram88_checked

def box5674_4_gram84 : Tree 12 := .split 8 0x93767693a173a3979376769390737192 1 9 (61775531923395) box5674_4_gram85 box5674_4_gram86
private theorem box5674_4_gram84_checked : box5674_4_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram60_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram84_run box5674_4_gram84_left_eq box5674_4_gram84_right_eq box5674_4_gram85_checked box5674_4_gram86_checked

def box5674_4_gram60 : Tree 12 := .split 1 0x9073 7 9 (-64837470614227) box5674_4_gram61 box5674_4_gram84
private theorem box5674_4_gram60_checked : box5674_4_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram60_run box5674_4_gram60_left_eq box5674_4_gram60_right_eq box5674_4_gram61_checked box5674_4_gram84_checked

private def box5674_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram59_right.bind (run row5674Orientation.signs 8 0xb29391326032321072a5a29521305320321095b65062b932603293212130321021303296))).map Grid.toRows)
private def box5674_4_gram89_run0 : Option (Grid 12) := box5674_4_gram89_run0Rows.map Grid.ofRows
private theorem box5674_4_gram89_run0_eq : (box5674_4_gram59_right.bind (run row5674Orientation.signs 8 0xb29391326032321072a5a29521305320321095b65062b932603293212130321021303296)) = box5674_4_gram89_run0 := by decide +kernel

private def box5674_4_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram89_run0.bind (run row5674Orientation.signs 8 0xb29391326032321072a5a29521305320321095b6))).map Grid.toRows)
private def box5674_4_gram89_run8 : Option (Grid 12) := box5674_4_gram89_run8Rows.map Grid.ofRows
private theorem box5674_4_gram89_run8_eq : (box5674_4_gram89_run0.bind (run row5674Orientation.signs 8 0xb29391326032321072a5a29521305320321095b6)) = box5674_4_gram89_run8 := by decide +kernel

private def box5674_4_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram89_run8.bind (run row5674Orientation.signs 2 0xb2939132))).map Grid.toRows)
private def box5674_4_gram89_run16 : Option (Grid 12) := box5674_4_gram89_run16Rows.map Grid.ofRows
private theorem box5674_4_gram89_run16_eq : (box5674_4_gram89_run8.bind (run row5674Orientation.signs 2 0xb2939132)) = box5674_4_gram89_run16 := by decide +kernel

private theorem box5674_4_gram89_run : box5674_4_gram59_right.bind (run row5674Orientation.signs 18 0xb29391326032321072a5a29521305320321095b65062b932603293212130321021303296) = box5674_4_gram89_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb29391326032321072a5a29521305320321095b65062b932603293212130321021303296 box5674_4_gram89_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb29391326032321072a5a29521305320321095b6 box5674_4_gram89_run8_eq (box5674_4_gram89_run16_eq))

private def box5674_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram89_run16 0 0 7 9 (-64837470614227) false).map Grid.toRows)
private def box5674_4_gram89_left : Option (Grid 12) := box5674_4_gram89_leftRows.map Grid.ofRows
private theorem box5674_4_gram89_left_eq : splitChild? row5674Orientation.signs box5674_4_gram89_run16 0 0 7 9 (-64837470614227) false = box5674_4_gram89_left := by decide +kernel

private def box5674_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram89_run16 0 0 7 9 (-64837470614227) true).map Grid.toRows)
private def box5674_4_gram89_right : Option (Grid 12) := box5674_4_gram89_rightRows.map Grid.ofRows
private theorem box5674_4_gram89_right_eq : splitChild? row5674Orientation.signs box5674_4_gram89_run16 0 0 7 9 (-64837470614227) true = box5674_4_gram89_right := by decide +kernel

private theorem box5674_4_gram90_run : box5674_4_gram89_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram89_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram89_left

private def box5674_4_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram89_left 0 0 1 9 (71267569571142) false).map Grid.toRows)
private def box5674_4_gram90_left : Option (Grid 12) := box5674_4_gram90_leftRows.map Grid.ofRows
private theorem box5674_4_gram90_left_eq : splitChild? row5674Orientation.signs box5674_4_gram89_left 0 0 1 9 (71267569571142) false = box5674_4_gram90_left := by decide +kernel

private def box5674_4_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram89_left 0 0 1 9 (71267569571142) true).map Grid.toRows)
private def box5674_4_gram90_right : Option (Grid 12) := box5674_4_gram90_rightRows.map Grid.ofRows
private theorem box5674_4_gram90_right_eq : splitChild? row5674Orientation.signs box5674_4_gram89_left 0 0 1 9 (71267569571142) true = box5674_4_gram90_right := by decide +kernel

private def box5674_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram90_left.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a39795b6b2937293917390637192b9329321))).map Grid.toRows)
private def box5674_4_gram91_run0 : Option (Grid 12) := box5674_4_gram91_run0Rows.map Grid.ofRows
private theorem box5674_4_gram91_run0_eq : (box5674_4_gram90_left.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a39795b6b2937293917390637192b9329321)) = box5674_4_gram91_run0 := by decide +kernel

private def box5674_4_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram91_run0.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a397))).map Grid.toRows)
private def box5674_4_gram91_run8 : Option (Grid 12) := box5674_4_gram91_run8Rows.map Grid.ofRows
private theorem box5674_4_gram91_run8_eq : (box5674_4_gram91_run0.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a397)) = box5674_4_gram91_run8 := by decide +kernel

private def box5674_4_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram91_run8.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759053a7a29795b6))).map Grid.toRows)
private def box5674_4_gram91_run16 : Option (Grid 12) := box5674_4_gram91_run16Rows.map Grid.ofRows
private theorem box5674_4_gram91_run16_eq : (box5674_4_gram91_run8.bind (run row5674Orientation.signs 8 0x973293212130329772a5a29595b3759053a7a29795b6)) = box5674_4_gram91_run16 := by decide +kernel

private def box5674_4_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram91_run16.bind (run row5674Orientation.signs 3 0x973293212130))).map Grid.toRows)
private def box5674_4_gram91_run24 : Option (Grid 12) := box5674_4_gram91_run24Rows.map Grid.ofRows
private theorem box5674_4_gram91_run24_eq : (box5674_4_gram91_run16.bind (run row5674Orientation.signs 3 0x973293212130)) = box5674_4_gram91_run24 := by decide +kernel

private theorem box5674_4_gram91_run : box5674_4_gram90_left.bind (run row5674Orientation.signs 27 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a39795b6b2937293917390637192b9329321) = box5674_4_gram91_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a39795b6b2937293917390637192b9329321 box5674_4_gram91_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a397 box5674_4_gram91_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x973293212130329772a5a29595b3759053a7a29795b6 box5674_4_gram91_run16_eq (box5674_4_gram91_run24_eq)))

def box5674_4_gram91 : Tree 12 := .close 27 0x973293212130329772a5a29595b3759053a7a29795b6b39672a5a295a293b93290317590a39795b6b2937293917390637192b9329321
private theorem box5674_4_gram91_checked : box5674_4_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram90_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram91_run (by decide +kernel)

private theorem box5674_4_gram92_run : box5674_4_gram90_right.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram90_right :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram90_right

private def box5674_4_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram90_right 0 0 3 9 (-99089299261972) false).map Grid.toRows)
private def box5674_4_gram92_left : Option (Grid 12) := box5674_4_gram92_leftRows.map Grid.ofRows
private theorem box5674_4_gram92_left_eq : splitChild? row5674Orientation.signs box5674_4_gram90_right 0 0 3 9 (-99089299261972) false = box5674_4_gram92_left := by decide +kernel

private def box5674_4_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram90_right 0 0 3 9 (-99089299261972) true).map Grid.toRows)
private def box5674_4_gram92_right : Option (Grid 12) := box5674_4_gram92_rightRows.map Grid.ofRows
private theorem box5674_4_gram92_right_eq : splitChild? row5674Orientation.signs box5674_4_gram90_right 0 0 3 9 (-99089299261972) true = box5674_4_gram92_right := by decide +kernel

private def box5674_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram92_left.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590a39795b6b396b29372939063b9324391))).map Grid.toRows)
private def box5674_4_gram93_run0 : Option (Grid 12) := box5674_4_gram93_run0Rows.map Grid.ofRows
private theorem box5674_4_gram93_run0_eq : (box5674_4_gram92_left.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590a39795b6b396b29372939063b9324391)) = box5674_4_gram93_run0 := by decide +kernel

private def box5674_4_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram93_run0.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590))).map Grid.toRows)
private def box5674_4_gram93_run8 : Option (Grid 12) := box5674_4_gram93_run8Rows.map Grid.ofRows
private theorem box5674_4_gram93_run8_eq : (box5674_4_gram93_run0.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590)) = box5674_4_gram93_run8 := by decide +kernel

private def box5674_4_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram93_run8.bind (run row5674Orientation.signs 5 0x72a5a2b3ba93759353b2))).map Grid.toRows)
private def box5674_4_gram93_run16 : Option (Grid 12) := box5674_4_gram93_run16Rows.map Grid.ofRows
private theorem box5674_4_gram93_run16_eq : (box5674_4_gram93_run8.bind (run row5674Orientation.signs 5 0x72a5a2b3ba93759353b2)) = box5674_4_gram93_run16 := by decide +kernel

private theorem box5674_4_gram93_run : box5674_4_gram92_left.bind (run row5674Orientation.signs 21 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590a39795b6b396b29372939063b9324391) = box5674_4_gram93_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590a39795b6b396b29372939063b9324391 box5674_4_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590 box5674_4_gram93_run8_eq (box5674_4_gram93_run16_eq))

def box5674_4_gram93 : Tree 12 := .close 21 0x72a5a2b3ba93759353b2b261b194b43053a7b162b06240917590a39795b6b396b29372939063b9324391
private theorem box5674_4_gram93_checked : box5674_4_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram92_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram93_run (by decide +kernel)

private def box5674_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram92_right.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b29321213053a7a39795b63296b2937293b932))).map Grid.toRows)
private def box5674_4_gram94_run0 : Option (Grid 12) := box5674_4_gram94_run0Rows.map Grid.ofRows
private theorem box5674_4_gram94_run0_eq : (box5674_4_gram92_right.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b29321213053a7a39795b63296b2937293b932)) = box5674_4_gram94_run0 := by decide +kernel

private def box5674_4_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram94_run0.bind (run row5674Orientation.signs 6 0x72a5a2b3ba93759353b29321))).map Grid.toRows)
private def box5674_4_gram94_run8 : Option (Grid 12) := box5674_4_gram94_run8Rows.map Grid.ofRows
private theorem box5674_4_gram94_run8_eq : (box5674_4_gram94_run0.bind (run row5674Orientation.signs 6 0x72a5a2b3ba93759353b29321)) = box5674_4_gram94_run8 := by decide +kernel

private theorem box5674_4_gram94_run : box5674_4_gram92_right.bind (run row5674Orientation.signs 14 0x72a5a2b3ba93759353b29321213053a7a39795b63296b2937293b932) = box5674_4_gram94_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x72a5a2b3ba93759353b29321213053a7a39795b63296b2937293b932 box5674_4_gram94_run0_eq (box5674_4_gram94_run8_eq)

def box5674_4_gram94 : Tree 12 := .close 14 0x72a5a2b3ba93759353b29321213053a7a39795b63296b2937293b932
private theorem box5674_4_gram94_checked : box5674_4_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram92_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram94_run (by decide +kernel)

def box5674_4_gram92 : Tree 12 := .split 0 0x0 3 9 (-99089299261972) box5674_4_gram93 box5674_4_gram94
private theorem box5674_4_gram92_checked : box5674_4_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram90_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram92_run box5674_4_gram92_left_eq box5674_4_gram92_right_eq box5674_4_gram93_checked box5674_4_gram94_checked

def box5674_4_gram90 : Tree 12 := .split 0 0x0 1 9 (71267569571142) box5674_4_gram91 box5674_4_gram92
private theorem box5674_4_gram90_checked : box5674_4_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram89_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram90_run box5674_4_gram90_left_eq box5674_4_gram90_right_eq box5674_4_gram91_checked box5674_4_gram92_checked

private theorem box5674_4_gram95_run : box5674_4_gram89_right.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram89_right :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram89_right

private def box5674_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram89_right 0 0 1 9 (71267569571142) false).map Grid.toRows)
private def box5674_4_gram95_left : Option (Grid 12) := box5674_4_gram95_leftRows.map Grid.ofRows
private theorem box5674_4_gram95_left_eq : splitChild? row5674Orientation.signs box5674_4_gram89_right 0 0 1 9 (71267569571142) false = box5674_4_gram95_left := by decide +kernel

private def box5674_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram89_right 0 0 1 9 (71267569571142) true).map Grid.toRows)
private def box5674_4_gram95_right : Option (Grid 12) := box5674_4_gram95_rightRows.map Grid.ofRows
private theorem box5674_4_gram95_right_eq : splitChild? row5674Orientation.signs box5674_4_gram89_right 0 0 1 9 (71267569571142) true = box5674_4_gram95_right := by decide +kernel

private def box5674_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram95_left.bind (run row5674Orientation.signs 8 0x907474b8b796b4966492b93242914091903174904290917376914091903171967693b29391739073906371929321))).map Grid.toRows)
private def box5674_4_gram96_run0 : Option (Grid 12) := box5674_4_gram96_run0Rows.map Grid.ofRows
private theorem box5674_4_gram96_run0_eq : (box5674_4_gram95_left.bind (run row5674Orientation.signs 8 0x907474b8b796b4966492b93242914091903174904290917376914091903171967693b29391739073906371929321)) = box5674_4_gram96_run0 := by decide +kernel

private def box5674_4_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram96_run0.bind (run row5674Orientation.signs 8 0x907474b8b796b4966492b932429140919031749042909173769140919031))).map Grid.toRows)
private def box5674_4_gram96_run8 : Option (Grid 12) := box5674_4_gram96_run8Rows.map Grid.ofRows
private theorem box5674_4_gram96_run8_eq : (box5674_4_gram96_run0.bind (run row5674Orientation.signs 8 0x907474b8b796b4966492b932429140919031749042909173769140919031)) = box5674_4_gram96_run8 := by decide +kernel

private def box5674_4_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram96_run8.bind (run row5674Orientation.signs 7 0x907474b8b796b4966492b9324291))).map Grid.toRows)
private def box5674_4_gram96_run16 : Option (Grid 12) := box5674_4_gram96_run16Rows.map Grid.ofRows
private theorem box5674_4_gram96_run16_eq : (box5674_4_gram96_run8.bind (run row5674Orientation.signs 7 0x907474b8b796b4966492b9324291)) = box5674_4_gram96_run16 := by decide +kernel

private theorem box5674_4_gram96_run : box5674_4_gram95_left.bind (run row5674Orientation.signs 23 0x907474b8b796b4966492b93242914091903174904290917376914091903171967693b29391739073906371929321) = box5674_4_gram96_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x907474b8b796b4966492b93242914091903174904290917376914091903171967693b29391739073906371929321 box5674_4_gram96_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x907474b8b796b4966492b932429140919031749042909173769140919031 box5674_4_gram96_run8_eq (box5674_4_gram96_run16_eq))

def box5674_4_gram96 : Tree 12 := .close 23 0x907474b8b796b4966492b93242914091903174904290917376914091903171967693b29391739073906371929321
private theorem box5674_4_gram96_checked : box5674_4_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram96_run (by decide +kernel)

private theorem box5674_4_gram97_run : box5674_4_gram95_right.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram95_right :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram95_right

private def box5674_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram95_right 0 0 3 9 (-99089299261972) false).map Grid.toRows)
private def box5674_4_gram97_left : Option (Grid 12) := box5674_4_gram97_leftRows.map Grid.ofRows
private theorem box5674_4_gram97_left_eq : splitChild? row5674Orientation.signs box5674_4_gram95_right 0 0 3 9 (-99089299261972) false = box5674_4_gram97_left := by decide +kernel

private def box5674_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram95_right 0 0 3 9 (-99089299261972) true).map Grid.toRows)
private def box5674_4_gram97_right : Option (Grid 12) := box5674_4_gram97_rightRows.map Grid.ofRows
private theorem box5674_4_gram97_right_eq : splitChild? row5674Orientation.signs box5674_4_gram95_right 0 0 3 9 (-99089299261972) true = box5674_4_gram97_right := by decide +kernel

private def box5674_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram97_left.bind (run row5674Orientation.signs 8 0x9074402174b8b49664924291749042904210b9324091b7967693b29390739063))).map Grid.toRows)
private def box5674_4_gram98_run0 : Option (Grid 12) := box5674_4_gram98_run0Rows.map Grid.ofRows
private theorem box5674_4_gram98_run0_eq : (box5674_4_gram97_left.bind (run row5674Orientation.signs 8 0x9074402174b8b49664924291749042904210b9324091b7967693b29390739063)) = box5674_4_gram98_run0 := by decide +kernel

private def box5674_4_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram98_run0.bind (run row5674Orientation.signs 8 0x9074402174b8b4966492429174904290))).map Grid.toRows)
private def box5674_4_gram98_run8 : Option (Grid 12) := box5674_4_gram98_run8Rows.map Grid.ofRows
private theorem box5674_4_gram98_run8_eq : (box5674_4_gram98_run0.bind (run row5674Orientation.signs 8 0x9074402174b8b4966492429174904290)) = box5674_4_gram98_run8 := by decide +kernel

private theorem box5674_4_gram98_run : box5674_4_gram97_left.bind (run row5674Orientation.signs 16 0x9074402174b8b49664924291749042904210b9324091b7967693b29390739063) = box5674_4_gram98_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x9074402174b8b49664924291749042904210b9324091b7967693b29390739063 box5674_4_gram98_run0_eq (box5674_4_gram98_run8_eq)

def box5674_4_gram98 : Tree 12 := .close 16 0x9074402174b8b49664924291749042904210b9324091b7967693b29390739063
private theorem box5674_4_gram98_checked : box5674_4_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram98_run (by decide +kernel)

private def box5674_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram97_right.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b0625062b9326032932121303296b2939263))).map Grid.toRows)
private def box5674_4_gram99_run0 : Option (Grid 12) := box5674_4_gram99_run0Rows.map Grid.ofRows
private theorem box5674_4_gram99_run0_eq : (box5674_4_gram97_right.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b0625062b9326032932121303296b2939263)) = box5674_4_gram99_run0 := by decide +kernel

private def box5674_4_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram99_run0.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b062))).map Grid.toRows)
private def box5674_4_gram99_run8 : Option (Grid 12) := box5674_4_gram99_run8Rows.map Grid.ofRows
private theorem box5674_4_gram99_run8_eq : (box5674_4_gram99_run0.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b062)) = box5674_4_gram99_run8 := by decide +kernel

private def box5674_4_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram99_run8.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b194))).map Grid.toRows)
private def box5674_4_gram99_run16 : Option (Grid 12) := box5674_4_gram99_run16Rows.map Grid.ofRows
private theorem box5674_4_gram99_run16_eq : (box5674_4_gram99_run8.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b194)) = box5674_4_gram99_run16 := by decide +kernel

private def box5674_4_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram99_run16.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b0))).map Grid.toRows)
private def box5674_4_gram99_run24 : Option (Grid 12) := box5674_4_gram99_run24Rows.map Grid.ofRows
private theorem box5674_4_gram99_run24_eq : (box5674_4_gram99_run16.bind (run row5674Orientation.signs 8 0x517351b271925362b16251626132652165b0)) = box5674_4_gram99_run24 := by decide +kernel

private def box5674_4_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram99_run24.bind (run row5674Orientation.signs 1 0x5173))).map Grid.toRows)
private def box5674_4_gram99_run32 : Option (Grid 12) := box5674_4_gram99_run32Rows.map Grid.ofRows
private theorem box5674_4_gram99_run32_eq : (box5674_4_gram99_run24.bind (run row5674Orientation.signs 1 0x5173)) = box5674_4_gram99_run32 := by decide +kernel

private theorem box5674_4_gram99_run : box5674_4_gram97_right.bind (run row5674Orientation.signs 33 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b0625062b9326032932121303296b2939263) = box5674_4_gram99_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b0625062b9326032932121303296b2939263 box5674_4_gram99_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b062 box5674_4_gram99_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b194 box5674_4_gram99_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x517351b271925362b16251626132652165b0 box5674_4_gram99_run24_eq (box5674_4_gram99_run32_eq))))

def box5674_4_gram99 : Tree 12 := .close 33 0x517351b271925362b16251626132652165b053b07590213051203210509795b6b19451b3b2939263906365b253b2b162b0625062b9326032932121303296b2939263
private theorem box5674_4_gram99_checked : box5674_4_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram99_run (by decide +kernel)

def box5674_4_gram97 : Tree 12 := .split 0 0x0 3 9 (-99089299261972) box5674_4_gram98 box5674_4_gram99
private theorem box5674_4_gram97_checked : box5674_4_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram95_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram97_run box5674_4_gram97_left_eq box5674_4_gram97_right_eq box5674_4_gram98_checked box5674_4_gram99_checked

def box5674_4_gram95 : Tree 12 := .split 0 0x0 1 9 (71267569571142) box5674_4_gram96 box5674_4_gram97
private theorem box5674_4_gram95_checked : box5674_4_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram89_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram95_run box5674_4_gram95_left_eq box5674_4_gram95_right_eq box5674_4_gram96_checked box5674_4_gram97_checked

def box5674_4_gram89 : Tree 12 := .split 18 0xb29391326032321072a5a29521305320321095b65062b932603293212130321021303296 7 9 (-64837470614227) box5674_4_gram90 box5674_4_gram95
private theorem box5674_4_gram89_checked : box5674_4_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram59_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram89_run box5674_4_gram89_left_eq box5674_4_gram89_right_eq box5674_4_gram90_checked box5674_4_gram95_checked

def box5674_4_gram59 : Tree 12 := .split 0 0x0 3 9 (-129065248993155) box5674_4_gram60 box5674_4_gram89
private theorem box5674_4_gram59_checked : box5674_4_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram59_run box5674_4_gram59_left_eq box5674_4_gram59_right_eq box5674_4_gram60_checked box5674_4_gram89_checked

private def box5674_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram58_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_4_gram100_run0 : Option (Grid 12) := box5674_4_gram100_run0Rows.map Grid.ofRows
private theorem box5674_4_gram100_run0_eq : (box5674_4_gram58_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_4_gram100_run0 := by decide +kernel

private theorem box5674_4_gram100_run : box5674_4_gram58_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_4_gram100_run0 :=
  box5674_4_gram100_run0_eq

private def box5674_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram100_run0 0 0 3 9 (-101260464675105) false).map Grid.toRows)
private def box5674_4_gram100_left : Option (Grid 12) := box5674_4_gram100_leftRows.map Grid.ofRows
private theorem box5674_4_gram100_left_eq : splitChild? row5674Orientation.signs box5674_4_gram100_run0 0 0 3 9 (-101260464675105) false = box5674_4_gram100_left := by decide +kernel

private def box5674_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram100_run0 0 0 3 9 (-101260464675105) true).map Grid.toRows)
private def box5674_4_gram100_right : Option (Grid 12) := box5674_4_gram100_rightRows.map Grid.ofRows
private theorem box5674_4_gram100_right_eq : splitChild? row5674Orientation.signs box5674_4_gram100_run0 0 0 3 9 (-101260464675105) true = box5674_4_gram100_right := by decide +kernel

private def box5674_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram100_left.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b2937193917393212130321032969173932121303296917393219173))).map Grid.toRows)
private def box5674_4_gram101_run0 : Option (Grid 12) := box5674_4_gram101_run0Rows.map Grid.ofRows
private theorem box5674_4_gram101_run0_eq : (box5674_4_gram100_left.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b2937193917393212130321032969173932121303296917393219173)) = box5674_4_gram101_run0 := by decide +kernel

private def box5674_4_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram101_run0.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b29371939173932121303210))).map Grid.toRows)
private def box5674_4_gram101_run8 : Option (Grid 12) := box5674_4_gram101_run8Rows.map Grid.ofRows
private theorem box5674_4_gram101_run8_eq : (box5674_4_gram101_run0.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b29371939173932121303210)) = box5674_4_gram101_run8 := by decide +kernel

private def box5674_4_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram101_run8.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b062439140919031932121303210329693212130))).map Grid.toRows)
private def box5674_4_gram101_run16 : Option (Grid 12) := box5674_4_gram101_run16Rows.map Grid.ofRows
private theorem box5674_4_gram101_run16_eq : (box5674_4_gram101_run8.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b062439140919031932121303210329693212130)) = box5674_4_gram101_run16 := by decide +kernel

private def box5674_4_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram101_run16.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b0624391))).map Grid.toRows)
private def box5674_4_gram101_run24 : Option (Grid 12) := box5674_4_gram101_run24Rows.map Grid.ofRows
private theorem box5674_4_gram101_run24_eq : (box5674_4_gram101_run16.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b0624391)) = box5674_4_gram101_run24 := by decide +kernel

private def box5674_4_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram101_run24.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321))).map Grid.toRows)
private def box5674_4_gram101_run32 : Option (Grid 12) := box5674_4_gram101_run32Rows.map Grid.ofRows
private theorem box5674_4_gram101_run32_eq : (box5674_4_gram101_run24.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321)) = box5674_4_gram101_run32 := by decide +kernel

private def box5674_4_gram101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram101_run32.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b094))).map Grid.toRows)
private def box5674_4_gram101_run40 : Option (Grid 12) := box5674_4_gram101_run40Rows.map Grid.ofRows
private theorem box5674_4_gram101_run40_eq : (box5674_4_gram101_run32.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b094)) = box5674_4_gram101_run40 := by decide +kernel

private def box5674_4_gram101_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram101_run40.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b931))).map Grid.toRows)
private def box5674_4_gram101_run48 : Option (Grid 12) := box5674_4_gram101_run48Rows.map Grid.ofRows
private theorem box5674_4_gram101_run48_eq : (box5674_4_gram101_run40.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b1949173b162b291b931)) = box5674_4_gram101_run48 := by decide +kernel

private def box5674_4_gram101_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram101_run48.bind (run row5674Orientation.signs 5 0xb194b941b921b4302130))).map Grid.toRows)
private def box5674_4_gram101_run56 : Option (Grid 12) := box5674_4_gram101_run56Rows.map Grid.ofRows
private theorem box5674_4_gram101_run56_eq : (box5674_4_gram101_run48.bind (run row5674Orientation.signs 5 0xb194b941b921b4302130)) = box5674_4_gram101_run56 := by decide +kernel

private theorem box5674_4_gram101_run : box5674_4_gram100_left.bind (run row5674Orientation.signs 61 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b2937193917393212130321032969173932121303296917393219173) = box5674_4_gram101_run56 :=
  run_from_eq row5674Orientation.signs 8 53 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b2937193917393212130321032969173932121303296917393219173 box5674_4_gram101_run0_eq (run_from_eq row5674Orientation.signs 8 45 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b29371939173932121303210 box5674_4_gram101_run8_eq (run_from_eq row5674Orientation.signs 8 37 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b062439140919031932121303210329693212130 box5674_4_gram101_run16_eq (run_from_eq row5674Orientation.signs 8 29 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b0624391 box5674_4_gram101_run24_eq (run_from_eq row5674Orientation.signs 8 21 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321 box5674_4_gram101_run32_eq (run_from_eq row5674Orientation.signs 8 13 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b094 box5674_4_gram101_run40_eq (run_from_eq row5674Orientation.signs 8 5 0xb194b941b921b43021303210b3963296b1949173b162b291b931 box5674_4_gram101_run48_eq (box5674_4_gram101_run56_eq)))))))

def box5674_4_gram101 : Tree 12 := .close 61 0xb194b941b921b43021303210b3963296b1949173b162b291b9319321b43021303210b3963296b194b0949173b162b062b9324391409190319321b430213032103296b2939173b06243914091903193212130321032969321213032103296b2937193917393212130321032969173932121303296917393219173
private theorem box5674_4_gram101_checked : box5674_4_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram101_run (by decide +kernel)

private def box5674_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram100_right.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b932613290326032409192612130321091629032902121303296))).map Grid.toRows)
private def box5674_4_gram102_run0 : Option (Grid 12) := box5674_4_gram102_run0Rows.map Grid.ofRows
private theorem box5674_4_gram102_run0_eq : (box5674_4_gram100_right.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b932613290326032409192612130321091629032902121303296)) = box5674_4_gram102_run0 := by decide +kernel

private def box5674_4_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram102_run0.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b9326132903260324091))).map Grid.toRows)
private def box5674_4_gram102_run8 : Option (Grid 12) := box5674_4_gram102_run8Rows.map Grid.ofRows
private theorem box5674_4_gram102_run8_eq : (box5674_4_gram102_run0.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b9326132903260324091)) = box5674_4_gram102_run8 := by decide +kernel

private def box5674_4_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram102_run8.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263))).map Grid.toRows)
private def box5674_4_gram102_run16 : Option (Grid 12) := box5674_4_gram102_run16Rows.map Grid.ofRows
private theorem box5674_4_gram102_run16_eq : (box5674_4_gram102_run8.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263)) = box5674_4_gram102_run16 := by decide +kernel

private def box5674_4_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram102_run16.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b9329032))).map Grid.toRows)
private def box5674_4_gram102_run24 : Option (Grid 12) := box5674_4_gram102_run24Rows.map Grid.ofRows
private theorem box5674_4_gram102_run24_eq : (box5674_4_gram102_run16.bind (run row5674Orientation.signs 8 0xb430431040b9b496b396906364929362b062b9329032)) = box5674_4_gram102_run24 := by decide +kernel

private def box5674_4_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram102_run24.bind (run row5674Orientation.signs 3 0xb430431040b9))).map Grid.toRows)
private def box5674_4_gram102_run32 : Option (Grid 12) := box5674_4_gram102_run32Rows.map Grid.ofRows
private theorem box5674_4_gram102_run32_eq : (box5674_4_gram102_run24.bind (run row5674Orientation.signs 3 0xb430431040b9)) = box5674_4_gram102_run32 := by decide +kernel

private theorem box5674_4_gram102_run : box5674_4_gram100_right.bind (run row5674Orientation.signs 35 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b932613290326032409192612130321091629032902121303296) = box5674_4_gram102_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b932613290326032409192612130321091629032902121303296 box5674_4_gram102_run0_eq (run_from_eq row5674Orientation.signs 8 19 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b9326132903260324091 box5674_4_gram102_run8_eq (run_from_eq row5674Orientation.signs 8 11 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263 box5674_4_gram102_run16_eq (run_from_eq row5674Orientation.signs 8 3 0xb430431040b9b496b396906364929362b062b9329032 box5674_4_gram102_run24_eq (box5674_4_gram102_run32_eq))))

def box5674_4_gram102 : Tree 12 := .close 35 0xb430431040b9b496b396906364929362b062b932903260324291409142103210b296b2939263906393629162b932613290326032409192612130321091629032902121303296
private theorem box5674_4_gram102_checked : box5674_4_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram100_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram102_run (by decide +kernel)

def box5674_4_gram100 : Tree 12 := .split 1 0x9321 3 9 (-101260464675105) box5674_4_gram101 box5674_4_gram102
private theorem box5674_4_gram100_checked : box5674_4_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram100_run box5674_4_gram100_left_eq box5674_4_gram100_right_eq box5674_4_gram101_checked box5674_4_gram102_checked

def box5674_4_gram58 : Tree 12 := .split 3 0x603272303210 1 9 (105646123918880) box5674_4_gram59 box5674_4_gram100
theorem box5674_4_gram58_checked : box5674_4_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram58_run box5674_4_gram58_left_eq box5674_4_gram58_right_eq box5674_4_gram59_checked box5674_4_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
