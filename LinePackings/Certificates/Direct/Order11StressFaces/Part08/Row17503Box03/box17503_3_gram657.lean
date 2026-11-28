module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram656_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_3_gram657_run0 : Option (Grid 11) := box17503_3_gram657_run0Rows.map Grid.ofRows
private theorem box17503_3_gram657_run0_eq : (box17503_3_gram656_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_3_gram657_run0 := by decide +kernel

private theorem box17503_3_gram657_run : box17503_3_gram656_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_3_gram657_run0 :=
  box17503_3_gram657_run0_eq

private def box17503_3_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram657_run0 0 0 1 10 (144482044541165) false).map Grid.toRows)
private def box17503_3_gram657_left : Option (Grid 11) := box17503_3_gram657_leftRows.map Grid.ofRows
private theorem box17503_3_gram657_left_eq : splitChild? row17503Orientation.signs box17503_3_gram657_run0 0 0 1 10 (144482044541165) false = box17503_3_gram657_left := by decide +kernel

private def box17503_3_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram657_run0 0 0 1 10 (144482044541165) true).map Grid.toRows)
private def box17503_3_gram657_right : Option (Grid 11) := box17503_3_gram657_rightRows.map Grid.ofRows
private theorem box17503_3_gram657_right_eq : splitChild? row17503Orientation.signs box17503_3_gram657_run0 0 0 1 10 (144482044541165) true = box17503_3_gram657_right := by decide +kernel

private theorem box17503_3_gram658_run : box17503_3_gram657_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram657_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram657_left

private def box17503_3_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram657_left 0 0 8 10 (-41571745234832) false).map Grid.toRows)
private def box17503_3_gram658_left : Option (Grid 11) := box17503_3_gram658_leftRows.map Grid.ofRows
private theorem box17503_3_gram658_left_eq : splitChild? row17503Orientation.signs box17503_3_gram657_left 0 0 8 10 (-41571745234832) false = box17503_3_gram658_left := by decide +kernel

private def box17503_3_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram657_left 0 0 8 10 (-41571745234832) true).map Grid.toRows)
private def box17503_3_gram658_right : Option (Grid 11) := box17503_3_gram658_rightRows.map Grid.ofRows
private theorem box17503_3_gram658_right_eq : splitChild? row17503Orientation.signs box17503_3_gram657_left 0 0 8 10 (-41571745234832) true = box17503_3_gram658_right := by decide +kernel

private theorem box17503_3_gram659_run : box17503_3_gram658_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram658_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram658_left

private def box17503_3_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram658_left 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram659_left : Option (Grid 11) := box17503_3_gram659_leftRows.map Grid.ofRows
private theorem box17503_3_gram659_left_eq : splitChild? row17503Orientation.signs box17503_3_gram658_left 0 0 1 8 (46575634123925) false = box17503_3_gram659_left := by decide +kernel

private def box17503_3_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram658_left 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram659_right : Option (Grid 11) := box17503_3_gram659_rightRows.map Grid.ofRows
private theorem box17503_3_gram659_right_eq : splitChild? row17503Orientation.signs box17503_3_gram658_left 0 0 1 8 (46575634123925) true = box17503_3_gram659_right := by decide +kernel

private def box17503_3_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram659_left.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a180a320a210a081a071a38787a17081))).map Grid.toRows)
private def box17503_3_gram660_run0 : Option (Grid 11) := box17503_3_gram660_run0Rows.map Grid.ofRows
private theorem box17503_3_gram660_run0_eq : (box17503_3_gram659_left.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a180a320a210a081a071a38787a17081)) = box17503_3_gram660_run0 := by decide +kernel

private def box17503_3_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram660_run0.bind (run row17503Orientation.signs 4 0x81a787a3a87387a1))).map Grid.toRows)
private def box17503_3_gram660_run8 : Option (Grid 11) := box17503_3_gram660_run8Rows.map Grid.ofRows
private theorem box17503_3_gram660_run8_eq : (box17503_3_gram660_run0.bind (run row17503Orientation.signs 4 0x81a787a3a87387a1)) = box17503_3_gram660_run8 := by decide +kernel

private theorem box17503_3_gram660_run : box17503_3_gram659_left.bind (run row17503Orientation.signs 12 0x81a787a3a87387a1a180a320a210a081a071a38787a17081) = box17503_3_gram660_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x81a787a3a87387a1a180a320a210a081a071a38787a17081 box17503_3_gram660_run0_eq (box17503_3_gram660_run8_eq)

def box17503_3_gram660 : Tree 11 := .close 12 0x81a787a3a87387a1a180a320a210a081a071a38787a17081
private theorem box17503_3_gram660_checked : box17503_3_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram659_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram660_run (by decide +kernel)

private def box17503_3_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram659_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_3_gram661_run0 : Option (Grid 11) := box17503_3_gram661_run0Rows.map Grid.ofRows
private theorem box17503_3_gram661_run0_eq : (box17503_3_gram659_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_3_gram661_run0 := by decide +kernel

private theorem box17503_3_gram661_run : box17503_3_gram659_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_3_gram661_run0 :=
  box17503_3_gram661_run0_eq

private def box17503_3_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram661_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram661_left : Option (Grid 11) := box17503_3_gram661_leftRows.map Grid.ofRows
private theorem box17503_3_gram661_left_eq : splitChild? row17503Orientation.signs box17503_3_gram661_run0 0 0 1 10 (118754469714581) false = box17503_3_gram661_left := by decide +kernel

private def box17503_3_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram661_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram661_right : Option (Grid 11) := box17503_3_gram661_rightRows.map Grid.ofRows
private theorem box17503_3_gram661_right_eq : splitChild? row17503Orientation.signs box17503_3_gram661_run0 0 0 1 10 (118754469714581) true = box17503_3_gram661_right := by decide +kernel

private def box17503_3_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram661_left.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_3_gram662_run0 : Option (Grid 11) := box17503_3_gram662_run0Rows.map Grid.ofRows
private theorem box17503_3_gram662_run0_eq : (box17503_3_gram661_left.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_3_gram662_run0 := by decide +kernel

private theorem box17503_3_gram662_run : box17503_3_gram661_left.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_3_gram662_run0 :=
  box17503_3_gram662_run0_eq

def box17503_3_gram662 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_3_gram662_checked : box17503_3_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram661_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram662_run (by decide +kernel)

private def box17503_3_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram661_right.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0431040314310438184a040314381904184a0431040a1a081a041403143104381408184a1))).map Grid.toRows)
private def box17503_3_gram663_run0 : Option (Grid 11) := box17503_3_gram663_run0Rows.map Grid.ofRows
private theorem box17503_3_gram663_run0_eq : (box17503_3_gram661_right.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0431040314310438184a040314381904184a0431040a1a081a041403143104381408184a1)) = box17503_3_gram663_run0 := by decide +kernel

private def box17503_3_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram663_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0431040314310438184a040314381904184a04310))).map Grid.toRows)
private def box17503_3_gram663_run8 : Option (Grid 11) := box17503_3_gram663_run8Rows.map Grid.ofRows
private theorem box17503_3_gram663_run8_eq : (box17503_3_gram663_run0.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a0431040314310438184a040314381904184a04310)) = box17503_3_gram663_run8 := by decide +kernel

private def box17503_3_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram663_run8.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104031))).map Grid.toRows)
private def box17503_3_gram663_run16 : Option (Grid 11) := box17503_3_gram663_run16Rows.map Grid.ofRows
private theorem box17503_3_gram663_run16_eq : (box17503_3_gram663_run8.bind (run row17503Orientation.signs 8 0x4381403184a043104381403184a043104031)) = box17503_3_gram663_run16 := by decide +kernel

private def box17503_3_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram663_run16.bind (run row17503Orientation.signs 1 0x4381))).map Grid.toRows)
private def box17503_3_gram663_run24 : Option (Grid 11) := box17503_3_gram663_run24Rows.map Grid.ofRows
private theorem box17503_3_gram663_run24_eq : (box17503_3_gram663_run16.bind (run row17503Orientation.signs 1 0x4381)) = box17503_3_gram663_run24 := by decide +kernel

private theorem box17503_3_gram663_run : box17503_3_gram661_right.bind (run row17503Orientation.signs 25 0x4381403184a043104381403184a0431040314310438184a040314381904184a0431040a1a081a041403143104381408184a1) = box17503_3_gram663_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4381403184a043104381403184a0431040314310438184a040314381904184a0431040a1a081a041403143104381408184a1 box17503_3_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4381403184a043104381403184a0431040314310438184a040314381904184a04310 box17503_3_gram663_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4381403184a043104381403184a043104031 box17503_3_gram663_run16_eq (box17503_3_gram663_run24_eq)))

private def box17503_3_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram663_run24 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram663_left : Option (Grid 11) := box17503_3_gram663_leftRows.map Grid.ofRows
private theorem box17503_3_gram663_left_eq : splitChild? row17503Orientation.signs box17503_3_gram663_run24 0 0 8 10 (-67299320061416) false = box17503_3_gram663_left := by decide +kernel

private def box17503_3_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram663_run24 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram663_right : Option (Grid 11) := box17503_3_gram663_rightRows.map Grid.ofRows
private theorem box17503_3_gram663_right_eq : splitChild? row17503Orientation.signs box17503_3_gram663_run24 0 0 8 10 (-67299320061416) true = box17503_3_gram663_right := by decide +kernel

private theorem box17503_3_gram664_run : box17503_3_gram663_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram663_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram663_left

private def box17503_3_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram663_left 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram664_left : Option (Grid 11) := box17503_3_gram664_leftRows.map Grid.ofRows
private theorem box17503_3_gram664_left_eq : splitChild? row17503Orientation.signs box17503_3_gram663_left 0 0 1 8 (71469227468993) false = box17503_3_gram664_left := by decide +kernel

private def box17503_3_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram663_left 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram664_right : Option (Grid 11) := box17503_3_gram664_rightRows.map Grid.ofRows
private theorem box17503_3_gram664_right_eq : splitChild? row17503Orientation.signs box17503_3_gram663_left 0 0 1 8 (71469227468993) true = box17503_3_gram664_right := by decide +kernel

private def box17503_3_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram664_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731))).map Grid.toRows)
private def box17503_3_gram665_run0 : Option (Grid 11) := box17503_3_gram665_run0Rows.map Grid.ofRows
private theorem box17503_3_gram665_run0_eq : (box17503_3_gram664_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731)) = box17503_3_gram665_run0 := by decide +kernel

private theorem box17503_3_gram665_run : box17503_3_gram664_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731) = box17503_3_gram665_run0 :=
  box17503_3_gram665_run0_eq

def box17503_3_gram665 : Tree 11 := .close 4 0xa87387a1a3418731
private theorem box17503_3_gram665_checked : box17503_3_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram664_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram665_run (by decide +kernel)

private def box17503_3_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram664_right.bind (run row17503Orientation.signs 8 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341403184a0431040314381a081803184a0))).map Grid.toRows)
private def box17503_3_gram666_run0 : Option (Grid 11) := box17503_3_gram666_run0Rows.map Grid.ofRows
private theorem box17503_3_gram666_run0_eq : (box17503_3_gram664_right.bind (run row17503Orientation.signs 8 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341403184a0431040314381a081803184a0)) = box17503_3_gram666_run0 := by decide +kernel

private def box17503_3_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram666_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341))).map Grid.toRows)
private def box17503_3_gram666_run8 : Option (Grid 11) := box17503_3_gram666_run8Rows.map Grid.ofRows
private theorem box17503_3_gram666_run8_eq : (box17503_3_gram666_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341)) = box17503_3_gram666_run8 := by decide +kernel

private def box17503_3_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram666_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a095803270a250723070a850a8a387a087))).map Grid.toRows)
private def box17503_3_gram666_run16 : Option (Grid 11) := box17503_3_gram666_run16Rows.map Grid.ofRows
private theorem box17503_3_gram666_run16_eq : (box17503_3_gram666_run8.bind (run row17503Orientation.signs 8 0x9052923132a021a095803270a250723070a850a8a387a087)) = box17503_3_gram666_run16 := by decide +kernel

private def box17503_3_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram666_run16.bind (run row17503Orientation.signs 4 0x9052923132a021a0))).map Grid.toRows)
private def box17503_3_gram666_run24 : Option (Grid 11) := box17503_3_gram666_run24Rows.map Grid.ofRows
private theorem box17503_3_gram666_run24_eq : (box17503_3_gram666_run16.bind (run row17503Orientation.signs 4 0x9052923132a021a0)) = box17503_3_gram666_run24 := by decide +kernel

private theorem box17503_3_gram666_run : box17503_3_gram664_right.bind (run row17503Orientation.signs 28 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341403184a0431040314381a081803184a0) = box17503_3_gram666_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341403184a0431040314381a081803184a0 box17503_3_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341 box17503_3_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9052923132a021a095803270a250723070a850a8a387a087 box17503_3_gram666_run16_eq (box17503_3_gram666_run24_eq)))

def box17503_3_gram666 : Tree 11 := .close 28 0x9052923132a021a095803270a250723070a850a8a387a08750a287a193849184908487a34381a341403184a0431040314381a081803184a0
private theorem box17503_3_gram666_checked : box17503_3_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram664_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram666_run (by decide +kernel)

def box17503_3_gram664 : Tree 11 := .split 0 0x0 1 8 (71469227468993) box17503_3_gram665 box17503_3_gram666
private theorem box17503_3_gram664_checked : box17503_3_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram663_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram664_run box17503_3_gram664_left_eq box17503_3_gram664_right_eq box17503_3_gram665_checked box17503_3_gram666_checked

private def box17503_3_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram663_right.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381a081a34180418431403184a081a04310))).map Grid.toRows)
private def box17503_3_gram667_run0 : Option (Grid 11) := box17503_3_gram667_run0Rows.map Grid.ofRows
private theorem box17503_3_gram667_run0_eq : (box17503_3_gram663_right.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381a081a34180418431403184a081a04310)) = box17503_3_gram667_run0 := by decide +kernel

private def box17503_3_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram667_run0.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381))).map Grid.toRows)
private def box17503_3_gram667_run8 : Option (Grid 11) := box17503_3_gram667_run8Rows.map Grid.ofRows
private theorem box17503_3_gram667_run8_eq : (box17503_3_gram667_run0.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381)) = box17503_3_gram667_run8 := by decide +kernel

private def box17503_3_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram667_run8.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430))).map Grid.toRows)
private def box17503_3_gram667_run16 : Option (Grid 11) := box17503_3_gram667_run16Rows.map Grid.ofRows
private theorem box17503_3_gram667_run16_eq : (box17503_3_gram667_run8.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430)) = box17503_3_gram667_run16 := by decide +kernel

private def box17503_3_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram667_run16.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a49384))).map Grid.toRows)
private def box17503_3_gram667_run24 : Option (Grid 11) := box17503_3_gram667_run24Rows.map Grid.ofRows
private theorem box17503_3_gram667_run24_eq : (box17503_3_gram667_run16.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a49384)) = box17503_3_gram667_run24 := by decide +kernel

private def box17503_3_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram667_run24.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a8))).map Grid.toRows)
private def box17503_3_gram667_run32 : Option (Grid 11) := box17503_3_gram667_run32Rows.map Grid.ofRows
private theorem box17503_3_gram667_run32_eq : (box17503_3_gram667_run24.bind (run row17503Orientation.signs 8 0x72a1729197818731923197212130321072a871a8)) = box17503_3_gram667_run32 := by decide +kernel

private def box17503_3_gram667_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram667_run32.bind (run row17503Orientation.signs 2 0x72a17291))).map Grid.toRows)
private def box17503_3_gram667_run40 : Option (Grid 11) := box17503_3_gram667_run40Rows.map Grid.ofRows
private theorem box17503_3_gram667_run40_eq : (box17503_3_gram667_run32.bind (run row17503Orientation.signs 2 0x72a17291)) = box17503_3_gram667_run40 := by decide +kernel

private theorem box17503_3_gram667_run : box17503_3_gram663_right.bind (run row17503Orientation.signs 42 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381a081a34180418431403184a081a04310) = box17503_3_gram667_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381a081a34180418431403184a081a04310 box17503_3_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381 box17503_3_gram667_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430 box17503_3_gram667_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a49384 box17503_3_gram667_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x72a1729197818731923197212130321072a871a8 box17503_3_gram667_run32_eq (box17503_3_gram667_run40_eq)))))

def box17503_3_gram667 : Tree 11 := .close 42 0x72a1729197818731923197212130321072a871a821a881a77296a285928597a491a4938487a3a981a34182a081a09580a2507430431070a850a891a4908487a3a9814381a081a34180418431403184a081a04310
private theorem box17503_3_gram667_checked : box17503_3_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram663_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram667_run (by decide +kernel)

def box17503_3_gram663 : Tree 11 := .split 25 0x4381403184a043104381403184a0431040314310438184a040314381904184a0431040a1a081a041403143104381408184a1 8 10 (-67299320061416) box17503_3_gram664 box17503_3_gram667
private theorem box17503_3_gram663_checked : box17503_3_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram661_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram663_run box17503_3_gram663_left_eq box17503_3_gram663_right_eq box17503_3_gram664_checked box17503_3_gram667_checked

def box17503_3_gram661 : Tree 11 := .split 4 0x4031438184a18031 1 10 (118754469714581) box17503_3_gram662 box17503_3_gram663
private theorem box17503_3_gram661_checked : box17503_3_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram659_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram661_run box17503_3_gram661_left_eq box17503_3_gram661_right_eq box17503_3_gram662_checked box17503_3_gram663_checked

def box17503_3_gram659 : Tree 11 := .split 0 0x0 1 8 (46575634123925) box17503_3_gram660 box17503_3_gram661
private theorem box17503_3_gram659_checked : box17503_3_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram658_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram659_run box17503_3_gram659_left_eq box17503_3_gram659_right_eq box17503_3_gram660_checked box17503_3_gram661_checked

private def box17503_3_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram658_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_3_gram668_run0 : Option (Grid 11) := box17503_3_gram668_run0Rows.map Grid.ofRows
private theorem box17503_3_gram668_run0_eq : (box17503_3_gram658_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_3_gram668_run0 := by decide +kernel

private theorem box17503_3_gram668_run : box17503_3_gram658_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_3_gram668_run0 :=
  box17503_3_gram668_run0_eq

private def box17503_3_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram668_run0 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram668_left : Option (Grid 11) := box17503_3_gram668_leftRows.map Grid.ofRows
private theorem box17503_3_gram668_left_eq : splitChild? row17503Orientation.signs box17503_3_gram668_run0 0 0 1 8 (46575634123925) false = box17503_3_gram668_left := by decide +kernel

private def box17503_3_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram668_run0 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram668_right : Option (Grid 11) := box17503_3_gram668_rightRows.map Grid.ofRows
private theorem box17503_3_gram668_right_eq : splitChild? row17503Orientation.signs box17503_3_gram668_run0 0 0 1 8 (46575634123925) true = box17503_3_gram668_right := by decide +kernel

private def box17503_3_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram668_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081))).map Grid.toRows)
private def box17503_3_gram669_run0 : Option (Grid 11) := box17503_3_gram669_run0Rows.map Grid.ofRows
private theorem box17503_3_gram669_run0_eq : (box17503_3_gram668_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081)) = box17503_3_gram669_run0 := by decide +kernel

private theorem box17503_3_gram669_run : box17503_3_gram668_left.bind (run row17503Orientation.signs 6 0x8041403184a040a14381a081) = box17503_3_gram669_run0 :=
  box17503_3_gram669_run0_eq

def box17503_3_gram669 : Tree 11 := .close 6 0x8041403184a040a14381a081
private theorem box17503_3_gram669_checked : box17503_3_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram669_run (by decide +kernel)

private def box17503_3_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram668_right.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a04121a0a180a320a387918484a1a0818031))).map Grid.toRows)
private def box17503_3_gram670_run0 : Option (Grid 11) := box17503_3_gram670_run0Rows.map Grid.ofRows
private theorem box17503_3_gram670_run0_eq : (box17503_3_gram668_right.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a04121a0a180a320a387918484a1a0818031)) = box17503_3_gram670_run0 := by decide +kernel

private def box17503_3_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram670_run0.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a041))).map Grid.toRows)
private def box17503_3_gram670_run8 : Option (Grid 11) := box17503_3_gram670_run8Rows.map Grid.ofRows
private theorem box17503_3_gram670_run8_eq : (box17503_3_gram670_run0.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a041)) = box17503_3_gram670_run8 := by decide +kernel

private def box17503_3_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram670_run8.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130))).map Grid.toRows)
private def box17503_3_gram670_run16 : Option (Grid 11) := box17503_3_gram670_run16Rows.map Grid.ofRows
private theorem box17503_3_gram670_run16_eq : (box17503_3_gram670_run8.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130)) = box17503_3_gram670_run16 := by decide +kernel

private def box17503_3_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram670_run16.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a1))).map Grid.toRows)
private def box17503_3_gram670_run24 : Option (Grid 11) := box17503_3_gram670_run24Rows.map Grid.ofRows
private theorem box17503_3_gram670_run24_eq : (box17503_3_gram670_run16.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a1)) = box17503_3_gram670_run24 := by decide +kernel

private def box17503_3_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram670_run24.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a180))).map Grid.toRows)
private def box17503_3_gram670_run32 : Option (Grid 11) := box17503_3_gram670_run32Rows.map Grid.ofRows
private theorem box17503_3_gram670_run32_eq : (box17503_3_gram670_run24.bind (run row17503Orientation.signs 8 0x857287a18291729197819761923181a021a0a180)) = box17503_3_gram670_run32 := by decide +kernel

private def box17503_3_gram670_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram670_run32.bind (run row17503Orientation.signs 2 0x857287a1))).map Grid.toRows)
private def box17503_3_gram670_run40 : Option (Grid 11) := box17503_3_gram670_run40Rows.map Grid.ofRows
private theorem box17503_3_gram670_run40_eq : (box17503_3_gram670_run32.bind (run row17503Orientation.signs 2 0x857287a1)) = box17503_3_gram670_run40 := by decide +kernel

private theorem box17503_3_gram670_run : box17503_3_gram668_right.bind (run row17503Orientation.signs 42 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a04121a0a180a320a387918484a1a0818031) = box17503_3_gram670_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a04121a0a180a320a387918484a1a0818031 box17503_3_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a041 box17503_3_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130 box17503_3_gram670_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a1 box17503_3_gram670_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x857287a18291729197819761923181a021a0a180 box17503_3_gram670_run32_eq (box17503_3_gram670_run40_eq)))))

def box17503_3_gram670 : Tree 11 := .close 42 0x857287a18291729197819761923181a021a0a18021306120321075a8619891a487a387a182a1a98197819381a04121a0a1802130a2103210a38791a487a387a1a981a04121a0a180a320a387918484a1a0818031
private theorem box17503_3_gram670_checked : box17503_3_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram668_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram670_run (by decide +kernel)

def box17503_3_gram668 : Tree 11 := .split 1 0x84a1 1 8 (46575634123925) box17503_3_gram669 box17503_3_gram670
private theorem box17503_3_gram668_checked : box17503_3_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram668_run box17503_3_gram668_left_eq box17503_3_gram668_right_eq box17503_3_gram669_checked box17503_3_gram670_checked

def box17503_3_gram658 : Tree 11 := .split 0 0x0 8 10 (-41571745234832) box17503_3_gram659 box17503_3_gram668
private theorem box17503_3_gram658_checked : box17503_3_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram657_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram658_run box17503_3_gram658_left_eq box17503_3_gram658_right_eq box17503_3_gram659_checked box17503_3_gram668_checked

private def box17503_3_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram657_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram671_run0 : Option (Grid 11) := box17503_3_gram671_run0Rows.map Grid.ofRows
private theorem box17503_3_gram671_run0_eq : (box17503_3_gram657_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram671_run0 := by decide +kernel

private theorem box17503_3_gram671_run : box17503_3_gram657_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram671_run0 :=
  box17503_3_gram671_run0_eq

private def box17503_3_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram671_run0 0 0 8 10 (-41571745234832) false).map Grid.toRows)
private def box17503_3_gram671_left : Option (Grid 11) := box17503_3_gram671_leftRows.map Grid.ofRows
private theorem box17503_3_gram671_left_eq : splitChild? row17503Orientation.signs box17503_3_gram671_run0 0 0 8 10 (-41571745234832) false = box17503_3_gram671_left := by decide +kernel

private def box17503_3_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram671_run0 0 0 8 10 (-41571745234832) true).map Grid.toRows)
private def box17503_3_gram671_right : Option (Grid 11) := box17503_3_gram671_rightRows.map Grid.ofRows
private theorem box17503_3_gram671_right_eq : splitChild? row17503Orientation.signs box17503_3_gram671_run0 0 0 8 10 (-41571745234832) true = box17503_3_gram671_right := by decide +kernel

private theorem box17503_3_gram672_run : box17503_3_gram671_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram671_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram671_left

private def box17503_3_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram671_left 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram672_left : Option (Grid 11) := box17503_3_gram672_leftRows.map Grid.ofRows
private theorem box17503_3_gram672_left_eq : splitChild? row17503Orientation.signs box17503_3_gram671_left 0 0 1 8 (46575634123925) false = box17503_3_gram672_left := by decide +kernel

private def box17503_3_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram671_left 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram672_right : Option (Grid 11) := box17503_3_gram672_rightRows.map Grid.ofRows
private theorem box17503_3_gram672_right_eq : splitChild? row17503Orientation.signs box17503_3_gram671_left 0 0 1 8 (46575634123925) true = box17503_3_gram672_right := by decide +kernel

private def box17503_3_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram672_left.bind (run row17503Orientation.signs 8 0xa81080a4a084a08184314310a04340314310403143104381403184a14381))).map Grid.toRows)
private def box17503_3_gram673_run0 : Option (Grid 11) := box17503_3_gram673_run0Rows.map Grid.ofRows
private theorem box17503_3_gram673_run0_eq : (box17503_3_gram672_left.bind (run row17503Orientation.signs 8 0xa81080a4a084a08184314310a04340314310403143104381403184a14381)) = box17503_3_gram673_run0 := by decide +kernel

private def box17503_3_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram673_run0.bind (run row17503Orientation.signs 7 0xa81080a4a084a08184314310a043))).map Grid.toRows)
private def box17503_3_gram673_run8 : Option (Grid 11) := box17503_3_gram673_run8Rows.map Grid.ofRows
private theorem box17503_3_gram673_run8_eq : (box17503_3_gram673_run0.bind (run row17503Orientation.signs 7 0xa81080a4a084a08184314310a043)) = box17503_3_gram673_run8 := by decide +kernel

private theorem box17503_3_gram673_run : box17503_3_gram672_left.bind (run row17503Orientation.signs 15 0xa81080a4a084a08184314310a04340314310403143104381403184a14381) = box17503_3_gram673_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa81080a4a084a08184314310a04340314310403143104381403184a14381 box17503_3_gram673_run0_eq (box17503_3_gram673_run8_eq)

def box17503_3_gram673 : Tree 11 := .close 15 0xa81080a4a084a08184314310a04340314310403143104381403184a14381
private theorem box17503_3_gram673_checked : box17503_3_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram672_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram673_run (by decide +kernel)

private def box17503_3_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram672_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram674_run0 : Option (Grid 11) := box17503_3_gram674_run0Rows.map Grid.ofRows
private theorem box17503_3_gram674_run0_eq : (box17503_3_gram672_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram674_run0 := by decide +kernel

private theorem box17503_3_gram674_run : box17503_3_gram672_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram674_run0 :=
  box17503_3_gram674_run0_eq

private def box17503_3_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram674_run0 0 0 1 10 (170209619367749) false).map Grid.toRows)
private def box17503_3_gram674_left : Option (Grid 11) := box17503_3_gram674_leftRows.map Grid.ofRows
private theorem box17503_3_gram674_left_eq : splitChild? row17503Orientation.signs box17503_3_gram674_run0 0 0 1 10 (170209619367749) false = box17503_3_gram674_left := by decide +kernel

private def box17503_3_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram674_run0 0 0 1 10 (170209619367749) true).map Grid.toRows)
private def box17503_3_gram674_right : Option (Grid 11) := box17503_3_gram674_rightRows.map Grid.ofRows
private theorem box17503_3_gram674_right_eq : splitChild? row17503Orientation.signs box17503_3_gram674_run0 0 0 1 10 (170209619367749) true = box17503_3_gram674_right := by decide +kernel

private def box17503_3_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram674_left.bind (run row17503Orientation.signs 4 0x4310408184a140a1))).map Grid.toRows)
private def box17503_3_gram675_run0 : Option (Grid 11) := box17503_3_gram675_run0Rows.map Grid.ofRows
private theorem box17503_3_gram675_run0_eq : (box17503_3_gram674_left.bind (run row17503Orientation.signs 4 0x4310408184a140a1)) = box17503_3_gram675_run0 := by decide +kernel

private theorem box17503_3_gram675_run : box17503_3_gram674_left.bind (run row17503Orientation.signs 4 0x4310408184a140a1) = box17503_3_gram675_run0 :=
  box17503_3_gram675_run0_eq

private def box17503_3_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram675_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram675_left : Option (Grid 11) := box17503_3_gram675_leftRows.map Grid.ofRows
private theorem box17503_3_gram675_left_eq : splitChild? row17503Orientation.signs box17503_3_gram675_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram675_left := by decide +kernel

private def box17503_3_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram675_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram675_right : Option (Grid 11) := box17503_3_gram675_rightRows.map Grid.ofRows
private theorem box17503_3_gram675_right_eq : splitChild? row17503Orientation.signs box17503_3_gram675_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram675_right := by decide +kernel

private theorem box17503_3_gram676_run : box17503_3_gram675_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram675_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram675_left

private def box17503_3_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram675_left 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram676_left : Option (Grid 11) := box17503_3_gram676_leftRows.map Grid.ofRows
private theorem box17503_3_gram676_left_eq : splitChild? row17503Orientation.signs box17503_3_gram675_left 0 0 1 8 (71469227468993) false = box17503_3_gram676_left := by decide +kernel

private def box17503_3_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram675_left 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram676_right : Option (Grid 11) := box17503_3_gram676_rightRows.map Grid.ofRows
private theorem box17503_3_gram676_right_eq : splitChild? row17503Orientation.signs box17503_3_gram675_left 0 0 1 8 (71469227468993) true = box17503_3_gram676_right := by decide +kernel

private def box17503_3_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram676_left.bind (run row17503Orientation.signs 8 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a850a8918484a140a1a381a08184318031))).map Grid.toRows)
private def box17503_3_gram677_run0 : Option (Grid 11) := box17503_3_gram677_run0Rows.map Grid.ofRows
private theorem box17503_3_gram677_run0_eq : (box17503_3_gram676_left.bind (run row17503Orientation.signs 8 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a850a8918484a140a1a381a08184318031)) = box17503_3_gram677_run0 := by decide +kernel

private def box17503_3_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram677_run0.bind (run row17503Orientation.signs 8 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a8))).map Grid.toRows)
private def box17503_3_gram677_run8 : Option (Grid 11) := box17503_3_gram677_run8Rows.map Grid.ofRows
private theorem box17503_3_gram677_run8_eq : (box17503_3_gram677_run0.bind (run row17503Orientation.signs 8 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a8)) = box17503_3_gram677_run8 := by decide +kernel

private def box17503_3_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram677_run8.bind (run row17503Orientation.signs 8 0xa4204298a28592859543938143814081a041))).map Grid.toRows)
private def box17503_3_gram677_run16 : Option (Grid 11) := box17503_3_gram677_run16Rows.map Grid.ofRows
private theorem box17503_3_gram677_run16_eq : (box17503_3_gram677_run8.bind (run row17503Orientation.signs 8 0xa4204298a28592859543938143814081a041)) = box17503_3_gram677_run16 := by decide +kernel

private def box17503_3_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram677_run16.bind (run row17503Orientation.signs 1 0xa420))).map Grid.toRows)
private def box17503_3_gram677_run24 : Option (Grid 11) := box17503_3_gram677_run24Rows.map Grid.ofRows
private theorem box17503_3_gram677_run24_eq : (box17503_3_gram677_run16.bind (run row17503Orientation.signs 1 0xa420)) = box17503_3_gram677_run24 := by decide +kernel

private theorem box17503_3_gram677_run : box17503_3_gram676_left.bind (run row17503Orientation.signs 25 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a850a8918484a140a1a381a08184318031) = box17503_3_gram677_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a850a8918484a140a1a381a08184318031 box17503_3_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a8 box17503_3_gram677_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa4204298a28592859543938143814081a041 box17503_3_gram677_run16_eq (box17503_3_gram677_run24_eq)))

def box17503_3_gram677 : Tree 11 := .close 25 0xa4204298a28592859543938143814081a04184a054a082a042a0a180a250431053a850a8918484a140a1a381a08184318031
private theorem box17503_3_gram677_checked : box17503_3_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram676_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram677_run (by decide +kernel)

private def box17503_3_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram676_right.bind (run row17503Orientation.signs 8 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081904184a082a0a25050a8a08140818031))).map Grid.toRows)
private def box17503_3_gram678_run0 : Option (Grid 11) := box17503_3_gram678_run0Rows.map Grid.ofRows
private theorem box17503_3_gram678_run0_eq : (box17503_3_gram676_right.bind (run row17503Orientation.signs 8 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081904184a082a0a25050a8a08140818031)) = box17503_3_gram678_run0 := by decide +kernel

private def box17503_3_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram678_run0.bind (run row17503Orientation.signs 8 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081))).map Grid.toRows)
private def box17503_3_gram678_run8 : Option (Grid 11) := box17503_3_gram678_run8Rows.map Grid.ofRows
private theorem box17503_3_gram678_run8_eq : (box17503_3_gram678_run0.bind (run row17503Orientation.signs 8 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081)) = box17503_3_gram678_run8 := by decide +kernel

private def box17503_3_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram678_run8.bind (run row17503Orientation.signs 7 0xa4204298a28592a1403184a082a0))).map Grid.toRows)
private def box17503_3_gram678_run16 : Option (Grid 11) := box17503_3_gram678_run16Rows.map Grid.ofRows
private theorem box17503_3_gram678_run16_eq : (box17503_3_gram678_run8.bind (run row17503Orientation.signs 7 0xa4204298a28592a1403184a082a0)) = box17503_3_gram678_run16 := by decide +kernel

private theorem box17503_3_gram678_run : box17503_3_gram676_right.bind (run row17503Orientation.signs 23 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081904184a082a0a25050a8a08140818031) = box17503_3_gram678_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081904184a082a0a25050a8a08140818031 box17503_3_gram678_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081 box17503_3_gram678_run8_eq (box17503_3_gram678_run16_eq))

def box17503_3_gram678 : Tree 11 := .close 23 0xa4204298a28592a1403184a082a042a021a0a9804310a285918443814081904184a082a0a25050a8a08140818031
private theorem box17503_3_gram678_checked : box17503_3_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram676_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram678_run (by decide +kernel)

def box17503_3_gram676 : Tree 11 := .split 0 0x0 1 8 (71469227468993) box17503_3_gram677 box17503_3_gram678
private theorem box17503_3_gram676_checked : box17503_3_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram675_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram676_run box17503_3_gram676_left_eq box17503_3_gram676_right_eq box17503_3_gram677_checked box17503_3_gram678_checked

private def box17503_3_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram675_right.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a2859384918490844381904184a082a0a250a31050a891a440a1a081))).map Grid.toRows)
private def box17503_3_gram679_run0 : Option (Grid 11) := box17503_3_gram679_run0Rows.map Grid.ofRows
private theorem box17503_3_gram679_run0_eq : (box17503_3_gram675_right.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a2859384918490844381904184a082a0a250a31050a891a440a1a081)) = box17503_3_gram679_run0 := by decide +kernel

private def box17503_3_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram679_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a28593849184908443819041))).map Grid.toRows)
private def box17503_3_gram679_run8 : Option (Grid 11) := box17503_3_gram679_run8Rows.map Grid.ofRows
private theorem box17503_3_gram679_run8_eq : (box17503_3_gram679_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403132a021a09580a28593849184908443819041)) = box17503_3_gram679_run8 := by decide +kernel

private def box17503_3_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram679_run8.bind (run row17503Orientation.signs 6 0x8094905280419231403132a0))).map Grid.toRows)
private def box17503_3_gram679_run16 : Option (Grid 11) := box17503_3_gram679_run16Rows.map Grid.ofRows
private theorem box17503_3_gram679_run16_eq : (box17503_3_gram679_run8.bind (run row17503Orientation.signs 6 0x8094905280419231403132a0)) = box17503_3_gram679_run16 := by decide +kernel

private theorem box17503_3_gram679_run : box17503_3_gram675_right.bind (run row17503Orientation.signs 22 0x8094905280419231403132a021a09580a2859384918490844381904184a082a0a250a31050a891a440a1a081) = box17503_3_gram679_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905280419231403132a021a09580a2859384918490844381904184a082a0a250a31050a891a440a1a081 box17503_3_gram679_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905280419231403132a021a09580a28593849184908443819041 box17503_3_gram679_run8_eq (box17503_3_gram679_run16_eq))

def box17503_3_gram679 : Tree 11 := .close 22 0x8094905280419231403132a021a09580a2859384918490844381904184a082a0a250a31050a891a440a1a081
private theorem box17503_3_gram679_checked : box17503_3_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram675_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram679_run (by decide +kernel)

def box17503_3_gram675 : Tree 11 := .split 4 0x4310408184a140a1 8 10 (-67299320061416) box17503_3_gram676 box17503_3_gram679
private theorem box17503_3_gram675_checked : box17503_3_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram674_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram675_run box17503_3_gram675_left_eq box17503_3_gram675_right_eq box17503_3_gram676_checked box17503_3_gram679_checked

private def box17503_3_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram674_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram680_run0 : Option (Grid 11) := box17503_3_gram680_run0Rows.map Grid.ofRows
private theorem box17503_3_gram680_run0_eq : (box17503_3_gram674_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram680_run0 := by decide +kernel

private theorem box17503_3_gram680_run : box17503_3_gram674_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram680_run0 :=
  box17503_3_gram680_run0_eq

private def box17503_3_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram680_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram680_left : Option (Grid 11) := box17503_3_gram680_leftRows.map Grid.ofRows
private theorem box17503_3_gram680_left_eq : splitChild? row17503Orientation.signs box17503_3_gram680_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram680_left := by decide +kernel

private def box17503_3_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram680_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram680_right : Option (Grid 11) := box17503_3_gram680_rightRows.map Grid.ofRows
private theorem box17503_3_gram680_right_eq : splitChild? row17503Orientation.signs box17503_3_gram680_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram680_right := by decide +kernel

private theorem box17503_3_gram681_run : box17503_3_gram680_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram680_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram680_left

private def box17503_3_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram680_left 0 0 1 8 (71469227468993) false).map Grid.toRows)
private def box17503_3_gram681_left : Option (Grid 11) := box17503_3_gram681_leftRows.map Grid.ofRows
private theorem box17503_3_gram681_left_eq : splitChild? row17503Orientation.signs box17503_3_gram680_left 0 0 1 8 (71469227468993) false = box17503_3_gram681_left := by decide +kernel

private def box17503_3_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram680_left 0 0 1 8 (71469227468993) true).map Grid.toRows)
private def box17503_3_gram681_right : Option (Grid 11) := box17503_3_gram681_rightRows.map Grid.ofRows
private theorem box17503_3_gram681_right_eq : splitChild? row17503Orientation.signs box17503_3_gram680_left 0 0 1 8 (71469227468993) true = box17503_3_gram681_right := by decide +kernel

private def box17503_3_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram681_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0431050a891a440a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram682_run0 : Option (Grid 11) := box17503_3_gram682_run0Rows.map Grid.ofRows
private theorem box17503_3_gram682_run0_eq : (box17503_3_gram681_left.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0431050a891a440a1a381a0818031)) = box17503_3_gram682_run0 := by decide +kernel

private def box17503_3_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram682_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a0))).map Grid.toRows)
private def box17503_3_gram682_run8 : Option (Grid 11) := box17503_3_gram682_run8Rows.map Grid.ofRows
private theorem box17503_3_gram682_run8_eq : (box17503_3_gram682_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a0)) = box17503_3_gram682_run8 := by decide +kernel

private def box17503_3_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram682_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580))).map Grid.toRows)
private def box17503_3_gram682_run16 : Option (Grid 11) := box17503_3_gram682_run16Rows.map Grid.ofRows
private theorem box17503_3_gram682_run16_eq : (box17503_3_gram682_run8.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580)) = box17503_3_gram682_run16 := by decide +kernel

private theorem box17503_3_gram682_run : box17503_3_gram681_left.bind (run row17503Orientation.signs 24 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0431050a891a440a1a381a0818031) = box17503_3_gram682_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0431050a891a440a1a381a0818031 box17503_3_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905292819081923182a032a021a09580a28593849184908443814081904184a0 box17503_3_gram682_run8_eq (box17503_3_gram682_run16_eq))

def box17503_3_gram682 : Tree 11 := .close 24 0x905292819081923182a032a021a09580a28593849184908443814081904184a082a0431050a891a440a1a381a0818031
private theorem box17503_3_gram682_checked : box17503_3_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram682_run (by decide +kernel)

private def box17503_3_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram681_right.bind (run row17503Orientation.signs 8 0xa28554a082a0a285605282a0a25050a8a08140818031))).map Grid.toRows)
private def box17503_3_gram683_run0 : Option (Grid 11) := box17503_3_gram683_run0Rows.map Grid.ofRows
private theorem box17503_3_gram683_run0_eq : (box17503_3_gram681_right.bind (run row17503Orientation.signs 8 0xa28554a082a0a285605282a0a25050a8a08140818031)) = box17503_3_gram683_run0 := by decide +kernel

private def box17503_3_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram683_run0.bind (run row17503Orientation.signs 3 0xa28554a082a0))).map Grid.toRows)
private def box17503_3_gram683_run8 : Option (Grid 11) := box17503_3_gram683_run8Rows.map Grid.ofRows
private theorem box17503_3_gram683_run8_eq : (box17503_3_gram683_run0.bind (run row17503Orientation.signs 3 0xa28554a082a0)) = box17503_3_gram683_run8 := by decide +kernel

private theorem box17503_3_gram683_run : box17503_3_gram681_right.bind (run row17503Orientation.signs 11 0xa28554a082a0a285605282a0a25050a8a08140818031) = box17503_3_gram683_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28554a082a0a285605282a0a25050a8a08140818031 box17503_3_gram683_run0_eq (box17503_3_gram683_run8_eq)

private def box17503_3_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram683_run8 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram683_left : Option (Grid 11) := box17503_3_gram683_leftRows.map Grid.ofRows
private theorem box17503_3_gram683_left_eq : splitChild? row17503Orientation.signs box17503_3_gram683_run8 0 0 1 10 (183073406781041) false = box17503_3_gram683_left := by decide +kernel

private def box17503_3_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram683_run8 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram683_right : Option (Grid 11) := box17503_3_gram683_rightRows.map Grid.ofRows
private theorem box17503_3_gram683_right_eq : splitChild? row17503Orientation.signs box17503_3_gram683_run8 0 0 1 10 (183073406781041) true = box17503_3_gram683_right := by decide +kernel

private def box17503_3_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram683_left.bind (run row17503Orientation.signs 8 0xa0424298a28592a39381a32184a082a042a032a021a0a980a31090a4918484a140a1a081))).map Grid.toRows)
private def box17503_3_gram684_run0 : Option (Grid 11) := box17503_3_gram684_run0Rows.map Grid.ofRows
private theorem box17503_3_gram684_run0_eq : (box17503_3_gram683_left.bind (run row17503Orientation.signs 8 0xa0424298a28592a39381a32184a082a042a032a021a0a980a31090a4918484a140a1a081)) = box17503_3_gram684_run0 := by decide +kernel

private def box17503_3_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram684_run0.bind (run row17503Orientation.signs 8 0xa0424298a28592a39381a32184a082a042a032a0))).map Grid.toRows)
private def box17503_3_gram684_run8 : Option (Grid 11) := box17503_3_gram684_run8Rows.map Grid.ofRows
private theorem box17503_3_gram684_run8_eq : (box17503_3_gram684_run0.bind (run row17503Orientation.signs 8 0xa0424298a28592a39381a32184a082a042a032a0)) = box17503_3_gram684_run8 := by decide +kernel

private def box17503_3_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram684_run8.bind (run row17503Orientation.signs 2 0xa0424298))).map Grid.toRows)
private def box17503_3_gram684_run16 : Option (Grid 11) := box17503_3_gram684_run16Rows.map Grid.ofRows
private theorem box17503_3_gram684_run16_eq : (box17503_3_gram684_run8.bind (run row17503Orientation.signs 2 0xa0424298)) = box17503_3_gram684_run16 := by decide +kernel

private theorem box17503_3_gram684_run : box17503_3_gram683_left.bind (run row17503Orientation.signs 18 0xa0424298a28592a39381a32184a082a042a032a021a0a980a31090a4918484a140a1a081) = box17503_3_gram684_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa0424298a28592a39381a32184a082a042a032a021a0a980a31090a4918484a140a1a081 box17503_3_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa0424298a28592a39381a32184a082a042a032a0 box17503_3_gram684_run8_eq (box17503_3_gram684_run16_eq))

def box17503_3_gram684 : Tree 11 := .close 18 0xa0424298a28592a39381a32184a082a042a032a021a0a980a31090a4918484a140a1a081
private theorem box17503_3_gram684_checked : box17503_3_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram683_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram684_run (by decide +kernel)

private def box17503_3_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram683_right.bind (run row17503Orientation.signs 8 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a042a021a0a310431053a840a1a341a041))).map Grid.toRows)
private def box17503_3_gram685_run0 : Option (Grid 11) := box17503_3_gram685_run0Rows.map Grid.ofRows
private theorem box17503_3_gram685_run0_eq : (box17503_3_gram683_right.bind (run row17503Orientation.signs 8 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a042a021a0a310431053a840a1a341a041)) = box17503_3_gram685_run0 := by decide +kernel

private def box17503_3_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram685_run0.bind (run row17503Orientation.signs 8 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a0))).map Grid.toRows)
private def box17503_3_gram685_run8 : Option (Grid 11) := box17503_3_gram685_run8Rows.map Grid.ofRows
private theorem box17503_3_gram685_run8_eq : (box17503_3_gram685_run0.bind (run row17503Orientation.signs 8 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a0)) = box17503_3_gram685_run8 := by decide +kernel

private def box17503_3_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram685_run8.bind (run row17503Orientation.signs 8 0xa04240a1a041429640a2a042642042969285954342a193816420))).map Grid.toRows)
private def box17503_3_gram685_run16 : Option (Grid 11) := box17503_3_gram685_run16Rows.map Grid.ofRows
private theorem box17503_3_gram685_run16_eq : (box17503_3_gram685_run8.bind (run row17503Orientation.signs 8 0xa04240a1a041429640a2a042642042969285954342a193816420)) = box17503_3_gram685_run16 := by decide +kernel

private def box17503_3_gram685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram685_run16.bind (run row17503Orientation.signs 5 0xa04240a1a041429640a2))).map Grid.toRows)
private def box17503_3_gram685_run24 : Option (Grid 11) := box17503_3_gram685_run24Rows.map Grid.ofRows
private theorem box17503_3_gram685_run24_eq : (box17503_3_gram685_run16.bind (run row17503Orientation.signs 5 0xa04240a1a041429640a2)) = box17503_3_gram685_run24 := by decide +kernel

private theorem box17503_3_gram685_run : box17503_3_gram683_right.bind (run row17503Orientation.signs 29 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a042a021a0a310431053a840a1a341a041) = box17503_3_gram685_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a042a021a0a310431053a840a1a341a041 box17503_3_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a0 box17503_3_gram685_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa04240a1a041429640a2a042642042969285954342a193816420 box17503_3_gram685_run16_eq (box17503_3_gram685_run24_eq)))

def box17503_3_gram685 : Tree 11 := .close 29 0xa04240a1a041429640a2a042642042969285954342a19381642053a8a285918454a342a1438184a082a042a021a0a310431053a840a1a341a041
private theorem box17503_3_gram685_checked : box17503_3_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram683_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram685_run (by decide +kernel)

def box17503_3_gram683 : Tree 11 := .split 11 0xa28554a082a0a285605282a0a25050a8a08140818031 1 10 (183073406781041) box17503_3_gram684 box17503_3_gram685
private theorem box17503_3_gram683_checked : box17503_3_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram683_run box17503_3_gram683_left_eq box17503_3_gram683_right_eq box17503_3_gram684_checked box17503_3_gram685_checked

def box17503_3_gram681 : Tree 11 := .split 0 0x0 1 8 (71469227468993) box17503_3_gram682 box17503_3_gram683
private theorem box17503_3_gram681_checked : box17503_3_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram681_run box17503_3_gram681_left_eq box17503_3_gram681_right_eq box17503_3_gram682_checked box17503_3_gram683_checked

private def box17503_3_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram680_right.bind (run row17503Orientation.signs 8 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184438184a082a0a250431050a840a1a081))).map Grid.toRows)
private def box17503_3_gram686_run0 : Option (Grid 11) := box17503_3_gram686_run0Rows.map Grid.ofRows
private theorem box17503_3_gram686_run0_eq : (box17503_3_gram680_right.bind (run row17503Orientation.signs 8 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184438184a082a0a250431050a840a1a081)) = box17503_3_gram686_run0 := by decide +kernel

private def box17503_3_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram686_run0.bind (run row17503Orientation.signs 8 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184))).map Grid.toRows)
private def box17503_3_gram686_run8 : Option (Grid 11) := box17503_3_gram686_run8Rows.map Grid.ofRows
private theorem box17503_3_gram686_run8_eq : (box17503_3_gram686_run0.bind (run row17503Orientation.signs 8 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184)) = box17503_3_gram686_run8 := by decide +kernel

private def box17503_3_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram686_run8.bind (run row17503Orientation.signs 8 0x429882a5829492439381a24032404298928591848431403142a09580))).map Grid.toRows)
private def box17503_3_gram686_run16 : Option (Grid 11) := box17503_3_gram686_run16Rows.map Grid.ofRows
private theorem box17503_3_gram686_run16_eq : (box17503_3_gram686_run8.bind (run row17503Orientation.signs 8 0x429882a5829492439381a24032404298928591848431403142a09580)) = box17503_3_gram686_run16 := by decide +kernel

private def box17503_3_gram686_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram686_run16.bind (run row17503Orientation.signs 6 0x429882a5829492439381a240))).map Grid.toRows)
private def box17503_3_gram686_run24 : Option (Grid 11) := box17503_3_gram686_run24Rows.map Grid.ofRows
private theorem box17503_3_gram686_run24_eq : (box17503_3_gram686_run16.bind (run row17503Orientation.signs 6 0x429882a5829492439381a240)) = box17503_3_gram686_run24 := by decide +kernel

private theorem box17503_3_gram686_run : box17503_3_gram680_right.bind (run row17503Orientation.signs 30 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184438184a082a0a250431050a840a1a081) = box17503_3_gram686_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184438184a082a0a250431050a840a1a081 box17503_3_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184 box17503_3_gram686_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a5829492439381a24032404298928591848431403142a09580 box17503_3_gram686_run16_eq (box17503_3_gram686_run24_eq)))

def box17503_3_gram686 : Tree 11 := .close 30 0x429882a5829492439381a24032404298928591848431403142a095804310a28590819041403182a0a2859184438184a082a0a250431050a840a1a081
private theorem box17503_3_gram686_checked : box17503_3_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram680_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram686_run (by decide +kernel)

def box17503_3_gram680 : Tree 11 := .split 1 0xa041 8 10 (-67299320061416) box17503_3_gram681 box17503_3_gram686
private theorem box17503_3_gram680_checked : box17503_3_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram674_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram680_run box17503_3_gram680_left_eq box17503_3_gram680_right_eq box17503_3_gram681_checked box17503_3_gram686_checked

def box17503_3_gram674 : Tree 11 := .split 1 0x8031 1 10 (170209619367749) box17503_3_gram675 box17503_3_gram680
private theorem box17503_3_gram674_checked : box17503_3_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram672_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram674_run box17503_3_gram674_left_eq box17503_3_gram674_right_eq box17503_3_gram675_checked box17503_3_gram680_checked

def box17503_3_gram672 : Tree 11 := .split 0 0x0 1 8 (46575634123925) box17503_3_gram673 box17503_3_gram674
private theorem box17503_3_gram672_checked : box17503_3_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram671_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram672_run box17503_3_gram672_left_eq box17503_3_gram672_right_eq box17503_3_gram673_checked box17503_3_gram674_checked

private theorem box17503_3_gram687_run : box17503_3_gram671_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram671_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram671_right

private def box17503_3_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram671_right 0 0 1 8 (46575634123925) false).map Grid.toRows)
private def box17503_3_gram687_left : Option (Grid 11) := box17503_3_gram687_leftRows.map Grid.ofRows
private theorem box17503_3_gram687_left_eq : splitChild? row17503Orientation.signs box17503_3_gram671_right 0 0 1 8 (46575634123925) false = box17503_3_gram687_left := by decide +kernel

private def box17503_3_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram671_right 0 0 1 8 (46575634123925) true).map Grid.toRows)
private def box17503_3_gram687_right : Option (Grid 11) := box17503_3_gram687_rightRows.map Grid.ofRows
private theorem box17503_3_gram687_right_eq : splitChild? row17503Orientation.signs box17503_3_gram671_right 0 0 1 8 (46575634123925) true = box17503_3_gram687_right := by decide +kernel

private def box17503_3_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram687_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_3_gram688_run0 : Option (Grid 11) := box17503_3_gram688_run0Rows.map Grid.ofRows
private theorem box17503_3_gram688_run0_eq : (box17503_3_gram687_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_3_gram688_run0 := by decide +kernel

private theorem box17503_3_gram688_run : box17503_3_gram687_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_3_gram688_run0 :=
  box17503_3_gram688_run0_eq

def box17503_3_gram688 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_3_gram688_checked : box17503_3_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram687_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram688_run (by decide +kernel)

private def box17503_3_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram687_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a0431043814081a04184a0a18040a1a0818031))).map Grid.toRows)
private def box17503_3_gram689_run0 : Option (Grid 11) := box17503_3_gram689_run0Rows.map Grid.ofRows
private theorem box17503_3_gram689_run0_eq : (box17503_3_gram687_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a0431043814081a04184a0a18040a1a0818031)) = box17503_3_gram689_run0 := by decide +kernel

private def box17503_3_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram689_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a04310))).map Grid.toRows)
private def box17503_3_gram689_run8 : Option (Grid 11) := box17503_3_gram689_run8Rows.map Grid.ofRows
private theorem box17503_3_gram689_run8_eq : (box17503_3_gram689_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a04310)) = box17503_3_gram689_run8 := by decide +kernel

private def box17503_3_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram689_run8.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a0))).map Grid.toRows)
private def box17503_3_gram689_run16 : Option (Grid 11) := box17503_3_gram689_run16Rows.map Grid.ofRows
private theorem box17503_3_gram689_run16_eq : (box17503_3_gram689_run8.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081a0418041403184a0)) = box17503_3_gram689_run16 := by decide +kernel

private def box17503_3_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram689_run16.bind (run row17503Orientation.signs 2 0x80414031))).map Grid.toRows)
private def box17503_3_gram689_run24 : Option (Grid 11) := box17503_3_gram689_run24Rows.map Grid.ofRows
private theorem box17503_3_gram689_run24_eq : (box17503_3_gram689_run16.bind (run row17503Orientation.signs 2 0x80414031)) = box17503_3_gram689_run24 := by decide +kernel

private theorem box17503_3_gram689_run : box17503_3_gram687_right.bind (run row17503Orientation.signs 26 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a0431043814081a04184a0a18040a1a0818031) = box17503_3_gram689_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a0431043814081a04184a0a18040a1a0818031 box17503_3_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a04310 box17503_3_gram689_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8041403184a043104381a081a0418041403184a0 box17503_3_gram689_run16_eq (box17503_3_gram689_run24_eq)))

def box17503_3_gram689 : Tree 11 := .close 26 0x8041403184a043104381a081a0418041403184a0a180a140431043818041403184a0431043814081a04184a0a18040a1a0818031
private theorem box17503_3_gram689_checked : box17503_3_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram687_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram689_run (by decide +kernel)

def box17503_3_gram687 : Tree 11 := .split 0 0x0 1 8 (46575634123925) box17503_3_gram688 box17503_3_gram689
private theorem box17503_3_gram687_checked : box17503_3_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram671_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram687_run box17503_3_gram687_left_eq box17503_3_gram687_right_eq box17503_3_gram688_checked box17503_3_gram689_checked

def box17503_3_gram671 : Tree 11 := .split 1 0xa041 8 10 (-41571745234832) box17503_3_gram672 box17503_3_gram687
private theorem box17503_3_gram671_checked : box17503_3_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram657_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram671_run box17503_3_gram671_left_eq box17503_3_gram671_right_eq box17503_3_gram672_checked box17503_3_gram687_checked

def box17503_3_gram657 : Tree 11 := .split 1 0x8731 1 10 (144482044541165) box17503_3_gram658 box17503_3_gram671
theorem box17503_3_gram657_checked : box17503_3_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram656_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram657_run box17503_3_gram657_left_eq box17503_3_gram657_right_eq box17503_3_gram658_checked box17503_3_gram671_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
