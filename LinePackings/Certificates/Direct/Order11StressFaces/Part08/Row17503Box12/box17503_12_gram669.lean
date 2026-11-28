module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram669_run : box17503_12_gram639_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram639_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram639_right

private def box17503_12_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram639_right 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram669_left : Option (Grid 11) := box17503_12_gram669_leftRows.map Grid.ofRows
private theorem box17503_12_gram669_left_eq : splitChild? row17503Orientation.signs box17503_12_gram639_right 0 0 1 8 (55018027423748) false = box17503_12_gram669_left := by decide +kernel

private def box17503_12_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram639_right 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram669_right : Option (Grid 11) := box17503_12_gram669_rightRows.map Grid.ofRows
private theorem box17503_12_gram669_right_eq : splitChild? row17503Orientation.signs box17503_12_gram639_right 0 0 1 8 (55018027423748) true = box17503_12_gram669_right := by decide +kernel

private def box17503_12_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram669_left.bind (run row17503Orientation.signs 3 0x438170818731))).map Grid.toRows)
private def box17503_12_gram670_run0 : Option (Grid 11) := box17503_12_gram670_run0Rows.map Grid.ofRows
private theorem box17503_12_gram670_run0_eq : (box17503_12_gram669_left.bind (run row17503Orientation.signs 3 0x438170818731)) = box17503_12_gram670_run0 := by decide +kernel

private theorem box17503_12_gram670_run : box17503_12_gram669_left.bind (run row17503Orientation.signs 3 0x438170818731) = box17503_12_gram670_run0 :=
  box17503_12_gram670_run0_eq

private def box17503_12_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram670_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
private def box17503_12_gram670_left : Option (Grid 11) := box17503_12_gram670_leftRows.map Grid.ofRows
private theorem box17503_12_gram670_left_eq : splitChild? row17503Orientation.signs box17503_12_gram670_run0 0 0 1 10 (125243122861795) false = box17503_12_gram670_left := by decide +kernel

private def box17503_12_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram670_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
private def box17503_12_gram670_right : Option (Grid 11) := box17503_12_gram670_rightRows.map Grid.ofRows
private theorem box17503_12_gram670_right_eq : splitChild? row17503Orientation.signs box17503_12_gram670_run0 0 0 1 10 (125243122861795) true = box17503_12_gram670_right := by decide +kernel

private def box17503_12_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram670_left.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_12_gram671_run0 : Option (Grid 11) := box17503_12_gram671_run0Rows.map Grid.ofRows
private theorem box17503_12_gram671_run0_eq : (box17503_12_gram670_left.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_12_gram671_run0 := by decide +kernel

private theorem box17503_12_gram671_run : box17503_12_gram670_left.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_12_gram671_run0 :=
  box17503_12_gram671_run0_eq

def box17503_12_gram671 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_12_gram671_checked : box17503_12_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram670_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram671_run (by decide +kernel)

private def box17503_12_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram670_right.bind (run row17503Orientation.signs 8 0x4310904184314031431091a4a071a0414031))).map Grid.toRows)
private def box17503_12_gram672_run0 : Option (Grid 11) := box17503_12_gram672_run0Rows.map Grid.ofRows
private theorem box17503_12_gram672_run0_eq : (box17503_12_gram670_right.bind (run row17503Orientation.signs 8 0x4310904184314031431091a4a071a0414031)) = box17503_12_gram672_run0 := by decide +kernel

private def box17503_12_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram672_run0.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_12_gram672_run8 : Option (Grid 11) := box17503_12_gram672_run8Rows.map Grid.ofRows
private theorem box17503_12_gram672_run8_eq : (box17503_12_gram672_run0.bind (run row17503Orientation.signs 1 0x4310)) = box17503_12_gram672_run8 := by decide +kernel

private theorem box17503_12_gram672_run : box17503_12_gram670_right.bind (run row17503Orientation.signs 9 0x4310904184314031431091a4a071a0414031) = box17503_12_gram672_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4310904184314031431091a4a071a0414031 box17503_12_gram672_run0_eq (box17503_12_gram672_run8_eq)

private def box17503_12_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram672_run8 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram672_left : Option (Grid 11) := box17503_12_gram672_leftRows.map Grid.ofRows
private theorem box17503_12_gram672_left_eq : splitChild? row17503Orientation.signs box17503_12_gram672_run8 0 0 8 10 (-125243122861796) false = box17503_12_gram672_left := by decide +kernel

private def box17503_12_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram672_run8 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram672_right : Option (Grid 11) := box17503_12_gram672_rightRows.map Grid.ofRows
private theorem box17503_12_gram672_right_eq : splitChild? row17503Orientation.signs box17503_12_gram672_run8 0 0 8 10 (-125243122861796) true = box17503_12_gram672_right := by decide +kernel

private def box17503_12_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram672_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_12_gram673_run0 : Option (Grid 11) := box17503_12_gram673_run0Rows.map Grid.ofRows
private theorem box17503_12_gram673_run0_eq : (box17503_12_gram672_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_12_gram673_run0 := by decide +kernel

private theorem box17503_12_gram673_run : box17503_12_gram672_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_12_gram673_run0 :=
  box17503_12_gram673_run0_eq

private def box17503_12_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram673_run0 0 0 1 8 (30886702029658) false).map Grid.toRows)
private def box17503_12_gram673_left : Option (Grid 11) := box17503_12_gram673_leftRows.map Grid.ofRows
private theorem box17503_12_gram673_left_eq : splitChild? row17503Orientation.signs box17503_12_gram673_run0 0 0 1 8 (30886702029658) false = box17503_12_gram673_left := by decide +kernel

private def box17503_12_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram673_run0 0 0 1 8 (30886702029658) true).map Grid.toRows)
private def box17503_12_gram673_right : Option (Grid 11) := box17503_12_gram673_rightRows.map Grid.ofRows
private theorem box17503_12_gram673_right_eq : splitChild? row17503Orientation.signs box17503_12_gram673_run0 0 0 1 8 (30886702029658) true = box17503_12_gram673_right := by decide +kernel

private def box17503_12_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram673_left.bind (run row17503Orientation.signs 8 0x8041403184a0431080a14381a08140818431))).map Grid.toRows)
private def box17503_12_gram674_run0 : Option (Grid 11) := box17503_12_gram674_run0Rows.map Grid.ofRows
private theorem box17503_12_gram674_run0_eq : (box17503_12_gram673_left.bind (run row17503Orientation.signs 8 0x8041403184a0431080a14381a08140818431)) = box17503_12_gram674_run0 := by decide +kernel

private def box17503_12_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram674_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_12_gram674_run8 : Option (Grid 11) := box17503_12_gram674_run8Rows.map Grid.ofRows
private theorem box17503_12_gram674_run8_eq : (box17503_12_gram674_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_12_gram674_run8 := by decide +kernel

private theorem box17503_12_gram674_run : box17503_12_gram673_left.bind (run row17503Orientation.signs 9 0x8041403184a0431080a14381a08140818431) = box17503_12_gram674_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041403184a0431080a14381a08140818431 box17503_12_gram674_run0_eq (box17503_12_gram674_run8_eq)

def box17503_12_gram674 : Tree 11 := .close 9 0x8041403184a0431080a14381a08140818431
private theorem box17503_12_gram674_checked : box17503_12_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram673_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram674_run (by decide +kernel)

private def box17503_12_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram673_right.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a8918460844081867184a021809781a08140818031))).map Grid.toRows)
private def box17503_12_gram675_run0 : Option (Grid 11) := box17503_12_gram675_run0Rows.map Grid.ofRows
private theorem box17503_12_gram675_run0_eq : (box17503_12_gram673_right.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a8918460844081867184a021809781a08140818031)) = box17503_12_gram675_run0 := by decide +kernel

private def box17503_12_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram675_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a891846084))).map Grid.toRows)
private def box17503_12_gram675_run8 : Option (Grid 11) := box17503_12_gram675_run8Rows.map Grid.ofRows
private theorem box17503_12_gram675_run8_eq : (box17503_12_gram675_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a891846084)) = box17503_12_gram675_run8 := by decide +kernel

private def box17503_12_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram675_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605282a192814081))).map Grid.toRows)
private def box17503_12_gram675_run16 : Option (Grid 11) := box17503_12_gram675_run16Rows.map Grid.ofRows
private theorem box17503_12_gram675_run16_eq : (box17503_12_gram675_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590849062605282a192814081)) = box17503_12_gram675_run16 := by decide +kernel

private def box17503_12_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram675_run16.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_12_gram675_run24 : Option (Grid 11) := box17503_12_gram675_run24Rows.map Grid.ofRows
private theorem box17503_12_gram675_run24_eq : (box17503_12_gram675_run16.bind (run row17503Orientation.signs 1 0xa940)) = box17503_12_gram675_run24 := by decide +kernel

private theorem box17503_12_gram675_run : box17503_12_gram673_right.bind (run row17503Orientation.signs 25 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a8918460844081867184a021809781a08140818031) = box17503_12_gram675_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a8918460844081867184a021809781a08140818031 box17503_12_gram675_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a891846084 box17503_12_gram675_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a28590849062605282a192814081 box17503_12_gram675_run16_eq (box17503_12_gram675_run24_eq)))

def box17503_12_gram675 : Tree 11 := .close 25 0xa940a920a28590849062605282a1928140819271804184a082a0a21050a8918460844081867184a021809781a08140818031
private theorem box17503_12_gram675_checked : box17503_12_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram673_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram675_run (by decide +kernel)

def box17503_12_gram673 : Tree 11 := .split 1 0x82a5 1 8 (30886702029658) box17503_12_gram674 box17503_12_gram675
private theorem box17503_12_gram673_checked : box17503_12_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram672_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram673_run box17503_12_gram673_left_eq box17503_12_gram673_right_eq box17503_12_gram674_checked box17503_12_gram675_checked

private def box17503_12_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram672_right.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0a250a310431050a850a280a140a1a081))).map Grid.toRows)
private def box17503_12_gram676_run0 : Option (Grid 11) := box17503_12_gram676_run0Rows.map Grid.ofRows
private theorem box17503_12_gram676_run0_eq : (box17503_12_gram672_right.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0a250a310431050a850a280a140a1a081)) = box17503_12_gram676_run0 := by decide +kernel

private def box17503_12_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram676_run0.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0))).map Grid.toRows)
private def box17503_12_gram676_run8 : Option (Grid 11) := box17503_12_gram676_run8Rows.map Grid.ofRows
private theorem box17503_12_gram676_run8_eq : (box17503_12_gram676_run0.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0)) = box17503_12_gram676_run8 := by decide +kernel

private def box17503_12_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram676_run8.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381))).map Grid.toRows)
private def box17503_12_gram676_run16 : Option (Grid 11) := box17503_12_gram676_run16Rows.map Grid.ofRows
private theorem box17503_12_gram676_run16_eq : (box17503_12_gram676_run8.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381)) = box17503_12_gram676_run16 := by decide +kernel

private def box17503_12_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram676_run16.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a980))).map Grid.toRows)
private def box17503_12_gram676_run24 : Option (Grid 11) := box17503_12_gram676_run24Rows.map Grid.ofRows
private theorem box17503_12_gram676_run24_eq : (box17503_12_gram676_run16.bind (run row17503Orientation.signs 8 0x906260526032928190818041403184a092a082a032a081a021a0a980)) = box17503_12_gram676_run24 := by decide +kernel

private def box17503_12_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram676_run24.bind (run row17503Orientation.signs 6 0x906260526032928190818041))).map Grid.toRows)
private def box17503_12_gram676_run32 : Option (Grid 11) := box17503_12_gram676_run32Rows.map Grid.ofRows
private theorem box17503_12_gram676_run32_eq : (box17503_12_gram676_run24.bind (run row17503Orientation.signs 6 0x906260526032928190818041)) = box17503_12_gram676_run32 := by decide +kernel

private theorem box17503_12_gram676_run : box17503_12_gram672_right.bind (run row17503Orientation.signs 38 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0a250a310431050a850a280a140a1a081) = box17503_12_gram676_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0a250a310431050a850a280a140a1a081 box17503_12_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0 box17503_12_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381 box17503_12_gram676_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x906260526032928190818041403184a092a082a032a081a021a0a980 box17503_12_gram676_run24_eq (box17503_12_gram676_run32_eq))))

def box17503_12_gram676 : Tree 11 := .close 38 0x906260526032928190818041403184a092a082a032a081a021a0a9809280825050a8a2859184908450a24381a081908140818041843184a082a081a0a250a310431050a850a280a140a1a081
private theorem box17503_12_gram676_checked : box17503_12_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram672_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram676_run (by decide +kernel)

def box17503_12_gram672 : Tree 11 := .split 9 0x4310904184314031431091a4a071a0414031 8 10 (-125243122861796) box17503_12_gram673 box17503_12_gram676
private theorem box17503_12_gram672_checked : box17503_12_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram670_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram672_run box17503_12_gram672_left_eq box17503_12_gram672_right_eq box17503_12_gram673_checked box17503_12_gram676_checked

def box17503_12_gram670 : Tree 11 := .split 3 0x438170818731 1 10 (125243122861795) box17503_12_gram671 box17503_12_gram672
private theorem box17503_12_gram670_checked : box17503_12_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram669_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram670_run box17503_12_gram670_left_eq box17503_12_gram670_right_eq box17503_12_gram671_checked box17503_12_gram672_checked

private def box17503_12_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram669_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram677_run0 : Option (Grid 11) := box17503_12_gram677_run0Rows.map Grid.ofRows
private theorem box17503_12_gram677_run0_eq : (box17503_12_gram669_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram677_run0 := by decide +kernel

private theorem box17503_12_gram677_run : box17503_12_gram669_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram677_run0 :=
  box17503_12_gram677_run0_eq

private def box17503_12_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram677_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
private def box17503_12_gram677_left : Option (Grid 11) := box17503_12_gram677_leftRows.map Grid.ofRows
private theorem box17503_12_gram677_left_eq : splitChild? row17503Orientation.signs box17503_12_gram677_run0 0 0 1 10 (125243122861795) false = box17503_12_gram677_left := by decide +kernel

private def box17503_12_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram677_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
private def box17503_12_gram677_right : Option (Grid 11) := box17503_12_gram677_rightRows.map Grid.ofRows
private theorem box17503_12_gram677_right_eq : splitChild? row17503Orientation.signs box17503_12_gram677_run0 0 0 1 10 (125243122861795) true = box17503_12_gram677_right := by decide +kernel

private def box17503_12_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram677_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_12_gram678_run0 : Option (Grid 11) := box17503_12_gram678_run0Rows.map Grid.ofRows
private theorem box17503_12_gram678_run0_eq : (box17503_12_gram677_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_12_gram678_run0 := by decide +kernel

private theorem box17503_12_gram678_run : box17503_12_gram677_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_12_gram678_run0 :=
  box17503_12_gram678_run0_eq

private def box17503_12_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram678_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram678_left : Option (Grid 11) := box17503_12_gram678_leftRows.map Grid.ofRows
private theorem box17503_12_gram678_left_eq : splitChild? row17503Orientation.signs box17503_12_gram678_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram678_left := by decide +kernel

private def box17503_12_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram678_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram678_right : Option (Grid 11) := box17503_12_gram678_rightRows.map Grid.ofRows
private theorem box17503_12_gram678_right_eq : splitChild? row17503Orientation.signs box17503_12_gram678_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram678_right := by decide +kernel

private def box17503_12_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram678_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_12_gram679_run0 : Option (Grid 11) := box17503_12_gram679_run0Rows.map Grid.ofRows
private theorem box17503_12_gram679_run0_eq : (box17503_12_gram678_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1)) = box17503_12_gram679_run0 := by decide +kernel

private theorem box17503_12_gram679_run : box17503_12_gram678_left.bind (run row17503Orientation.signs 6 0xa081a041408182a5a28584a1) = box17503_12_gram679_run0 :=
  box17503_12_gram679_run0_eq

private def box17503_12_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram679_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram679_left : Option (Grid 11) := box17503_12_gram679_leftRows.map Grid.ofRows
private theorem box17503_12_gram679_left_eq : splitChild? row17503Orientation.signs box17503_12_gram679_run0 0 0 1 8 (79149352817838) false = box17503_12_gram679_left := by decide +kernel

private def box17503_12_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram679_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram679_right : Option (Grid 11) := box17503_12_gram679_rightRows.map Grid.ofRows
private theorem box17503_12_gram679_right_eq : splitChild? row17503Orientation.signs box17503_12_gram679_run0 0 0 1 8 (79149352817838) true = box17503_12_gram679_right := by decide +kernel

private def box17503_12_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram679_left.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a285918482a1408184a02180a0814081803184a0))).map Grid.toRows)
private def box17503_12_gram680_run0 : Option (Grid 11) := box17503_12_gram680_run0Rows.map Grid.ofRows
private theorem box17503_12_gram680_run0_eq : (box17503_12_gram679_left.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a285918482a1408184a02180a0814081803184a0)) = box17503_12_gram680_run0 := by decide +kernel

private def box17503_12_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram680_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a2859184))).map Grid.toRows)
private def box17503_12_gram680_run8 : Option (Grid 11) := box17503_12_gram680_run8Rows.map Grid.ofRows
private theorem box17503_12_gram680_run8_eq : (box17503_12_gram680_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a2859184)) = box17503_12_gram680_run8 := by decide +kernel

private def box17503_12_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram680_run8.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08290626032a981928192419041))).map Grid.toRows)
private def box17503_12_gram680_run16 : Option (Grid 11) := box17503_12_gram680_run16Rows.map Grid.ofRows
private theorem box17503_12_gram680_run16_eq : (box17503_12_gram680_run8.bind (run row17503Orientation.signs 8 0xa940a920a285908490a2a08290626032a981928192419041)) = box17503_12_gram680_run16 := by decide +kernel

private def box17503_12_gram680_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram680_run16.bind (run row17503Orientation.signs 4 0xa940a920a2859084))).map Grid.toRows)
private def box17503_12_gram680_run24 : Option (Grid 11) := box17503_12_gram680_run24Rows.map Grid.ofRows
private theorem box17503_12_gram680_run24_eq : (box17503_12_gram680_run16.bind (run row17503Orientation.signs 4 0xa940a920a2859084)) = box17503_12_gram680_run24 := by decide +kernel

private theorem box17503_12_gram680_run : box17503_12_gram679_left.bind (run row17503Orientation.signs 28 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a285918482a1408184a02180a0814081803184a0) = box17503_12_gram680_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a285918482a1408184a02180a0814081803184a0 box17503_12_gram680_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a2859184 box17503_12_gram680_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a920a285908490a2a08290626032a981928192419041 box17503_12_gram680_run16_eq (box17503_12_gram680_run24_eq)))

def box17503_12_gram680 : Tree 11 := .close 28 0xa940a920a285908490a2a08290626032a98192819241904182a0428021804210321021a8a285918482a1408184a02180a0814081803184a0
private theorem box17503_12_gram680_checked : box17503_12_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram679_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram680_run (by decide +kernel)

private def box17503_12_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram679_right.bind (run row17503Orientation.signs 8 0x4081518384a053a8a381a08140818731803184a0))).map Grid.toRows)
private def box17503_12_gram681_run0 : Option (Grid 11) := box17503_12_gram681_run0Rows.map Grid.ofRows
private theorem box17503_12_gram681_run0_eq : (box17503_12_gram679_right.bind (run row17503Orientation.signs 8 0x4081518384a053a8a381a08140818731803184a0)) = box17503_12_gram681_run0 := by decide +kernel

private def box17503_12_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram681_run0.bind (run row17503Orientation.signs 2 0x40815183))).map Grid.toRows)
private def box17503_12_gram681_run8 : Option (Grid 11) := box17503_12_gram681_run8Rows.map Grid.ofRows
private theorem box17503_12_gram681_run8_eq : (box17503_12_gram681_run0.bind (run row17503Orientation.signs 2 0x40815183)) = box17503_12_gram681_run8 := by decide +kernel

private theorem box17503_12_gram681_run : box17503_12_gram679_right.bind (run row17503Orientation.signs 10 0x4081518384a053a8a381a08140818731803184a0) = box17503_12_gram681_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4081518384a053a8a381a08140818731803184a0 box17503_12_gram681_run0_eq (box17503_12_gram681_run8_eq)

private def box17503_12_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram681_run8 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram681_left : Option (Grid 11) := box17503_12_gram681_leftRows.map Grid.ofRows
private theorem box17503_12_gram681_left_eq : splitChild? row17503Orientation.signs box17503_12_gram681_run8 0 0 1 10 (112815980040712) false = box17503_12_gram681_left := by decide +kernel

private def box17503_12_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram681_run8 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram681_right : Option (Grid 11) := box17503_12_gram681_rightRows.map Grid.ofRows
private theorem box17503_12_gram681_right_eq : splitChild? row17503Orientation.signs box17503_12_gram681_run8 0 0 1 10 (112815980040712) true = box17503_12_gram681_right := by decide +kernel

private def box17503_12_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram681_left.bind (run row17503Orientation.signs 8 0x74a174304381408184a0408184a070a8a081))).map Grid.toRows)
private def box17503_12_gram682_run0 : Option (Grid 11) := box17503_12_gram682_run0Rows.map Grid.ofRows
private theorem box17503_12_gram682_run0_eq : (box17503_12_gram681_left.bind (run row17503Orientation.signs 8 0x74a174304381408184a0408184a070a8a081)) = box17503_12_gram682_run0 := by decide +kernel

private def box17503_12_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram682_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_12_gram682_run8 : Option (Grid 11) := box17503_12_gram682_run8Rows.map Grid.ofRows
private theorem box17503_12_gram682_run8_eq : (box17503_12_gram682_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_12_gram682_run8 := by decide +kernel

private theorem box17503_12_gram682_run : box17503_12_gram681_left.bind (run row17503Orientation.signs 9 0x74a174304381408184a0408184a070a8a081) = box17503_12_gram682_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a174304381408184a0408184a070a8a081 box17503_12_gram682_run0_eq (box17503_12_gram682_run8_eq)

private def box17503_12_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram682_run8 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram682_left : Option (Grid 11) := box17503_12_gram682_leftRows.map Grid.ofRows
private theorem box17503_12_gram682_left_eq : splitChild? row17503Orientation.signs box17503_12_gram682_run8 0 0 8 10 (-137670265682879) false = box17503_12_gram682_left := by decide +kernel

private def box17503_12_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram682_run8 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram682_right : Option (Grid 11) := box17503_12_gram682_rightRows.map Grid.ofRows
private theorem box17503_12_gram682_right_eq : splitChild? row17503Orientation.signs box17503_12_gram682_run8 0 0 8 10 (-137670265682879) true = box17503_12_gram682_right := by decide +kernel

private def box17503_12_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram682_left.bind (run row17503Orientation.signs 8 0x21a721877296a28592a182a19781a251a980218051a882a591849084718387a1a08184a0))).map Grid.toRows)
private def box17503_12_gram683_run0 : Option (Grid 11) := box17503_12_gram683_run0Rows.map Grid.ofRows
private theorem box17503_12_gram683_run0_eq : (box17503_12_gram682_left.bind (run row17503Orientation.signs 8 0x21a721877296a28592a182a19781a251a980218051a882a591849084718387a1a08184a0)) = box17503_12_gram683_run0 := by decide +kernel

private def box17503_12_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram683_run0.bind (run row17503Orientation.signs 8 0x21a721877296a28592a182a19781a251a9802180))).map Grid.toRows)
private def box17503_12_gram683_run8 : Option (Grid 11) := box17503_12_gram683_run8Rows.map Grid.ofRows
private theorem box17503_12_gram683_run8_eq : (box17503_12_gram683_run0.bind (run row17503Orientation.signs 8 0x21a721877296a28592a182a19781a251a9802180)) = box17503_12_gram683_run8 := by decide +kernel

private def box17503_12_gram683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram683_run8.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_12_gram683_run16 : Option (Grid 11) := box17503_12_gram683_run16Rows.map Grid.ofRows
private theorem box17503_12_gram683_run16_eq : (box17503_12_gram683_run8.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_12_gram683_run16 := by decide +kernel

private theorem box17503_12_gram683_run : box17503_12_gram682_left.bind (run row17503Orientation.signs 18 0x21a721877296a28592a182a19781a251a980218051a882a591849084718387a1a08184a0) = box17503_12_gram683_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a721877296a28592a182a19781a251a980218051a882a591849084718387a1a08184a0 box17503_12_gram683_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a721877296a28592a182a19781a251a9802180 box17503_12_gram683_run8_eq (box17503_12_gram683_run16_eq))

def box17503_12_gram683 : Tree 11 := .close 18 0x21a721877296a28592a182a19781a251a980218051a882a591849084718387a1a08184a0
private theorem box17503_12_gram683_checked : box17503_12_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram682_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram683_run (by decide +kernel)

private def box17503_12_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram682_right.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a08770a49184718350a287a1a081408184a0))).map Grid.toRows)
private def box17503_12_gram684_run0 : Option (Grid 11) := box17503_12_gram684_run0Rows.map Grid.ofRows
private theorem box17503_12_gram684_run0_eq : (box17503_12_gram682_right.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a08770a49184718350a287a1a081408184a0)) = box17503_12_gram684_run0 := by decide +kernel

private def box17503_12_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram684_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a087))).map Grid.toRows)
private def box17503_12_gram684_run8 : Option (Grid 11) := box17503_12_gram684_run8Rows.map Grid.ofRows
private theorem box17503_12_gram684_run8_eq : (box17503_12_gram684_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a087)) = box17503_12_gram684_run8 := by decide +kernel

private def box17503_12_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram684_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a2857285918482a1a981))).map Grid.toRows)
private def box17503_12_gram684_run16 : Option (Grid 11) := box17503_12_gram684_run16Rows.map Grid.ofRows
private theorem box17503_12_gram684_run16_eq : (box17503_12_gram684_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a2857285918482a1a981)) = box17503_12_gram684_run16 := by decide +kernel

private def box17503_12_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram684_run16.bind (run row17503Orientation.signs 4 0x8021218021308210))).map Grid.toRows)
private def box17503_12_gram684_run24 : Option (Grid 11) := box17503_12_gram684_run24Rows.map Grid.ofRows
private theorem box17503_12_gram684_run24_eq : (box17503_12_gram684_run16.bind (run row17503Orientation.signs 4 0x8021218021308210)) = box17503_12_gram684_run24 := by decide +kernel

private theorem box17503_12_gram684_run : box17503_12_gram682_right.bind (run row17503Orientation.signs 28 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a08770a49184718350a287a1a081408184a0) = box17503_12_gram684_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a08770a49184718350a287a1a081408184a0 box17503_12_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a087 box17503_12_gram684_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8021218021308210321021a99276a2857285918482a1a981 box17503_12_gram684_run16_eq (box17503_12_gram684_run24_eq)))

def box17503_12_gram684 : Tree 11 := .close 28 0x8021218021308210321021a99276a2857285918482a1a9819781a25184a0215075a851a850a8a08770a49184718350a287a1a081408184a0
private theorem box17503_12_gram684_checked : box17503_12_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram682_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram684_run (by decide +kernel)

def box17503_12_gram682 : Tree 11 := .split 9 0x74a174304381408184a0408184a070a8a081 8 10 (-137670265682879) box17503_12_gram683 box17503_12_gram684
private theorem box17503_12_gram682_checked : box17503_12_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram681_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram682_run box17503_12_gram682_left_eq box17503_12_gram682_right_eq box17503_12_gram683_checked box17503_12_gram684_checked

private def box17503_12_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram681_right.bind (run row17503Orientation.signs 4 0x9041918484a0a041))).map Grid.toRows)
private def box17503_12_gram685_run0 : Option (Grid 11) := box17503_12_gram685_run0Rows.map Grid.ofRows
private theorem box17503_12_gram685_run0_eq : (box17503_12_gram681_right.bind (run row17503Orientation.signs 4 0x9041918484a0a041)) = box17503_12_gram685_run0 := by decide +kernel

private theorem box17503_12_gram685_run : box17503_12_gram681_right.bind (run row17503Orientation.signs 4 0x9041918484a0a041) = box17503_12_gram685_run0 :=
  box17503_12_gram685_run0_eq

private def box17503_12_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram685_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram685_left : Option (Grid 11) := box17503_12_gram685_leftRows.map Grid.ofRows
private theorem box17503_12_gram685_left_eq : splitChild? row17503Orientation.signs box17503_12_gram685_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram685_left := by decide +kernel

private def box17503_12_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram685_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram685_right : Option (Grid 11) := box17503_12_gram685_rightRows.map Grid.ofRows
private theorem box17503_12_gram685_right_eq : splitChild? row17503Orientation.signs box17503_12_gram685_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram685_right := by decide +kernel

private def box17503_12_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram685_left.bind (run row17503Orientation.signs 8 0x108380a2a092905292a195802180a285908482a1a25184a0a980218051a850a882a5a0814081))).map Grid.toRows)
private def box17503_12_gram686_run0 : Option (Grid 11) := box17503_12_gram686_run0Rows.map Grid.ofRows
private theorem box17503_12_gram686_run0_eq : (box17503_12_gram685_left.bind (run row17503Orientation.signs 8 0x108380a2a092905292a195802180a285908482a1a25184a0a980218051a850a882a5a0814081)) = box17503_12_gram686_run0 := by decide +kernel

private def box17503_12_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram686_run0.bind (run row17503Orientation.signs 8 0x108380a2a092905292a195802180a285908482a1a251))).map Grid.toRows)
private def box17503_12_gram686_run8 : Option (Grid 11) := box17503_12_gram686_run8Rows.map Grid.ofRows
private theorem box17503_12_gram686_run8_eq : (box17503_12_gram686_run0.bind (run row17503Orientation.signs 8 0x108380a2a092905292a195802180a285908482a1a251)) = box17503_12_gram686_run8 := by decide +kernel

private def box17503_12_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram686_run8.bind (run row17503Orientation.signs 3 0x108380a2a092))).map Grid.toRows)
private def box17503_12_gram686_run16 : Option (Grid 11) := box17503_12_gram686_run16Rows.map Grid.ofRows
private theorem box17503_12_gram686_run16_eq : (box17503_12_gram686_run8.bind (run row17503Orientation.signs 3 0x108380a2a092)) = box17503_12_gram686_run16 := by decide +kernel

private theorem box17503_12_gram686_run : box17503_12_gram685_left.bind (run row17503Orientation.signs 19 0x108380a2a092905292a195802180a285908482a1a25184a0a980218051a850a882a5a0814081) = box17503_12_gram686_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x108380a2a092905292a195802180a285908482a1a25184a0a980218051a850a882a5a0814081 box17503_12_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x108380a2a092905292a195802180a285908482a1a251 box17503_12_gram686_run8_eq (box17503_12_gram686_run16_eq))

def box17503_12_gram686 : Tree 11 := .close 19 0x108380a2a092905292a195802180a285908482a1a25184a0a980218051a850a882a5a0814081
private theorem box17503_12_gram686_checked : box17503_12_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram685_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram686_run (by decide +kernel)

private def box17503_12_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram685_right.bind (run row17503Orientation.signs 8 0x729692a1a981978195809184908484a0408184a042a051a850a8718387a1a0814081))).map Grid.toRows)
private def box17503_12_gram687_run0 : Option (Grid 11) := box17503_12_gram687_run0Rows.map Grid.ofRows
private theorem box17503_12_gram687_run0_eq : (box17503_12_gram685_right.bind (run row17503Orientation.signs 8 0x729692a1a981978195809184908484a0408184a042a051a850a8718387a1a0814081)) = box17503_12_gram687_run0 := by decide +kernel

private def box17503_12_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram687_run0.bind (run row17503Orientation.signs 8 0x729692a1a981978195809184908484a04081))).map Grid.toRows)
private def box17503_12_gram687_run8 : Option (Grid 11) := box17503_12_gram687_run8Rows.map Grid.ofRows
private theorem box17503_12_gram687_run8_eq : (box17503_12_gram687_run0.bind (run row17503Orientation.signs 8 0x729692a1a981978195809184908484a04081)) = box17503_12_gram687_run8 := by decide +kernel

private def box17503_12_gram687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram687_run8.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_12_gram687_run16 : Option (Grid 11) := box17503_12_gram687_run16Rows.map Grid.ofRows
private theorem box17503_12_gram687_run16_eq : (box17503_12_gram687_run8.bind (run row17503Orientation.signs 1 0x7296)) = box17503_12_gram687_run16 := by decide +kernel

private theorem box17503_12_gram687_run : box17503_12_gram685_right.bind (run row17503Orientation.signs 17 0x729692a1a981978195809184908484a0408184a042a051a850a8718387a1a0814081) = box17503_12_gram687_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x729692a1a981978195809184908484a0408184a042a051a850a8718387a1a0814081 box17503_12_gram687_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x729692a1a981978195809184908484a04081 box17503_12_gram687_run8_eq (box17503_12_gram687_run16_eq))

private def box17503_12_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram687_run16 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram687_left : Option (Grid 11) := box17503_12_gram687_leftRows.map Grid.ofRows
private theorem box17503_12_gram687_left_eq : splitChild? row17503Orientation.signs box17503_12_gram687_run16 0 0 1 8 (91215015514883) false = box17503_12_gram687_left := by decide +kernel

private def box17503_12_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram687_run16 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram687_right : Option (Grid 11) := box17503_12_gram687_rightRows.map Grid.ofRows
private theorem box17503_12_gram687_right_eq : splitChild? row17503Orientation.signs box17503_12_gram687_run16 0 0 1 8 (91215015514883) true = box17503_12_gram687_right := by decide +kernel

private def box17503_12_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram687_left.bind (run row17503Orientation.signs 8 0x50a250929582508292a182a1a28190818271a25180312180))).map Grid.toRows)
private def box17503_12_gram688_run0 : Option (Grid 11) := box17503_12_gram688_run0Rows.map Grid.ofRows
private theorem box17503_12_gram688_run0_eq : (box17503_12_gram687_left.bind (run row17503Orientation.signs 8 0x50a250929582508292a182a1a28190818271a25180312180)) = box17503_12_gram688_run0 := by decide +kernel

private def box17503_12_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram688_run0.bind (run row17503Orientation.signs 4 0x50a2509295825082))).map Grid.toRows)
private def box17503_12_gram688_run8 : Option (Grid 11) := box17503_12_gram688_run8Rows.map Grid.ofRows
private theorem box17503_12_gram688_run8_eq : (box17503_12_gram688_run0.bind (run row17503Orientation.signs 4 0x50a2509295825082)) = box17503_12_gram688_run8 := by decide +kernel

private theorem box17503_12_gram688_run : box17503_12_gram687_left.bind (run row17503Orientation.signs 12 0x50a250929582508292a182a1a28190818271a25180312180) = box17503_12_gram688_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x50a250929582508292a182a1a28190818271a25180312180 box17503_12_gram688_run0_eq (box17503_12_gram688_run8_eq)

def box17503_12_gram688 : Tree 11 := .close 12 0x50a250929582508292a182a1a28190818271a25180312180
private theorem box17503_12_gram688_checked : box17503_12_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram687_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram688_run (by decide +kernel)

private def box17503_12_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram687_right.bind (run row17503Orientation.signs 8 0x905292a1a2818271a2519580218082404210908450a2a98140818031))).map Grid.toRows)
private def box17503_12_gram689_run0 : Option (Grid 11) := box17503_12_gram689_run0Rows.map Grid.ofRows
private theorem box17503_12_gram689_run0_eq : (box17503_12_gram687_right.bind (run row17503Orientation.signs 8 0x905292a1a2818271a2519580218082404210908450a2a98140818031)) = box17503_12_gram689_run0 := by decide +kernel

private def box17503_12_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram689_run0.bind (run row17503Orientation.signs 6 0x905292a1a2818271a2519580))).map Grid.toRows)
private def box17503_12_gram689_run8 : Option (Grid 11) := box17503_12_gram689_run8Rows.map Grid.ofRows
private theorem box17503_12_gram689_run8_eq : (box17503_12_gram689_run0.bind (run row17503Orientation.signs 6 0x905292a1a2818271a2519580)) = box17503_12_gram689_run8 := by decide +kernel

private theorem box17503_12_gram689_run : box17503_12_gram687_right.bind (run row17503Orientation.signs 14 0x905292a1a2818271a2519580218082404210908450a2a98140818031) = box17503_12_gram689_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a2818271a2519580218082404210908450a2a98140818031 box17503_12_gram689_run0_eq (box17503_12_gram689_run8_eq)

def box17503_12_gram689 : Tree 11 := .close 14 0x905292a1a2818271a2519580218082404210908450a2a98140818031
private theorem box17503_12_gram689_checked : box17503_12_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram687_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram689_run (by decide +kernel)

def box17503_12_gram687 : Tree 11 := .split 17 0x729692a1a981978195809184908484a0408184a042a051a850a8718387a1a0814081 1 8 (91215015514883) box17503_12_gram688 box17503_12_gram689
private theorem box17503_12_gram687_checked : box17503_12_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram685_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram687_run box17503_12_gram687_left_eq box17503_12_gram687_right_eq box17503_12_gram688_checked box17503_12_gram689_checked

def box17503_12_gram685 : Tree 11 := .split 4 0x9041918484a0a041 8 10 (-137670265682879) box17503_12_gram686 box17503_12_gram687
private theorem box17503_12_gram685_checked : box17503_12_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram685_run box17503_12_gram685_left_eq box17503_12_gram685_right_eq box17503_12_gram686_checked box17503_12_gram687_checked

def box17503_12_gram681 : Tree 11 := .split 10 0x4081518384a053a8a381a08140818731803184a0 1 10 (112815980040712) box17503_12_gram682 box17503_12_gram685
private theorem box17503_12_gram681_checked : box17503_12_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram679_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram681_run box17503_12_gram681_left_eq box17503_12_gram681_right_eq box17503_12_gram682_checked box17503_12_gram685_checked

def box17503_12_gram679 : Tree 11 := .split 6 0xa081a041408182a5a28584a1 1 8 (79149352817838) box17503_12_gram680 box17503_12_gram681
private theorem box17503_12_gram679_checked : box17503_12_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram678_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram679_run box17503_12_gram679_left_eq box17503_12_gram679_right_eq box17503_12_gram680_checked box17503_12_gram681_checked

private def box17503_12_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram678_right.bind (run row17503Orientation.signs 8 0x9184408184a0408184a0408184a0a081))).map Grid.toRows)
private def box17503_12_gram690_run0 : Option (Grid 11) := box17503_12_gram690_run0Rows.map Grid.ofRows
private theorem box17503_12_gram690_run0_eq : (box17503_12_gram678_right.bind (run row17503Orientation.signs 8 0x9184408184a0408184a0408184a0a081)) = box17503_12_gram690_run0 := by decide +kernel

private theorem box17503_12_gram690_run : box17503_12_gram678_right.bind (run row17503Orientation.signs 8 0x9184408184a0408184a0408184a0a081) = box17503_12_gram690_run0 :=
  box17503_12_gram690_run0_eq

private def box17503_12_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram690_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram690_left : Option (Grid 11) := box17503_12_gram690_leftRows.map Grid.ofRows
private theorem box17503_12_gram690_left_eq : splitChild? row17503Orientation.signs box17503_12_gram690_run0 0 0 1 8 (79149352817838) false = box17503_12_gram690_left := by decide +kernel

private def box17503_12_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram690_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram690_right : Option (Grid 11) := box17503_12_gram690_rightRows.map Grid.ofRows
private theorem box17503_12_gram690_right_eq : splitChild? row17503Orientation.signs box17503_12_gram690_run0 0 0 1 8 (79149352817838) true = box17503_12_gram690_right := by decide +kernel

private def box17503_12_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram690_left.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a25070a850a850a2a08140819041803184a0))).map Grid.toRows)
private def box17503_12_gram691_run0 : Option (Grid 11) := box17503_12_gram691_run0Rows.map Grid.ofRows
private theorem box17503_12_gram691_run0_eq : (box17503_12_gram690_left.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a25070a850a850a2a08140819041803184a0)) = box17503_12_gram691_run0 := by decide +kernel

private def box17503_12_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram691_run0.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a250))).map Grid.toRows)
private def box17503_12_gram691_run8 : Option (Grid 11) := box17503_12_gram691_run8Rows.map Grid.ofRows
private theorem box17503_12_gram691_run8_eq : (box17503_12_gram691_run0.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a250)) = box17503_12_gram691_run8 := by decide +kernel

private def box17503_12_gram691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram691_run8.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8))).map Grid.toRows)
private def box17503_12_gram691_run16 : Option (Grid 11) := box17503_12_gram691_run16Rows.map Grid.ofRows
private theorem box17503_12_gram691_run16_eq : (box17503_12_gram691_run8.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8)) = box17503_12_gram691_run16 := by decide +kernel

private def box17503_12_gram691_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram691_run16.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081))).map Grid.toRows)
private def box17503_12_gram691_run24 : Option (Grid 11) := box17503_12_gram691_run24Rows.map Grid.ofRows
private theorem box17503_12_gram691_run24_eq : (box17503_12_gram691_run16.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081)) = box17503_12_gram691_run24 := by decide +kernel

private def box17503_12_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram691_run24.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a920))).map Grid.toRows)
private def box17503_12_gram691_run32 : Option (Grid 11) := box17503_12_gram691_run32Rows.map Grid.ofRows
private theorem box17503_12_gram691_run32_eq : (box17503_12_gram691_run24.bind (run row17503Orientation.signs 8 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a920)) = box17503_12_gram691_run32 := by decide +kernel

private def box17503_12_gram691_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram691_run32.bind (run row17503Orientation.signs 7 0x907697a490a470a4a094608490a2))).map Grid.toRows)
private def box17503_12_gram691_run40 : Option (Grid 11) := box17503_12_gram691_run40Rows.map Grid.ofRows
private theorem box17503_12_gram691_run40_eq : (box17503_12_gram691_run32.bind (run row17503Orientation.signs 7 0x907697a490a470a4a094608490a2)) = box17503_12_gram691_run40 := by decide +kernel

private theorem box17503_12_gram691_run : box17503_12_gram690_left.bind (run row17503Orientation.signs 47 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a25070a850a850a2a08140819041803184a0) = box17503_12_gram691_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a25070a850a850a2a08140819041803184a0 box17503_12_gram691_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a250 box17503_12_gram691_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8 box17503_12_gram691_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081 box17503_12_gram691_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a920 box17503_12_gram691_run32_eq (box17503_12_gram691_run40_eq)))))

def box17503_12_gram691 : Tree 11 := .close 47 0x907697a490a470a4a094608490a28692976292a172a1a94074302130a92043103210a285905292a1a98143819081408184a082a09580a9402130321021a8a2859184908482a1408184a021a0a25070a850a850a2a08140819041803184a0
private theorem box17503_12_gram691_checked : box17503_12_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram690_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram691_run (by decide +kernel)

private def box17503_12_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram690_right.bind (run row17503Orientation.signs 5 0xa0814081904187318031))).map Grid.toRows)
private def box17503_12_gram692_run0 : Option (Grid 11) := box17503_12_gram692_run0Rows.map Grid.ofRows
private theorem box17503_12_gram692_run0_eq : (box17503_12_gram690_right.bind (run row17503Orientation.signs 5 0xa0814081904187318031)) = box17503_12_gram692_run0 := by decide +kernel

private theorem box17503_12_gram692_run : box17503_12_gram690_right.bind (run row17503Orientation.signs 5 0xa0814081904187318031) = box17503_12_gram692_run0 :=
  box17503_12_gram692_run0_eq

private def box17503_12_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram692_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram692_left : Option (Grid 11) := box17503_12_gram692_leftRows.map Grid.ofRows
private theorem box17503_12_gram692_left_eq : splitChild? row17503Orientation.signs box17503_12_gram692_run0 0 0 1 10 (112815980040712) false = box17503_12_gram692_left := by decide +kernel

private def box17503_12_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram692_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram692_right : Option (Grid 11) := box17503_12_gram692_rightRows.map Grid.ofRows
private theorem box17503_12_gram692_right_eq : splitChild? row17503Orientation.signs box17503_12_gram692_run0 0 0 1 10 (112815980040712) true = box17503_12_gram692_right := by decide +kernel

private def box17503_12_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram692_left.bind (run row17503Orientation.signs 8 0x9276928572859781873182a09580a25075a850a8a087918490847183817350a287a184a070a887a3a381a081))).map Grid.toRows)
private def box17503_12_gram693_run0 : Option (Grid 11) := box17503_12_gram693_run0Rows.map Grid.ofRows
private theorem box17503_12_gram693_run0_eq : (box17503_12_gram692_left.bind (run row17503Orientation.signs 8 0x9276928572859781873182a09580a25075a850a8a087918490847183817350a287a184a070a887a3a381a081)) = box17503_12_gram693_run0 := by decide +kernel

private def box17503_12_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram693_run0.bind (run row17503Orientation.signs 8 0x9276928572859781873182a09580a25075a850a8a087918490847183))).map Grid.toRows)
private def box17503_12_gram693_run8 : Option (Grid 11) := box17503_12_gram693_run8Rows.map Grid.ofRows
private theorem box17503_12_gram693_run8_eq : (box17503_12_gram693_run0.bind (run row17503Orientation.signs 8 0x9276928572859781873182a09580a25075a850a8a087918490847183)) = box17503_12_gram693_run8 := by decide +kernel

private def box17503_12_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram693_run8.bind (run row17503Orientation.signs 6 0x9276928572859781873182a0))).map Grid.toRows)
private def box17503_12_gram693_run16 : Option (Grid 11) := box17503_12_gram693_run16Rows.map Grid.ofRows
private theorem box17503_12_gram693_run16_eq : (box17503_12_gram693_run8.bind (run row17503Orientation.signs 6 0x9276928572859781873182a0)) = box17503_12_gram693_run16 := by decide +kernel

private theorem box17503_12_gram693_run : box17503_12_gram692_left.bind (run row17503Orientation.signs 22 0x9276928572859781873182a09580a25075a850a8a087918490847183817350a287a184a070a887a3a381a081) = box17503_12_gram693_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276928572859781873182a09580a25075a850a8a087918490847183817350a287a184a070a887a3a381a081 box17503_12_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276928572859781873182a09580a25075a850a8a087918490847183 box17503_12_gram693_run8_eq (box17503_12_gram693_run16_eq))

def box17503_12_gram693 : Tree 11 := .close 22 0x9276928572859781873182a09580a25075a850a8a087918490847183817350a287a184a070a887a3a381a081
private theorem box17503_12_gram693_checked : box17503_12_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram692_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram693_run (by decide +kernel)

private def box17503_12_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram692_right.bind (run row17503Orientation.signs 6 0x42a0408184a087a3a381a041))).map Grid.toRows)
private def box17503_12_gram694_run0 : Option (Grid 11) := box17503_12_gram694_run0Rows.map Grid.ofRows
private theorem box17503_12_gram694_run0_eq : (box17503_12_gram692_right.bind (run row17503Orientation.signs 6 0x42a0408184a087a3a381a041)) = box17503_12_gram694_run0 := by decide +kernel

private theorem box17503_12_gram694_run : box17503_12_gram692_right.bind (run row17503Orientation.signs 6 0x42a0408184a087a3a381a041) = box17503_12_gram694_run0 :=
  box17503_12_gram694_run0_eq

private def box17503_12_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram694_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram694_left : Option (Grid 11) := box17503_12_gram694_leftRows.map Grid.ofRows
private theorem box17503_12_gram694_left_eq : splitChild? row17503Orientation.signs box17503_12_gram694_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram694_left := by decide +kernel

private def box17503_12_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram694_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram694_right : Option (Grid 11) := box17503_12_gram694_rightRows.map Grid.ofRows
private theorem box17503_12_gram694_right_eq : splitChild? row17503Orientation.signs box17503_12_gram694_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram694_right := by decide +kernel

private def box17503_12_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram694_left.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a28572859184a9819781938184a08240421075a882a59184718387a1408184a0))).map Grid.toRows)
private def box17503_12_gram695_run0 : Option (Grid 11) := box17503_12_gram695_run0Rows.map Grid.ofRows
private theorem box17503_12_gram695_run0_eq : (box17503_12_gram694_left.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a28572859184a9819781938184a08240421075a882a59184718387a1408184a0)) = box17503_12_gram695_run0 := by decide +kernel

private def box17503_12_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram695_run0.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a28572859184a9819781938184a08240))).map Grid.toRows)
private def box17503_12_gram695_run8 : Option (Grid 11) := box17503_12_gram695_run8Rows.map Grid.ofRows
private theorem box17503_12_gram695_run8_eq : (box17503_12_gram695_run0.bind (run row17503Orientation.signs 8 0x9321218021308210321021a99276a28572859184a9819781938184a08240)) = box17503_12_gram695_run8 := by decide +kernel

private def box17503_12_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram695_run8.bind (run row17503Orientation.signs 7 0x9321218021308210321021a99276))).map Grid.toRows)
private def box17503_12_gram695_run16 : Option (Grid 11) := box17503_12_gram695_run16Rows.map Grid.ofRows
private theorem box17503_12_gram695_run16_eq : (box17503_12_gram695_run8.bind (run row17503Orientation.signs 7 0x9321218021308210321021a99276)) = box17503_12_gram695_run16 := by decide +kernel

private theorem box17503_12_gram695_run : box17503_12_gram694_left.bind (run row17503Orientation.signs 23 0x9321218021308210321021a99276a28572859184a9819781938184a08240421075a882a59184718387a1408184a0) = box17503_12_gram695_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9321218021308210321021a99276a28572859184a9819781938184a08240421075a882a59184718387a1408184a0 box17503_12_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9321218021308210321021a99276a28572859184a9819781938184a08240 box17503_12_gram695_run8_eq (box17503_12_gram695_run16_eq))

def box17503_12_gram695 : Tree 11 := .close 23 0x9321218021308210321021a99276a28572859184a9819781938184a08240421075a882a59184718387a1408184a0
private theorem box17503_12_gram695_checked : box17503_12_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram694_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram695_run (by decide +kernel)

private def box17503_12_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram694_right.bind (run row17503Orientation.signs 8 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8a08791847183708350a287a1a08184a0))).map Grid.toRows)
private def box17503_12_gram696_run0 : Option (Grid 11) := box17503_12_gram696_run0Rows.map Grid.ofRows
private theorem box17503_12_gram696_run0_eq : (box17503_12_gram694_right.bind (run row17503Orientation.signs 8 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8a08791847183708350a287a1a08184a0)) = box17503_12_gram696_run0 := by decide +kernel

private def box17503_12_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram696_run0.bind (run row17503Orientation.signs 8 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8))).map Grid.toRows)
private def box17503_12_gram696_run8 : Option (Grid 11) := box17503_12_gram696_run8Rows.map Grid.ofRows
private theorem box17503_12_gram696_run8_eq : (box17503_12_gram696_run0.bind (run row17503Orientation.signs 8 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8)) = box17503_12_gram696_run8 := by decide +kernel

private def box17503_12_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram696_run8.bind (run row17503Orientation.signs 5 0x9276728592a1a9819781))).map Grid.toRows)
private def box17503_12_gram696_run16 : Option (Grid 11) := box17503_12_gram696_run16Rows.map Grid.ofRows
private theorem box17503_12_gram696_run16_eq : (box17503_12_gram696_run8.bind (run row17503Orientation.signs 5 0x9276728592a1a9819781)) = box17503_12_gram696_run16 := by decide +kernel

private theorem box17503_12_gram696_run : box17503_12_gram694_right.bind (run row17503Orientation.signs 21 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8a08791847183708350a287a1a08184a0) = box17503_12_gram696_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8a08791847183708350a287a1a08184a0 box17503_12_gram696_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8 box17503_12_gram696_run8_eq (box17503_12_gram696_run16_eq))

def box17503_12_gram696 : Tree 11 := .close 21 0x9276728592a1a9819781a25182a021a0a250215075a851a850a8a08791847183708350a287a1a08184a0
private theorem box17503_12_gram696_checked : box17503_12_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram694_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram696_run (by decide +kernel)

def box17503_12_gram694 : Tree 11 := .split 6 0x42a0408184a087a3a381a041 8 10 (-112815980040714) box17503_12_gram695 box17503_12_gram696
private theorem box17503_12_gram694_checked : box17503_12_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram692_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram694_run box17503_12_gram694_left_eq box17503_12_gram694_right_eq box17503_12_gram695_checked box17503_12_gram696_checked

def box17503_12_gram692 : Tree 11 := .split 5 0xa0814081904187318031 1 10 (112815980040712) box17503_12_gram693 box17503_12_gram694
private theorem box17503_12_gram692_checked : box17503_12_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram690_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram692_run box17503_12_gram692_left_eq box17503_12_gram692_right_eq box17503_12_gram693_checked box17503_12_gram694_checked

def box17503_12_gram690 : Tree 11 := .split 8 0x9184408184a0408184a0408184a0a081 1 8 (79149352817838) box17503_12_gram691 box17503_12_gram692
private theorem box17503_12_gram690_checked : box17503_12_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram678_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram690_run box17503_12_gram690_left_eq box17503_12_gram690_right_eq box17503_12_gram691_checked box17503_12_gram692_checked

def box17503_12_gram678 : Tree 11 := .split 3 0xa041408184a1 8 10 (-125243122861796) box17503_12_gram679 box17503_12_gram690
private theorem box17503_12_gram678_checked : box17503_12_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram677_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram678_run box17503_12_gram678_left_eq box17503_12_gram678_right_eq box17503_12_gram679_checked box17503_12_gram690_checked

private def box17503_12_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram677_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_12_gram697_run0 : Option (Grid 11) := box17503_12_gram697_run0Rows.map Grid.ofRows
private theorem box17503_12_gram697_run0_eq : (box17503_12_gram677_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_12_gram697_run0 := by decide +kernel

private theorem box17503_12_gram697_run : box17503_12_gram677_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_12_gram697_run0 :=
  box17503_12_gram697_run0_eq

private def box17503_12_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram697_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram697_left : Option (Grid 11) := box17503_12_gram697_leftRows.map Grid.ofRows
private theorem box17503_12_gram697_left_eq : splitChild? row17503Orientation.signs box17503_12_gram697_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram697_left := by decide +kernel

private def box17503_12_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram697_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram697_right : Option (Grid 11) := box17503_12_gram697_rightRows.map Grid.ofRows
private theorem box17503_12_gram697_right_eq : splitChild? row17503Orientation.signs box17503_12_gram697_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram697_right := by decide +kernel

private def box17503_12_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram697_left.bind (run row17503Orientation.signs 2 0x82a584a1))).map Grid.toRows)
private def box17503_12_gram698_run0 : Option (Grid 11) := box17503_12_gram698_run0Rows.map Grid.ofRows
private theorem box17503_12_gram698_run0_eq : (box17503_12_gram697_left.bind (run row17503Orientation.signs 2 0x82a584a1)) = box17503_12_gram698_run0 := by decide +kernel

private theorem box17503_12_gram698_run : box17503_12_gram697_left.bind (run row17503Orientation.signs 2 0x82a584a1) = box17503_12_gram698_run0 :=
  box17503_12_gram698_run0_eq

private def box17503_12_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram698_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram698_left : Option (Grid 11) := box17503_12_gram698_leftRows.map Grid.ofRows
private theorem box17503_12_gram698_left_eq : splitChild? row17503Orientation.signs box17503_12_gram698_run0 0 0 1 8 (79149352817838) false = box17503_12_gram698_left := by decide +kernel

private def box17503_12_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram698_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram698_right : Option (Grid 11) := box17503_12_gram698_rightRows.map Grid.ofRows
private theorem box17503_12_gram698_right_eq : splitChild? row17503Orientation.signs box17503_12_gram698_run0 0 0 1 8 (79149352817838) true = box17503_12_gram698_right := by decide +kernel

private def box17503_12_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram698_left.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a980421050a8a0819081a0419041218040818031))).map Grid.toRows)
private def box17503_12_gram699_run0 : Option (Grid 11) := box17503_12_gram699_run0Rows.map Grid.ofRows
private theorem box17503_12_gram699_run0_eq : (box17503_12_gram698_left.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a980421050a8a0819081a0419041218040818031)) = box17503_12_gram699_run0 := by decide +kernel

private def box17503_12_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram699_run0.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a9804210))).map Grid.toRows)
private def box17503_12_gram699_run8 : Option (Grid 11) := box17503_12_gram699_run8Rows.map Grid.ofRows
private theorem box17503_12_gram699_run8_eq : (box17503_12_gram699_run0.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a9804210)) = box17503_12_gram699_run8 := by decide +kernel

private def box17503_12_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram699_run8.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a4))).map Grid.toRows)
private def box17503_12_gram699_run16 : Option (Grid 11) := box17503_12_gram699_run16Rows.map Grid.ofRows
private theorem box17503_12_gram699_run16_eq : (box17503_12_gram699_run8.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a4)) = box17503_12_gram699_run16 := by decide +kernel

private def box17503_12_gram699_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram699_run16.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a2859084))).map Grid.toRows)
private def box17503_12_gram699_run24 : Option (Grid 11) := box17503_12_gram699_run24Rows.map Grid.ofRows
private theorem box17503_12_gram699_run24_eq : (box17503_12_gram699_run16.bind (run row17503Orientation.signs 8 0x108380a2a092905292a0a940a2859084)) = box17503_12_gram699_run24 := by decide +kernel

private theorem box17503_12_gram699_run : box17503_12_gram698_left.bind (run row17503Orientation.signs 32 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a980421050a8a0819081a0419041218040818031) = box17503_12_gram699_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a980421050a8a0819081a0419041218040818031 box17503_12_gram699_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a9804210 box17503_12_gram699_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a4 box17503_12_gram699_run16_eq (box17503_12_gram699_run24_eq)))

def box17503_12_gram699 : Tree 11 := .close 32 0x108380a2a092905292a0a940a285908490529281408184a082a09580a28592a49184908482544281408184a0a980421050a8a0819081a0419041218040818031
private theorem box17503_12_gram699_checked : box17503_12_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram698_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram699_run (by decide +kernel)

private def box17503_12_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram698_right.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_12_gram700_run0 : Option (Grid 11) := box17503_12_gram700_run0Rows.map Grid.ofRows
private theorem box17503_12_gram700_run0_eq : (box17503_12_gram698_right.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_12_gram700_run0 := by decide +kernel

private theorem box17503_12_gram700_run : box17503_12_gram698_right.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_12_gram700_run0 :=
  box17503_12_gram700_run0_eq

private def box17503_12_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram700_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram700_left : Option (Grid 11) := box17503_12_gram700_leftRows.map Grid.ofRows
private theorem box17503_12_gram700_left_eq : splitChild? row17503Orientation.signs box17503_12_gram700_run0 0 0 1 10 (137670265682877) false = box17503_12_gram700_left := by decide +kernel

private def box17503_12_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram700_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram700_right : Option (Grid 11) := box17503_12_gram700_rightRows.map Grid.ofRows
private theorem box17503_12_gram700_right_eq : splitChild? row17503Orientation.signs box17503_12_gram700_run0 0 0 1 10 (137670265682877) true = box17503_12_gram700_right := by decide +kernel

private def box17503_12_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram700_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381))).map Grid.toRows)
private def box17503_12_gram701_run0 : Option (Grid 11) := box17503_12_gram701_run0Rows.map Grid.ofRows
private theorem box17503_12_gram701_run0_eq : (box17503_12_gram700_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381)) = box17503_12_gram701_run0 := by decide +kernel

private theorem box17503_12_gram701_run : box17503_12_gram700_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381) = box17503_12_gram701_run0 :=
  box17503_12_gram701_run0_eq

private def box17503_12_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram701_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram701_left : Option (Grid 11) := box17503_12_gram701_leftRows.map Grid.ofRows
private theorem box17503_12_gram701_left_eq : splitChild? row17503Orientation.signs box17503_12_gram701_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram701_left := by decide +kernel

private def box17503_12_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram701_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram701_right : Option (Grid 11) := box17503_12_gram701_rightRows.map Grid.ofRows
private theorem box17503_12_gram701_right_eq : splitChild? row17503Orientation.signs box17503_12_gram701_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram701_right := by decide +kernel

private def box17503_12_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram701_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408182a02180a285908484a082a0a980a28582544281408184a042a0218082a5a285a081))).map Grid.toRows)
private def box17503_12_gram702_run0 : Option (Grid 11) := box17503_12_gram702_run0Rows.map Grid.ofRows
private theorem box17503_12_gram702_run0_eq : (box17503_12_gram701_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408182a02180a285908484a082a0a980a28582544281408184a042a0218082a5a285a081)) = box17503_12_gram702_run0 := by decide +kernel

private def box17503_12_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram702_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408182a02180a285908484a082a0a980a2858254))).map Grid.toRows)
private def box17503_12_gram702_run8 : Option (Grid 11) := box17503_12_gram702_run8Rows.map Grid.ofRows
private theorem box17503_12_gram702_run8_eq : (box17503_12_gram702_run0.bind (run row17503Orientation.signs 8 0x809490a2a08292a1408182a02180a285908484a082a0a980a2858254)) = box17503_12_gram702_run8 := by decide +kernel

private def box17503_12_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram702_run8.bind (run row17503Orientation.signs 6 0x809490a2a08292a1408182a0))).map Grid.toRows)
private def box17503_12_gram702_run16 : Option (Grid 11) := box17503_12_gram702_run16Rows.map Grid.ofRows
private theorem box17503_12_gram702_run16_eq : (box17503_12_gram702_run8.bind (run row17503Orientation.signs 6 0x809490a2a08292a1408182a0)) = box17503_12_gram702_run16 := by decide +kernel

private theorem box17503_12_gram702_run : box17503_12_gram701_left.bind (run row17503Orientation.signs 22 0x809490a2a08292a1408182a02180a285908484a082a0a980a28582544281408184a042a0218082a5a285a081) = box17503_12_gram702_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2a08292a1408182a02180a285908484a082a0a980a28582544281408184a042a0218082a5a285a081 box17503_12_gram702_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2a08292a1408182a02180a285908484a082a0a980a2858254 box17503_12_gram702_run8_eq (box17503_12_gram702_run16_eq))

def box17503_12_gram702 : Tree 11 := .close 22 0x809490a2a08292a1408182a02180a285908484a082a0a980a28582544281408184a042a0218082a5a285a081
private theorem box17503_12_gram702_checked : box17503_12_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram701_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram702_run (by decide +kernel)

private def box17503_12_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram701_right.bind (run row17503Orientation.signs 6 0x84a0a980408184a051a8a081))).map Grid.toRows)
private def box17503_12_gram703_run0 : Option (Grid 11) := box17503_12_gram703_run0Rows.map Grid.ofRows
private theorem box17503_12_gram703_run0_eq : (box17503_12_gram701_right.bind (run row17503Orientation.signs 6 0x84a0a980408184a051a8a081)) = box17503_12_gram703_run0 := by decide +kernel

private theorem box17503_12_gram703_run : box17503_12_gram701_right.bind (run row17503Orientation.signs 6 0x84a0a980408184a051a8a081) = box17503_12_gram703_run0 :=
  box17503_12_gram703_run0_eq

private def box17503_12_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram703_run0 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram703_left : Option (Grid 11) := box17503_12_gram703_leftRows.map Grid.ofRows
private theorem box17503_12_gram703_left_eq : splitChild? row17503Orientation.signs box17503_12_gram703_run0 0 0 1 8 (91215015514883) false = box17503_12_gram703_left := by decide +kernel

private def box17503_12_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram703_run0 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram703_right : Option (Grid 11) := box17503_12_gram703_rightRows.map Grid.ofRows
private theorem box17503_12_gram703_right_eq : splitChild? row17503Orientation.signs box17503_12_gram703_run0 0 0 1 8 (91215015514883) true = box17503_12_gram703_right := by decide +kernel

private def box17503_12_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram703_left.bind (run row17503Orientation.signs 8 0xa921a980a2802180821021a9a2859184908482a1a081a25180312180))).map Grid.toRows)
private def box17503_12_gram704_run0 : Option (Grid 11) := box17503_12_gram704_run0Rows.map Grid.ofRows
private theorem box17503_12_gram704_run0_eq : (box17503_12_gram703_left.bind (run row17503Orientation.signs 8 0xa921a980a2802180821021a9a2859184908482a1a081a25180312180)) = box17503_12_gram704_run0 := by decide +kernel

private def box17503_12_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram704_run0.bind (run row17503Orientation.signs 6 0xa921a980a2802180821021a9))).map Grid.toRows)
private def box17503_12_gram704_run8 : Option (Grid 11) := box17503_12_gram704_run8Rows.map Grid.ofRows
private theorem box17503_12_gram704_run8_eq : (box17503_12_gram704_run0.bind (run row17503Orientation.signs 6 0xa921a980a2802180821021a9)) = box17503_12_gram704_run8 := by decide +kernel

private theorem box17503_12_gram704_run : box17503_12_gram703_left.bind (run row17503Orientation.signs 14 0xa921a980a2802180821021a9a2859184908482a1a081a25180312180) = box17503_12_gram704_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa921a980a2802180821021a9a2859184908482a1a081a25180312180 box17503_12_gram704_run0_eq (box17503_12_gram704_run8_eq)

def box17503_12_gram704 : Tree 11 := .close 14 0xa921a980a2802180821021a9a2859184908482a1a081a25180312180
private theorem box17503_12_gram704_checked : box17503_12_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram703_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram704_run (by decide +kernel)

private def box17503_12_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram703_right.bind (run row17503Orientation.signs 8 0x812082102198918492a182a1a25184a0a980218051a89184908440818031))).map Grid.toRows)
private def box17503_12_gram705_run0 : Option (Grid 11) := box17503_12_gram705_run0Rows.map Grid.ofRows
private theorem box17503_12_gram705_run0_eq : (box17503_12_gram703_right.bind (run row17503Orientation.signs 8 0x812082102198918492a182a1a25184a0a980218051a89184908440818031)) = box17503_12_gram705_run0 := by decide +kernel

private def box17503_12_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram705_run0.bind (run row17503Orientation.signs 7 0x812082102198918492a182a1a251))).map Grid.toRows)
private def box17503_12_gram705_run8 : Option (Grid 11) := box17503_12_gram705_run8Rows.map Grid.ofRows
private theorem box17503_12_gram705_run8_eq : (box17503_12_gram705_run0.bind (run row17503Orientation.signs 7 0x812082102198918492a182a1a251)) = box17503_12_gram705_run8 := by decide +kernel

private theorem box17503_12_gram705_run : box17503_12_gram703_right.bind (run row17503Orientation.signs 15 0x812082102198918492a182a1a25184a0a980218051a89184908440818031) = box17503_12_gram705_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x812082102198918492a182a1a25184a0a980218051a89184908440818031 box17503_12_gram705_run0_eq (box17503_12_gram705_run8_eq)

def box17503_12_gram705 : Tree 11 := .close 15 0x812082102198918492a182a1a25184a0a980218051a89184908440818031
private theorem box17503_12_gram705_checked : box17503_12_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram703_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram705_run (by decide +kernel)

def box17503_12_gram703 : Tree 11 := .split 6 0x84a0a980408184a051a8a081 1 8 (91215015514883) box17503_12_gram704 box17503_12_gram705
private theorem box17503_12_gram703_checked : box17503_12_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram701_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram703_run box17503_12_gram703_left_eq box17503_12_gram703_right_eq box17503_12_gram704_checked box17503_12_gram705_checked

def box17503_12_gram701 : Tree 11 := .split 4 0x9041518353a8a381 8 10 (-137670265682879) box17503_12_gram702 box17503_12_gram703
private theorem box17503_12_gram701_checked : box17503_12_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram700_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram701_run box17503_12_gram701_left_eq box17503_12_gram701_right_eq box17503_12_gram702_checked box17503_12_gram703_checked

private def box17503_12_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram700_right.bind (run row17503Orientation.signs 5 0x9081904191a451a4a041))).map Grid.toRows)
private def box17503_12_gram706_run0 : Option (Grid 11) := box17503_12_gram706_run0Rows.map Grid.ofRows
private theorem box17503_12_gram706_run0_eq : (box17503_12_gram700_right.bind (run row17503Orientation.signs 5 0x9081904191a451a4a041)) = box17503_12_gram706_run0 := by decide +kernel

private theorem box17503_12_gram706_run : box17503_12_gram700_right.bind (run row17503Orientation.signs 5 0x9081904191a451a4a041) = box17503_12_gram706_run0 :=
  box17503_12_gram706_run0_eq

private def box17503_12_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram706_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram706_left : Option (Grid 11) := box17503_12_gram706_leftRows.map Grid.ofRows
private theorem box17503_12_gram706_left_eq : splitChild? row17503Orientation.signs box17503_12_gram706_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram706_left := by decide +kernel

private def box17503_12_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram706_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram706_right : Option (Grid 11) := box17503_12_gram706_rightRows.map Grid.ofRows
private theorem box17503_12_gram706_right_eq : splitChild? row17503Orientation.signs box17503_12_gram706_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram706_right := by decide +kernel

private def box17503_12_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram706_left.bind (run row17503Orientation.signs 8 0x80646082408186908490648090a28692a082905292a182a02180a285605284a082a0a980958050a882a5a285a081))).map Grid.toRows)
private def box17503_12_gram707_run0 : Option (Grid 11) := box17503_12_gram707_run0Rows.map Grid.ofRows
private theorem box17503_12_gram707_run0_eq : (box17503_12_gram706_left.bind (run row17503Orientation.signs 8 0x80646082408186908490648090a28692a082905292a182a02180a285605284a082a0a980958050a882a5a285a081)) = box17503_12_gram707_run0 := by decide +kernel

private def box17503_12_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram707_run0.bind (run row17503Orientation.signs 8 0x80646082408186908490648090a28692a082905292a182a02180a2856052))).map Grid.toRows)
private def box17503_12_gram707_run8 : Option (Grid 11) := box17503_12_gram707_run8Rows.map Grid.ofRows
private theorem box17503_12_gram707_run8_eq : (box17503_12_gram707_run0.bind (run row17503Orientation.signs 8 0x80646082408186908490648090a28692a082905292a182a02180a2856052)) = box17503_12_gram707_run8 := by decide +kernel

private def box17503_12_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram707_run8.bind (run row17503Orientation.signs 7 0x80646082408186908490648090a2))).map Grid.toRows)
private def box17503_12_gram707_run16 : Option (Grid 11) := box17503_12_gram707_run16Rows.map Grid.ofRows
private theorem box17503_12_gram707_run16_eq : (box17503_12_gram707_run8.bind (run row17503Orientation.signs 7 0x80646082408186908490648090a2)) = box17503_12_gram707_run16 := by decide +kernel

private theorem box17503_12_gram707_run : box17503_12_gram706_left.bind (run row17503Orientation.signs 23 0x80646082408186908490648090a28692a082905292a182a02180a285605284a082a0a980958050a882a5a285a081) = box17503_12_gram707_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80646082408186908490648090a28692a082905292a182a02180a285605284a082a0a980958050a882a5a285a081 box17503_12_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80646082408186908490648090a28692a082905292a182a02180a2856052 box17503_12_gram707_run8_eq (box17503_12_gram707_run16_eq))

def box17503_12_gram707 : Tree 11 := .close 23 0x80646082408186908490648090a28692a082905292a182a02180a285605284a082a0a980958050a882a5a285a081
private theorem box17503_12_gram707_checked : box17503_12_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram706_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram707_run (by decide +kernel)

private def box17503_12_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram706_right.bind (run row17503Orientation.signs 8 0x84a0a980605254a1408184a051a850a8a081))).map Grid.toRows)
private def box17503_12_gram708_run0 : Option (Grid 11) := box17503_12_gram708_run0Rows.map Grid.ofRows
private theorem box17503_12_gram708_run0_eq : (box17503_12_gram706_right.bind (run row17503Orientation.signs 8 0x84a0a980605254a1408184a051a850a8a081)) = box17503_12_gram708_run0 := by decide +kernel

private def box17503_12_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram708_run0.bind (run row17503Orientation.signs 1 0x84a0))).map Grid.toRows)
private def box17503_12_gram708_run8 : Option (Grid 11) := box17503_12_gram708_run8Rows.map Grid.ofRows
private theorem box17503_12_gram708_run8_eq : (box17503_12_gram708_run0.bind (run row17503Orientation.signs 1 0x84a0)) = box17503_12_gram708_run8 := by decide +kernel

private theorem box17503_12_gram708_run : box17503_12_gram706_right.bind (run row17503Orientation.signs 9 0x84a0a980605254a1408184a051a850a8a081) = box17503_12_gram708_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a0a980605254a1408184a051a850a8a081 box17503_12_gram708_run0_eq (box17503_12_gram708_run8_eq)

private def box17503_12_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram708_run8 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram708_left : Option (Grid 11) := box17503_12_gram708_leftRows.map Grid.ofRows
private theorem box17503_12_gram708_left_eq : splitChild? row17503Orientation.signs box17503_12_gram708_run8 0 0 1 8 (91215015514883) false = box17503_12_gram708_left := by decide +kernel

private def box17503_12_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram708_run8 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram708_right : Option (Grid 11) := box17503_12_gram708_rightRows.map Grid.ofRows
private theorem box17503_12_gram708_right_eq : splitChild? row17503Orientation.signs box17503_12_gram708_run8 0 0 1 8 (91215015514883) true = box17503_12_gram708_right := by decide +kernel

private def box17503_12_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram708_left.bind (run row17503Orientation.signs 8 0x809490529281408184a082a09580218050a8a2859184825484a192a14281a081a251425180312180))).map Grid.toRows)
private def box17503_12_gram709_run0 : Option (Grid 11) := box17503_12_gram709_run0Rows.map Grid.ofRows
private theorem box17503_12_gram709_run0_eq : (box17503_12_gram708_left.bind (run row17503Orientation.signs 8 0x809490529281408184a082a09580218050a8a2859184825484a192a14281a081a251425180312180)) = box17503_12_gram709_run0 := by decide +kernel

private def box17503_12_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram709_run0.bind (run row17503Orientation.signs 8 0x809490529281408184a082a09580218050a8a28591848254))).map Grid.toRows)
private def box17503_12_gram709_run8 : Option (Grid 11) := box17503_12_gram709_run8Rows.map Grid.ofRows
private theorem box17503_12_gram709_run8_eq : (box17503_12_gram709_run0.bind (run row17503Orientation.signs 8 0x809490529281408184a082a09580218050a8a28591848254)) = box17503_12_gram709_run8 := by decide +kernel

private def box17503_12_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram709_run8.bind (run row17503Orientation.signs 4 0x8094905292814081))).map Grid.toRows)
private def box17503_12_gram709_run16 : Option (Grid 11) := box17503_12_gram709_run16Rows.map Grid.ofRows
private theorem box17503_12_gram709_run16_eq : (box17503_12_gram709_run8.bind (run row17503Orientation.signs 4 0x8094905292814081)) = box17503_12_gram709_run16 := by decide +kernel

private theorem box17503_12_gram709_run : box17503_12_gram708_left.bind (run row17503Orientation.signs 20 0x809490529281408184a082a09580218050a8a2859184825484a192a14281a081a251425180312180) = box17503_12_gram709_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490529281408184a082a09580218050a8a2859184825484a192a14281a081a251425180312180 box17503_12_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529281408184a082a09580218050a8a28591848254 box17503_12_gram709_run8_eq (box17503_12_gram709_run16_eq))

def box17503_12_gram709 : Tree 11 := .close 20 0x809490529281408184a082a09580218050a8a2859184825484a192a14281a081a251425180312180
private theorem box17503_12_gram709_checked : box17503_12_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram709_run (by decide +kernel)

private def box17503_12_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram708_right.bind (run row17503Orientation.signs 8 0x8420429692a142a1a25142516480218051a840818031))).map Grid.toRows)
private def box17503_12_gram710_run0 : Option (Grid 11) := box17503_12_gram710_run0Rows.map Grid.ofRows
private theorem box17503_12_gram710_run0_eq : (box17503_12_gram708_right.bind (run row17503Orientation.signs 8 0x8420429692a142a1a25142516480218051a840818031)) = box17503_12_gram710_run0 := by decide +kernel

private def box17503_12_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram710_run0.bind (run row17503Orientation.signs 3 0x8420429692a1))).map Grid.toRows)
private def box17503_12_gram710_run8 : Option (Grid 11) := box17503_12_gram710_run8Rows.map Grid.ofRows
private theorem box17503_12_gram710_run8_eq : (box17503_12_gram710_run0.bind (run row17503Orientation.signs 3 0x8420429692a1)) = box17503_12_gram710_run8 := by decide +kernel

private theorem box17503_12_gram710_run : box17503_12_gram708_right.bind (run row17503Orientation.signs 11 0x8420429692a142a1a25142516480218051a840818031) = box17503_12_gram710_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8420429692a142a1a25142516480218051a840818031 box17503_12_gram710_run0_eq (box17503_12_gram710_run8_eq)

def box17503_12_gram710 : Tree 11 := .close 11 0x8420429692a142a1a25142516480218051a840818031
private theorem box17503_12_gram710_checked : box17503_12_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram708_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram710_run (by decide +kernel)

def box17503_12_gram708 : Tree 11 := .split 9 0x84a0a980605254a1408184a051a850a8a081 1 8 (91215015514883) box17503_12_gram709 box17503_12_gram710
private theorem box17503_12_gram708_checked : box17503_12_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram706_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram708_run box17503_12_gram708_left_eq box17503_12_gram708_right_eq box17503_12_gram709_checked box17503_12_gram710_checked

def box17503_12_gram706 : Tree 11 := .split 5 0x9081904191a451a4a041 8 10 (-137670265682879) box17503_12_gram707 box17503_12_gram708
private theorem box17503_12_gram706_checked : box17503_12_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram700_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram706_run box17503_12_gram706_left_eq box17503_12_gram706_right_eq box17503_12_gram707_checked box17503_12_gram708_checked

def box17503_12_gram700 : Tree 11 := .split 3 0xa04140818031 1 10 (137670265682877) box17503_12_gram701 box17503_12_gram706
private theorem box17503_12_gram700_checked : box17503_12_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram698_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram700_run box17503_12_gram700_left_eq box17503_12_gram700_right_eq box17503_12_gram701_checked box17503_12_gram706_checked

def box17503_12_gram698 : Tree 11 := .split 2 0x82a584a1 1 8 (79149352817838) box17503_12_gram699 box17503_12_gram700
private theorem box17503_12_gram698_checked : box17503_12_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram697_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram698_run box17503_12_gram698_left_eq box17503_12_gram698_right_eq box17503_12_gram699_checked box17503_12_gram700_checked

private def box17503_12_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram697_right.bind (run row17503Orientation.signs 2 0xa04184a1))).map Grid.toRows)
private def box17503_12_gram711_run0 : Option (Grid 11) := box17503_12_gram711_run0Rows.map Grid.ofRows
private theorem box17503_12_gram711_run0_eq : (box17503_12_gram697_right.bind (run row17503Orientation.signs 2 0xa04184a1)) = box17503_12_gram711_run0 := by decide +kernel

private theorem box17503_12_gram711_run : box17503_12_gram697_right.bind (run row17503Orientation.signs 2 0xa04184a1) = box17503_12_gram711_run0 :=
  box17503_12_gram711_run0_eq

private def box17503_12_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram711_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram711_left : Option (Grid 11) := box17503_12_gram711_leftRows.map Grid.ofRows
private theorem box17503_12_gram711_left_eq : splitChild? row17503Orientation.signs box17503_12_gram711_run0 0 0 1 8 (79149352817838) false = box17503_12_gram711_left := by decide +kernel

private def box17503_12_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram711_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram711_right : Option (Grid 11) := box17503_12_gram711_rightRows.map Grid.ofRows
private theorem box17503_12_gram711_right_eq : splitChild? row17503Orientation.signs box17503_12_gram711_run0 0 0 1 8 (79149352817838) true = box17503_12_gram711_right := by decide +kernel

private def box17503_12_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram711_left.bind (run row17503Orientation.signs 8 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a980213032104081904184a021a0a08140818031))).map Grid.toRows)
private def box17503_12_gram712_run0 : Option (Grid 11) := box17503_12_gram712_run0Rows.map Grid.ofRows
private theorem box17503_12_gram712_run0_eq : (box17503_12_gram711_left.bind (run row17503Orientation.signs 8 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a980213032104081904184a021a0a08140818031)) = box17503_12_gram712_run0 := by decide +kernel

private def box17503_12_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram712_run0.bind (run row17503Orientation.signs 8 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a9802130))).map Grid.toRows)
private def box17503_12_gram712_run8 : Option (Grid 11) := box17503_12_gram712_run8Rows.map Grid.ofRows
private theorem box17503_12_gram712_run8_eq : (box17503_12_gram712_run0.bind (run row17503Orientation.signs 8 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a9802130)) = box17503_12_gram712_run8 := by decide +kernel

private def box17503_12_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram712_run8.bind (run row17503Orientation.signs 8 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285))).map Grid.toRows)
private def box17503_12_gram712_run16 : Option (Grid 11) := box17503_12_gram712_run16Rows.map Grid.ofRows
private theorem box17503_12_gram712_run16_eq : (box17503_12_gram712_run8.bind (run row17503Orientation.signs 8 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285)) = box17503_12_gram712_run16 := by decide +kernel

private def box17503_12_gram712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram712_run16.bind (run row17503Orientation.signs 6 0x90a29281923182a021a0a980))).map Grid.toRows)
private def box17503_12_gram712_run24 : Option (Grid 11) := box17503_12_gram712_run24Rows.map Grid.ofRows
private theorem box17503_12_gram712_run24_eq : (box17503_12_gram712_run16.bind (run row17503Orientation.signs 6 0x90a29281923182a021a0a980)) = box17503_12_gram712_run24 := by decide +kernel

private theorem box17503_12_gram712_run : box17503_12_gram711_left.bind (run row17503Orientation.signs 30 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a980213032104081904184a021a0a08140818031) = box17503_12_gram712_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a980213032104081904184a021a0a08140818031 box17503_12_gram712_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a9802130 box17503_12_gram712_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285 box17503_12_gram712_run16_eq (box17503_12_gram712_run24_eq)))

def box17503_12_gram712 : Tree 11 := .close 30 0x90a29281923182a021a0a980321021a9a28593844381908182a0a285918482404210408184a042a0a980213032104081904184a021a0a08140818031
private theorem box17503_12_gram712_checked : box17503_12_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram711_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram712_run (by decide +kernel)

private def box17503_12_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram711_right.bind (run row17503Orientation.signs 6 0x9041a081a041408187318031))).map Grid.toRows)
private def box17503_12_gram713_run0 : Option (Grid 11) := box17503_12_gram713_run0Rows.map Grid.ofRows
private theorem box17503_12_gram713_run0_eq : (box17503_12_gram711_right.bind (run row17503Orientation.signs 6 0x9041a081a041408187318031)) = box17503_12_gram713_run0 := by decide +kernel

private theorem box17503_12_gram713_run : box17503_12_gram711_right.bind (run row17503Orientation.signs 6 0x9041a081a041408187318031) = box17503_12_gram713_run0 :=
  box17503_12_gram713_run0_eq

private def box17503_12_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram713_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram713_left : Option (Grid 11) := box17503_12_gram713_leftRows.map Grid.ofRows
private theorem box17503_12_gram713_left_eq : splitChild? row17503Orientation.signs box17503_12_gram713_run0 0 0 1 10 (137670265682877) false = box17503_12_gram713_left := by decide +kernel

private def box17503_12_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram713_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram713_right : Option (Grid 11) := box17503_12_gram713_rightRows.map Grid.ofRows
private theorem box17503_12_gram713_right_eq : splitChild? row17503Orientation.signs box17503_12_gram713_run0 0 0 1 10 (137670265682877) true = box17503_12_gram713_right := by decide +kernel

private def box17503_12_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram713_left.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a081))).map Grid.toRows)
private def box17503_12_gram714_run0 : Option (Grid 11) := box17503_12_gram714_run0Rows.map Grid.ofRows
private theorem box17503_12_gram714_run0_eq : (box17503_12_gram713_left.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a081)) = box17503_12_gram714_run0 := by decide +kernel

private theorem box17503_12_gram714_run : box17503_12_gram713_left.bind (run row17503Orientation.signs 7 0x9580908484a0408184a050a8a081) = box17503_12_gram714_run0 :=
  box17503_12_gram714_run0_eq

private def box17503_12_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram714_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram714_left : Option (Grid 11) := box17503_12_gram714_leftRows.map Grid.ofRows
private theorem box17503_12_gram714_left_eq : splitChild? row17503Orientation.signs box17503_12_gram714_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram714_left := by decide +kernel

private def box17503_12_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram714_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram714_right : Option (Grid 11) := box17503_12_gram714_rightRows.map Grid.ofRows
private theorem box17503_12_gram714_right_eq : splitChild? row17503Orientation.signs box17503_12_gram714_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram714_right := by decide +kernel

private def box17503_12_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram714_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0408184a051a850a85198408184a0a980))).map Grid.toRows)
private def box17503_12_gram715_run0 : Option (Grid 11) := box17503_12_gram715_run0Rows.map Grid.ofRows
private theorem box17503_12_gram715_run0_eq : (box17503_12_gram714_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0408184a051a850a85198408184a0a980)) = box17503_12_gram715_run0 := by decide +kernel

private def box17503_12_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram715_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0))).map Grid.toRows)
private def box17503_12_gram715_run8 : Option (Grid 11) := box17503_12_gram715_run8Rows.map Grid.ofRows
private theorem box17503_12_gram715_run8_eq : (box17503_12_gram715_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0)) = box17503_12_gram715_run8 := by decide +kernel

private def box17503_12_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram715_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a285))).map Grid.toRows)
private def box17503_12_gram715_run16 : Option (Grid 11) := box17503_12_gram715_run16Rows.map Grid.ofRows
private theorem box17503_12_gram715_run16_eq : (box17503_12_gram715_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a182a021a0a285)) = box17503_12_gram715_run16 := by decide +kernel

private def box17503_12_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram715_run16.bind (run row17503Orientation.signs 1 0x50a2))).map Grid.toRows)
private def box17503_12_gram715_run24 : Option (Grid 11) := box17503_12_gram715_run24Rows.map Grid.ofRows
private theorem box17503_12_gram715_run24_eq : (box17503_12_gram715_run16.bind (run row17503Orientation.signs 1 0x50a2)) = box17503_12_gram715_run24 := by decide +kernel

private theorem box17503_12_gram715_run : box17503_12_gram714_left.bind (run row17503Orientation.signs 25 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0408184a051a850a85198408184a0a980) = box17503_12_gram715_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0408184a051a850a85198408184a0a980 box17503_12_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0 box17503_12_gram715_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x50a2a09250929582905292a182a021a0a285 box17503_12_gram715_run16_eq (box17503_12_gram715_run24_eq)))

def box17503_12_gram715 : Tree 11 := .close 25 0x50a2a09250929582905292a182a021a0a28582a0a2515198918495809084408184a0408184a051a850a85198408184a0a980
private theorem box17503_12_gram715_checked : box17503_12_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram714_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram715_run (by decide +kernel)

private def box17503_12_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram714_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a25184a051a8519887a3a381a081408184a0))).map Grid.toRows)
private def box17503_12_gram716_run0 : Option (Grid 11) := box17503_12_gram716_run0Rows.map Grid.ofRows
private theorem box17503_12_gram716_run0_eq : (box17503_12_gram714_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a25184a051a8519887a3a381a081408184a0)) = box17503_12_gram716_run0 := by decide +kernel

private def box17503_12_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram716_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a251))).map Grid.toRows)
private def box17503_12_gram716_run8 : Option (Grid 11) := box17503_12_gram716_run8Rows.map Grid.ofRows
private theorem box17503_12_gram716_run8_eq : (box17503_12_gram716_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a251)) = box17503_12_gram716_run8 := by decide +kernel

private def box17503_12_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram716_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781))).map Grid.toRows)
private def box17503_12_gram716_run16 : Option (Grid 11) := box17503_12_gram716_run16Rows.map Grid.ofRows
private theorem box17503_12_gram716_run16_eq : (box17503_12_gram716_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a9819781)) = box17503_12_gram716_run16 := by decide +kernel

private theorem box17503_12_gram716_run : box17503_12_gram714_right.bind (run row17503Orientation.signs 24 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a25184a051a8519887a3a381a081408184a0) = box17503_12_gram716_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a25184a051a8519887a3a381a081408184a0 box17503_12_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a251 box17503_12_gram716_run8_eq (box17503_12_gram716_run16_eq))

def box17503_12_gram716 : Tree 11 := .close 24 0x312021a99276a28572859184a981978184a082a075a89184718387a14081a25184a051a8519887a3a381a081408184a0
private theorem box17503_12_gram716_checked : box17503_12_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram714_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram716_run (by decide +kernel)

def box17503_12_gram714 : Tree 11 := .split 7 0x9580908484a0408184a050a8a081 8 10 (-112815980040714) box17503_12_gram715 box17503_12_gram716
private theorem box17503_12_gram714_checked : box17503_12_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram713_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram714_run box17503_12_gram714_left_eq box17503_12_gram714_right_eq box17503_12_gram715_checked box17503_12_gram716_checked

private def box17503_12_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram713_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_12_gram717_run0 : Option (Grid 11) := box17503_12_gram717_run0Rows.map Grid.ofRows
private theorem box17503_12_gram717_run0_eq : (box17503_12_gram713_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_12_gram717_run0 := by decide +kernel

private theorem box17503_12_gram717_run : box17503_12_gram713_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_12_gram717_run0 :=
  box17503_12_gram717_run0_eq

private def box17503_12_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram717_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram717_left : Option (Grid 11) := box17503_12_gram717_leftRows.map Grid.ofRows
private theorem box17503_12_gram717_left_eq : splitChild? row17503Orientation.signs box17503_12_gram717_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram717_left := by decide +kernel

private def box17503_12_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram717_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram717_right : Option (Grid 11) := box17503_12_gram717_rightRows.map Grid.ofRows
private theorem box17503_12_gram717_right_eq : splitChild? row17503Orientation.signs box17503_12_gram717_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram717_right := by decide +kernel

private def box17503_12_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram717_left.bind (run row17503Orientation.signs 7 0x9184a25184a051a882a5408184a0))).map Grid.toRows)
private def box17503_12_gram718_run0 : Option (Grid 11) := box17503_12_gram718_run0Rows.map Grid.ofRows
private theorem box17503_12_gram718_run0_eq : (box17503_12_gram717_left.bind (run row17503Orientation.signs 7 0x9184a25184a051a882a5408184a0)) = box17503_12_gram718_run0 := by decide +kernel

private theorem box17503_12_gram718_run : box17503_12_gram717_left.bind (run row17503Orientation.signs 7 0x9184a25184a051a882a5408184a0) = box17503_12_gram718_run0 :=
  box17503_12_gram718_run0_eq

private def box17503_12_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram718_run0 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram718_left : Option (Grid 11) := box17503_12_gram718_leftRows.map Grid.ofRows
private theorem box17503_12_gram718_left_eq : splitChild? row17503Orientation.signs box17503_12_gram718_run0 0 0 1 8 (91215015514883) false = box17503_12_gram718_left := by decide +kernel

private def box17503_12_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram718_run0 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram718_right : Option (Grid 11) := box17503_12_gram718_rightRows.map Grid.ofRows
private theorem box17503_12_gram718_right_eq : splitChild? row17503Orientation.signs box17503_12_gram718_run0 0 0 1 8 (91215015514883) true = box17503_12_gram718_right := by decide +kernel

private def box17503_12_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram718_left.bind (run row17503Orientation.signs 8 0x8120821021a9a285918482a1a25184a0a9802180215050a8a08190818031))).map Grid.toRows)
private def box17503_12_gram719_run0 : Option (Grid 11) := box17503_12_gram719_run0Rows.map Grid.ofRows
private theorem box17503_12_gram719_run0_eq : (box17503_12_gram718_left.bind (run row17503Orientation.signs 8 0x8120821021a9a285918482a1a25184a0a9802180215050a8a08190818031)) = box17503_12_gram719_run0 := by decide +kernel

private def box17503_12_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram719_run0.bind (run row17503Orientation.signs 7 0x8120821021a9a285918482a1a251))).map Grid.toRows)
private def box17503_12_gram719_run8 : Option (Grid 11) := box17503_12_gram719_run8Rows.map Grid.ofRows
private theorem box17503_12_gram719_run8_eq : (box17503_12_gram719_run0.bind (run row17503Orientation.signs 7 0x8120821021a9a285918482a1a251)) = box17503_12_gram719_run8 := by decide +kernel

private theorem box17503_12_gram719_run : box17503_12_gram718_left.bind (run row17503Orientation.signs 15 0x8120821021a9a285918482a1a25184a0a9802180215050a8a08190818031) = box17503_12_gram719_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8120821021a9a285918482a1a25184a0a9802180215050a8a08190818031 box17503_12_gram719_run0_eq (box17503_12_gram719_run8_eq)

def box17503_12_gram719 : Tree 11 := .close 15 0x8120821021a9a285918482a1a25184a0a9802180215050a8a08190818031
private theorem box17503_12_gram719_checked : box17503_12_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram718_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram719_run (by decide +kernel)

private def box17503_12_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram718_right.bind (run row17503Orientation.signs 8 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180215051a850a89184a081908140818031))).map Grid.toRows)
private def box17503_12_gram720_run0 : Option (Grid 11) := box17503_12_gram720_run0Rows.map Grid.ofRows
private theorem box17503_12_gram720_run0_eq : (box17503_12_gram718_right.bind (run row17503Orientation.signs 8 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180215051a850a89184a081908140818031)) = box17503_12_gram720_run0 := by decide +kernel

private def box17503_12_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram720_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180))).map Grid.toRows)
private def box17503_12_gram720_run8 : Option (Grid 11) := box17503_12_gram720_run8Rows.map Grid.ofRows
private theorem box17503_12_gram720_run8_eq : (box17503_12_gram720_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180)) = box17503_12_gram720_run8 := by decide +kernel

private def box17503_12_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram720_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940821021a9a28591849052))).map Grid.toRows)
private def box17503_12_gram720_run16 : Option (Grid 11) := box17503_12_gram720_run16Rows.map Grid.ofRows
private theorem box17503_12_gram720_run16_eq : (box17503_12_gram720_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940821021a9a28591849052)) = box17503_12_gram720_run16 := by decide +kernel

private def box17503_12_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram720_run16.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_12_gram720_run24 : Option (Grid 11) := box17503_12_gram720_run24Rows.map Grid.ofRows
private theorem box17503_12_gram720_run24_eq : (box17503_12_gram720_run16.bind (run row17503Orientation.signs 1 0xa921)) = box17503_12_gram720_run24 := by decide +kernel

private theorem box17503_12_gram720_run : box17503_12_gram718_right.bind (run row17503Orientation.signs 25 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180215051a850a89184a081908140818031) = box17503_12_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180215051a850a89184a081908140818031 box17503_12_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180 box17503_12_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa92191802180a940821021a9a28591849052 box17503_12_gram720_run16_eq (box17503_12_gram720_run24_eq)))

def box17503_12_gram720 : Tree 11 := .close 25 0xa92191802180a940821021a9a2859184905292a14081a25184a082a0a98095802180215051a850a89184a081908140818031
private theorem box17503_12_gram720_checked : box17503_12_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram718_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram720_run (by decide +kernel)

def box17503_12_gram718 : Tree 11 := .split 7 0x9184a25184a051a882a5408184a0 1 8 (91215015514883) box17503_12_gram719 box17503_12_gram720
private theorem box17503_12_gram718_checked : box17503_12_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram717_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram718_run box17503_12_gram718_left_eq box17503_12_gram718_right_eq box17503_12_gram719_checked box17503_12_gram720_checked

private def box17503_12_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram717_right.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09580a2859184908484a082a0a25151a850a8a081408184a0))).map Grid.toRows)
private def box17503_12_gram721_run0 : Option (Grid 11) := box17503_12_gram721_run0Rows.map Grid.ofRows
private theorem box17503_12_gram721_run0_eq : (box17503_12_gram717_right.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09580a2859184908484a082a0a25151a850a8a081408184a0)) = box17503_12_gram721_run0 := by decide +kernel

private def box17503_12_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram721_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09580a28591849084))).map Grid.toRows)
private def box17503_12_gram721_run8 : Option (Grid 11) := box17503_12_gram721_run8Rows.map Grid.ofRows
private theorem box17503_12_gram721_run8_eq : (box17503_12_gram721_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292a1a98182a021a09580a28591849084)) = box17503_12_gram721_run8 := by decide +kernel

private def box17503_12_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram721_run8.bind (run row17503Orientation.signs 5 0x50a2a092509295829052))).map Grid.toRows)
private def box17503_12_gram721_run16 : Option (Grid 11) := box17503_12_gram721_run16Rows.map Grid.ofRows
private theorem box17503_12_gram721_run16_eq : (box17503_12_gram721_run8.bind (run row17503Orientation.signs 5 0x50a2a092509295829052)) = box17503_12_gram721_run16 := by decide +kernel

private theorem box17503_12_gram721_run : box17503_12_gram717_right.bind (run row17503Orientation.signs 21 0x50a2a09250929582905292a1a98182a021a09580a2859184908484a082a0a25151a850a8a081408184a0) = box17503_12_gram721_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x50a2a09250929582905292a1a98182a021a09580a2859184908484a082a0a25151a850a8a081408184a0 box17503_12_gram721_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x50a2a09250929582905292a1a98182a021a09580a28591849084 box17503_12_gram721_run8_eq (box17503_12_gram721_run16_eq))

def box17503_12_gram721 : Tree 11 := .close 21 0x50a2a09250929582905292a1a98182a021a09580a2859184908484a082a0a25151a850a8a081408184a0
private theorem box17503_12_gram721_checked : box17503_12_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram717_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram721_run (by decide +kernel)

def box17503_12_gram717 : Tree 11 := .split 2 0x51a4a041 8 10 (-112815980040714) box17503_12_gram718 box17503_12_gram721
private theorem box17503_12_gram717_checked : box17503_12_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram713_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram717_run box17503_12_gram717_left_eq box17503_12_gram717_right_eq box17503_12_gram718_checked box17503_12_gram721_checked

def box17503_12_gram713 : Tree 11 := .split 6 0x9041a081a041408187318031 1 10 (137670265682877) box17503_12_gram714 box17503_12_gram717
private theorem box17503_12_gram713_checked : box17503_12_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram711_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram713_run box17503_12_gram713_left_eq box17503_12_gram713_right_eq box17503_12_gram714_checked box17503_12_gram717_checked

def box17503_12_gram711 : Tree 11 := .split 2 0xa04184a1 1 8 (79149352817838) box17503_12_gram712 box17503_12_gram713
private theorem box17503_12_gram711_checked : box17503_12_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram697_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram711_run box17503_12_gram711_left_eq box17503_12_gram711_right_eq box17503_12_gram712_checked box17503_12_gram713_checked

def box17503_12_gram697 : Tree 11 := .split 1 0x91a4 8 10 (-125243122861796) box17503_12_gram698 box17503_12_gram711
private theorem box17503_12_gram697_checked : box17503_12_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram677_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram697_run box17503_12_gram697_left_eq box17503_12_gram697_right_eq box17503_12_gram698_checked box17503_12_gram711_checked

def box17503_12_gram677 : Tree 11 := .split 1 0x8031 1 10 (125243122861795) box17503_12_gram678 box17503_12_gram697
private theorem box17503_12_gram677_checked : box17503_12_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram669_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram677_run box17503_12_gram677_left_eq box17503_12_gram677_right_eq box17503_12_gram678_checked box17503_12_gram697_checked

def box17503_12_gram669 : Tree 11 := .split 0 0x0 1 8 (55018027423748) box17503_12_gram670 box17503_12_gram677
theorem box17503_12_gram669_checked : box17503_12_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram639_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram669_run box17503_12_gram669_left_eq box17503_12_gram669_right_eq box17503_12_gram670_checked box17503_12_gram677_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
