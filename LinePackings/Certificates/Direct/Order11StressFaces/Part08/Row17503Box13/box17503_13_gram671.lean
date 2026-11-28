module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram671_run : box17503_13_gram647_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram647_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram647_right

private def box17503_13_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram647_right 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram671_left : Option (Grid 11) := box17503_13_gram671_leftRows.map Grid.ofRows
private theorem box17503_13_gram671_left_eq : splitChild? row17503Orientation.signs box17503_13_gram647_right 0 0 1 10 (76457783358413) false = box17503_13_gram671_left := by decide +kernel

private def box17503_13_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram647_right 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram671_right : Option (Grid 11) := box17503_13_gram671_rightRows.map Grid.ofRows
private theorem box17503_13_gram671_right_eq : splitChild? row17503Orientation.signs box17503_13_gram647_right 0 0 1 10 (76457783358413) true = box17503_13_gram671_right := by decide +kernel

private def box17503_13_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram671_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram672_run0 : Option (Grid 11) := box17503_13_gram672_run0Rows.map Grid.ofRows
private theorem box17503_13_gram672_run0_eq : (box17503_13_gram671_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram672_run0 := by decide +kernel

private theorem box17503_13_gram672_run : box17503_13_gram671_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram672_run0 :=
  box17503_13_gram672_run0_eq

def box17503_13_gram672 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram672_checked : box17503_13_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram671_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram672_run (by decide +kernel)

private theorem box17503_13_gram673_run : box17503_13_gram671_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram671_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram671_right

private def box17503_13_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram671_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram673_left : Option (Grid 11) := box17503_13_gram673_leftRows.map Grid.ofRows
private theorem box17503_13_gram673_left_eq : splitChild? row17503Orientation.signs box17503_13_gram671_right 0 0 1 8 (176191523173517) false = box17503_13_gram673_left := by decide +kernel

private def box17503_13_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram671_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram673_right : Option (Grid 11) := box17503_13_gram673_rightRows.map Grid.ofRows
private theorem box17503_13_gram673_right_eq : splitChild? row17503Orientation.signs box17503_13_gram671_right 0 0 1 8 (176191523173517) true = box17503_13_gram673_right := by decide +kernel

private def box17503_13_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram673_left.bind (run row17503Orientation.signs 6 0x817387a1873171a887a3a381))).map Grid.toRows)
private def box17503_13_gram674_run0 : Option (Grid 11) := box17503_13_gram674_run0Rows.map Grid.ofRows
private theorem box17503_13_gram674_run0_eq : (box17503_13_gram673_left.bind (run row17503Orientation.signs 6 0x817387a1873171a887a3a381)) = box17503_13_gram674_run0 := by decide +kernel

private theorem box17503_13_gram674_run : box17503_13_gram673_left.bind (run row17503Orientation.signs 6 0x817387a1873171a887a3a381) = box17503_13_gram674_run0 :=
  box17503_13_gram674_run0_eq

def box17503_13_gram674 : Tree 11 := .close 6 0x817387a1873171a887a3a381
private theorem box17503_13_gram674_checked : box17503_13_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram673_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram674_run (by decide +kernel)

private def box17503_13_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram673_right.bind (run row17503Orientation.signs 5 0x518353a851a8a3818431))).map Grid.toRows)
private def box17503_13_gram675_run0 : Option (Grid 11) := box17503_13_gram675_run0Rows.map Grid.ofRows
private theorem box17503_13_gram675_run0_eq : (box17503_13_gram673_right.bind (run row17503Orientation.signs 5 0x518353a851a8a3818431)) = box17503_13_gram675_run0 := by decide +kernel

private theorem box17503_13_gram675_run : box17503_13_gram673_right.bind (run row17503Orientation.signs 5 0x518353a851a8a3818431) = box17503_13_gram675_run0 :=
  box17503_13_gram675_run0_eq

private def box17503_13_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram675_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram675_left : Option (Grid 11) := box17503_13_gram675_leftRows.map Grid.ofRows
private theorem box17503_13_gram675_left_eq : splitChild? row17503Orientation.signs box17503_13_gram675_run0 0 0 1 10 (88835589508000) false = box17503_13_gram675_left := by decide +kernel

private def box17503_13_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram675_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram675_right : Option (Grid 11) := box17503_13_gram675_rightRows.map Grid.ofRows
private theorem box17503_13_gram675_right_eq : splitChild? row17503Orientation.signs box17503_13_gram675_run0 0 0 1 10 (88835589508000) true = box17503_13_gram675_right := by decide +kernel

private def box17503_13_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram675_left.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481a8719041873171a887a5918475a184a1))).map Grid.toRows)
private def box17503_13_gram676_run0 : Option (Grid 11) := box17503_13_gram676_run0Rows.map Grid.ofRows
private theorem box17503_13_gram676_run0_eq : (box17503_13_gram675_left.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481a8719041873171a887a5918475a184a1)) = box17503_13_gram676_run0 := by decide +kernel

private def box17503_13_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram676_run0.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481))).map Grid.toRows)
private def box17503_13_gram676_run8 : Option (Grid 11) := box17503_13_gram676_run8Rows.map Grid.ofRows
private theorem box17503_13_gram676_run8_eq : (box17503_13_gram676_run0.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481)) = box17503_13_gram676_run8 := by decide +kernel

private def box17503_13_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram676_run8.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a8))).map Grid.toRows)
private def box17503_13_gram676_run16 : Option (Grid 11) := box17503_13_gram676_run16Rows.map Grid.ofRows
private theorem box17503_13_gram676_run16_eq : (box17503_13_gram676_run8.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a8)) = box17503_13_gram676_run16 := by decide +kernel

private def box17503_13_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram676_run16.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251))).map Grid.toRows)
private def box17503_13_gram676_run24 : Option (Grid 11) := box17503_13_gram676_run24Rows.map Grid.ofRows
private theorem box17503_13_gram676_run24_eq : (box17503_13_gram676_run16.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251)) = box17503_13_gram676_run24 := by decide +kernel

private def box17503_13_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram676_run24.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a08792769076))).map Grid.toRows)
private def box17503_13_gram676_run32 : Option (Grid 11) := box17503_13_gram676_run32Rows.map Grid.ofRows
private theorem box17503_13_gram676_run32_eq : (box17503_13_gram676_run24.bind (run row17503Orientation.signs 8 0x92709230723097207210321021a990a8a08792769076)) = box17503_13_gram676_run32 := by decide +kernel

private def box17503_13_gram676_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram676_run32.bind (run row17503Orientation.signs 3 0x927092307230))).map Grid.toRows)
private def box17503_13_gram676_run40 : Option (Grid 11) := box17503_13_gram676_run40Rows.map Grid.ofRows
private theorem box17503_13_gram676_run40_eq : (box17503_13_gram676_run32.bind (run row17503Orientation.signs 3 0x927092307230)) = box17503_13_gram676_run40 := by decide +kernel

private theorem box17503_13_gram676_run : box17503_13_gram675_left.bind (run row17503Orientation.signs 43 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481a8719041873171a887a5918475a184a1) = box17503_13_gram676_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481a8719041873171a887a5918475a184a1 box17503_13_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481 box17503_13_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a8 box17503_13_gram676_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251 box17503_13_gram676_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x92709230723097207210321021a990a8a08792769076 box17503_13_gram676_run32_eq (box17503_13_gram676_run40_eq)))))

def box17503_13_gram676 : Tree 11 := .close 43 0x92709230723097207210321021a990a8a0879276907697849184a974607384a174a19751a251803170312150723095a875a871a851a884a781a76387a187708387a174a17481a8719041873171a887a5918475a184a1
private theorem box17503_13_gram676_checked : box17503_13_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram675_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram676_run (by decide +kernel)

private def box17503_13_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram675_right.bind (run row17503Orientation.signs 8 0x71a8708387a17451904187a59184918375a184a154a1))).map Grid.toRows)
private def box17503_13_gram677_run0 : Option (Grid 11) := box17503_13_gram677_run0Rows.map Grid.ofRows
private theorem box17503_13_gram677_run0_eq : (box17503_13_gram675_right.bind (run row17503Orientation.signs 8 0x71a8708387a17451904187a59184918375a184a154a1)) = box17503_13_gram677_run0 := by decide +kernel

private def box17503_13_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram677_run0.bind (run row17503Orientation.signs 3 0x71a8708387a1))).map Grid.toRows)
private def box17503_13_gram677_run8 : Option (Grid 11) := box17503_13_gram677_run8Rows.map Grid.ofRows
private theorem box17503_13_gram677_run8_eq : (box17503_13_gram677_run0.bind (run row17503Orientation.signs 3 0x71a8708387a1)) = box17503_13_gram677_run8 := by decide +kernel

private theorem box17503_13_gram677_run : box17503_13_gram675_right.bind (run row17503Orientation.signs 11 0x71a8708387a17451904187a59184918375a184a154a1) = box17503_13_gram677_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x71a8708387a17451904187a59184918375a184a154a1 box17503_13_gram677_run0_eq (box17503_13_gram677_run8_eq)

private def box17503_13_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram677_run8 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram677_left : Option (Grid 11) := box17503_13_gram677_leftRows.map Grid.ofRows
private theorem box17503_13_gram677_left_eq : splitChild? row17503Orientation.signs box17503_13_gram677_run8 0 0 8 10 (-14568752610478) false = box17503_13_gram677_left := by decide +kernel

private def box17503_13_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram677_run8 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram677_right : Option (Grid 11) := box17503_13_gram677_rightRows.map Grid.ofRows
private theorem box17503_13_gram677_right_eq : splitChild? row17503Orientation.signs box17503_13_gram677_run8 0 0 8 10 (-14568752610478) true = box17503_13_gram677_right := by decide +kernel

private def box17503_13_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram677_left.bind (run row17503Orientation.signs 7 0x53a85187a37175a8a38791839381))).map Grid.toRows)
private def box17503_13_gram678_run0 : Option (Grid 11) := box17503_13_gram678_run0Rows.map Grid.ofRows
private theorem box17503_13_gram678_run0_eq : (box17503_13_gram677_left.bind (run row17503Orientation.signs 7 0x53a85187a37175a8a38791839381)) = box17503_13_gram678_run0 := by decide +kernel

private theorem box17503_13_gram678_run : box17503_13_gram677_left.bind (run row17503Orientation.signs 7 0x53a85187a37175a8a38791839381) = box17503_13_gram678_run0 :=
  box17503_13_gram678_run0_eq

private def box17503_13_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram678_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram678_left : Option (Grid 11) := box17503_13_gram678_leftRows.map Grid.ofRows
private theorem box17503_13_gram678_left_eq : splitChild? row17503Orientation.signs box17503_13_gram678_run0 0 0 1 8 (188213684013902) false = box17503_13_gram678_left := by decide +kernel

private def box17503_13_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram678_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram678_right : Option (Grid 11) := box17503_13_gram678_rightRows.map Grid.ofRows
private theorem box17503_13_gram678_right_eq : splitChild? row17503Orientation.signs box17503_13_gram678_run0 0 0 1 8 (188213684013902) true = box17503_13_gram678_right := by decide +kernel

private def box17503_13_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram678_left.bind (run row17503Orientation.signs 8 0x932121303210219772969276978192313270723071a8728591849183708387a184a193818031))).map Grid.toRows)
private def box17503_13_gram679_run0 : Option (Grid 11) := box17503_13_gram679_run0Rows.map Grid.ofRows
private theorem box17503_13_gram679_run0_eq : (box17503_13_gram678_left.bind (run row17503Orientation.signs 8 0x932121303210219772969276978192313270723071a8728591849183708387a184a193818031)) = box17503_13_gram679_run0 := by decide +kernel

private def box17503_13_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram679_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276978192313270723071a8))).map Grid.toRows)
private def box17503_13_gram679_run8 : Option (Grid 11) := box17503_13_gram679_run8Rows.map Grid.ofRows
private theorem box17503_13_gram679_run8_eq : (box17503_13_gram679_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276978192313270723071a8)) = box17503_13_gram679_run8 := by decide +kernel

private def box17503_13_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram679_run8.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_13_gram679_run16 : Option (Grid 11) := box17503_13_gram679_run16Rows.map Grid.ofRows
private theorem box17503_13_gram679_run16_eq : (box17503_13_gram679_run8.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_13_gram679_run16 := by decide +kernel

private theorem box17503_13_gram679_run : box17503_13_gram678_left.bind (run row17503Orientation.signs 19 0x932121303210219772969276978192313270723071a8728591849183708387a184a193818031) = box17503_13_gram679_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x932121303210219772969276978192313270723071a8728591849183708387a184a193818031 box17503_13_gram679_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x932121303210219772969276978192313270723071a8 box17503_13_gram679_run8_eq (box17503_13_gram679_run16_eq))

def box17503_13_gram679 : Tree 11 := .close 19 0x932121303210219772969276978192313270723071a8728591849183708387a184a193818031
private theorem box17503_13_gram679_checked : box17503_13_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram678_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram679_run (by decide +kernel)

private def box17503_13_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram678_right.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a9417031403171a851a843989184918384a193814381))).map Grid.toRows)
private def box17503_13_gram680_run0 : Option (Grid 11) := box17503_13_gram680_run0Rows.map Grid.ofRows
private theorem box17503_13_gram680_run0_eq : (box17503_13_gram678_right.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a9417031403171a851a843989184918384a193814381)) = box17503_13_gram680_run0 := by decide +kernel

private def box17503_13_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram680_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a94170314031))).map Grid.toRows)
private def box17503_13_gram680_run8 : Option (Grid 11) := box17503_13_gram680_run8Rows.map Grid.ofRows
private theorem box17503_13_gram680_run8_eq : (box17503_13_gram680_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a94170314031)) = box17503_13_gram680_run8 := by decide +kernel

private def box17503_13_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram680_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a94172302130))).map Grid.toRows)
private def box17503_13_gram680_run16 : Option (Grid 11) := box17503_13_gram680_run16Rows.map Grid.ofRows
private theorem box17503_13_gram680_run16_eq : (box17503_13_gram680_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a94172302130)) = box17503_13_gram680_run16 := by decide +kernel

private def box17503_13_gram680_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram680_run16.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a84296))).map Grid.toRows)
private def box17503_13_gram680_run24 : Option (Grid 11) := box17503_13_gram680_run24Rows.map Grid.ofRows
private theorem box17503_13_gram680_run24_eq : (box17503_13_gram680_run16.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a84296)) = box17503_13_gram680_run24 := by decide +kernel

private def box17503_13_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram680_run24.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276))).map Grid.toRows)
private def box17503_13_gram680_run32 : Option (Grid 11) := box17503_13_gram680_run32Rows.map Grid.ofRows
private theorem box17503_13_gram680_run32_eq : (box17503_13_gram680_run24.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251a941923193212130321091a89276)) = box17503_13_gram680_run32 := by decide +kernel

private def box17503_13_gram680_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram680_run32.bind (run row17503Orientation.signs 4 0x934242a1a2913291))).map Grid.toRows)
private def box17503_13_gram680_run40 : Option (Grid 11) := box17503_13_gram680_run40Rows.map Grid.ofRows
private theorem box17503_13_gram680_run40_eq : (box17503_13_gram680_run32.bind (run row17503Orientation.signs 4 0x934242a1a2913291)) = box17503_13_gram680_run40 := by decide +kernel

private theorem box17503_13_gram680_run : box17503_13_gram678_right.bind (run row17503Orientation.signs 44 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a9417031403171a851a843989184918384a193814381) = box17503_13_gram680_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a9417031403171a851a843989184918384a193814381 box17503_13_gram680_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a94170314031 box17503_13_gram680_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a94172302130 box17503_13_gram680_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a84296 box17503_13_gram680_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x934242a1a2913291a251a941923193212130321091a89276 box17503_13_gram680_run32_eq (box17503_13_gram680_run40_eq)))))

def box17503_13_gram680 : Tree 11 := .close 44 0x934242a1a2913291a251a941923193212130321091a89276219391839781a941324093a891a8429692769183a98197814251a9417230213093a832a5918354a19381a9417031403171a851a843989184918384a193814381
private theorem box17503_13_gram680_checked : box17503_13_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram678_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram680_run (by decide +kernel)

def box17503_13_gram678 : Tree 11 := .split 7 0x53a85187a37175a8a38791839381 1 8 (188213684013902) box17503_13_gram679 box17503_13_gram680
private theorem box17503_13_gram678_checked : box17503_13_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram677_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram678_run box17503_13_gram678_left_eq box17503_13_gram678_right_eq box17503_13_gram679_checked box17503_13_gram680_checked

private def box17503_13_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram677_right.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387a187a08791849183708387a184a19381))).map Grid.toRows)
private def box17503_13_gram681_run0 : Option (Grid 11) := box17503_13_gram681_run0Rows.map Grid.ofRows
private theorem box17503_13_gram681_run0_eq : (box17503_13_gram677_right.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387a187a08791849183708387a184a19381)) = box17503_13_gram681_run0 := by decide +kernel

private def box17503_13_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram681_run0.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387))).map Grid.toRows)
private def box17503_13_gram681_run8 : Option (Grid 11) := box17503_13_gram681_run8Rows.map Grid.ofRows
private theorem box17503_13_gram681_run8_eq : (box17503_13_gram681_run0.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387)) = box17503_13_gram681_run8 := by decide +kernel

private def box17503_13_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram681_run8.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250))).map Grid.toRows)
private def box17503_13_gram681_run16 : Option (Grid 11) := box17503_13_gram681_run16Rows.map Grid.ofRows
private theorem box17503_13_gram681_run16_eq : (box17503_13_gram681_run8.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250)) = box17503_13_gram681_run16 := by decide +kernel

private def box17503_13_gram681_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram681_run16.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a1))).map Grid.toRows)
private def box17503_13_gram681_run24 : Option (Grid 11) := box17503_13_gram681_run24Rows.map Grid.ofRows
private theorem box17503_13_gram681_run24_eq : (box17503_13_gram681_run16.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a1)) = box17503_13_gram681_run24 := by decide +kernel

private def box17503_13_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram681_run24.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a087))).map Grid.toRows)
private def box17503_13_gram681_run32 : Option (Grid 11) := box17503_13_gram681_run32Rows.map Grid.ofRows
private theorem box17503_13_gram681_run32_eq : (box17503_13_gram681_run24.bind (run row17503Orientation.signs 8 0x9062603232919231932121a0a290928082707230213093a890a8a087)) = box17503_13_gram681_run32 := by decide +kernel

private def box17503_13_gram681_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram681_run32.bind (run row17503Orientation.signs 6 0x9062603232919231932121a0))).map Grid.toRows)
private def box17503_13_gram681_run40 : Option (Grid 11) := box17503_13_gram681_run40Rows.map Grid.ofRows
private theorem box17503_13_gram681_run40_eq : (box17503_13_gram681_run32.bind (run row17503Orientation.signs 6 0x9062603232919231932121a0)) = box17503_13_gram681_run40 := by decide +kernel

private theorem box17503_13_gram681_run : box17503_13_gram677_right.bind (run row17503Orientation.signs 46 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387a187a08791849183708387a184a19381) = box17503_13_gram681_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387a187a08791849183708387a184a19381 box17503_13_gram681_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387 box17503_13_gram681_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250 box17503_13_gram681_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a1 box17503_13_gram681_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9062603232919231932121a0a290928082707230213093a890a8a087 box17503_13_gram681_run32_eq (box17503_13_gram681_run40_eq)))))

def box17503_13_gram681 : Tree 11 := .close 46 0x9062603232919231932121a0a290928082707230213093a890a8a0879276907632a59184a9749183607384a174a197819381a371a25180317031a250723053a871a851a850a881a7a3876387a187a08791849183708387a184a19381
private theorem box17503_13_gram681_checked : box17503_13_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram677_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram681_run (by decide +kernel)

def box17503_13_gram677 : Tree 11 := .split 11 0x71a8708387a17451904187a59184918375a184a154a1 8 10 (-14568752610478) box17503_13_gram678 box17503_13_gram681
private theorem box17503_13_gram677_checked : box17503_13_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram675_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram677_run box17503_13_gram677_left_eq box17503_13_gram677_right_eq box17503_13_gram678_checked box17503_13_gram681_checked

def box17503_13_gram675 : Tree 11 := .split 5 0x518353a851a8a3818431 1 10 (88835589508000) box17503_13_gram676 box17503_13_gram677
private theorem box17503_13_gram675_checked : box17503_13_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram673_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram675_run box17503_13_gram675_left_eq box17503_13_gram675_right_eq box17503_13_gram676_checked box17503_13_gram677_checked

def box17503_13_gram673 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram674 box17503_13_gram675
private theorem box17503_13_gram673_checked : box17503_13_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram671_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram673_run box17503_13_gram673_left_eq box17503_13_gram673_right_eq box17503_13_gram674_checked box17503_13_gram675_checked

def box17503_13_gram671 : Tree 11 := .split 0 0x0 1 10 (76457783358413) box17503_13_gram672 box17503_13_gram673
theorem box17503_13_gram671_checked : box17503_13_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram647_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram671_run box17503_13_gram671_left_eq box17503_13_gram671_right_eq box17503_13_gram672_checked box17503_13_gram673_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
