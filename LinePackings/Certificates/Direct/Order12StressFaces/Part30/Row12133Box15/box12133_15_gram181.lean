module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram180_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_15_gram181_run0 : Option (Grid 12) := box12133_15_gram181_run0Rows.map Grid.ofRows
private theorem box12133_15_gram181_run0_eq : (box12133_15_gram180_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_15_gram181_run0 := by decide +kernel

private theorem box12133_15_gram181_run : box12133_15_gram180_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_15_gram181_run0 :=
  box12133_15_gram181_run0_eq

private def box12133_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram181_run0 0 0 4 8 (87531001520567) false).map Grid.toRows)
private def box12133_15_gram181_left : Option (Grid 12) := box12133_15_gram181_leftRows.map Grid.ofRows
private theorem box12133_15_gram181_left_eq : splitChild? row12133Orientation.signs box12133_15_gram181_run0 0 0 4 8 (87531001520567) false = box12133_15_gram181_left := by decide +kernel

private def box12133_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram181_run0 0 0 4 8 (87531001520567) true).map Grid.toRows)
private def box12133_15_gram181_right : Option (Grid 12) := box12133_15_gram181_rightRows.map Grid.ofRows
private theorem box12133_15_gram181_right_eq : splitChild? row12133Orientation.signs box12133_15_gram181_run0 0 0 4 8 (87531001520567) true = box12133_15_gram181_right := by decide +kernel

private def box12133_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram181_left.bind (run row12133Orientation.signs 16 0x54b8b580b043903140315398b384938443b1b38443b1b384b184b498b1984381))).map Grid.toRows)
private def box12133_15_gram182_run0 : Option (Grid 12) := box12133_15_gram182_run0Rows.map Grid.ofRows
private theorem box12133_15_gram182_run0_eq : (box12133_15_gram181_left.bind (run row12133Orientation.signs 16 0x54b8b580b043903140315398b384938443b1b38443b1b384b184b498b1984381)) = box12133_15_gram182_run0 := by decide +kernel

private theorem box12133_15_gram182_run : box12133_15_gram181_left.bind (run row12133Orientation.signs 16 0x54b8b580b043903140315398b384938443b1b38443b1b384b184b498b1984381) = box12133_15_gram182_run0 :=
  box12133_15_gram182_run0_eq

private def box12133_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram182_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram182_left : Option (Grid 12) := box12133_15_gram182_leftRows.map Grid.ofRows
private theorem box12133_15_gram182_left_eq : splitChild? row12133Orientation.signs box12133_15_gram182_run0 0 0 1 10 (41115277309591) false = box12133_15_gram182_left := by decide +kernel

private def box12133_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram182_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram182_right : Option (Grid 12) := box12133_15_gram182_rightRows.map Grid.ofRows
private theorem box12133_15_gram182_right_eq : splitChild? row12133Orientation.signs box12133_15_gram182_run0 0 0 1 10 (41115277309591) true = box12133_15_gram182_right := by decide +kernel

private def box12133_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram182_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram183_run0 : Option (Grid 12) := box12133_15_gram183_run0Rows.map Grid.ofRows
private theorem box12133_15_gram183_run0_eq : (box12133_15_gram182_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram183_run0 := by decide +kernel

private theorem box12133_15_gram183_run : box12133_15_gram182_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram183_run0 :=
  box12133_15_gram183_run0_eq

private def box12133_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram183_run0 0 0 1 8 (176709175010836) false).map Grid.toRows)
private def box12133_15_gram183_left : Option (Grid 12) := box12133_15_gram183_leftRows.map Grid.ofRows
private theorem box12133_15_gram183_left_eq : splitChild? row12133Orientation.signs box12133_15_gram183_run0 0 0 1 8 (176709175010836) false = box12133_15_gram183_left := by decide +kernel

private def box12133_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram183_run0 0 0 1 8 (176709175010836) true).map Grid.toRows)
private def box12133_15_gram183_right : Option (Grid 12) := box12133_15_gram183_rightRows.map Grid.ofRows
private theorem box12133_15_gram183_right_eq : splitChild? row12133Orientation.signs box12133_15_gram183_run0 0 0 1 8 (176709175010836) true = box12133_15_gram183_right := by decide +kernel

private def box12133_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram183_left.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140421042b3213032404210b384b184438140818031))).map Grid.toRows)
private def box12133_15_gram184_run0 : Option (Grid 12) := box12133_15_gram184_run0Rows.map Grid.ofRows
private theorem box12133_15_gram184_run0_eq : (box12133_15_gram183_left.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140421042b3213032404210b384b184438140818031)) = box12133_15_gram184_run0 := by decide +kernel

private theorem box12133_15_gram184_run : box12133_15_gram183_left.bind (run row12133Orientation.signs 16 0xb3212130321021b332402140421042b3213032404210b384b184438140818031) = box12133_15_gram184_run0 :=
  box12133_15_gram184_run0_eq

def box12133_15_gram184 : Tree 12 := .close 16 0xb3212130321021b332402140421042b3213032404210b384b184438140818031
private theorem box12133_15_gram184_checked : box12133_15_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram183_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram184_run (by decide +kernel)

private def box12133_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram183_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b332402130421042b332402130421042b332402130421042b3b04343b1324021304210b38442a132402130421040313240421043b14031b38443b1b198b3849184438140818031))).map Grid.toRows)
private def box12133_15_gram185_run0 : Option (Grid 12) := box12133_15_gram185_run0Rows.map Grid.ofRows
private theorem box12133_15_gram185_run0_eq : (box12133_15_gram183_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b332402130421042b332402130421042b332402130421042b3b04343b1324021304210b38442a132402130421040313240421043b14031b38443b1b198b3849184438140818031)) = box12133_15_gram185_run0 := by decide +kernel

private def box12133_15_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram185_run0.bind (run row12133Orientation.signs 9 0xb0626032b2312130321021b3324021304210))).map Grid.toRows)
private def box12133_15_gram185_run32 : Option (Grid 12) := box12133_15_gram185_run32Rows.map Grid.ofRows
private theorem box12133_15_gram185_run32_eq : (box12133_15_gram185_run0.bind (run row12133Orientation.signs 9 0xb0626032b2312130321021b3324021304210)) = box12133_15_gram185_run32 := by decide +kernel

private theorem box12133_15_gram185_run : box12133_15_gram183_right.bind (run row12133Orientation.signs 41 0xb0626032b2312130321021b332402130421042b332402130421042b332402130421042b3b04343b1324021304210b38442a132402130421040313240421043b14031b38443b1b198b3849184438140818031) = box12133_15_gram185_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0xb0626032b2312130321021b332402130421042b332402130421042b332402130421042b3b04343b1324021304210b38442a132402130421040313240421043b14031b38443b1b198b3849184438140818031 box12133_15_gram185_run0_eq (box12133_15_gram185_run32_eq)

def box12133_15_gram185 : Tree 12 := .close 41 0xb0626032b2312130321021b332402130421042b332402130421042b332402130421042b3b04343b1324021304210b38442a132402130421040313240421043b14031b38443b1b198b3849184438140818031
private theorem box12133_15_gram185_checked : box12133_15_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram183_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram185_run (by decide +kernel)

def box12133_15_gram183 : Tree 12 := .split 1 0x42a1 1 8 (176709175010836) box12133_15_gram184 box12133_15_gram185
private theorem box12133_15_gram183_checked : box12133_15_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram182_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram183_run box12133_15_gram183_left_eq box12133_15_gram183_right_eq box12133_15_gram184_checked box12133_15_gram185_checked

private def box12133_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram182_right.bind (run row12133Orientation.signs 2 0x51a442a1))).map Grid.toRows)
private def box12133_15_gram186_run0 : Option (Grid 12) := box12133_15_gram186_run0Rows.map Grid.ofRows
private theorem box12133_15_gram186_run0_eq : (box12133_15_gram182_right.bind (run row12133Orientation.signs 2 0x51a442a1)) = box12133_15_gram186_run0 := by decide +kernel

private theorem box12133_15_gram186_run : box12133_15_gram182_right.bind (run row12133Orientation.signs 2 0x51a442a1) = box12133_15_gram186_run0 :=
  box12133_15_gram186_run0_eq

private def box12133_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram186_run0 0 0 1 8 (176709175010836) false).map Grid.toRows)
private def box12133_15_gram186_left : Option (Grid 12) := box12133_15_gram186_leftRows.map Grid.ofRows
private theorem box12133_15_gram186_left_eq : splitChild? row12133Orientation.signs box12133_15_gram186_run0 0 0 1 8 (176709175010836) false = box12133_15_gram186_left := by decide +kernel

private def box12133_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram186_run0 0 0 1 8 (176709175010836) true).map Grid.toRows)
private def box12133_15_gram186_right : Option (Grid 12) := box12133_15_gram186_rightRows.map Grid.ofRows
private theorem box12133_15_gram186_right_eq : splitChild? row12133Orientation.signs box12133_15_gram186_run0 0 0 1 8 (176709175010836) true = box12133_15_gram186_right := by decide +kernel

private def box12133_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram186_left.bind (run row12133Orientation.signs 19 0xb3212130321021b332402140421042b33240213042b3b24332404210b1989184438140818031))).map Grid.toRows)
private def box12133_15_gram187_run0 : Option (Grid 12) := box12133_15_gram187_run0Rows.map Grid.ofRows
private theorem box12133_15_gram187_run0_eq : (box12133_15_gram186_left.bind (run row12133Orientation.signs 19 0xb3212130321021b332402140421042b33240213042b3b24332404210b1989184438140818031)) = box12133_15_gram187_run0 := by decide +kernel

private theorem box12133_15_gram187_run : box12133_15_gram186_left.bind (run row12133Orientation.signs 19 0xb3212130321021b332402140421042b33240213042b3b24332404210b1989184438140818031) = box12133_15_gram187_run0 :=
  box12133_15_gram187_run0_eq

def box12133_15_gram187 : Tree 12 := .close 19 0xb3212130321021b332402140421042b33240213042b3b24332404210b1989184438140818031
private theorem box12133_15_gram187_checked : box12133_15_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram186_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram187_run (by decide +kernel)

private def box12133_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram186_right.bind (run row12133Orientation.signs 32 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4b38493849084518343b1b5a1403154b85398ba85b3849384518343b1b5a1ba4153805398b1985098ba85ba84b3849384918490845183904343814081a8418031))).map Grid.toRows)
private def box12133_15_gram188_run0 : Option (Grid 12) := box12133_15_gram188_run0Rows.map Grid.ofRows
private theorem box12133_15_gram188_run0_eq : (box12133_15_gram186_right.bind (run row12133Orientation.signs 32 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4b38493849084518343b1b5a1403154b85398ba85b3849384518343b1b5a1ba4153805398b1985098ba85ba84b3849384918490845183904343814081a8418031)) = box12133_15_gram188_run0 := by decide +kernel

private def box12133_15_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram188_run0.bind (run row12133Orientation.signs 32 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4))).map Grid.toRows)
private def box12133_15_gram188_run32 : Option (Grid 12) := box12133_15_gram188_run32Rows.map Grid.ofRows
private theorem box12133_15_gram188_run32_eq : (box12133_15_gram188_run0.bind (run row12133Orientation.signs 32 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4)) = box12133_15_gram188_run32 := by decide +kernel

private def box12133_15_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram188_run32.bind (run row12133Orientation.signs 32 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a2512130))).map Grid.toRows)
private def box12133_15_gram188_run64 : Option (Grid 12) := box12133_15_gram188_run64Rows.map Grid.ofRows
private theorem box12133_15_gram188_run64_eq : (box12133_15_gram188_run32.bind (run row12133Orientation.signs 32 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a2512130)) = box12133_15_gram188_run64 := by decide +kernel

private def box12133_15_gram188_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram188_run64.bind (run row12133Orientation.signs 28 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b3))).map Grid.toRows)
private def box12133_15_gram188_run96 : Option (Grid 12) := box12133_15_gram188_run96Rows.map Grid.ofRows
private theorem box12133_15_gram188_run96_eq : (box12133_15_gram188_run64.bind (run row12133Orientation.signs 28 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b3)) = box12133_15_gram188_run96 := by decide +kernel

private theorem box12133_15_gram188_run : box12133_15_gram186_right.bind (run row12133Orientation.signs 124 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4b38493849084518343b1b5a1403154b85398ba85b3849384518343b1b5a1ba4153805398b1985098ba85ba84b3849384918490845183904343814081a8418031) = box12133_15_gram188_run96 :=
  run_from_eq row12133Orientation.signs 32 92 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4b38493849084518343b1b5a1403154b85398ba85b3849384518343b1b5a1ba4153805398b1985098ba85ba84b3849384918490845183904343814081a8418031 box12133_15_gram188_run0_eq (run_from_eq row12133Orientation.signs 32 60 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4 box12133_15_gram188_run32_eq (run_from_eq row12133Orientation.signs 32 28 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a2512130 box12133_15_gram188_run64_eq (box12133_15_gram188_run96_eq)))

def box12133_15_gram188 : Tree 12 := .close 124 0xb08440b3b052504243b1b5a154a150a1ba514251ba41a041b23142b08490b4803240b13021304210321021ba90b840b851a4b084908442b340b3b062b2a1a271ba51a2512130321021ba54b872b651a46072b5a154a1b2a1ba51a2512130321021ba54b872b651a470b3b043b7a1b5a1b2a1ba51a251213054b851a4b3845183b5a1ba5153803240421054b85398509851a4b5a142a1ba514031213095b854b851a49384518343b1b5a153803240421054b85398509851a4b38493849084518343b1b5a1403154b85398ba85b3849384518343b1b5a1ba4153805398b1985098ba85ba84b3849384918490845183904343814081a8418031
private theorem box12133_15_gram188_checked : box12133_15_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram186_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram188_run (by decide +kernel)

def box12133_15_gram186 : Tree 12 := .split 2 0x51a442a1 1 8 (176709175010836) box12133_15_gram187 box12133_15_gram188
private theorem box12133_15_gram186_checked : box12133_15_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram182_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram186_run box12133_15_gram186_left_eq box12133_15_gram186_right_eq box12133_15_gram187_checked box12133_15_gram188_checked

def box12133_15_gram182 : Tree 12 := .split 16 0x54b8b580b043903140315398b384938443b1b38443b1b384b184b498b1984381 1 10 (41115277309591) box12133_15_gram183 box12133_15_gram186
private theorem box12133_15_gram182_checked : box12133_15_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram181_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram182_run box12133_15_gram182_left_eq box12133_15_gram182_right_eq box12133_15_gram183_checked box12133_15_gram186_checked

private def box12133_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram181_right.bind (run row12133Orientation.signs 17 0x51835380509874b19081ba71b731b0319031b4985398b198ba84b384938491844381))).map Grid.toRows)
private def box12133_15_gram189_run0 : Option (Grid 12) := box12133_15_gram189_run0Rows.map Grid.ofRows
private theorem box12133_15_gram189_run0_eq : (box12133_15_gram181_right.bind (run row12133Orientation.signs 17 0x51835380509874b19081ba71b731b0319031b4985398b198ba84b384938491844381)) = box12133_15_gram189_run0 := by decide +kernel

private theorem box12133_15_gram189_run : box12133_15_gram181_right.bind (run row12133Orientation.signs 17 0x51835380509874b19081ba71b731b0319031b4985398b198ba84b384938491844381) = box12133_15_gram189_run0 :=
  box12133_15_gram189_run0_eq

private def box12133_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram189_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram189_left : Option (Grid 12) := box12133_15_gram189_leftRows.map Grid.ofRows
private theorem box12133_15_gram189_left_eq : splitChild? row12133Orientation.signs box12133_15_gram189_run0 0 0 1 10 (41115277309591) false = box12133_15_gram189_left := by decide +kernel

private def box12133_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram189_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram189_right : Option (Grid 12) := box12133_15_gram189_rightRows.map Grid.ofRows
private theorem box12133_15_gram189_right_eq : splitChild? row12133Orientation.signs box12133_15_gram189_run0 0 0 1 10 (41115277309591) true = box12133_15_gram189_right := by decide +kernel

private def box12133_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram189_left.bind (run row12133Orientation.signs 8 0xa07387b470b3a3b1b7a175a174a1ba41))).map Grid.toRows)
private def box12133_15_gram190_run0 : Option (Grid 12) := box12133_15_gram190_run0Rows.map Grid.ofRows
private theorem box12133_15_gram190_run0_eq : (box12133_15_gram189_left.bind (run row12133Orientation.signs 8 0xa07387b470b3a3b1b7a175a174a1ba41)) = box12133_15_gram190_run0 := by decide +kernel

private theorem box12133_15_gram190_run : box12133_15_gram189_left.bind (run row12133Orientation.signs 8 0xa07387b470b3a3b1b7a175a174a1ba41) = box12133_15_gram190_run0 :=
  box12133_15_gram190_run0_eq

private def box12133_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram190_run0 0 0 1 8 (176709175010836) false).map Grid.toRows)
private def box12133_15_gram190_left : Option (Grid 12) := box12133_15_gram190_leftRows.map Grid.ofRows
private theorem box12133_15_gram190_left_eq : splitChild? row12133Orientation.signs box12133_15_gram190_run0 0 0 1 8 (176709175010836) false = box12133_15_gram190_left := by decide +kernel

private def box12133_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram190_run0 0 0 1 8 (176709175010836) true).map Grid.toRows)
private def box12133_15_gram190_right : Option (Grid 12) := box12133_15_gram190_rightRows.map Grid.ofRows
private theorem box12133_15_gram190_right_eq : splitChild? row12133Orientation.signs box12133_15_gram190_run0 0 0 1 8 (176709175010836) true = box12133_15_gram190_right := by decide +kernel

private def box12133_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram190_left.bind (run row12133Orientation.signs 20 0xb076b08460b3b7a1b0a140a1ba51a041b731b19851985187a08791847183708387a14081a8418031))).map Grid.toRows)
private def box12133_15_gram191_run0 : Option (Grid 12) := box12133_15_gram191_run0Rows.map Grid.ofRows
private theorem box12133_15_gram191_run0_eq : (box12133_15_gram190_left.bind (run row12133Orientation.signs 20 0xb076b08460b3b7a1b0a140a1ba51a041b731b19851985187a08791847183708387a14081a8418031)) = box12133_15_gram191_run0 := by decide +kernel

private theorem box12133_15_gram191_run : box12133_15_gram190_left.bind (run row12133Orientation.signs 20 0xb076b08460b3b7a1b0a140a1ba51a041b731b19851985187a08791847183708387a14081a8418031) = box12133_15_gram191_run0 :=
  box12133_15_gram191_run0_eq

def box12133_15_gram191 : Tree 12 := .close 20 0xb076b08460b3b7a1b0a140a1ba51a041b731b19851985187a08791847183708387a14081a8418031
private theorem box12133_15_gram191_checked : box12133_15_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram191_run (by decide +kernel)

private def box12133_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram190_right.bind (run row12133Orientation.signs 32 0x84b0b48040b8b076b0436072b7a172b6ba85b7a1b5a1b2a1ba71a871ba51b7315180a250b198519850985187a08791849084708387a1a0814081a871a8418031))).map Grid.toRows)
private def box12133_15_gram192_run0 : Option (Grid 12) := box12133_15_gram192_run0Rows.map Grid.ofRows
private theorem box12133_15_gram192_run0_eq : (box12133_15_gram190_right.bind (run row12133Orientation.signs 32 0x84b0b48040b8b076b0436072b7a172b6ba85b7a1b5a1b2a1ba71a871ba51b7315180a250b198519850985187a08791849084708387a1a0814081a871a8418031)) = box12133_15_gram192_run0 := by decide +kernel

private theorem box12133_15_gram192_run : box12133_15_gram190_right.bind (run row12133Orientation.signs 32 0x84b0b48040b8b076b0436072b7a172b6ba85b7a1b5a1b2a1ba71a871ba51b7315180a250b198519850985187a08791849084708387a1a0814081a871a8418031) = box12133_15_gram192_run0 :=
  box12133_15_gram192_run0_eq

def box12133_15_gram192 : Tree 12 := .close 32 0x84b0b48040b8b076b0436072b7a172b6ba85b7a1b5a1b2a1ba71a871ba51b7315180a250b198519850985187a08791849084708387a1a0814081a871a8418031
private theorem box12133_15_gram192_checked : box12133_15_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram192_run (by decide +kernel)

def box12133_15_gram190 : Tree 12 := .split 8 0xa07387b470b3a3b1b7a175a174a1ba41 1 8 (176709175010836) box12133_15_gram191 box12133_15_gram192
private theorem box12133_15_gram190_checked : box12133_15_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram190_run box12133_15_gram190_left_eq box12133_15_gram190_right_eq box12133_15_gram191_checked box12133_15_gram192_checked

private def box12133_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram189_right.bind (run row12133Orientation.signs 6 0xb5a1ba85b5a142a1ba41a841))).map Grid.toRows)
private def box12133_15_gram193_run0 : Option (Grid 12) := box12133_15_gram193_run0Rows.map Grid.ofRows
private theorem box12133_15_gram193_run0_eq : (box12133_15_gram189_right.bind (run row12133Orientation.signs 6 0xb5a1ba85b5a142a1ba41a841)) = box12133_15_gram193_run0 := by decide +kernel

private theorem box12133_15_gram193_run : box12133_15_gram189_right.bind (run row12133Orientation.signs 6 0xb5a1ba85b5a142a1ba41a841) = box12133_15_gram193_run0 :=
  box12133_15_gram193_run0_eq

private def box12133_15_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram193_run0 0 0 1 8 (176709175010836) false).map Grid.toRows)
private def box12133_15_gram193_left : Option (Grid 12) := box12133_15_gram193_leftRows.map Grid.ofRows
private theorem box12133_15_gram193_left_eq : splitChild? row12133Orientation.signs box12133_15_gram193_run0 0 0 1 8 (176709175010836) false = box12133_15_gram193_left := by decide +kernel

private def box12133_15_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram193_run0 0 0 1 8 (176709175010836) true).map Grid.toRows)
private def box12133_15_gram193_right : Option (Grid 12) := box12133_15_gram193_rightRows.map Grid.ofRows
private theorem box12133_15_gram193_right_eq : splitChild? row12133Orientation.signs box12133_15_gram193_run0 0 0 1 8 (176709175010836) true = box12133_15_gram193_right := by decide +kernel

private def box12133_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram193_left.bind (run row12133Orientation.signs 20 0x32b12130321021b772b6b243b7a1ba51b731518032404210b1985198509891849084518340818031))).map Grid.toRows)
private def box12133_15_gram194_run0 : Option (Grid 12) := box12133_15_gram194_run0Rows.map Grid.ofRows
private theorem box12133_15_gram194_run0_eq : (box12133_15_gram193_left.bind (run row12133Orientation.signs 20 0x32b12130321021b772b6b243b7a1ba51b731518032404210b1985198509891849084518340818031)) = box12133_15_gram194_run0 := by decide +kernel

private theorem box12133_15_gram194_run : box12133_15_gram193_left.bind (run row12133Orientation.signs 20 0x32b12130321021b772b6b243b7a1ba51b731518032404210b1985198509891849084518340818031) = box12133_15_gram194_run0 :=
  box12133_15_gram194_run0_eq

def box12133_15_gram194 : Tree 12 := .close 20 0x32b12130321021b772b6b243b7a1ba51b731518032404210b1985198509891849084518340818031
private theorem box12133_15_gram194_checked : box12133_15_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram193_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram194_run (by decide +kernel)

private def box12133_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram193_right.bind (run row12133Orientation.signs 32 0xb3212130321021b3321021b772b6b384b2313240213021b772b642b343b1b7a1b271ba513240421072b651a4b38443b1b7a142a1b271ba51213054b8b598519872b65183b243b7a1b73195805380324042105398b1985098ba85b38493849184908443814081a8418031))).map Grid.toRows)
private def box12133_15_gram195_run0 : Option (Grid 12) := box12133_15_gram195_run0Rows.map Grid.ofRows
private theorem box12133_15_gram195_run0_eq : (box12133_15_gram193_right.bind (run row12133Orientation.signs 32 0xb3212130321021b3321021b772b6b384b2313240213021b772b642b343b1b7a1b271ba513240421072b651a4b38443b1b7a142a1b271ba51213054b8b598519872b65183b243b7a1b73195805380324042105398b1985098ba85b38493849184908443814081a8418031)) = box12133_15_gram195_run0 := by decide +kernel

private def box12133_15_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram195_run0.bind (run row12133Orientation.signs 21 0xb3212130321021b3321021b772b6b384b2313240213021b772b642b343b1b7a1b271ba513240421072b6))).map Grid.toRows)
private def box12133_15_gram195_run32 : Option (Grid 12) := box12133_15_gram195_run32Rows.map Grid.ofRows
private theorem box12133_15_gram195_run32_eq : (box12133_15_gram195_run0.bind (run row12133Orientation.signs 21 0xb3212130321021b3321021b772b6b384b2313240213021b772b642b343b1b7a1b271ba513240421072b6)) = box12133_15_gram195_run32 := by decide +kernel

private theorem box12133_15_gram195_run : box12133_15_gram193_right.bind (run row12133Orientation.signs 53 0xb3212130321021b3321021b772b6b384b2313240213021b772b642b343b1b7a1b271ba513240421072b651a4b38443b1b7a142a1b271ba51213054b8b598519872b65183b243b7a1b73195805380324042105398b1985098ba85b38493849184908443814081a8418031) = box12133_15_gram195_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0xb3212130321021b3321021b772b6b384b2313240213021b772b642b343b1b7a1b271ba513240421072b651a4b38443b1b7a142a1b271ba51213054b8b598519872b65183b243b7a1b73195805380324042105398b1985098ba85b38493849184908443814081a8418031 box12133_15_gram195_run0_eq (box12133_15_gram195_run32_eq)

def box12133_15_gram195 : Tree 12 := .close 53 0xb3212130321021b3321021b772b6b384b2313240213021b772b642b343b1b7a1b271ba513240421072b651a4b38443b1b7a142a1b271ba51213054b8b598519872b65183b243b7a1b73195805380324042105398b1985098ba85b38493849184908443814081a8418031
private theorem box12133_15_gram195_checked : box12133_15_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram193_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram195_run (by decide +kernel)

def box12133_15_gram193 : Tree 12 := .split 6 0xb5a1ba85b5a142a1ba41a841 1 8 (176709175010836) box12133_15_gram194 box12133_15_gram195
private theorem box12133_15_gram193_checked : box12133_15_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram189_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram193_run box12133_15_gram193_left_eq box12133_15_gram193_right_eq box12133_15_gram194_checked box12133_15_gram195_checked

def box12133_15_gram189 : Tree 12 := .split 17 0x51835380509874b19081ba71b731b0319031b4985398b198ba84b384938491844381 1 10 (41115277309591) box12133_15_gram190 box12133_15_gram193
private theorem box12133_15_gram189_checked : box12133_15_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram181_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram189_run box12133_15_gram189_left_eq box12133_15_gram189_right_eq box12133_15_gram190_checked box12133_15_gram193_checked

def box12133_15_gram181 : Tree 12 := .split 1 0x8031 4 8 (87531001520567) box12133_15_gram182 box12133_15_gram189
theorem box12133_15_gram181_checked : box12133_15_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram180_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram181_run box12133_15_gram181_left_eq box12133_15_gram181_right_eq box12133_15_gram182_checked box12133_15_gram189_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
