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
private def box27686_30_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1967_left.bind (run row27686Orientation.signs 7 0x3210a2732130a471a37132718731))).map Grid.toRows)
private def box27686_30_gram1968_run0 : Option (Grid 12) := box27686_30_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1968_run0_eq : (box27686_30_gram1967_left.bind (run row27686Orientation.signs 7 0x3210a2732130a471a37132718731)) = box27686_30_gram1968_run0 := by decide +kernel

private theorem box27686_30_gram1968_run : box27686_30_gram1967_left.bind (run row27686Orientation.signs 7 0x3210a2732130a471a37132718731) = box27686_30_gram1968_run0 :=
  box27686_30_gram1968_run0_eq

private def box27686_30_gram1968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1968_run0 0 0 3 7 (103929748701853) false).map Grid.toRows)
private def box27686_30_gram1968_left : Option (Grid 12) := box27686_30_gram1968_leftRows.map Grid.ofRows
private theorem box27686_30_gram1968_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1968_run0 0 0 3 7 (103929748701853) false = box27686_30_gram1968_left := by decide +kernel

private def box27686_30_gram1968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1968_run0 0 0 3 7 (103929748701853) true).map Grid.toRows)
private def box27686_30_gram1968_right : Option (Grid 12) := box27686_30_gram1968_rightRows.map Grid.ofRows
private theorem box27686_30_gram1968_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1968_run0 0 0 3 7 (103929748701853) true = box27686_30_gram1968_right := by decide +kernel

private def box27686_30_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1968_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram1969_run0 : Option (Grid 12) := box27686_30_gram1969_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1969_run0_eq : (box27686_30_gram1968_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram1969_run0 := by decide +kernel

private theorem box27686_30_gram1969_run : box27686_30_gram1968_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram1969_run0 :=
  box27686_30_gram1969_run0_eq

private def box27686_30_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1969_run0 0 0 1 10 (86013174373092) false).map Grid.toRows)
private def box27686_30_gram1969_left : Option (Grid 12) := box27686_30_gram1969_leftRows.map Grid.ofRows
private theorem box27686_30_gram1969_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1969_run0 0 0 1 10 (86013174373092) false = box27686_30_gram1969_left := by decide +kernel

private def box27686_30_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1969_run0 0 0 1 10 (86013174373092) true).map Grid.toRows)
private def box27686_30_gram1969_right : Option (Grid 12) := box27686_30_gram1969_rightRows.map Grid.ofRows
private theorem box27686_30_gram1969_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1969_run0 0 0 1 10 (86013174373092) true = box27686_30_gram1969_right := by decide +kernel

private def box27686_30_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1969_left.bind (run row27686Orientation.signs 11 0x87a187318193918391749783817391809830807387a1))).map Grid.toRows)
private def box27686_30_gram1970_run0 : Option (Grid 12) := box27686_30_gram1970_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1970_run0_eq : (box27686_30_gram1969_left.bind (run row27686Orientation.signs 11 0x87a187318193918391749783817391809830807387a1)) = box27686_30_gram1970_run0 := by decide +kernel

private theorem box27686_30_gram1970_run : box27686_30_gram1969_left.bind (run row27686Orientation.signs 11 0x87a187318193918391749783817391809830807387a1) = box27686_30_gram1970_run0 :=
  box27686_30_gram1970_run0_eq

def box27686_30_gram1970 : Tree 12 := .close 11 0x87a187318193918391749783817391809830807387a1
private theorem box27686_30_gram1970_checked : box27686_30_gram1970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1969_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1970_run (by decide +kernel)

private def box27686_30_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1969_right.bind (run row27686Orientation.signs 32 0x409884a7a487807387a14081a471847187319031703184909840719491748193978391738173807387a1408184719731903184909174978391838173807387a187318193917384a09174978387a1a081983084a78173807387a187a3a073a371))).map Grid.toRows)
private def box27686_30_gram1971_run0 : Option (Grid 12) := box27686_30_gram1971_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1971_run0_eq : (box27686_30_gram1969_right.bind (run row27686Orientation.signs 32 0x409884a7a487807387a14081a471847187319031703184909840719491748193978391738173807387a1408184719731903184909174978391838173807387a187318193917384a09174978387a1a081983084a78173807387a187a3a073a371)) = box27686_30_gram1971_run0 := by decide +kernel

private def box27686_30_gram1971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1971_run0.bind (run row27686Orientation.signs 16 0x409884a7a487807387a14081a471847187319031703184909840719491748193))).map Grid.toRows)
private def box27686_30_gram1971_run32 : Option (Grid 12) := box27686_30_gram1971_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1971_run32_eq : (box27686_30_gram1971_run0.bind (run row27686Orientation.signs 16 0x409884a7a487807387a14081a471847187319031703184909840719491748193)) = box27686_30_gram1971_run32 := by decide +kernel

private theorem box27686_30_gram1971_run : box27686_30_gram1969_right.bind (run row27686Orientation.signs 48 0x409884a7a487807387a14081a471847187319031703184909840719491748193978391738173807387a1408184719731903184909174978391838173807387a187318193917384a09174978387a1a081983084a78173807387a187a3a073a371) = box27686_30_gram1971_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409884a7a487807387a14081a471847187319031703184909840719491748193978391738173807387a1408184719731903184909174978391838173807387a187318193917384a09174978387a1a081983084a78173807387a187a3a073a371 box27686_30_gram1971_run0_eq (box27686_30_gram1971_run32_eq)

def box27686_30_gram1971 : Tree 12 := .close 48 0x409884a7a487807387a14081a471847187319031703184909840719491748193978391738173807387a1408184719731903184909174978391838173807387a187318193917384a09174978387a1a081983084a78173807387a187a3a073a371
private theorem box27686_30_gram1971_checked : box27686_30_gram1971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1969_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1971_run (by decide +kernel)

def box27686_30_gram1969 : Tree 12 := .split 1 0x7031 1 10 (86013174373092) box27686_30_gram1970 box27686_30_gram1971
private theorem box27686_30_gram1969_checked : box27686_30_gram1969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1968_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1969_run box27686_30_gram1969_left_eq box27686_30_gram1969_right_eq box27686_30_gram1970_checked box27686_30_gram1971_checked

private def box27686_30_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1968_right.bind (run row27686Orientation.signs 32 0x81747183817387a18490984081938173807387a14081847190317031849091748193978391837183817387a18731917481939783817387a1917481939783817387a19174819397839173817387a191749783817387a1983084a78173807387a187a282a18273a271213032102130327187317031))).map Grid.toRows)
private def box27686_30_gram1972_run0 : Option (Grid 12) := box27686_30_gram1972_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1972_run0_eq : (box27686_30_gram1968_right.bind (run row27686Orientation.signs 32 0x81747183817387a18490984081938173807387a14081847190317031849091748193978391837183817387a18731917481939783817387a1917481939783817387a19174819397839173817387a191749783817387a1983084a78173807387a187a282a18273a271213032102130327187317031)) = box27686_30_gram1972_run0 := by decide +kernel

private def box27686_30_gram1972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1972_run0.bind (run row27686Orientation.signs 26 0x81747183817387a18490984081938173807387a14081847190317031849091748193978391837183817387a18731917481939783))).map Grid.toRows)
private def box27686_30_gram1972_run32 : Option (Grid 12) := box27686_30_gram1972_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1972_run32_eq : (box27686_30_gram1972_run0.bind (run row27686Orientation.signs 26 0x81747183817387a18490984081938173807387a14081847190317031849091748193978391837183817387a18731917481939783)) = box27686_30_gram1972_run32 := by decide +kernel

private theorem box27686_30_gram1972_run : box27686_30_gram1968_right.bind (run row27686Orientation.signs 58 0x81747183817387a18490984081938173807387a14081847190317031849091748193978391837183817387a18731917481939783817387a1917481939783817387a19174819397839173817387a191749783817387a1983084a78173807387a187a282a18273a271213032102130327187317031) = box27686_30_gram1972_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x81747183817387a18490984081938173807387a14081847190317031849091748193978391837183817387a18731917481939783817387a1917481939783817387a19174819397839173817387a191749783817387a1983084a78173807387a187a282a18273a271213032102130327187317031 box27686_30_gram1972_run0_eq (box27686_30_gram1972_run32_eq)

private def box27686_30_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1972_run32 0 0 1 10 (89926478049409) false).map Grid.toRows)
private def box27686_30_gram1972_left : Option (Grid 12) := box27686_30_gram1972_leftRows.map Grid.ofRows
private theorem box27686_30_gram1972_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1972_run32 0 0 1 10 (89926478049409) false = box27686_30_gram1972_left := by decide +kernel

private def box27686_30_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1972_run32 0 0 1 10 (89926478049409) true).map Grid.toRows)
private def box27686_30_gram1972_right : Option (Grid 12) := box27686_30_gram1972_rightRows.map Grid.ofRows
private theorem box27686_30_gram1972_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1972_run32 0 0 1 10 (89926478049409) true = box27686_30_gram1972_right := by decide +kernel

private def box27686_30_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1972_left.bind (run row27686Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box27686_30_gram1973_run0 : Option (Grid 12) := box27686_30_gram1973_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1973_run0_eq : (box27686_30_gram1972_left.bind (run row27686Orientation.signs 2 0x87a18731)) = box27686_30_gram1973_run0 := by decide +kernel

private theorem box27686_30_gram1973_run : box27686_30_gram1972_left.bind (run row27686Orientation.signs 2 0x87a18731) = box27686_30_gram1973_run0 :=
  box27686_30_gram1973_run0_eq

def box27686_30_gram1973 : Tree 12 := .close 2 0x87a18731
private theorem box27686_30_gram1973_checked : box27686_30_gram1973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1972_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1973_run (by decide +kernel)

private def box27686_30_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1972_right.bind (run row27686Orientation.signs 5 0x7183817387a173818731))).map Grid.toRows)
private def box27686_30_gram1974_run0 : Option (Grid 12) := box27686_30_gram1974_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1974_run0_eq : (box27686_30_gram1972_right.bind (run row27686Orientation.signs 5 0x7183817387a173818731)) = box27686_30_gram1974_run0 := by decide +kernel

private theorem box27686_30_gram1974_run : box27686_30_gram1972_right.bind (run row27686Orientation.signs 5 0x7183817387a173818731) = box27686_30_gram1974_run0 :=
  box27686_30_gram1974_run0_eq

def box27686_30_gram1974 : Tree 12 := .close 5 0x7183817387a173818731
private theorem box27686_30_gram1974_checked : box27686_30_gram1974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1972_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1974_run (by decide +kernel)

def box27686_30_gram1972 : Tree 12 := .split 58 0x81747183817387a18490984081938173807387a14081847190317031849091748193978391837183817387a18731917481939783817387a1917481939783817387a19174819397839173817387a191749783817387a1983084a78173807387a187a282a18273a271213032102130327187317031 1 10 (89926478049409) box27686_30_gram1973 box27686_30_gram1974
private theorem box27686_30_gram1972_checked : box27686_30_gram1972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1968_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1972_run box27686_30_gram1972_left_eq box27686_30_gram1972_right_eq box27686_30_gram1973_checked box27686_30_gram1974_checked

def box27686_30_gram1968 : Tree 12 := .split 7 0x3210a2732130a471a37132718731 3 7 (103929748701853) box27686_30_gram1969 box27686_30_gram1972
theorem box27686_30_gram1968_checked : box27686_30_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1967_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1968_run box27686_30_gram1968_left_eq box27686_30_gram1968_right_eq box27686_30_gram1969_checked box27686_30_gram1972_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
