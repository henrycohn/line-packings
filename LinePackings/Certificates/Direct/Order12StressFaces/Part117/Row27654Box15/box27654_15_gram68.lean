module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram38_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_15_gram68_run0 : Option (Grid 12) := box27654_15_gram68_run0Rows.map Grid.ofRows
private theorem box27654_15_gram68_run0_eq : (box27654_15_gram38_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_15_gram68_run0 := by decide +kernel

private theorem box27654_15_gram68_run : box27654_15_gram38_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_15_gram68_run0 :=
  box27654_15_gram68_run0_eq

private def box27654_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram68_run0 0 0 0 7 (111256788181220) false).map Grid.toRows)
private def box27654_15_gram68_left : Option (Grid 12) := box27654_15_gram68_leftRows.map Grid.ofRows
private theorem box27654_15_gram68_left_eq : splitChild? row27654Orientation.signs box27654_15_gram68_run0 0 0 0 7 (111256788181220) false = box27654_15_gram68_left := by decide +kernel

private def box27654_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram68_run0 0 0 0 7 (111256788181220) true).map Grid.toRows)
private def box27654_15_gram68_right : Option (Grid 12) := box27654_15_gram68_rightRows.map Grid.ofRows
private theorem box27654_15_gram68_right_eq : splitChild? row27654Orientation.signs box27654_15_gram68_run0 0 0 0 7 (111256788181220) true = box27654_15_gram68_right := by decide +kernel

private theorem box27654_15_gram69_run : box27654_15_gram68_left.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram68_left :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram68_left

private def box27654_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram68_left 0 0 1 7 (-71080988749262) false).map Grid.toRows)
private def box27654_15_gram69_left : Option (Grid 12) := box27654_15_gram69_leftRows.map Grid.ofRows
private theorem box27654_15_gram69_left_eq : splitChild? row27654Orientation.signs box27654_15_gram68_left 0 0 1 7 (-71080988749262) false = box27654_15_gram69_left := by decide +kernel

private def box27654_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram68_left 0 0 1 7 (-71080988749262) true).map Grid.toRows)
private def box27654_15_gram69_right : Option (Grid 12) := box27654_15_gram69_rightRows.map Grid.ofRows
private theorem box27654_15_gram69_right_eq : splitChild? row27654Orientation.signs box27654_15_gram68_left 0 0 1 7 (-71080988749262) true = box27654_15_gram69_right := by decide +kernel

private def box27654_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram69_left.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_15_gram70_run0 : Option (Grid 12) := box27654_15_gram70_run0Rows.map Grid.ofRows
private theorem box27654_15_gram70_run0_eq : (box27654_15_gram69_left.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_15_gram70_run0 := by decide +kernel

private theorem box27654_15_gram70_run : box27654_15_gram69_left.bind (run row27654Orientation.signs 2 0x43505071) = box27654_15_gram70_run0 :=
  box27654_15_gram70_run0_eq

private def box27654_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram70_run0 0 0 0 7 (106434465221526) false).map Grid.toRows)
private def box27654_15_gram70_left : Option (Grid 12) := box27654_15_gram70_leftRows.map Grid.ofRows
private theorem box27654_15_gram70_left_eq : splitChild? row27654Orientation.signs box27654_15_gram70_run0 0 0 0 7 (106434465221526) false = box27654_15_gram70_left := by decide +kernel

private def box27654_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram70_run0 0 0 0 7 (106434465221526) true).map Grid.toRows)
private def box27654_15_gram70_right : Option (Grid 12) := box27654_15_gram70_rightRows.map Grid.ofRows
private theorem box27654_15_gram70_right_eq : splitChild? row27654Orientation.signs box27654_15_gram70_run0 0 0 0 7 (106434465221526) true = box27654_15_gram70_right := by decide +kernel

private def box27654_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram70_left.bind (run row27654Orientation.signs 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310))).map Grid.toRows)
private def box27654_15_gram71_run0 : Option (Grid 12) := box27654_15_gram71_run0Rows.map Grid.ofRows
private theorem box27654_15_gram71_run0_eq : (box27654_15_gram70_left.bind (run row27654Orientation.signs 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310)) = box27654_15_gram71_run0 := by decide +kernel

private theorem box27654_15_gram71_run : box27654_15_gram70_left.bind (run row27654Orientation.signs 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310) = box27654_15_gram71_run0 :=
  box27654_15_gram71_run0_eq

def box27654_15_gram71 : Tree 12 := .close 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310
private theorem box27654_15_gram71_checked : box27654_15_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram71_run (by decide +kernel)

private theorem box27654_15_gram72_run : box27654_15_gram70_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram70_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram70_right

private def box27654_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram70_right 0 0 1 7 (-75201450428828) false).map Grid.toRows)
private def box27654_15_gram72_left : Option (Grid 12) := box27654_15_gram72_leftRows.map Grid.ofRows
private theorem box27654_15_gram72_left_eq : splitChild? row27654Orientation.signs box27654_15_gram70_right 0 0 1 7 (-75201450428828) false = box27654_15_gram72_left := by decide +kernel

private def box27654_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram70_right 0 0 1 7 (-75201450428828) true).map Grid.toRows)
private def box27654_15_gram72_right : Option (Grid 12) := box27654_15_gram72_rightRows.map Grid.ofRows
private theorem box27654_15_gram72_right_eq : splitChild? row27654Orientation.signs box27654_15_gram70_right 0 0 1 7 (-75201450428828) true = box27654_15_gram72_right := by decide +kernel

private theorem box27654_15_gram73_run : box27654_15_gram72_left.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram72_left :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram72_left

private def box27654_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram72_left 0 0 0 7 (108845626701373) false).map Grid.toRows)
private def box27654_15_gram73_left : Option (Grid 12) := box27654_15_gram73_leftRows.map Grid.ofRows
private theorem box27654_15_gram73_left_eq : splitChild? row27654Orientation.signs box27654_15_gram72_left 0 0 0 7 (108845626701373) false = box27654_15_gram73_left := by decide +kernel

private def box27654_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram72_left 0 0 0 7 (108845626701373) true).map Grid.toRows)
private def box27654_15_gram73_right : Option (Grid 12) := box27654_15_gram73_rightRows.map Grid.ofRows
private theorem box27654_15_gram73_right_eq : splitChild? row27654Orientation.signs box27654_15_gram72_left 0 0 0 7 (108845626701373) true = box27654_15_gram73_right := by decide +kernel

private def box27654_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram73_left.bind (run row27654Orientation.signs 11 0x80b4b084b0748493b073986363524371407132707310))).map Grid.toRows)
private def box27654_15_gram74_run0 : Option (Grid 12) := box27654_15_gram74_run0Rows.map Grid.ofRows
private theorem box27654_15_gram74_run0_eq : (box27654_15_gram73_left.bind (run row27654Orientation.signs 11 0x80b4b084b0748493b073986363524371407132707310)) = box27654_15_gram74_run0 := by decide +kernel

private theorem box27654_15_gram74_run : box27654_15_gram73_left.bind (run row27654Orientation.signs 11 0x80b4b084b0748493b073986363524371407132707310) = box27654_15_gram74_run0 :=
  box27654_15_gram74_run0_eq

def box27654_15_gram74 : Tree 12 := .close 11 0x80b4b084b0748493b073986363524371407132707310
private theorem box27654_15_gram74_checked : box27654_15_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram74_run (by decide +kernel)

private theorem box27654_15_gram75_run : box27654_15_gram73_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram73_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram73_right

private def box27654_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram73_right 0 0 1 7 (-77261681268611) false).map Grid.toRows)
private def box27654_15_gram75_left : Option (Grid 12) := box27654_15_gram75_leftRows.map Grid.ofRows
private theorem box27654_15_gram75_left_eq : splitChild? row27654Orientation.signs box27654_15_gram73_right 0 0 1 7 (-77261681268611) false = box27654_15_gram75_left := by decide +kernel

private def box27654_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram73_right 0 0 1 7 (-77261681268611) true).map Grid.toRows)
private def box27654_15_gram75_right : Option (Grid 12) := box27654_15_gram75_rightRows.map Grid.ofRows
private theorem box27654_15_gram75_right_eq : splitChild? row27654Orientation.signs box27654_15_gram73_right 0 0 1 7 (-77261681268611) true = box27654_15_gram75_right := by decide +kernel

private def box27654_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram75_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484938073905398524371507173414350925095404310a475507485715471b07150714071872121707310))).map Grid.toRows)
private def box27654_15_gram76_run0 : Option (Grid 12) := box27654_15_gram76_run0Rows.map Grid.ofRows
private theorem box27654_15_gram76_run0_eq : (box27654_15_gram75_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484938073905398524371507173414350925095404310a475507485715471b07150714071872121707310)) = box27654_15_gram76_run0 := by decide +kernel

private theorem box27654_15_gram76_run : box27654_15_gram75_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484938073905398524371507173414350925095404310a475507485715471b07150714071872121707310) = box27654_15_gram76_run0 :=
  box27654_15_gram76_run0_eq

def box27654_15_gram76 : Tree 12 := .close 24 0xa095a0b4b08484938073905398524371507173414350925095404310a475507485715471b07150714071872121707310
private theorem box27654_15_gram76_checked : box27654_15_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram76_run (by decide +kernel)

private def box27654_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram75_right.bind (run row27654Orientation.signs 16 0xb08484939873b073807343719870b370974097307310b0714071735187212170))).map Grid.toRows)
private def box27654_15_gram77_run0 : Option (Grid 12) := box27654_15_gram77_run0Rows.map Grid.ofRows
private theorem box27654_15_gram77_run0_eq : (box27654_15_gram75_right.bind (run row27654Orientation.signs 16 0xb08484939873b073807343719870b370974097307310b0714071735187212170)) = box27654_15_gram77_run0 := by decide +kernel

private theorem box27654_15_gram77_run : box27654_15_gram75_right.bind (run row27654Orientation.signs 16 0xb08484939873b073807343719870b370974097307310b0714071735187212170) = box27654_15_gram77_run0 :=
  box27654_15_gram77_run0_eq

def box27654_15_gram77 : Tree 12 := .close 16 0xb08484939873b073807343719870b370974097307310b0714071735187212170
private theorem box27654_15_gram77_checked : box27654_15_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram77_run (by decide +kernel)

def box27654_15_gram75 : Tree 12 := .split 0 0x0 1 7 (-77261681268611) box27654_15_gram76 box27654_15_gram77
private theorem box27654_15_gram75_checked : box27654_15_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram75_run box27654_15_gram75_left_eq box27654_15_gram75_right_eq box27654_15_gram76_checked box27654_15_gram77_checked

def box27654_15_gram73 : Tree 12 := .split 0 0x0 0 7 (108845626701373) box27654_15_gram74 box27654_15_gram75
private theorem box27654_15_gram73_checked : box27654_15_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram73_run box27654_15_gram73_left_eq box27654_15_gram73_right_eq box27654_15_gram74_checked box27654_15_gram75_checked

private def box27654_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram72_right.bind (run row27654Orientation.signs 26 0xb0848493b0738073b3729852853284714371b2718721842142703270217043509250425021509540731050747154547150714071))).map Grid.toRows)
private def box27654_15_gram78_run0 : Option (Grid 12) := box27654_15_gram78_run0Rows.map Grid.ofRows
private theorem box27654_15_gram78_run0_eq : (box27654_15_gram72_right.bind (run row27654Orientation.signs 26 0xb0848493b0738073b3729852853284714371b2718721842142703270217043509250425021509540731050747154547150714071)) = box27654_15_gram78_run0 := by decide +kernel

private theorem box27654_15_gram78_run : box27654_15_gram72_right.bind (run row27654Orientation.signs 26 0xb0848493b0738073b3729852853284714371b2718721842142703270217043509250425021509540731050747154547150714071) = box27654_15_gram78_run0 :=
  box27654_15_gram78_run0_eq

def box27654_15_gram78 : Tree 12 := .close 26 0xb0848493b0738073b3729852853284714371b2718721842142703270217043509250425021509540731050747154547150714071
private theorem box27654_15_gram78_checked : box27654_15_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram78_run (by decide +kernel)

def box27654_15_gram72 : Tree 12 := .split 0 0x0 1 7 (-75201450428828) box27654_15_gram73 box27654_15_gram78
private theorem box27654_15_gram72_checked : box27654_15_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram72_run box27654_15_gram72_left_eq box27654_15_gram72_right_eq box27654_15_gram73_checked box27654_15_gram78_checked

def box27654_15_gram70 : Tree 12 := .split 2 0x43505071 0 7 (106434465221526) box27654_15_gram71 box27654_15_gram72
private theorem box27654_15_gram70_checked : box27654_15_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram70_run box27654_15_gram70_left_eq box27654_15_gram70_right_eq box27654_15_gram71_checked box27654_15_gram72_checked

private def box27654_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram69_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_15_gram79_run0 : Option (Grid 12) := box27654_15_gram79_run0Rows.map Grid.ofRows
private theorem box27654_15_gram79_run0_eq : (box27654_15_gram69_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_15_gram79_run0 := by decide +kernel

private theorem box27654_15_gram79_run : box27654_15_gram69_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_15_gram79_run0 :=
  box27654_15_gram79_run0_eq

def box27654_15_gram79 : Tree 12 := .close 1 0x5471
private theorem box27654_15_gram79_checked : box27654_15_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram79_run (by decide +kernel)

def box27654_15_gram69 : Tree 12 := .split 0 0x0 1 7 (-71080988749262) box27654_15_gram70 box27654_15_gram79
private theorem box27654_15_gram69_checked : box27654_15_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram69_run box27654_15_gram69_left_eq box27654_15_gram69_right_eq box27654_15_gram70_checked box27654_15_gram79_checked

private theorem box27654_15_gram80_run : box27654_15_gram68_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram68_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram68_right

private def box27654_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram68_right 0 0 1 7 (-71080988749262) false).map Grid.toRows)
private def box27654_15_gram80_left : Option (Grid 12) := box27654_15_gram80_leftRows.map Grid.ofRows
private theorem box27654_15_gram80_left_eq : splitChild? row27654Orientation.signs box27654_15_gram68_right 0 0 1 7 (-71080988749262) false = box27654_15_gram80_left := by decide +kernel

private def box27654_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram68_right 0 0 1 7 (-71080988749262) true).map Grid.toRows)
private def box27654_15_gram80_right : Option (Grid 12) := box27654_15_gram80_rightRows.map Grid.ofRows
private theorem box27654_15_gram80_right_eq : splitChild? row27654Orientation.signs box27654_15_gram68_right 0 0 1 7 (-71080988749262) true = box27654_15_gram80_right := by decide +kernel

private def box27654_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram80_left.bind (run row27654Orientation.signs 3 0x954054715071))).map Grid.toRows)
private def box27654_15_gram81_run0 : Option (Grid 12) := box27654_15_gram81_run0Rows.map Grid.ofRows
private theorem box27654_15_gram81_run0_eq : (box27654_15_gram80_left.bind (run row27654Orientation.signs 3 0x954054715071)) = box27654_15_gram81_run0 := by decide +kernel

private theorem box27654_15_gram81_run : box27654_15_gram80_left.bind (run row27654Orientation.signs 3 0x954054715071) = box27654_15_gram81_run0 :=
  box27654_15_gram81_run0_eq

private def box27654_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram81_run0 0 0 0 7 (116079111140914) false).map Grid.toRows)
private def box27654_15_gram81_left : Option (Grid 12) := box27654_15_gram81_leftRows.map Grid.ofRows
private theorem box27654_15_gram81_left_eq : splitChild? row27654Orientation.signs box27654_15_gram81_run0 0 0 0 7 (116079111140914) false = box27654_15_gram81_left := by decide +kernel

private def box27654_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram81_run0 0 0 0 7 (116079111140914) true).map Grid.toRows)
private def box27654_15_gram81_right : Option (Grid 12) := box27654_15_gram81_rightRows.map Grid.ofRows
private theorem box27654_15_gram81_right_eq : splitChild? row27654Orientation.signs box27654_15_gram81_run0 0 0 0 7 (116079111140914) true = box27654_15_gram81_right := by decide +kernel

private def box27654_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram81_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_15_gram82_run0 : Option (Grid 12) := box27654_15_gram82_run0Rows.map Grid.ofRows
private theorem box27654_15_gram82_run0_eq : (box27654_15_gram81_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_15_gram82_run0 := by decide +kernel

private theorem box27654_15_gram82_run : box27654_15_gram81_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_15_gram82_run0 :=
  box27654_15_gram82_run0_eq

private def box27654_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram82_run0 0 0 1 7 (-75201450428828) false).map Grid.toRows)
private def box27654_15_gram82_left : Option (Grid 12) := box27654_15_gram82_leftRows.map Grid.ofRows
private theorem box27654_15_gram82_left_eq : splitChild? row27654Orientation.signs box27654_15_gram82_run0 0 0 1 7 (-75201450428828) false = box27654_15_gram82_left := by decide +kernel

private def box27654_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram82_run0 0 0 1 7 (-75201450428828) true).map Grid.toRows)
private def box27654_15_gram82_right : Option (Grid 12) := box27654_15_gram82_rightRows.map Grid.ofRows
private theorem box27654_15_gram82_right_eq : splitChild? row27654Orientation.signs box27654_15_gram82_run0 0 0 1 7 (-75201450428828) true = box27654_15_gram82_right := by decide +kernel

private def box27654_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram82_left.bind (run row27654Orientation.signs 12 0x954090539540905395409053954090539540435054715071))).map Grid.toRows)
private def box27654_15_gram83_run0 : Option (Grid 12) := box27654_15_gram83_run0Rows.map Grid.ofRows
private theorem box27654_15_gram83_run0_eq : (box27654_15_gram82_left.bind (run row27654Orientation.signs 12 0x954090539540905395409053954090539540435054715071)) = box27654_15_gram83_run0 := by decide +kernel

private theorem box27654_15_gram83_run : box27654_15_gram82_left.bind (run row27654Orientation.signs 12 0x954090539540905395409053954090539540435054715071) = box27654_15_gram83_run0 :=
  box27654_15_gram83_run0_eq

private def box27654_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram83_run0 0 0 0 7 (113667949661067) false).map Grid.toRows)
private def box27654_15_gram83_left : Option (Grid 12) := box27654_15_gram83_leftRows.map Grid.ofRows
private theorem box27654_15_gram83_left_eq : splitChild? row27654Orientation.signs box27654_15_gram83_run0 0 0 0 7 (113667949661067) false = box27654_15_gram83_left := by decide +kernel

private def box27654_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram83_run0 0 0 0 7 (113667949661067) true).map Grid.toRows)
private def box27654_15_gram83_right : Option (Grid 12) := box27654_15_gram83_rightRows.map Grid.ofRows
private theorem box27654_15_gram83_right_eq : splitChild? row27654Orientation.signs box27654_15_gram83_run0 0 0 0 7 (113667949661067) true = box27654_15_gram83_right := by decide +kernel

private def box27654_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram83_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_15_gram84_run0 : Option (Grid 12) := box27654_15_gram84_run0Rows.map Grid.ofRows
private theorem box27654_15_gram84_run0_eq : (box27654_15_gram83_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_15_gram84_run0 := by decide +kernel

private theorem box27654_15_gram84_run : box27654_15_gram83_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_15_gram84_run0 :=
  box27654_15_gram84_run0_eq

private def box27654_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram84_run0 0 0 1 7 (-77261681268611) false).map Grid.toRows)
private def box27654_15_gram84_left : Option (Grid 12) := box27654_15_gram84_leftRows.map Grid.ofRows
private theorem box27654_15_gram84_left_eq : splitChild? row27654Orientation.signs box27654_15_gram84_run0 0 0 1 7 (-77261681268611) false = box27654_15_gram84_left := by decide +kernel

private def box27654_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram84_run0 0 0 1 7 (-77261681268611) true).map Grid.toRows)
private def box27654_15_gram84_right : Option (Grid 12) := box27654_15_gram84_rightRows.map Grid.ofRows
private theorem box27654_15_gram84_right_eq : splitChild? row27654Orientation.signs box27654_15_gram84_run0 0 0 1 7 (-77261681268611) true = box27654_15_gram84_right := by decide +kernel

private def box27654_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram84_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a09580b480948052b5718471b07150718490b170b9409840954050b7b0a5a0958593b983905387b1b571b3218490b270b1709840b54050b7b0a5a095b17584b0b5409540b0a5a0958493905398528532843254714371b071507173418721327021707310))).map Grid.toRows)
private def box27654_15_gram85_run0 : Option (Grid 12) := box27654_15_gram85_run0Rows.map Grid.ofRows
private theorem box27654_15_gram85_run0_eq : (box27654_15_gram84_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a09580b480948052b5718471b07150718490b170b9409840954050b7b0a5a0958593b983905387b1b571b3218490b270b1709840b54050b7b0a5a095b17584b0b5409540b0a5a0958493905398528532843254714371b071507173418721327021707310)) = box27654_15_gram85_run0 := by decide +kernel

private def box27654_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram85_run0.bind (run row27654Orientation.signs 21 0xb098b9a5b0a5a09580b480948052b5718471b07150718490b170b9409840954050b7b0a5a0958593b983))).map Grid.toRows)
private def box27654_15_gram85_run32 : Option (Grid 12) := box27654_15_gram85_run32Rows.map Grid.ofRows
private theorem box27654_15_gram85_run32_eq : (box27654_15_gram85_run0.bind (run row27654Orientation.signs 21 0xb098b9a5b0a5a09580b480948052b5718471b07150718490b170b9409840954050b7b0a5a0958593b983)) = box27654_15_gram85_run32 := by decide +kernel

private theorem box27654_15_gram85_run : box27654_15_gram84_left.bind (run row27654Orientation.signs 53 0xb098b9a5b0a5a09580b480948052b5718471b07150718490b170b9409840954050b7b0a5a0958593b983905387b1b571b3218490b270b1709840b54050b7b0a5a095b17584b0b5409540b0a5a0958493905398528532843254714371b071507173418721327021707310) = box27654_15_gram85_run32 :=
  run_from_eq row27654Orientation.signs 32 21 0xb098b9a5b0a5a09580b480948052b5718471b07150718490b170b9409840954050b7b0a5a0958593b983905387b1b571b3218490b270b1709840b54050b7b0a5a095b17584b0b5409540b0a5a0958493905398528532843254714371b071507173418721327021707310 box27654_15_gram85_run0_eq (box27654_15_gram85_run32_eq)

def box27654_15_gram85 : Tree 12 := .close 53 0xb098b9a5b0a5a09580b480948052b5718471b07150718490b170b9409840954050b7b0a5a0958593b983905387b1b571b3218490b270b1709840b54050b7b0a5a095b17584b0b5409540b0a5a0958493905398528532843254714371b071507173418721327021707310
private theorem box27654_15_gram85_checked : box27654_15_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram85_run (by decide +kernel)

private def box27654_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram84_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a5a095b084b9838490b9409840954050b7b0a5a0958493985285718471b32184b0b9a0b270b5409540b0a5a095a0b492539053843287b1b071a4513270b1704350a150b540954042b7b287b0a5a095b17490535471b0715071734187212170))).map Grid.toRows)
private def box27654_15_gram86_run0 : Option (Grid 12) := box27654_15_gram86_run0Rows.map Grid.ofRows
private theorem box27654_15_gram86_run0_eq : (box27654_15_gram84_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a5a095b084b9838490b9409840954050b7b0a5a0958493985285718471b32184b0b9a0b270b5409540b0a5a095a0b492539053843287b1b071a4513270b1704350a150b540954042b7b287b0a5a095b17490535471b0715071734187212170)) = box27654_15_gram86_run0 := by decide +kernel

private def box27654_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram86_run0.bind (run row27654Orientation.signs 19 0x90b8b098b9a5b0a5a095b084b9838490b9409840954050b7b0a5a0958493985285718471b321))).map Grid.toRows)
private def box27654_15_gram86_run32 : Option (Grid 12) := box27654_15_gram86_run32Rows.map Grid.ofRows
private theorem box27654_15_gram86_run32_eq : (box27654_15_gram86_run0.bind (run row27654Orientation.signs 19 0x90b8b098b9a5b0a5a095b084b9838490b9409840954050b7b0a5a0958493985285718471b321)) = box27654_15_gram86_run32 := by decide +kernel

private theorem box27654_15_gram86_run : box27654_15_gram84_right.bind (run row27654Orientation.signs 51 0x90b8b098b9a5b0a5a095b084b9838490b9409840954050b7b0a5a0958493985285718471b32184b0b9a0b270b5409540b0a5a095a0b492539053843287b1b071a4513270b1704350a150b540954042b7b287b0a5a095b17490535471b0715071734187212170) = box27654_15_gram86_run32 :=
  run_from_eq row27654Orientation.signs 32 19 0x90b8b098b9a5b0a5a095b084b9838490b9409840954050b7b0a5a0958493985285718471b32184b0b9a0b270b5409540b0a5a095a0b492539053843287b1b071a4513270b1704350a150b540954042b7b287b0a5a095b17490535471b0715071734187212170 box27654_15_gram86_run0_eq (box27654_15_gram86_run32_eq)

def box27654_15_gram86 : Tree 12 := .close 51 0x90b8b098b9a5b0a5a095b084b9838490b9409840954050b7b0a5a0958493985285718471b32184b0b9a0b270b5409540b0a5a095a0b492539053843287b1b071a4513270b1704350a150b540954042b7b287b0a5a095b17490535471b0715071734187212170
private theorem box27654_15_gram86_checked : box27654_15_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram86_run (by decide +kernel)

def box27654_15_gram84 : Tree 12 := .split 1 0x8072 1 7 (-77261681268611) box27654_15_gram85 box27654_15_gram86
private theorem box27654_15_gram84_checked : box27654_15_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram84_run box27654_15_gram84_left_eq box27654_15_gram84_right_eq box27654_15_gram85_checked box27654_15_gram86_checked

private def box27654_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram83_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a5a095b9839053b071b321b9409840b540954050b7b0a5a095847184b0b9a08490b175a0b4849390539852843287b1a451b1704350a150b540954042b7b287b0a5a09592538532b07150718721327021707310))).map Grid.toRows)
private def box27654_15_gram87_run0 : Option (Grid 12) := box27654_15_gram87_run0Rows.map Grid.ofRows
private theorem box27654_15_gram87_run0_eq : (box27654_15_gram83_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a5a095b9839053b071b321b9409840b540954050b7b0a5a095847184b0b9a08490b175a0b4849390539852843287b1a451b1704350a150b540954042b7b287b0a5a09592538532b07150718721327021707310)) = box27654_15_gram87_run0 := by decide +kernel

private def box27654_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram87_run0.bind (run row27654Orientation.signs 13 0x90b8b098b9a5b0a5a095b9839053b071b321b9409840b5409540))).map Grid.toRows)
private def box27654_15_gram87_run32 : Option (Grid 12) := box27654_15_gram87_run32Rows.map Grid.ofRows
private theorem box27654_15_gram87_run32_eq : (box27654_15_gram87_run0.bind (run row27654Orientation.signs 13 0x90b8b098b9a5b0a5a095b9839053b071b321b9409840b5409540)) = box27654_15_gram87_run32 := by decide +kernel

private theorem box27654_15_gram87_run : box27654_15_gram83_right.bind (run row27654Orientation.signs 45 0x90b8b098b9a5b0a5a095b9839053b071b321b9409840b540954050b7b0a5a095847184b0b9a08490b175a0b4849390539852843287b1a451b1704350a150b540954042b7b287b0a5a09592538532b07150718721327021707310) = box27654_15_gram87_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0x90b8b098b9a5b0a5a095b9839053b071b321b9409840b540954050b7b0a5a095847184b0b9a08490b175a0b4849390539852843287b1a451b1704350a150b540954042b7b287b0a5a09592538532b07150718721327021707310 box27654_15_gram87_run0_eq (box27654_15_gram87_run32_eq)

def box27654_15_gram87 : Tree 12 := .close 45 0x90b8b098b9a5b0a5a095b9839053b071b321b9409840b540954050b7b0a5a095847184b0b9a08490b175a0b4849390539852843287b1a451b1704350a150b540954042b7b287b0a5a09592538532b07150718721327021707310
private theorem box27654_15_gram87_checked : box27654_15_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram87_run (by decide +kernel)

def box27654_15_gram83 : Tree 12 := .split 12 0x954090539540905395409053954090539540435054715071 0 7 (113667949661067) box27654_15_gram84 box27654_15_gram87
private theorem box27654_15_gram83_checked : box27654_15_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram83_run box27654_15_gram83_left_eq box27654_15_gram83_right_eq box27654_15_gram84_checked box27654_15_gram87_checked

private def box27654_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram82_right.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a4518721b17021704350a150b5409540731042b7b287b0a5a0957154925390535471b071507132709540731071549053547150719540b17471549053547150717351))).map Grid.toRows)
private def box27654_15_gram88_run0 : Option (Grid 12) := box27654_15_gram88_run0Rows.map Grid.ofRows
private theorem box27654_15_gram88_run0_eq : (box27654_15_gram82_right.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a4518721b17021704350a150b5409540731042b7b287b0a5a0957154925390535471b071507132709540731071549053547150719540b17471549053547150717351)) = box27654_15_gram88_run0 := by decide +kernel

private def box27654_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram88_run0.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a451))).map Grid.toRows)
private def box27654_15_gram88_run32 : Option (Grid 12) := box27654_15_gram88_run32Rows.map Grid.ofRows
private theorem box27654_15_gram88_run32_eq : (box27654_15_gram88_run0.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a451)) = box27654_15_gram88_run32 := by decide +kernel

private def box27654_15_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram88_run32.bind (run row27654Orientation.signs 11 0x90b8b9a5b0a5a095b9839053b571b0715071b321b270))).map Grid.toRows)
private def box27654_15_gram88_run64 : Option (Grid 12) := box27654_15_gram88_run64Rows.map Grid.ofRows
private theorem box27654_15_gram88_run64_eq : (box27654_15_gram88_run32.bind (run row27654Orientation.signs 11 0x90b8b9a5b0a5a095b9839053b571b0715071b321b270)) = box27654_15_gram88_run64 := by decide +kernel

private theorem box27654_15_gram88_run : box27654_15_gram82_right.bind (run row27654Orientation.signs 75 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a4518721b17021704350a150b5409540731042b7b287b0a5a0957154925390535471b071507132709540731071549053547150719540b17471549053547150717351) = box27654_15_gram88_run64 :=
  run_from_eq row27654Orientation.signs 32 43 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a4518721b17021704350a150b5409540731042b7b287b0a5a0957154925390535471b071507132709540731071549053547150719540b17471549053547150717351 box27654_15_gram88_run0_eq (run_from_eq row27654Orientation.signs 32 11 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a451 box27654_15_gram88_run32_eq (box27654_15_gram88_run64_eq))

def box27654_15_gram88 : Tree 12 := .close 75 0x90b8b9a5b0a5a095b9839053b571b0715071b321b2703270b1702170b9409840b540954050b7b0a5a0957154849390539852857184715471507184b0b9a0b5409540b0a5a095a0b47154843287b15471b0715071a4518721b17021704350a150b5409540731042b7b287b0a5a0957154925390535471b071507132709540731071549053547150719540b17471549053547150717351
private theorem box27654_15_gram88_checked : box27654_15_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram88_run (by decide +kernel)

def box27654_15_gram82 : Tree 12 := .split 1 0x8072 1 7 (-75201450428828) box27654_15_gram83 box27654_15_gram88
private theorem box27654_15_gram82_checked : box27654_15_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram82_run box27654_15_gram82_left_eq box27654_15_gram82_right_eq box27654_15_gram83_checked box27654_15_gram88_checked

private def box27654_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram81_right.bind (run row27654Orientation.signs 3 0x954090535071))).map Grid.toRows)
private def box27654_15_gram89_run0 : Option (Grid 12) := box27654_15_gram89_run0Rows.map Grid.ofRows
private theorem box27654_15_gram89_run0_eq : (box27654_15_gram81_right.bind (run row27654Orientation.signs 3 0x954090535071)) = box27654_15_gram89_run0 := by decide +kernel

private theorem box27654_15_gram89_run : box27654_15_gram81_right.bind (run row27654Orientation.signs 3 0x954090535071) = box27654_15_gram89_run0 :=
  box27654_15_gram89_run0_eq

private def box27654_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram89_run0 0 0 1 7 (-75201450428828) false).map Grid.toRows)
private def box27654_15_gram89_left : Option (Grid 12) := box27654_15_gram89_leftRows.map Grid.ofRows
private theorem box27654_15_gram89_left_eq : splitChild? row27654Orientation.signs box27654_15_gram89_run0 0 0 1 7 (-75201450428828) false = box27654_15_gram89_left := by decide +kernel

private def box27654_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram89_run0 0 0 1 7 (-75201450428828) true).map Grid.toRows)
private def box27654_15_gram89_right : Option (Grid 12) := box27654_15_gram89_rightRows.map Grid.ofRows
private theorem box27654_15_gram89_right_eq : splitChild? row27654Orientation.signs box27654_15_gram89_run0 0 0 1 7 (-75201450428828) true = box27654_15_gram89_right := by decide +kernel

private def box27654_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram89_left.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a5b983b571b071b32198b0b170b940b0a5a095b175b98390539852b321b9a0b270b5409540b0a5a095925390538532b07150713270b17021707310))).map Grid.toRows)
private def box27654_15_gram90_run0 : Option (Grid 12) := box27654_15_gram90_run0Rows.map Grid.ofRows
private theorem box27654_15_gram90_run0_eq : (box27654_15_gram89_left.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a5b983b571b071b32198b0b170b940b0a5a095b175b98390539852b321b9a0b270b5409540b0a5a095925390538532b07150713270b17021707310)) = box27654_15_gram90_run0 := by decide +kernel

private def box27654_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram90_run0.bind (run row27654Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box27654_15_gram90_run32 : Option (Grid 12) := box27654_15_gram90_run32Rows.map Grid.ofRows
private theorem box27654_15_gram90_run32_eq : (box27654_15_gram90_run0.bind (run row27654Orientation.signs 1 0x90b8)) = box27654_15_gram90_run32 := by decide +kernel

private theorem box27654_15_gram90_run : box27654_15_gram89_left.bind (run row27654Orientation.signs 33 0x90b8b098b9a5b0a5b983b571b071b32198b0b170b940b0a5a095b175b98390539852b321b9a0b270b5409540b0a5a095925390538532b07150713270b17021707310) = box27654_15_gram90_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0x90b8b098b9a5b0a5b983b571b071b32198b0b170b940b0a5a095b175b98390539852b321b9a0b270b5409540b0a5a095925390538532b07150713270b17021707310 box27654_15_gram90_run0_eq (box27654_15_gram90_run32_eq)

def box27654_15_gram90 : Tree 12 := .close 33 0x90b8b098b9a5b0a5b983b571b071b32198b0b170b940b0a5a095b175b98390539852b321b9a0b270b5409540b0a5a095925390538532b07150713270b17021707310
private theorem box27654_15_gram90_checked : box27654_15_gram90.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram90_run (by decide +kernel)

private def box27654_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram89_right.bind (run row27654Orientation.signs 32 0x908797a5a795a975a7b497a487b1a751a4519741a490b170a1509740954091a5a175a7b4a0b4b0a45071a451a490a150a095a0b4715490535471b0715071a451a1509540a095b174715490535471507187212170))).map Grid.toRows)
private def box27654_15_gram91_run0 : Option (Grid 12) := box27654_15_gram91_run0Rows.map Grid.ofRows
private theorem box27654_15_gram91_run0_eq : (box27654_15_gram89_right.bind (run row27654Orientation.signs 32 0x908797a5a795a975a7b497a487b1a751a4519741a490b170a1509740954091a5a175a7b4a0b4b0a45071a451a490a150a095a0b4715490535471b0715071a451a1509540a095b174715490535471507187212170)) = box27654_15_gram91_run0 := by decide +kernel

private def box27654_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram91_run0.bind (run row27654Orientation.signs 10 0x908797a5a795a975a7b497a487b1a751a4519741))).map Grid.toRows)
private def box27654_15_gram91_run32 : Option (Grid 12) := box27654_15_gram91_run32Rows.map Grid.ofRows
private theorem box27654_15_gram91_run32_eq : (box27654_15_gram91_run0.bind (run row27654Orientation.signs 10 0x908797a5a795a975a7b497a487b1a751a4519741)) = box27654_15_gram91_run32 := by decide +kernel

private theorem box27654_15_gram91_run : box27654_15_gram89_right.bind (run row27654Orientation.signs 42 0x908797a5a795a975a7b497a487b1a751a4519741a490b170a1509740954091a5a175a7b4a0b4b0a45071a451a490a150a095a0b4715490535471b0715071a451a1509540a095b174715490535471507187212170) = box27654_15_gram91_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0x908797a5a795a975a7b497a487b1a751a4519741a490b170a1509740954091a5a175a7b4a0b4b0a45071a451a490a150a095a0b4715490535471b0715071a451a1509540a095b174715490535471507187212170 box27654_15_gram91_run0_eq (box27654_15_gram91_run32_eq)

def box27654_15_gram91 : Tree 12 := .close 42 0x908797a5a795a975a7b497a487b1a751a4519741a490b170a1509740954091a5a175a7b4a0b4b0a45071a451a490a150a095a0b4715490535471b0715071a451a1509540a095b174715490535471507187212170
private theorem box27654_15_gram91_checked : box27654_15_gram91.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram91_run (by decide +kernel)

def box27654_15_gram89 : Tree 12 := .split 3 0x954090535071 1 7 (-75201450428828) box27654_15_gram90 box27654_15_gram91
private theorem box27654_15_gram89_checked : box27654_15_gram89.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram89_run box27654_15_gram89_left_eq box27654_15_gram89_right_eq box27654_15_gram90_checked box27654_15_gram91_checked

def box27654_15_gram81 : Tree 12 := .split 3 0x954054715071 0 7 (116079111140914) box27654_15_gram82 box27654_15_gram89
private theorem box27654_15_gram81_checked : box27654_15_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram81_run box27654_15_gram81_left_eq box27654_15_gram81_right_eq box27654_15_gram82_checked box27654_15_gram89_checked

private def box27654_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram80_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_15_gram92_run0 : Option (Grid 12) := box27654_15_gram92_run0Rows.map Grid.ofRows
private theorem box27654_15_gram92_run0_eq : (box27654_15_gram80_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_15_gram92_run0 := by decide +kernel

private theorem box27654_15_gram92_run : box27654_15_gram80_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_15_gram92_run0 :=
  box27654_15_gram92_run0_eq

def box27654_15_gram92 : Tree 12 := .close 1 0x5471
private theorem box27654_15_gram92_checked : box27654_15_gram92.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram80_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram92_run (by decide +kernel)

def box27654_15_gram80 : Tree 12 := .split 0 0x0 1 7 (-71080988749262) box27654_15_gram81 box27654_15_gram92
private theorem box27654_15_gram80_checked : box27654_15_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram80_run box27654_15_gram80_left_eq box27654_15_gram80_right_eq box27654_15_gram81_checked box27654_15_gram92_checked

def box27654_15_gram68 : Tree 12 := .split 2 0xb1747351 0 7 (111256788181220) box27654_15_gram69 box27654_15_gram80
theorem box27654_15_gram68_checked : box27654_15_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram68_run box27654_15_gram68_left_eq box27654_15_gram68_right_eq box27654_15_gram69_checked box27654_15_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
