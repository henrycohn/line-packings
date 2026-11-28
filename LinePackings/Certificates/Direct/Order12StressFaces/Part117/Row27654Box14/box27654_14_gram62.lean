module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

/-! # Gram checks for row 27654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram36_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_14_gram62_run0 : Option (Grid 12) := box27654_14_gram62_run0Rows.map Grid.ofRows
private theorem box27654_14_gram62_run0_eq : (box27654_14_gram36_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_14_gram62_run0 := by decide +kernel

private theorem box27654_14_gram62_run : box27654_14_gram36_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_14_gram62_run0 :=
  box27654_14_gram62_run0_eq

private def box27654_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram62_run0 0 0 0 7 (110220574780902) false).map Grid.toRows)
private def box27654_14_gram62_left : Option (Grid 12) := box27654_14_gram62_leftRows.map Grid.ofRows
private theorem box27654_14_gram62_left_eq : splitChild? row27654Orientation.signs box27654_14_gram62_run0 0 0 0 7 (110220574780902) false = box27654_14_gram62_left := by decide +kernel

private def box27654_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram62_run0 0 0 0 7 (110220574780902) true).map Grid.toRows)
private def box27654_14_gram62_right : Option (Grid 12) := box27654_14_gram62_rightRows.map Grid.ofRows
private theorem box27654_14_gram62_right_eq : splitChild? row27654Orientation.signs box27654_14_gram62_run0 0 0 0 7 (110220574780902) true = box27654_14_gram62_right := by decide +kernel

private theorem box27654_14_gram63_run : box27654_14_gram62_left.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram62_left :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram62_left

private def box27654_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram62_left 0 0 1 7 (-71064988438253) false).map Grid.toRows)
private def box27654_14_gram63_left : Option (Grid 12) := box27654_14_gram63_leftRows.map Grid.ofRows
private theorem box27654_14_gram63_left_eq : splitChild? row27654Orientation.signs box27654_14_gram62_left 0 0 1 7 (-71064988438253) false = box27654_14_gram63_left := by decide +kernel

private def box27654_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram62_left 0 0 1 7 (-71064988438253) true).map Grid.toRows)
private def box27654_14_gram63_right : Option (Grid 12) := box27654_14_gram63_rightRows.map Grid.ofRows
private theorem box27654_14_gram63_right_eq : splitChild? row27654Orientation.signs box27654_14_gram62_left 0 0 1 7 (-71064988438253) true = box27654_14_gram63_right := by decide +kernel

private def box27654_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram63_left.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_14_gram64_run0 : Option (Grid 12) := box27654_14_gram64_run0Rows.map Grid.ofRows
private theorem box27654_14_gram64_run0_eq : (box27654_14_gram63_left.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_14_gram64_run0 := by decide +kernel

private theorem box27654_14_gram64_run : box27654_14_gram63_left.bind (run row27654Orientation.signs 2 0x43505071) = box27654_14_gram64_run0 :=
  box27654_14_gram64_run0_eq

private def box27654_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram64_run0 0 0 0 7 (105288200623930) false).map Grid.toRows)
private def box27654_14_gram64_left : Option (Grid 12) := box27654_14_gram64_leftRows.map Grid.ofRows
private theorem box27654_14_gram64_left_eq : splitChild? row27654Orientation.signs box27654_14_gram64_run0 0 0 0 7 (105288200623930) false = box27654_14_gram64_left := by decide +kernel

private def box27654_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram64_run0 0 0 0 7 (105288200623930) true).map Grid.toRows)
private def box27654_14_gram64_right : Option (Grid 12) := box27654_14_gram64_rightRows.map Grid.ofRows
private theorem box27654_14_gram64_right_eq : splitChild? row27654Orientation.signs box27654_14_gram64_run0 0 0 0 7 (105288200623930) true = box27654_14_gram64_right := by decide +kernel

private def box27654_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram64_left.bind (run row27654Orientation.signs 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310))).map Grid.toRows)
private def box27654_14_gram65_run0 : Option (Grid 12) := box27654_14_gram65_run0Rows.map Grid.ofRows
private theorem box27654_14_gram65_run0_eq : (box27654_14_gram64_left.bind (run row27654Orientation.signs 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310)) = box27654_14_gram65_run0 := by decide +kernel

private theorem box27654_14_gram65_run : box27654_14_gram64_left.bind (run row27654Orientation.signs 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310) = box27654_14_gram65_run0 :=
  box27654_14_gram65_run0_eq

def box27654_14_gram65 : Tree 12 := .close 15 0x80b780b4b084b0748493b073807398636352437140713270873087207310
private theorem box27654_14_gram65_checked : box27654_14_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram65_run (by decide +kernel)

private theorem box27654_14_gram66_run : box27654_14_gram64_right.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram64_right :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram64_right

private def box27654_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram64_right 0 0 1 7 (-75293651056207) false).map Grid.toRows)
private def box27654_14_gram66_left : Option (Grid 12) := box27654_14_gram66_leftRows.map Grid.ofRows
private theorem box27654_14_gram66_left_eq : splitChild? row27654Orientation.signs box27654_14_gram64_right 0 0 1 7 (-75293651056207) false = box27654_14_gram66_left := by decide +kernel

private def box27654_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram64_right 0 0 1 7 (-75293651056207) true).map Grid.toRows)
private def box27654_14_gram66_right : Option (Grid 12) := box27654_14_gram66_rightRows.map Grid.ofRows
private theorem box27654_14_gram66_right_eq : splitChild? row27654Orientation.signs box27654_14_gram64_right 0 0 1 7 (-75293651056207) true = box27654_14_gram66_right := by decide +kernel

private def box27654_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram66_left.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053985284525271507185218421a02142702170435092504250215095404310a475b0745074547150714071))).map Grid.toRows)
private def box27654_14_gram67_run0 : Option (Grid 12) := box27654_14_gram67_run0Rows.map Grid.ofRows
private theorem box27654_14_gram67_run0_eq : (box27654_14_gram66_left.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053985284525271507185218421a02142702170435092504250215095404310a475b0745074547150714071)) = box27654_14_gram67_run0 := by decide +kernel

private theorem box27654_14_gram67_run : box27654_14_gram66_left.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053985284525271507185218421a02142702170435092504250215095404310a475b0745074547150714071) = box27654_14_gram67_run0 :=
  box27654_14_gram67_run0_eq

def box27654_14_gram67 : Tree 12 := .close 26 0xa095a0b4b08484939053985284525271507185218421a02142702170435092504250215095404310a475b0745074547150714071
private theorem box27654_14_gram67_checked : box27654_14_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram67_run (by decide +kernel)

private def box27654_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram66_right.bind (run row27654Orientation.signs 12 0x80b4b084b0748493b0738073986363524371407132707310))).map Grid.toRows)
private def box27654_14_gram68_run0 : Option (Grid 12) := box27654_14_gram68_run0Rows.map Grid.ofRows
private theorem box27654_14_gram68_run0_eq : (box27654_14_gram66_right.bind (run row27654Orientation.signs 12 0x80b4b084b0748493b0738073986363524371407132707310)) = box27654_14_gram68_run0 := by decide +kernel

private theorem box27654_14_gram68_run : box27654_14_gram66_right.bind (run row27654Orientation.signs 12 0x80b4b084b0748493b0738073986363524371407132707310) = box27654_14_gram68_run0 :=
  box27654_14_gram68_run0_eq

def box27654_14_gram68 : Tree 12 := .close 12 0x80b4b084b0748493b0738073986363524371407132707310
private theorem box27654_14_gram68_checked : box27654_14_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram68_run (by decide +kernel)

def box27654_14_gram66 : Tree 12 := .split 0 0x0 1 7 (-75293651056207) box27654_14_gram67 box27654_14_gram68
private theorem box27654_14_gram66_checked : box27654_14_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram66_run box27654_14_gram66_left_eq box27654_14_gram66_right_eq box27654_14_gram67_checked box27654_14_gram68_checked

def box27654_14_gram64 : Tree 12 := .split 2 0x43505071 0 7 (105288200623930) box27654_14_gram65 box27654_14_gram66
private theorem box27654_14_gram64_checked : box27654_14_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram64_run box27654_14_gram64_left_eq box27654_14_gram64_right_eq box27654_14_gram65_checked box27654_14_gram66_checked

private def box27654_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram63_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_14_gram69_run0 : Option (Grid 12) := box27654_14_gram69_run0Rows.map Grid.ofRows
private theorem box27654_14_gram69_run0_eq : (box27654_14_gram63_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_14_gram69_run0 := by decide +kernel

private theorem box27654_14_gram69_run : box27654_14_gram63_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_14_gram69_run0 :=
  box27654_14_gram69_run0_eq

def box27654_14_gram69 : Tree 12 := .close 1 0x5471
private theorem box27654_14_gram69_checked : box27654_14_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram69_run (by decide +kernel)

def box27654_14_gram63 : Tree 12 := .split 0 0x0 1 7 (-71064988438253) box27654_14_gram64 box27654_14_gram69
private theorem box27654_14_gram63_checked : box27654_14_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram63_run box27654_14_gram63_left_eq box27654_14_gram63_right_eq box27654_14_gram64_checked box27654_14_gram69_checked

private theorem box27654_14_gram70_run : box27654_14_gram62_right.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram62_right :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram62_right

private def box27654_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram62_right 0 0 1 7 (-71064988438253) false).map Grid.toRows)
private def box27654_14_gram70_left : Option (Grid 12) := box27654_14_gram70_leftRows.map Grid.ofRows
private theorem box27654_14_gram70_left_eq : splitChild? row27654Orientation.signs box27654_14_gram62_right 0 0 1 7 (-71064988438253) false = box27654_14_gram70_left := by decide +kernel

private def box27654_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram62_right 0 0 1 7 (-71064988438253) true).map Grid.toRows)
private def box27654_14_gram70_right : Option (Grid 12) := box27654_14_gram70_rightRows.map Grid.ofRows
private theorem box27654_14_gram70_right_eq : splitChild? row27654Orientation.signs box27654_14_gram62_right 0 0 1 7 (-71064988438253) true = box27654_14_gram70_right := by decide +kernel

private def box27654_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram70_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_14_gram71_run0 : Option (Grid 12) := box27654_14_gram71_run0Rows.map Grid.ofRows
private theorem box27654_14_gram71_run0_eq : (box27654_14_gram70_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_14_gram71_run0 := by decide +kernel

private theorem box27654_14_gram71_run : box27654_14_gram70_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_14_gram71_run0 :=
  box27654_14_gram71_run0_eq

private def box27654_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram71_run0 0 0 0 7 (115152948937874) false).map Grid.toRows)
private def box27654_14_gram71_left : Option (Grid 12) := box27654_14_gram71_leftRows.map Grid.ofRows
private theorem box27654_14_gram71_left_eq : splitChild? row27654Orientation.signs box27654_14_gram71_run0 0 0 0 7 (115152948937874) false = box27654_14_gram71_left := by decide +kernel

private def box27654_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram71_run0 0 0 0 7 (115152948937874) true).map Grid.toRows)
private def box27654_14_gram71_right : Option (Grid 12) := box27654_14_gram71_rightRows.map Grid.ofRows
private theorem box27654_14_gram71_right_eq : splitChild? row27654Orientation.signs box27654_14_gram71_run0 0 0 0 7 (115152948937874) true = box27654_14_gram71_right := by decide +kernel

private def box27654_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram71_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787212170))).map Grid.toRows)
private def box27654_14_gram72_run0 : Option (Grid 12) := box27654_14_gram72_run0Rows.map Grid.ofRows
private theorem box27654_14_gram72_run0_eq : (box27654_14_gram71_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787212170)) = box27654_14_gram72_run0 := by decide +kernel

private theorem box27654_14_gram72_run : box27654_14_gram71_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787212170) = box27654_14_gram72_run0 :=
  box27654_14_gram72_run0_eq

private def box27654_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram72_run0 0 0 1 7 (-75293651056207) false).map Grid.toRows)
private def box27654_14_gram72_left : Option (Grid 12) := box27654_14_gram72_leftRows.map Grid.ofRows
private theorem box27654_14_gram72_left_eq : splitChild? row27654Orientation.signs box27654_14_gram72_run0 0 0 1 7 (-75293651056207) false = box27654_14_gram72_left := by decide +kernel

private def box27654_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram72_run0 0 0 1 7 (-75293651056207) true).map Grid.toRows)
private def box27654_14_gram72_right : Option (Grid 12) := box27654_14_gram72_rightRows.map Grid.ofRows
private theorem box27654_14_gram72_right_eq : splitChild? row27654Orientation.signs box27654_14_gram72_run0 0 0 1 7 (-75293651056207) true = box27654_14_gram72_right := by decide +kernel

private def box27654_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram72_left.bind (run row27654Orientation.signs 3 0x954054715071))).map Grid.toRows)
private def box27654_14_gram73_run0 : Option (Grid 12) := box27654_14_gram73_run0Rows.map Grid.ofRows
private theorem box27654_14_gram73_run0_eq : (box27654_14_gram72_left.bind (run row27654Orientation.signs 3 0x954054715071)) = box27654_14_gram73_run0 := by decide +kernel

private theorem box27654_14_gram73_run : box27654_14_gram72_left.bind (run row27654Orientation.signs 3 0x954054715071) = box27654_14_gram73_run0 :=
  box27654_14_gram73_run0_eq

private def box27654_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram73_run0 0 0 0 7 (112686761859388) false).map Grid.toRows)
private def box27654_14_gram73_left : Option (Grid 12) := box27654_14_gram73_leftRows.map Grid.ofRows
private theorem box27654_14_gram73_left_eq : splitChild? row27654Orientation.signs box27654_14_gram73_run0 0 0 0 7 (112686761859388) false = box27654_14_gram73_left := by decide +kernel

private def box27654_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram73_run0 0 0 0 7 (112686761859388) true).map Grid.toRows)
private def box27654_14_gram73_right : Option (Grid 12) := box27654_14_gram73_rightRows.map Grid.ofRows
private theorem box27654_14_gram73_right_eq : splitChild? row27654Orientation.signs box27654_14_gram73_run0 0 0 0 7 (112686761859388) true = box27654_14_gram73_right := by decide +kernel

private theorem box27654_14_gram74_run : box27654_14_gram73_left.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram73_left :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram73_left

private def box27654_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram73_left 0 0 1 7 (-77407982365184) false).map Grid.toRows)
private def box27654_14_gram74_left : Option (Grid 12) := box27654_14_gram74_leftRows.map Grid.ofRows
private theorem box27654_14_gram74_left_eq : splitChild? row27654Orientation.signs box27654_14_gram73_left 0 0 1 7 (-77407982365184) false = box27654_14_gram74_left := by decide +kernel

private def box27654_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram73_left 0 0 1 7 (-77407982365184) true).map Grid.toRows)
private def box27654_14_gram74_right : Option (Grid 12) := box27654_14_gram74_rightRows.map Grid.ofRows
private theorem box27654_14_gram74_right_eq : splitChild? row27654Orientation.signs box27654_14_gram73_left 0 0 1 7 (-77407982365184) true = box27654_14_gram74_right := by decide +kernel

private def box27654_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram74_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a09580948052b57184715071b940b0a950b7b0a5a0958593b983905387b1b321b270b1709840b540954050b7b0a5a095b17584b0b5409540b0a5a09584939053985285328432437173414350b5409540925390535471b0715071327021707310))).map Grid.toRows)
private def box27654_14_gram75_run0 : Option (Grid 12) := box27654_14_gram75_run0Rows.map Grid.ofRows
private theorem box27654_14_gram75_run0_eq : (box27654_14_gram74_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a09580948052b57184715071b940b0a950b7b0a5a0958593b983905387b1b321b270b1709840b540954050b7b0a5a095b17584b0b5409540b0a5a09584939053985285328432437173414350b5409540925390535471b0715071327021707310)) = box27654_14_gram75_run0 := by decide +kernel

private def box27654_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram75_run0.bind (run row27654Orientation.signs 19 0xb098b9a5b0a5a09580948052b57184715071b940b0a950b7b0a5a0958593b983905387b1b321))).map Grid.toRows)
private def box27654_14_gram75_run32 : Option (Grid 12) := box27654_14_gram75_run32Rows.map Grid.ofRows
private theorem box27654_14_gram75_run32_eq : (box27654_14_gram75_run0.bind (run row27654Orientation.signs 19 0xb098b9a5b0a5a09580948052b57184715071b940b0a950b7b0a5a0958593b983905387b1b321)) = box27654_14_gram75_run32 := by decide +kernel

private theorem box27654_14_gram75_run : box27654_14_gram74_left.bind (run row27654Orientation.signs 51 0xb098b9a5b0a5a09580948052b57184715071b940b0a950b7b0a5a0958593b983905387b1b321b270b1709840b540954050b7b0a5a095b17584b0b5409540b0a5a09584939053985285328432437173414350b5409540925390535471b0715071327021707310) = box27654_14_gram75_run32 :=
  run_from_eq row27654Orientation.signs 32 19 0xb098b9a5b0a5a09580948052b57184715071b940b0a950b7b0a5a0958593b983905387b1b321b270b1709840b540954050b7b0a5a095b17584b0b5409540b0a5a09584939053985285328432437173414350b5409540925390535471b0715071327021707310 box27654_14_gram75_run0_eq (box27654_14_gram75_run32_eq)

def box27654_14_gram75 : Tree 12 := .close 51 0xb098b9a5b0a5a09580948052b57184715071b940b0a950b7b0a5a0958593b983905387b1b321b270b1709840b540954050b7b0a5a095b17584b0b5409540b0a5a09584939053985285328432437173414350b5409540925390535471b0715071327021707310
private theorem box27654_14_gram75_checked : box27654_14_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram75_run (by decide +kernel)

private def box27654_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram74_right.bind (run row27654Orientation.signs 16 0xa095a0b4b084849390539871b071507143509740954091405310507490534071))).map Grid.toRows)
private def box27654_14_gram76_run0 : Option (Grid 12) := box27654_14_gram76_run0Rows.map Grid.ofRows
private theorem box27654_14_gram76_run0_eq : (box27654_14_gram74_right.bind (run row27654Orientation.signs 16 0xa095a0b4b084849390539871b071507143509740954091405310507490534071)) = box27654_14_gram76_run0 := by decide +kernel

private theorem box27654_14_gram76_run : box27654_14_gram74_right.bind (run row27654Orientation.signs 16 0xa095a0b4b084849390539871b071507143509740954091405310507490534071) = box27654_14_gram76_run0 :=
  box27654_14_gram76_run0_eq

def box27654_14_gram76 : Tree 12 := .close 16 0xa095a0b4b084849390539871b071507143509740954091405310507490534071
private theorem box27654_14_gram76_checked : box27654_14_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram76_run (by decide +kernel)

def box27654_14_gram74 : Tree 12 := .split 0 0x0 1 7 (-77407982365184) box27654_14_gram75 box27654_14_gram76
private theorem box27654_14_gram74_checked : box27654_14_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram74_run box27654_14_gram74_left_eq box27654_14_gram74_right_eq box27654_14_gram75_checked box27654_14_gram76_checked

private def box27654_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram73_right.bind (run row27654Orientation.signs 8 0x95409053435095409053507132707310))).map Grid.toRows)
private def box27654_14_gram77_run0 : Option (Grid 12) := box27654_14_gram77_run0Rows.map Grid.ofRows
private theorem box27654_14_gram77_run0_eq : (box27654_14_gram73_right.bind (run row27654Orientation.signs 8 0x95409053435095409053507132707310)) = box27654_14_gram77_run0 := by decide +kernel

private theorem box27654_14_gram77_run : box27654_14_gram73_right.bind (run row27654Orientation.signs 8 0x95409053435095409053507132707310) = box27654_14_gram77_run0 :=
  box27654_14_gram77_run0_eq

private def box27654_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram77_run0 0 0 1 7 (-77407982365184) false).map Grid.toRows)
private def box27654_14_gram77_left : Option (Grid 12) := box27654_14_gram77_leftRows.map Grid.ofRows
private theorem box27654_14_gram77_left_eq : splitChild? row27654Orientation.signs box27654_14_gram77_run0 0 0 1 7 (-77407982365184) false = box27654_14_gram77_left := by decide +kernel

private def box27654_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram77_run0 0 0 1 7 (-77407982365184) true).map Grid.toRows)
private def box27654_14_gram77_right : Option (Grid 12) := box27654_14_gram77_rightRows.map Grid.ofRows
private theorem box27654_14_gram77_right_eq : splitChild? row27654Orientation.signs box27654_14_gram77_run0 0 0 1 7 (-77407982365184) true = box27654_14_gram77_right := by decide +kernel

private def box27654_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram77_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a095807580948593b983905387b1b57184715071b321b270b170b94098409540b0a950b7b0a5a095b175b98390539852853287b1b32184b0b9a0b2703270b170b5409540b0a5a09584939253905398528532843254714371b07150717341327021707310))).map Grid.toRows)
private def box27654_14_gram78_run0 : Option (Grid 12) := box27654_14_gram78_run0Rows.map Grid.ofRows
private theorem box27654_14_gram78_run0_eq : (box27654_14_gram77_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a095807580948593b983905387b1b57184715071b321b270b170b94098409540b0a950b7b0a5a095b175b98390539852853287b1b32184b0b9a0b2703270b170b5409540b0a5a09584939253905398528532843254714371b07150717341327021707310)) = box27654_14_gram78_run0 := by decide +kernel

private def box27654_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram78_run0.bind (run row27654Orientation.signs 21 0xb098b9a5b0a5a095807580948593b983905387b1b57184715071b321b270b170b94098409540b0a950b7))).map Grid.toRows)
private def box27654_14_gram78_run32 : Option (Grid 12) := box27654_14_gram78_run32Rows.map Grid.ofRows
private theorem box27654_14_gram78_run32_eq : (box27654_14_gram78_run0.bind (run row27654Orientation.signs 21 0xb098b9a5b0a5a095807580948593b983905387b1b57184715071b321b270b170b94098409540b0a950b7)) = box27654_14_gram78_run32 := by decide +kernel

private theorem box27654_14_gram78_run : box27654_14_gram77_left.bind (run row27654Orientation.signs 53 0xb098b9a5b0a5a095807580948593b983905387b1b57184715071b321b270b170b94098409540b0a950b7b0a5a095b175b98390539852853287b1b32184b0b9a0b2703270b170b5409540b0a5a09584939253905398528532843254714371b07150717341327021707310) = box27654_14_gram78_run32 :=
  run_from_eq row27654Orientation.signs 32 21 0xb098b9a5b0a5a095807580948593b983905387b1b57184715071b321b270b170b94098409540b0a950b7b0a5a095b175b98390539852853287b1b32184b0b9a0b2703270b170b5409540b0a5a09584939253905398528532843254714371b07150717341327021707310 box27654_14_gram78_run0_eq (box27654_14_gram78_run32_eq)

def box27654_14_gram78 : Tree 12 := .close 53 0xb098b9a5b0a5a095807580948593b983905387b1b57184715071b321b270b170b94098409540b0a950b7b0a5a095b175b98390539852853287b1b32184b0b9a0b2703270b170b5409540b0a5a09584939253905398528532843254714371b07150717341327021707310
private theorem box27654_14_gram78_checked : box27654_14_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram78_run (by decide +kernel)

private def box27654_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram77_right.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094b98390538052b571857184715071b170b94098409540b31050b7b0a5a09587b1b5718471b07184b0b9a0b170b540954050b7b0a5a095b175b071b5409540b0a5a095b1749053843254714371b07150717341))).map Grid.toRows)
private def box27654_14_gram79_run0 : Option (Grid 12) := box27654_14_gram79_run0Rows.map Grid.ofRows
private theorem box27654_14_gram79_run0_eq : (box27654_14_gram77_right.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094b98390538052b571857184715071b170b94098409540b31050b7b0a5a09587b1b5718471b07184b0b9a0b170b540954050b7b0a5a095b175b071b5409540b0a5a095b1749053843254714371b07150717341)) = box27654_14_gram79_run0 := by decide +kernel

private def box27654_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram79_run0.bind (run row27654Orientation.signs 14 0xb098b9a5b0a5a0958094b98390538052b571857184715071b170b940))).map Grid.toRows)
private def box27654_14_gram79_run32 : Option (Grid 12) := box27654_14_gram79_run32Rows.map Grid.ofRows
private theorem box27654_14_gram79_run32_eq : (box27654_14_gram79_run0.bind (run row27654Orientation.signs 14 0xb098b9a5b0a5a0958094b98390538052b571857184715071b170b940)) = box27654_14_gram79_run32 := by decide +kernel

private theorem box27654_14_gram79_run : box27654_14_gram77_right.bind (run row27654Orientation.signs 46 0xb098b9a5b0a5a0958094b98390538052b571857184715071b170b94098409540b31050b7b0a5a09587b1b5718471b07184b0b9a0b170b540954050b7b0a5a095b175b071b5409540b0a5a095b1749053843254714371b07150717341) = box27654_14_gram79_run32 :=
  run_from_eq row27654Orientation.signs 32 14 0xb098b9a5b0a5a0958094b98390538052b571857184715071b170b94098409540b31050b7b0a5a09587b1b5718471b07184b0b9a0b170b540954050b7b0a5a095b175b071b5409540b0a5a095b1749053843254714371b07150717341 box27654_14_gram79_run0_eq (box27654_14_gram79_run32_eq)

def box27654_14_gram79 : Tree 12 := .close 46 0xb098b9a5b0a5a0958094b98390538052b571857184715071b170b94098409540b31050b7b0a5a09587b1b5718471b07184b0b9a0b170b540954050b7b0a5a095b175b071b5409540b0a5a095b1749053843254714371b07150717341
private theorem box27654_14_gram79_checked : box27654_14_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram79_run (by decide +kernel)

def box27654_14_gram77 : Tree 12 := .split 8 0x95409053435095409053507132707310 1 7 (-77407982365184) box27654_14_gram78 box27654_14_gram79
private theorem box27654_14_gram77_checked : box27654_14_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram77_run box27654_14_gram77_left_eq box27654_14_gram77_right_eq box27654_14_gram78_checked box27654_14_gram79_checked

def box27654_14_gram73 : Tree 12 := .split 3 0x954054715071 0 7 (112686761859388) box27654_14_gram74 box27654_14_gram77
private theorem box27654_14_gram73_checked : box27654_14_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram73_run box27654_14_gram73_left_eq box27654_14_gram73_right_eq box27654_14_gram74_checked box27654_14_gram77_checked

private def box27654_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram72_right.bind (run row27654Orientation.signs 7 0x9053b0719540b174547150717351))).map Grid.toRows)
private def box27654_14_gram80_run0 : Option (Grid 12) := box27654_14_gram80_run0Rows.map Grid.ofRows
private theorem box27654_14_gram80_run0_eq : (box27654_14_gram72_right.bind (run row27654Orientation.signs 7 0x9053b0719540b174547150717351)) = box27654_14_gram80_run0 := by decide +kernel

private theorem box27654_14_gram80_run : box27654_14_gram72_right.bind (run row27654Orientation.signs 7 0x9053b0719540b174547150717351) = box27654_14_gram80_run0 :=
  box27654_14_gram80_run0_eq

private def box27654_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram80_run0 0 0 0 7 (112686761859388) false).map Grid.toRows)
private def box27654_14_gram80_left : Option (Grid 12) := box27654_14_gram80_leftRows.map Grid.ofRows
private theorem box27654_14_gram80_left_eq : splitChild? row27654Orientation.signs box27654_14_gram80_run0 0 0 0 7 (112686761859388) false = box27654_14_gram80_left := by decide +kernel

private def box27654_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram80_run0 0 0 0 7 (112686761859388) true).map Grid.toRows)
private def box27654_14_gram80_right : Option (Grid 12) := box27654_14_gram80_rightRows.map Grid.ofRows
private theorem box27654_14_gram80_right_eq : splitChild? row27654Orientation.signs box27654_14_gram80_run0 0 0 0 7 (112686761859388) true = box27654_14_gram80_right := by decide +kernel

private def box27654_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram80_left.bind (run row27654Orientation.signs 16 0xb0848493b0738073985287328532843243714071b37043709270327097307310))).map Grid.toRows)
private def box27654_14_gram81_run0 : Option (Grid 12) := box27654_14_gram81_run0Rows.map Grid.ofRows
private theorem box27654_14_gram81_run0_eq : (box27654_14_gram80_left.bind (run row27654Orientation.signs 16 0xb0848493b0738073985287328532843243714071b37043709270327097307310)) = box27654_14_gram81_run0 := by decide +kernel

private theorem box27654_14_gram81_run : box27654_14_gram80_left.bind (run row27654Orientation.signs 16 0xb0848493b0738073985287328532843243714071b37043709270327097307310) = box27654_14_gram81_run0 :=
  box27654_14_gram81_run0_eq

def box27654_14_gram81 : Tree 12 := .close 16 0xb0848493b0738073985287328532843243714071b37043709270327097307310
private theorem box27654_14_gram81_checked : box27654_14_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram81_run (by decide +kernel)

private def box27654_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram80_right.bind (run row27654Orientation.signs 3 0x954090535071))).map Grid.toRows)
private def box27654_14_gram82_run0 : Option (Grid 12) := box27654_14_gram82_run0Rows.map Grid.ofRows
private theorem box27654_14_gram82_run0_eq : (box27654_14_gram80_right.bind (run row27654Orientation.signs 3 0x954090535071)) = box27654_14_gram82_run0 := by decide +kernel

private theorem box27654_14_gram82_run : box27654_14_gram80_right.bind (run row27654Orientation.signs 3 0x954090535071) = box27654_14_gram82_run0 :=
  box27654_14_gram82_run0_eq

private def box27654_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram82_run0 0 0 1 7 (-73179319747230) false).map Grid.toRows)
private def box27654_14_gram82_left : Option (Grid 12) := box27654_14_gram82_leftRows.map Grid.ofRows
private theorem box27654_14_gram82_left_eq : splitChild? row27654Orientation.signs box27654_14_gram82_run0 0 0 1 7 (-73179319747230) false = box27654_14_gram82_left := by decide +kernel

private def box27654_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram82_run0 0 0 1 7 (-73179319747230) true).map Grid.toRows)
private def box27654_14_gram82_right : Option (Grid 12) := box27654_14_gram82_rightRows.map Grid.ofRows
private theorem box27654_14_gram82_right_eq : splitChild? row27654Orientation.signs box27654_14_gram82_run0 0 0 1 7 (-73179319747230) true = box27654_14_gram82_right := by decide +kernel

private def box27654_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram82_left.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095507198b0b940b0a950b7b0a5a095b9839053b321b9a0b270b170b5409540b0a9a095a0b4b98390539852a451b3219540b28792539053a15285325471b271b071507187213270b17021707310))).map Grid.toRows)
private def box27654_14_gram83_run0 : Option (Grid 12) := box27654_14_gram83_run0Rows.map Grid.ofRows
private theorem box27654_14_gram83_run0_eq : (box27654_14_gram82_left.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095507198b0b940b0a950b7b0a5a095b9839053b321b9a0b270b170b5409540b0a9a095a0b4b98390539852a451b3219540b28792539053a15285325471b271b071507187213270b17021707310)) = box27654_14_gram83_run0 := by decide +kernel

private def box27654_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram83_run0.bind (run row27654Orientation.signs 10 0x90b8b9a5b0a5a095507198b0b940b0a950b7b0a5))).map Grid.toRows)
private def box27654_14_gram83_run32 : Option (Grid 12) := box27654_14_gram83_run32Rows.map Grid.ofRows
private theorem box27654_14_gram83_run32_eq : (box27654_14_gram83_run0.bind (run row27654Orientation.signs 10 0x90b8b9a5b0a5a095507198b0b940b0a950b7b0a5)) = box27654_14_gram83_run32 := by decide +kernel

private theorem box27654_14_gram83_run : box27654_14_gram82_left.bind (run row27654Orientation.signs 42 0x90b8b9a5b0a5a095507198b0b940b0a950b7b0a5a095b9839053b321b9a0b270b170b5409540b0a9a095a0b4b98390539852a451b3219540b28792539053a15285325471b271b071507187213270b17021707310) = box27654_14_gram83_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0x90b8b9a5b0a5a095507198b0b940b0a950b7b0a5a095b9839053b321b9a0b270b170b5409540b0a9a095a0b4b98390539852a451b3219540b28792539053a15285325471b271b071507187213270b17021707310 box27654_14_gram83_run0_eq (box27654_14_gram83_run32_eq)

def box27654_14_gram83 : Tree 12 := .close 42 0x90b8b9a5b0a5a095507198b0b940b0a950b7b0a5a095b9839053b321b9a0b270b170b5409540b0a9a095a0b4b98390539852a451b3219540b28792539053a15285325471b271b071507187213270b17021707310
private theorem box27654_14_gram83_checked : box27654_14_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram83_run (by decide +kernel)

private def box27654_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram82_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_14_gram84_run0 : Option (Grid 12) := box27654_14_gram84_run0Rows.map Grid.ofRows
private theorem box27654_14_gram84_run0_eq : (box27654_14_gram82_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_14_gram84_run0 := by decide +kernel

private theorem box27654_14_gram84_run : box27654_14_gram82_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_14_gram84_run0 :=
  box27654_14_gram84_run0_eq

def box27654_14_gram84 : Tree 12 := .close 1 0x5471
private theorem box27654_14_gram84_checked : box27654_14_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram84_run (by decide +kernel)

def box27654_14_gram82 : Tree 12 := .split 3 0x954090535071 1 7 (-73179319747230) box27654_14_gram83 box27654_14_gram84
private theorem box27654_14_gram82_checked : box27654_14_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram82_run box27654_14_gram82_left_eq box27654_14_gram82_right_eq box27654_14_gram83_checked box27654_14_gram84_checked

def box27654_14_gram80 : Tree 12 := .split 7 0x9053b0719540b174547150717351 0 7 (112686761859388) box27654_14_gram81 box27654_14_gram82
private theorem box27654_14_gram80_checked : box27654_14_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram80_run box27654_14_gram80_left_eq box27654_14_gram80_right_eq box27654_14_gram81_checked box27654_14_gram82_checked

def box27654_14_gram72 : Tree 12 := .split 5 0xb07242b7b28787212170 1 7 (-75293651056207) box27654_14_gram73 box27654_14_gram80
private theorem box27654_14_gram72_checked : box27654_14_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram72_run box27654_14_gram72_left_eq box27654_14_gram72_right_eq box27654_14_gram73_checked box27654_14_gram80_checked

private def box27654_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram71_right.bind (run row27654Orientation.signs 13 0x9540905395409053b072954042b7b287b0745071872121707310))).map Grid.toRows)
private def box27654_14_gram85_run0 : Option (Grid 12) := box27654_14_gram85_run0Rows.map Grid.ofRows
private theorem box27654_14_gram85_run0_eq : (box27654_14_gram71_right.bind (run row27654Orientation.signs 13 0x9540905395409053b072954042b7b287b0745071872121707310)) = box27654_14_gram85_run0 := by decide +kernel

private theorem box27654_14_gram85_run : box27654_14_gram71_right.bind (run row27654Orientation.signs 13 0x9540905395409053b072954042b7b287b0745071872121707310) = box27654_14_gram85_run0 :=
  box27654_14_gram85_run0_eq

private def box27654_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram85_run0 0 0 1 7 (-75293651056207) false).map Grid.toRows)
private def box27654_14_gram85_left : Option (Grid 12) := box27654_14_gram85_leftRows.map Grid.ofRows
private theorem box27654_14_gram85_left_eq : splitChild? row27654Orientation.signs box27654_14_gram85_run0 0 0 1 7 (-75293651056207) false = box27654_14_gram85_left := by decide +kernel

private def box27654_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram85_run0 0 0 1 7 (-75293651056207) true).map Grid.toRows)
private def box27654_14_gram85_right : Option (Grid 12) := box27654_14_gram85_rightRows.map Grid.ofRows
private theorem box27654_14_gram85_right_eq : splitChild? row27654Orientation.signs box27654_14_gram85_run0 0 0 1 7 (-75293651056207) true = box27654_14_gram85_right := by decide +kernel

private def box27654_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram85_left.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b983b9409840954050b7b0a58471b071b32184b0b9a0a0958475b17585938493905398528532843287b1b270b1704350b5409540b0a5a095925390535471b0715071327021707310))).map Grid.toRows)
private def box27654_14_gram86_run0 : Option (Grid 12) := box27654_14_gram86_run0Rows.map Grid.ofRows
private theorem box27654_14_gram86_run0_eq : (box27654_14_gram85_left.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b983b9409840954050b7b0a58471b071b32184b0b9a0a0958475b17585938493905398528532843287b1b270b1704350b5409540b0a5a095925390535471b0715071327021707310)) = box27654_14_gram86_run0 := by decide +kernel

private def box27654_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram86_run0.bind (run row27654Orientation.signs 7 0x90b8b098b9a5b983b94098409540))).map Grid.toRows)
private def box27654_14_gram86_run32 : Option (Grid 12) := box27654_14_gram86_run32Rows.map Grid.ofRows
private theorem box27654_14_gram86_run32_eq : (box27654_14_gram86_run0.bind (run row27654Orientation.signs 7 0x90b8b098b9a5b983b94098409540)) = box27654_14_gram86_run32 := by decide +kernel

private theorem box27654_14_gram86_run : box27654_14_gram85_left.bind (run row27654Orientation.signs 39 0x90b8b098b9a5b983b9409840954050b7b0a58471b071b32184b0b9a0a0958475b17585938493905398528532843287b1b270b1704350b5409540b0a5a095925390535471b0715071327021707310) = box27654_14_gram86_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0x90b8b098b9a5b983b9409840954050b7b0a58471b071b32184b0b9a0a0958475b17585938493905398528532843287b1b270b1704350b5409540b0a5a095925390535471b0715071327021707310 box27654_14_gram86_run0_eq (box27654_14_gram86_run32_eq)

def box27654_14_gram86 : Tree 12 := .close 39 0x90b8b098b9a5b983b9409840954050b7b0a58471b071b32184b0b9a0a0958475b17585938493905398528532843287b1b270b1704350b5409540b0a5a095925390535471b0715071327021707310
private theorem box27654_14_gram86_checked : box27654_14_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram86_run (by decide +kernel)

private def box27654_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram85_right.bind (run row27654Orientation.signs 32 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540954050b7b0a5a0958475a0b4859392539053985287b1a451b170a150b5409540b0a5a0959253905385328432b07132704350b5409540b1749053547150717351))).map Grid.toRows)
private def box27654_14_gram87_run0 : Option (Grid 12) := box27654_14_gram87_run0Rows.map Grid.ofRows
private theorem box27654_14_gram87_run0_eq : (box27654_14_gram85_right.bind (run row27654Orientation.signs 32 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540954050b7b0a5a0958475a0b4859392539053985287b1a451b170a150b5409540b0a5a0959253905385328432b07132704350b5409540b1749053547150717351)) = box27654_14_gram87_run0 := by decide +kernel

private def box27654_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram87_run0.bind (run row27654Orientation.signs 32 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540))).map Grid.toRows)
private def box27654_14_gram87_run32 : Option (Grid 12) := box27654_14_gram87_run32Rows.map Grid.ofRows
private theorem box27654_14_gram87_run32_eq : (box27654_14_gram87_run0.bind (run row27654Orientation.signs 32 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540)) = box27654_14_gram87_run32 := by decide +kernel

private def box27654_14_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram87_run32.bind (run row27654Orientation.signs 3 0x913091b890b8))).map Grid.toRows)
private def box27654_14_gram87_run64 : Option (Grid 12) := box27654_14_gram87_run64Rows.map Grid.ofRows
private theorem box27654_14_gram87_run64_eq : (box27654_14_gram87_run32.bind (run row27654Orientation.signs 3 0x913091b890b8)) = box27654_14_gram87_run64 := by decide +kernel

private theorem box27654_14_gram87_run : box27654_14_gram85_right.bind (run row27654Orientation.signs 67 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540954050b7b0a5a0958475a0b4859392539053985287b1a451b170a150b5409540b0a5a0959253905385328432b07132704350b5409540b1749053547150717351) = box27654_14_gram87_run64 :=
  run_from_eq row27654Orientation.signs 32 35 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540954050b7b0a5a0958475a0b4859392539053985287b1a451b170a150b5409540b0a5a0959253905385328432b07132704350b5409540b1749053547150717351 box27654_14_gram87_run0_eq (run_from_eq row27654Orientation.signs 32 3 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540 box27654_14_gram87_run32_eq (box27654_14_gram87_run64_eq))

def box27654_14_gram87 : Tree 12 := .close 67 0x913091b890b8b9a5b0a4b983a451a490a150b94098409540b310b0a950b7b0a5a095a175a7b4a0b48493b9839053985285718471a451b32184b0b9a0a490b2704350a150b540954050b7b0a5a0958475a0b4859392539053985287b1a451b170a150b5409540b0a5a0959253905385328432b07132704350b5409540b1749053547150717351
private theorem box27654_14_gram87_checked : box27654_14_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram87_run (by decide +kernel)

def box27654_14_gram85 : Tree 12 := .split 13 0x9540905395409053b072954042b7b287b0745071872121707310 1 7 (-75293651056207) box27654_14_gram86 box27654_14_gram87
private theorem box27654_14_gram85_checked : box27654_14_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram85_run box27654_14_gram85_left_eq box27654_14_gram85_right_eq box27654_14_gram86_checked box27654_14_gram87_checked

def box27654_14_gram71 : Tree 12 := .split 1 0x5471 0 7 (115152948937874) box27654_14_gram72 box27654_14_gram85
private theorem box27654_14_gram71_checked : box27654_14_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram71_run box27654_14_gram71_left_eq box27654_14_gram71_right_eq box27654_14_gram72_checked box27654_14_gram85_checked

private def box27654_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram70_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_14_gram88_run0 : Option (Grid 12) := box27654_14_gram88_run0Rows.map Grid.ofRows
private theorem box27654_14_gram88_run0_eq : (box27654_14_gram70_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_14_gram88_run0 := by decide +kernel

private theorem box27654_14_gram88_run : box27654_14_gram70_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_14_gram88_run0 :=
  box27654_14_gram88_run0_eq

def box27654_14_gram88 : Tree 12 := .close 1 0x5471
private theorem box27654_14_gram88_checked : box27654_14_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram88_run (by decide +kernel)

def box27654_14_gram70 : Tree 12 := .split 0 0x0 1 7 (-71064988438253) box27654_14_gram71 box27654_14_gram88
private theorem box27654_14_gram70_checked : box27654_14_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram70_run box27654_14_gram70_left_eq box27654_14_gram70_right_eq box27654_14_gram71_checked box27654_14_gram88_checked

def box27654_14_gram62 : Tree 12 := .split 2 0xb1747351 0 7 (110220574780902) box27654_14_gram63 box27654_14_gram70
theorem box27654_14_gram62_checked : box27654_14_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram62_run box27654_14_gram62_left_eq box27654_14_gram62_right_eq box27654_14_gram63_checked box27654_14_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
