module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29055Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29055Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29055 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29055_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29055Pattern row29055Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box29055_1_start : Option (Grid 12) := box29055_1_startRows.map Grid.ofRows
private theorem box29055_1_start_eq : (some (angleStart row29055Pattern row29055Cuts (205265626766245, 206004498580110))) = box29055_1_start := by decide +kernel

private def box29055_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_1_start.bind (run row29055Orientation.signs 32 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b4907190219097407540734075ba85b4b584b08487938493504370828091548192819821b79021909740b194b0848793b0938563904354919281853121709740734071407130))).map Grid.toRows)
private def box29055_1_gram0_run0 : Option (Grid 12) := box29055_1_gram0_run0Rows.map Grid.ofRows
private theorem box29055_1_gram0_run0_eq : (box29055_1_start.bind (run row29055Orientation.signs 32 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b4907190219097407540734075ba85b4b584b08487938493504370828091548192819821b79021909740b194b0848793b0938563904354919281853121709740734071407130)) = box29055_1_gram0_run0 := by decide +kernel

private def box29055_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_1_gram0_run0.bind (run row29055Orientation.signs 32 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b49071902190))).map Grid.toRows)
private def box29055_1_gram0_run32 : Option (Grid 12) := box29055_1_gram0_run32Rows.map Grid.ofRows
private theorem box29055_1_gram0_run32_eq : (box29055_1_gram0_run0.bind (run row29055Orientation.signs 32 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b49071902190)) = box29055_1_gram0_run32 := by decide +kernel

private def box29055_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_1_gram0_run32.bind (run row29055Orientation.signs 8 0xb490b450541050b9b5a7b097b7a5b584))).map Grid.toRows)
private def box29055_1_gram0_run64 : Option (Grid 12) := box29055_1_gram0_run64Rows.map Grid.ofRows
private theorem box29055_1_gram0_run64_eq : (box29055_1_gram0_run32.bind (run row29055Orientation.signs 8 0xb490b450541050b9b5a7b097b7a5b584)) = box29055_1_gram0_run64 := by decide +kernel

private theorem box29055_1_gram0_run : box29055_1_start.bind (run row29055Orientation.signs 72 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b4907190219097407540734075ba85b4b584b08487938493504370828091548192819821b79021909740b194b0848793b0938563904354919281853121709740734071407130) = box29055_1_gram0_run64 :=
  run_from_eq row29055Orientation.signs 32 40 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b4907190219097407540734075ba85b4b584b08487938493504370828091548192819821b79021909740b194b0848793b0938563904354919281853121709740734071407130 box29055_1_gram0_run0_eq (run_from_eq row29055Orientation.signs 32 8 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b49071902190 box29055_1_gram0_run32_eq (box29055_1_gram0_run64_eq))

def box29055_1_gram0 : Tree 12 := .close 72 0xb490b450541050b9b5a7b097b7a5b58484939573708298b1b091b790b490547097407540951075bab1a5a17585b4b584b184b08450747354b0548793849350737082809154819821b790b4907190219097407540734075ba85b4b584b08487938493504370828091548192819821b79021909740b194b0848793b0938563904354919281853121709740734071407130
private theorem box29055_1_gram0_checked : box29055_1_gram0.checkToFrom row29055Orientation.signs (fun _ => false) box29055_1_start = true :=
  Tree.checkToFrom_close_eq box29055_1_gram0_run (by decide +kernel)

def box29055_1 : CoherenceTree 12 := .box box29055_1_gram0

theorem box29055_1_checked : box29055_1.withAngles row29055Pattern row29055Orientation.signs row29055Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29055Pattern) (s := row29055Orientation.signs) (cuts := row29055Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box29055_1_gram0)
    box29055_1_start_eq box29055_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
