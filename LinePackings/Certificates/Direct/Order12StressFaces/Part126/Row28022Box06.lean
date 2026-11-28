module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box28022_6_start : Option (Grid 12) := box28022_6_startRows.map Grid.ofRows
private theorem box28022_6_start_eq : (some (angleStart row28022Pattern row28022Cuts (206004498580110, 206373934487043))) = box28022_6_start := by decide +kernel

private def box28022_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_start.bind (run row28022Orientation.signs 9 0x634054a3a153a04360928691926121608640))).map Grid.toRows)
private def box28022_6_gram0_run0 : Option (Grid 12) := box28022_6_gram0_run0Rows.map Grid.ofRows
private theorem box28022_6_gram0_run0_eq : (box28022_6_start.bind (run row28022Orientation.signs 9 0x634054a3a153a04360928691926121608640)) = box28022_6_gram0_run0 := by decide +kernel

private theorem box28022_6_gram0_run : box28022_6_start.bind (run row28022Orientation.signs 9 0x634054a3a153a04360928691926121608640) = box28022_6_gram0_run0 :=
  box28022_6_gram0_run0_eq

private def box28022_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram0_run0 0 0 3 11 (-113219021286511) false).map Grid.toRows)
private def box28022_6_gram0_left : Option (Grid 12) := box28022_6_gram0_leftRows.map Grid.ofRows
private theorem box28022_6_gram0_left_eq : splitChild? row28022Orientation.signs box28022_6_gram0_run0 0 0 3 11 (-113219021286511) false = box28022_6_gram0_left := by decide +kernel

private def box28022_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram0_run0 0 0 3 11 (-113219021286511) true).map Grid.toRows)
private def box28022_6_gram0_right : Option (Grid 12) := box28022_6_gram0_rightRows.map Grid.ofRows
private theorem box28022_6_gram0_right_eq : splitChild? row28022Orientation.signs box28022_6_gram0_run0 0 0 3 11 (-113219021286511) true = box28022_6_gram0_right := by decide +kernel

private theorem box28022_6_gram1_run : box28022_6_gram0_left.bind (run row28022Orientation.signs 0 0x0) = box28022_6_gram0_left :=
  run_from_zero row28022Orientation.signs 0 box28022_6_gram0_left

private def box28022_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram0_left 0 0 1 11 (79435786168854) false).map Grid.toRows)
private def box28022_6_gram1_left : Option (Grid 12) := box28022_6_gram1_leftRows.map Grid.ofRows
private theorem box28022_6_gram1_left_eq : splitChild? row28022Orientation.signs box28022_6_gram0_left 0 0 1 11 (79435786168854) false = box28022_6_gram1_left := by decide +kernel

private def box28022_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram0_left 0 0 1 11 (79435786168854) true).map Grid.toRows)
private def box28022_6_gram1_right : Option (Grid 12) := box28022_6_gram1_rightRows.map Grid.ofRows
private theorem box28022_6_gram1_right_eq : splitChild? row28022Orientation.signs box28022_6_gram0_left 0 0 1 11 (79435786168854) true = box28022_6_gram1_right := by decide +kernel

private def box28022_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram1_left.bind (run row28022Orientation.signs 30 0x321032a921a9a287a195a964a8939483a163a953a943a64395b16391829194816381926121909260b19861846084849381939183908398b186b1b691))).map Grid.toRows)
private def box28022_6_gram2_run0 : Option (Grid 12) := box28022_6_gram2_run0Rows.map Grid.ofRows
private theorem box28022_6_gram2_run0_eq : (box28022_6_gram1_left.bind (run row28022Orientation.signs 30 0x321032a921a9a287a195a964a8939483a163a953a943a64395b16391829194816381926121909260b19861846084849381939183908398b186b1b691)) = box28022_6_gram2_run0 := by decide +kernel

private theorem box28022_6_gram2_run : box28022_6_gram1_left.bind (run row28022Orientation.signs 30 0x321032a921a9a287a195a964a8939483a163a953a943a64395b16391829194816381926121909260b19861846084849381939183908398b186b1b691) = box28022_6_gram2_run0 :=
  box28022_6_gram2_run0_eq

def box28022_6_gram2 : Tree 12 := .close 30 0x321032a921a9a287a195a964a8939483a163a953a943a64395b16391829194816381926121909260b19861846084849381939183908398b186b1b691
private theorem box28022_6_gram2_checked : box28022_6_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_6_gram2_run (by decide +kernel)

private def box28022_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram1_right.bind (run row28022Orientation.signs 4 0xb043b195b493b381))).map Grid.toRows)
private def box28022_6_gram3_run0 : Option (Grid 12) := box28022_6_gram3_run0Rows.map Grid.ofRows
private theorem box28022_6_gram3_run0_eq : (box28022_6_gram1_right.bind (run row28022Orientation.signs 4 0xb043b195b493b381)) = box28022_6_gram3_run0 := by decide +kernel

private theorem box28022_6_gram3_run : box28022_6_gram1_right.bind (run row28022Orientation.signs 4 0xb043b195b493b381) = box28022_6_gram3_run0 :=
  box28022_6_gram3_run0_eq

private def box28022_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram3_run0 0 0 3 11 (-146684219415723) false).map Grid.toRows)
private def box28022_6_gram3_left : Option (Grid 12) := box28022_6_gram3_leftRows.map Grid.ofRows
private theorem box28022_6_gram3_left_eq : splitChild? row28022Orientation.signs box28022_6_gram3_run0 0 0 3 11 (-146684219415723) false = box28022_6_gram3_left := by decide +kernel

private def box28022_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram3_run0 0 0 3 11 (-146684219415723) true).map Grid.toRows)
private def box28022_6_gram3_right : Option (Grid 12) := box28022_6_gram3_rightRows.map Grid.ofRows
private theorem box28022_6_gram3_right_eq : splitChild? row28022Orientation.signs box28022_6_gram3_run0 0 0 3 11 (-146684219415723) true = box28022_6_gram3_right := by decide +kernel

private def box28022_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_6_gram4_run0 : Option (Grid 12) := box28022_6_gram4_run0Rows.map Grid.ofRows
private theorem box28022_6_gram4_run0_eq : (box28022_6_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_6_gram4_run0 := by decide +kernel

private theorem box28022_6_gram4_run : box28022_6_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_6_gram4_run0 :=
  box28022_6_gram4_run0_eq

def box28022_6_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_6_gram4_checked : box28022_6_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_6_gram4_run (by decide +kernel)

private def box28022_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram3_right.bind (run row28022Orientation.signs 32 0xa921a290a920a287a964a893a653a053659150919261826195b02190a9406394a9649483a05391435091926195b02160a6409430618460848493819391839083b04350b1869198b3b493b083))).map Grid.toRows)
private def box28022_6_gram5_run0 : Option (Grid 12) := box28022_6_gram5_run0Rows.map Grid.ofRows
private theorem box28022_6_gram5_run0_eq : (box28022_6_gram3_right.bind (run row28022Orientation.signs 32 0xa921a290a920a287a964a893a653a053659150919261826195b02190a9406394a9649483a05391435091926195b02160a6409430618460848493819391839083b04350b1869198b3b493b083)) = box28022_6_gram5_run0 := by decide +kernel

private def box28022_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram5_run0.bind (run row28022Orientation.signs 6 0xa921a290a920a287a964a893))).map Grid.toRows)
private def box28022_6_gram5_run32 : Option (Grid 12) := box28022_6_gram5_run32Rows.map Grid.ofRows
private theorem box28022_6_gram5_run32_eq : (box28022_6_gram5_run0.bind (run row28022Orientation.signs 6 0xa921a290a920a287a964a893)) = box28022_6_gram5_run32 := by decide +kernel

private theorem box28022_6_gram5_run : box28022_6_gram3_right.bind (run row28022Orientation.signs 38 0xa921a290a920a287a964a893a653a053659150919261826195b02190a9406394a9649483a05391435091926195b02160a6409430618460848493819391839083b04350b1869198b3b493b083) = box28022_6_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 6 0xa921a290a920a287a964a893a653a053659150919261826195b02190a9406394a9649483a05391435091926195b02160a6409430618460848493819391839083b04350b1869198b3b493b083 box28022_6_gram5_run0_eq (box28022_6_gram5_run32_eq)

def box28022_6_gram5 : Tree 12 := .close 38 0xa921a290a920a287a964a893a653a053659150919261826195b02190a9406394a9649483a05391435091926195b02160a6409430618460848493819391839083b04350b1869198b3b493b083
private theorem box28022_6_gram5_checked : box28022_6_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_6_gram5_run (by decide +kernel)

def box28022_6_gram3 : Tree 12 := .split 4 0xb043b195b493b381 3 11 (-146684219415723) box28022_6_gram4 box28022_6_gram5
private theorem box28022_6_gram3_checked : box28022_6_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_6_gram3_run box28022_6_gram3_left_eq box28022_6_gram3_right_eq box28022_6_gram4_checked box28022_6_gram5_checked

def box28022_6_gram1 : Tree 12 := .split 0 0x0 1 11 (79435786168854) box28022_6_gram2 box28022_6_gram3
private theorem box28022_6_gram1_checked : box28022_6_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_6_gram1_run box28022_6_gram1_left_eq box28022_6_gram1_right_eq box28022_6_gram2_checked box28022_6_gram3_checked

private theorem box28022_6_gram6_run : box28022_6_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_6_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_6_gram0_right

private def box28022_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram0_right 0 0 1 11 (81714262041156) false).map Grid.toRows)
private def box28022_6_gram6_left : Option (Grid 12) := box28022_6_gram6_leftRows.map Grid.ofRows
private theorem box28022_6_gram6_left_eq : splitChild? row28022Orientation.signs box28022_6_gram0_right 0 0 1 11 (81714262041156) false = box28022_6_gram6_left := by decide +kernel

private def box28022_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram0_right 0 0 1 11 (81714262041156) true).map Grid.toRows)
private def box28022_6_gram6_right : Option (Grid 12) := box28022_6_gram6_rightRows.map Grid.ofRows
private theorem box28022_6_gram6_right_eq : splitChild? row28022Orientation.signs box28022_6_gram0_right 0 0 1 11 (81714262041156) true = box28022_6_gram6_right := by decide +kernel

private def box28022_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box28022_6_gram7_run0 : Option (Grid 12) := box28022_6_gram7_run0Rows.map Grid.ofRows
private theorem box28022_6_gram7_run0_eq : (box28022_6_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1)) = box28022_6_gram7_run0 := by decide +kernel

private theorem box28022_6_gram7_run : box28022_6_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1) = box28022_6_gram7_run0 :=
  box28022_6_gram7_run0_eq

def box28022_6_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box28022_6_gram7_checked : box28022_6_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_6_gram7_run (by decide +kernel)

private def box28022_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram6_right.bind (run row28022Orientation.signs 8 0xb451b19595b1b19595b1b19595b1b195))).map Grid.toRows)
private def box28022_6_gram8_run0 : Option (Grid 12) := box28022_6_gram8_run0Rows.map Grid.ofRows
private theorem box28022_6_gram8_run0_eq : (box28022_6_gram6_right.bind (run row28022Orientation.signs 8 0xb451b19595b1b19595b1b19595b1b195)) = box28022_6_gram8_run0 := by decide +kernel

private theorem box28022_6_gram8_run : box28022_6_gram6_right.bind (run row28022Orientation.signs 8 0xb451b19595b1b19595b1b19595b1b195) = box28022_6_gram8_run0 :=
  box28022_6_gram8_run0_eq

private def box28022_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram8_run0 0 0 3 11 (-66641564686245) false).map Grid.toRows)
private def box28022_6_gram8_left : Option (Grid 12) := box28022_6_gram8_leftRows.map Grid.ofRows
private theorem box28022_6_gram8_left_eq : splitChild? row28022Orientation.signs box28022_6_gram8_run0 0 0 3 11 (-66641564686245) false = box28022_6_gram8_left := by decide +kernel

private def box28022_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram8_run0 0 0 3 11 (-66641564686245) true).map Grid.toRows)
private def box28022_6_gram8_right : Option (Grid 12) := box28022_6_gram8_rightRows.map Grid.ofRows
private theorem box28022_6_gram8_right_eq : splitChild? row28022Orientation.signs box28022_6_gram8_run0 0 0 3 11 (-66641564686245) true = box28022_6_gram8_right := by decide +kernel

private theorem box28022_6_gram9_run : box28022_6_gram8_left.bind (run row28022Orientation.signs 0 0x0) = box28022_6_gram8_left :=
  run_from_zero row28022Orientation.signs 0 box28022_6_gram8_left

private def box28022_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram8_left 0 0 1 11 (109573561417417) false).map Grid.toRows)
private def box28022_6_gram9_left : Option (Grid 12) := box28022_6_gram9_leftRows.map Grid.ofRows
private theorem box28022_6_gram9_left_eq : splitChild? row28022Orientation.signs box28022_6_gram8_left 0 0 1 11 (109573561417417) false = box28022_6_gram9_left := by decide +kernel

private def box28022_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram8_left 0 0 1 11 (109573561417417) true).map Grid.toRows)
private def box28022_6_gram9_right : Option (Grid 12) := box28022_6_gram9_rightRows.map Grid.ofRows
private theorem box28022_6_gram9_right_eq : splitChild? row28022Orientation.signs box28022_6_gram8_left 0 0 1 11 (109573561417417) true = box28022_6_gram9_right := by decide +kernel

private def box28022_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram9_left.bind (run row28022Orientation.signs 11 0x65a4a6405410a0536591b0915091b48195b1b691b451))).map Grid.toRows)
private def box28022_6_gram10_run0 : Option (Grid 12) := box28022_6_gram10_run0Rows.map Grid.ofRows
private theorem box28022_6_gram10_run0_eq : (box28022_6_gram9_left.bind (run row28022Orientation.signs 11 0x65a4a6405410a0536591b0915091b48195b1b691b451)) = box28022_6_gram10_run0 := by decide +kernel

private theorem box28022_6_gram10_run : box28022_6_gram9_left.bind (run row28022Orientation.signs 11 0x65a4a6405410a0536591b0915091b48195b1b691b451) = box28022_6_gram10_run0 :=
  box28022_6_gram10_run0_eq

private def box28022_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram10_run0 0 0 3 11 (-89930292986378) false).map Grid.toRows)
private def box28022_6_gram10_left : Option (Grid 12) := box28022_6_gram10_leftRows.map Grid.ofRows
private theorem box28022_6_gram10_left_eq : splitChild? row28022Orientation.signs box28022_6_gram10_run0 0 0 3 11 (-89930292986378) false = box28022_6_gram10_left := by decide +kernel

private def box28022_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_6_gram10_run0 0 0 3 11 (-89930292986378) true).map Grid.toRows)
private def box28022_6_gram10_right : Option (Grid 12) := box28022_6_gram10_rightRows.map Grid.ofRows
private theorem box28022_6_gram10_right_eq : splitChild? row28022Orientation.signs box28022_6_gram10_run0 0 0 3 11 (-89930292986378) true = box28022_6_gram10_right := by decide +kernel

private def box28022_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram10_left.bind (run row28022Orientation.signs 32 0x9062924042969281428182a7a893a291a195a953926195b0216060b4a964a65360926591b0915091b481926195b02160943065a484939083a65354b1509195b063b460b498b3b493b083))).map Grid.toRows)
private def box28022_6_gram11_run0 : Option (Grid 12) := box28022_6_gram11_run0Rows.map Grid.ofRows
private theorem box28022_6_gram11_run0_eq : (box28022_6_gram10_left.bind (run row28022Orientation.signs 32 0x9062924042969281428182a7a893a291a195a953926195b0216060b4a964a65360926591b0915091b481926195b02160943065a484939083a65354b1509195b063b460b498b3b493b083)) = box28022_6_gram11_run0 := by decide +kernel

private def box28022_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram11_run0.bind (run row28022Orientation.signs 5 0x90629240429692814281))).map Grid.toRows)
private def box28022_6_gram11_run32 : Option (Grid 12) := box28022_6_gram11_run32Rows.map Grid.ofRows
private theorem box28022_6_gram11_run32_eq : (box28022_6_gram11_run0.bind (run row28022Orientation.signs 5 0x90629240429692814281)) = box28022_6_gram11_run32 := by decide +kernel

private theorem box28022_6_gram11_run : box28022_6_gram10_left.bind (run row28022Orientation.signs 37 0x9062924042969281428182a7a893a291a195a953926195b0216060b4a964a65360926591b0915091b481926195b02160943065a484939083a65354b1509195b063b460b498b3b493b083) = box28022_6_gram11_run32 :=
  run_from_eq row28022Orientation.signs 32 5 0x9062924042969281428182a7a893a291a195a953926195b0216060b4a964a65360926591b0915091b481926195b02160943065a484939083a65354b1509195b063b460b498b3b493b083 box28022_6_gram11_run0_eq (box28022_6_gram11_run32_eq)

def box28022_6_gram11 : Tree 12 := .close 37 0x9062924042969281428182a7a893a291a195a953926195b0216060b4a964a65360926591b0915091b481926195b02160943065a484939083a65354b1509195b063b460b498b3b493b083
private theorem box28022_6_gram11_checked : box28022_6_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box28022_6_gram11_run (by decide +kernel)

private def box28022_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram10_right.bind (run row28022Orientation.signs 4 0x10b3b031b053b043))).map Grid.toRows)
private def box28022_6_gram12_run0 : Option (Grid 12) := box28022_6_gram12_run0Rows.map Grid.ofRows
private theorem box28022_6_gram12_run0_eq : (box28022_6_gram10_right.bind (run row28022Orientation.signs 4 0x10b3b031b053b043)) = box28022_6_gram12_run0 := by decide +kernel

private theorem box28022_6_gram12_run : box28022_6_gram10_right.bind (run row28022Orientation.signs 4 0x10b3b031b053b043) = box28022_6_gram12_run0 :=
  box28022_6_gram12_run0_eq

def box28022_6_gram12 : Tree 12 := .close 4 0x10b3b031b053b043
private theorem box28022_6_gram12_checked : box28022_6_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box28022_6_gram12_run (by decide +kernel)

def box28022_6_gram10 : Tree 12 := .split 11 0x65a4a6405410a0536591b0915091b48195b1b691b451 3 11 (-89930292986378) box28022_6_gram11 box28022_6_gram12
private theorem box28022_6_gram10_checked : box28022_6_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box28022_6_gram10_run box28022_6_gram10_left_eq box28022_6_gram10_right_eq box28022_6_gram11_checked box28022_6_gram12_checked

private def box28022_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a961a1b561b560b465a4ba64a953a65395b165b154b1b6919261a951a651b45154b0b19563946184b493849395b165b150b1b691869165916391b09160919831943191b5b19595b1b051))).map Grid.toRows)
private def box28022_6_gram13_run0 : Option (Grid 12) := box28022_6_gram13_run0Rows.map Grid.ofRows
private theorem box28022_6_gram13_run0_eq : (box28022_6_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a961a1b561b560b465a4ba64a953a65395b165b154b1b6919261a951a651b45154b0b19563946184b493849395b165b150b1b691869165916391b09160919831943191b5b19595b1b051)) = box28022_6_gram13_run0 := by decide +kernel

private def box28022_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram13_run0.bind (run row28022Orientation.signs 9 0xa062a691a291a091a961a1b561b560b465a4))).map Grid.toRows)
private def box28022_6_gram13_run32 : Option (Grid 12) := box28022_6_gram13_run32Rows.map Grid.ofRows
private theorem box28022_6_gram13_run32_eq : (box28022_6_gram13_run0.bind (run row28022Orientation.signs 9 0xa062a691a291a091a961a1b561b560b465a4)) = box28022_6_gram13_run32 := by decide +kernel

private theorem box28022_6_gram13_run : box28022_6_gram9_right.bind (run row28022Orientation.signs 41 0xa062a691a291a091a961a1b561b560b465a4ba64a953a65395b165b154b1b6919261a951a651b45154b0b19563946184b493849395b165b150b1b691869165916391b09160919831943191b5b19595b1b051) = box28022_6_gram13_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0xa062a691a291a091a961a1b561b560b465a4ba64a953a65395b165b154b1b6919261a951a651b45154b0b19563946184b493849395b165b150b1b691869165916391b09160919831943191b5b19595b1b051 box28022_6_gram13_run0_eq (box28022_6_gram13_run32_eq)

def box28022_6_gram13 : Tree 12 := .close 41 0xa062a691a291a091a961a1b561b560b465a4ba64a953a65395b165b154b1b6919261a951a651b45154b0b19563946184b493849395b165b150b1b691869165916391b09160919831943191b5b19595b1b051
private theorem box28022_6_gram13_checked : box28022_6_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_6_gram13_run (by decide +kernel)

def box28022_6_gram9 : Tree 12 := .split 0 0x0 1 11 (109573561417417) box28022_6_gram10 box28022_6_gram13
private theorem box28022_6_gram9_checked : box28022_6_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_6_gram9_run box28022_6_gram9_left_eq box28022_6_gram9_right_eq box28022_6_gram10_checked box28022_6_gram13_checked

private def box28022_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram8_right.bind (run row28022Orientation.signs 32 0x312032a921a9a287a196a1b4a964a864a9b3ba53a6918691a29192618261b45154a02160a140a9b8b398a1b5a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53))).map Grid.toRows)
private def box28022_6_gram14_run0 : Option (Grid 12) := box28022_6_gram14_run0Rows.map Grid.ofRows
private theorem box28022_6_gram14_run0_eq : (box28022_6_gram8_right.bind (run row28022Orientation.signs 32 0x312032a921a9a287a196a1b4a964a864a9b3ba53a6918691a29192618261b45154a02160a140a9b8b398a1b5a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53)) = box28022_6_gram14_run0 := by decide +kernel

private def box28022_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_6_gram14_run0.bind (run row28022Orientation.signs 9 0x312032a921a9a287a196a1b4a964a864a9b3))).map Grid.toRows)
private def box28022_6_gram14_run32 : Option (Grid 12) := box28022_6_gram14_run32Rows.map Grid.ofRows
private theorem box28022_6_gram14_run32_eq : (box28022_6_gram14_run0.bind (run row28022Orientation.signs 9 0x312032a921a9a287a196a1b4a964a864a9b3)) = box28022_6_gram14_run32 := by decide +kernel

private theorem box28022_6_gram14_run : box28022_6_gram8_right.bind (run row28022Orientation.signs 41 0x312032a921a9a287a196a1b4a964a864a9b3ba53a6918691a29192618261b45154a02160a140a9b8b398a1b5a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53) = box28022_6_gram14_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0x312032a921a9a287a196a1b4a964a864a9b3ba53a6918691a29192618261b45154a02160a140a9b8b398a1b5a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53 box28022_6_gram14_run0_eq (box28022_6_gram14_run32_eq)

def box28022_6_gram14 : Tree 12 := .close 41 0x312032a921a9a287a196a1b4a964a864a9b3ba53a6918691a29192618261b45154a02160a140a9b8b398a1b5a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53
private theorem box28022_6_gram14_checked : box28022_6_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_6_gram14_run (by decide +kernel)

def box28022_6_gram8 : Tree 12 := .split 8 0xb451b19595b1b19595b1b19595b1b195 3 11 (-66641564686245) box28022_6_gram9 box28022_6_gram14
private theorem box28022_6_gram8_checked : box28022_6_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_6_gram8_run box28022_6_gram8_left_eq box28022_6_gram8_right_eq box28022_6_gram9_checked box28022_6_gram14_checked

def box28022_6_gram6 : Tree 12 := .split 0 0x0 1 11 (81714262041156) box28022_6_gram7 box28022_6_gram8
private theorem box28022_6_gram6_checked : box28022_6_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_6_gram6_run box28022_6_gram6_left_eq box28022_6_gram6_right_eq box28022_6_gram7_checked box28022_6_gram8_checked

def box28022_6_gram0 : Tree 12 := .split 9 0x634054a3a153a04360928691926121608640 3 11 (-113219021286511) box28022_6_gram1 box28022_6_gram6
private theorem box28022_6_gram0_checked : box28022_6_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_6_start = true :=
  Tree.checkToFrom_split_eq box28022_6_gram0_run box28022_6_gram0_left_eq box28022_6_gram0_right_eq box28022_6_gram1_checked box28022_6_gram6_checked

def box28022_6 : CoherenceTree 12 := .box box28022_6_gram0

theorem box28022_6_checked : box28022_6.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box28022_6_gram0)
    box28022_6_start_eq box28022_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
