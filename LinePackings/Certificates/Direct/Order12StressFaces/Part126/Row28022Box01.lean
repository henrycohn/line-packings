module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box28022_1_start : Option (Grid 12) := box28022_1_startRows.map Grid.ofRows
private theorem box28022_1_start_eq : (some (angleStart row28022Pattern row28022Cuts (204157319045446, 204526754952379))) = box28022_1_start := by decide +kernel

private def box28022_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_start.bind (run row28022Orientation.signs 10 0x926121606340b195a153a0436092869160918640))).map Grid.toRows)
private def box28022_1_gram0_run0 : Option (Grid 12) := box28022_1_gram0_run0Rows.map Grid.ofRows
private theorem box28022_1_gram0_run0_eq : (box28022_1_start.bind (run row28022Orientation.signs 10 0x926121606340b195a153a0436092869160918640)) = box28022_1_gram0_run0 := by decide +kernel

private theorem box28022_1_gram0_run : box28022_1_start.bind (run row28022Orientation.signs 10 0x926121606340b195a153a0436092869160918640) = box28022_1_gram0_run0 :=
  box28022_1_gram0_run0_eq

private def box28022_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram0_run0 0 0 3 11 (-109603744591010) false).map Grid.toRows)
private def box28022_1_gram0_left : Option (Grid 12) := box28022_1_gram0_leftRows.map Grid.ofRows
private theorem box28022_1_gram0_left_eq : splitChild? row28022Orientation.signs box28022_1_gram0_run0 0 0 3 11 (-109603744591010) false = box28022_1_gram0_left := by decide +kernel

private def box28022_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram0_run0 0 0 3 11 (-109603744591010) true).map Grid.toRows)
private def box28022_1_gram0_right : Option (Grid 12) := box28022_1_gram0_rightRows.map Grid.ofRows
private theorem box28022_1_gram0_right_eq : splitChild? row28022Orientation.signs box28022_1_gram0_run0 0 0 3 11 (-109603744591010) true = box28022_1_gram0_right := by decide +kernel

private def box28022_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_1_gram1_run0 : Option (Grid 12) := box28022_1_gram1_run0Rows.map Grid.ofRows
private theorem box28022_1_gram1_run0_eq : (box28022_1_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_1_gram1_run0 := by decide +kernel

private theorem box28022_1_gram1_run : box28022_1_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_1_gram1_run0 :=
  box28022_1_gram1_run0_eq

private def box28022_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram1_run0 0 0 1 11 (78666462167469) false).map Grid.toRows)
private def box28022_1_gram1_left : Option (Grid 12) := box28022_1_gram1_leftRows.map Grid.ofRows
private theorem box28022_1_gram1_left_eq : splitChild? row28022Orientation.signs box28022_1_gram1_run0 0 0 1 11 (78666462167469) false = box28022_1_gram1_left := by decide +kernel

private def box28022_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram1_run0 0 0 1 11 (78666462167469) true).map Grid.toRows)
private def box28022_1_gram1_right : Option (Grid 12) := box28022_1_gram1_rightRows.map Grid.ofRows
private theorem box28022_1_gram1_right_eq : splitChild? row28022Orientation.signs box28022_1_gram1_run0 0 0 1 11 (78666462167469) true = box28022_1_gram1_right := by decide +kernel

private def box28022_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram1_left.bind (run row28022Orientation.signs 16 0x862121909260823080b991b86184b084908460848493819398b186b1b691b091))).map Grid.toRows)
private def box28022_1_gram2_run0 : Option (Grid 12) := box28022_1_gram2_run0Rows.map Grid.ofRows
private theorem box28022_1_gram2_run0_eq : (box28022_1_gram1_left.bind (run row28022Orientation.signs 16 0x862121909260823080b991b86184b084908460848493819398b186b1b691b091)) = box28022_1_gram2_run0 := by decide +kernel

private theorem box28022_1_gram2_run : box28022_1_gram1_left.bind (run row28022Orientation.signs 16 0x862121909260823080b991b86184b084908460848493819398b186b1b691b091) = box28022_1_gram2_run0 :=
  box28022_1_gram2_run0_eq

def box28022_1_gram2 : Tree 12 := .close 16 0x862121909260823080b991b86184b084908460848493819398b186b1b691b091
private theorem box28022_1_gram2_checked : box28022_1_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_1_gram2_run (by decide +kernel)

private def box28022_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram1_right.bind (run row28022Orientation.signs 32 0xb043509195b0b490b043509195b0b49065a4b043509195b0509195b0b490a6405410b043509195b0b490a053b043509195b0b490b043509195b0b490509195b0509195b1b195b04395b1b195b49395b1b381b051))).map Grid.toRows)
private def box28022_1_gram3_run0 : Option (Grid 12) := box28022_1_gram3_run0Rows.map Grid.ofRows
private theorem box28022_1_gram3_run0_eq : (box28022_1_gram1_right.bind (run row28022Orientation.signs 32 0xb043509195b0b490b043509195b0b49065a4b043509195b0509195b0b490a6405410b043509195b0b490a053b043509195b0b490b043509195b0b490509195b0509195b1b195b04395b1b195b49395b1b381b051)) = box28022_1_gram3_run0 := by decide +kernel

private def box28022_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram3_run0.bind (run row28022Orientation.signs 10 0xb043509195b0b490b043509195b0b49065a4b043))).map Grid.toRows)
private def box28022_1_gram3_run32 : Option (Grid 12) := box28022_1_gram3_run32Rows.map Grid.ofRows
private theorem box28022_1_gram3_run32_eq : (box28022_1_gram3_run0.bind (run row28022Orientation.signs 10 0xb043509195b0b490b043509195b0b49065a4b043)) = box28022_1_gram3_run32 := by decide +kernel

private theorem box28022_1_gram3_run : box28022_1_gram1_right.bind (run row28022Orientation.signs 42 0xb043509195b0b490b043509195b0b49065a4b043509195b0509195b0b490a6405410b043509195b0b490a053b043509195b0b490b043509195b0b490509195b0509195b1b195b04395b1b195b49395b1b381b051) = box28022_1_gram3_run32 :=
  run_from_eq row28022Orientation.signs 32 10 0xb043509195b0b490b043509195b0b49065a4b043509195b0509195b0b490a6405410b043509195b0b490a053b043509195b0b490b043509195b0b490509195b0509195b1b195b04395b1b195b49395b1b381b051 box28022_1_gram3_run0_eq (box28022_1_gram3_run32_eq)

private def box28022_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram3_run32 0 0 3 11 (-144743435285462) false).map Grid.toRows)
private def box28022_1_gram3_left : Option (Grid 12) := box28022_1_gram3_leftRows.map Grid.ofRows
private theorem box28022_1_gram3_left_eq : splitChild? row28022Orientation.signs box28022_1_gram3_run32 0 0 3 11 (-144743435285462) false = box28022_1_gram3_left := by decide +kernel

private def box28022_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram3_run32 0 0 3 11 (-144743435285462) true).map Grid.toRows)
private def box28022_1_gram3_right : Option (Grid 12) := box28022_1_gram3_rightRows.map Grid.ofRows
private theorem box28022_1_gram3_right_eq : splitChild? row28022Orientation.signs box28022_1_gram3_run32 0 0 3 11 (-144743435285462) true = box28022_1_gram3_right := by decide +kernel

private def box28022_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_1_gram4_run0 : Option (Grid 12) := box28022_1_gram4_run0Rows.map Grid.ofRows
private theorem box28022_1_gram4_run0_eq : (box28022_1_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_1_gram4_run0 := by decide +kernel

private theorem box28022_1_gram4_run : box28022_1_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_1_gram4_run0 :=
  box28022_1_gram4_run0_eq

def box28022_1_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_1_gram4_checked : box28022_1_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_1_gram4_run (by decide +kernel)

private def box28022_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram3_right.bind (run row28022Orientation.signs 21 0x921021a9a287a1b5ba93a89391839083a9538291a95195b0a96498b3b083a653b0436591509195b0b490))).map Grid.toRows)
private def box28022_1_gram5_run0 : Option (Grid 12) := box28022_1_gram5_run0Rows.map Grid.ofRows
private theorem box28022_1_gram5_run0_eq : (box28022_1_gram3_right.bind (run row28022Orientation.signs 21 0x921021a9a287a1b5ba93a89391839083a9538291a95195b0a96498b3b083a653b0436591509195b0b490)) = box28022_1_gram5_run0 := by decide +kernel

private theorem box28022_1_gram5_run : box28022_1_gram3_right.bind (run row28022Orientation.signs 21 0x921021a9a287a1b5ba93a89391839083a9538291a95195b0a96498b3b083a653b0436591509195b0b490) = box28022_1_gram5_run0 :=
  box28022_1_gram5_run0_eq

def box28022_1_gram5 : Tree 12 := .close 21 0x921021a9a287a1b5ba93a89391839083a9538291a95195b0a96498b3b083a653b0436591509195b0b490
private theorem box28022_1_gram5_checked : box28022_1_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_1_gram5_run (by decide +kernel)

def box28022_1_gram3 : Tree 12 := .split 42 0xb043509195b0b490b043509195b0b49065a4b043509195b0509195b0b490a6405410b043509195b0b490a053b043509195b0b490b043509195b0b490509195b0509195b1b195b04395b1b195b49395b1b381b051 3 11 (-144743435285462) box28022_1_gram4 box28022_1_gram5
private theorem box28022_1_gram3_checked : box28022_1_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_1_gram3_run box28022_1_gram3_left_eq box28022_1_gram3_right_eq box28022_1_gram4_checked box28022_1_gram5_checked

def box28022_1_gram1 : Tree 12 := .split 1 0xb493 1 11 (78666462167469) box28022_1_gram2 box28022_1_gram3
private theorem box28022_1_gram1_checked : box28022_1_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_1_gram1_run box28022_1_gram1_left_eq box28022_1_gram1_right_eq box28022_1_gram2_checked box28022_1_gram3_checked

private theorem box28022_1_gram6_run : box28022_1_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_1_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_1_gram0_right

private def box28022_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram0_right 0 0 1 11 (78666462167469) false).map Grid.toRows)
private def box28022_1_gram6_left : Option (Grid 12) := box28022_1_gram6_leftRows.map Grid.ofRows
private theorem box28022_1_gram6_left_eq : splitChild? row28022Orientation.signs box28022_1_gram0_right 0 0 1 11 (78666462167469) false = box28022_1_gram6_left := by decide +kernel

private def box28022_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram0_right 0 0 1 11 (78666462167469) true).map Grid.toRows)
private def box28022_1_gram6_right : Option (Grid 12) := box28022_1_gram6_rightRows.map Grid.ofRows
private theorem box28022_1_gram6_right_eq : splitChild? row28022Orientation.signs box28022_1_gram0_right 0 0 1 11 (78666462167469) true = box28022_1_gram6_right := by decide +kernel

private def box28022_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box28022_1_gram7_run0 : Option (Grid 12) := box28022_1_gram7_run0Rows.map Grid.ofRows
private theorem box28022_1_gram7_run0_eq : (box28022_1_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1)) = box28022_1_gram7_run0 := by decide +kernel

private theorem box28022_1_gram7_run : box28022_1_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1) = box28022_1_gram7_run0 :=
  box28022_1_gram7_run0_eq

def box28022_1_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box28022_1_gram7_checked : box28022_1_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_1_gram7_run (by decide +kernel)

private def box28022_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram6_right.bind (run row28022Orientation.signs 9 0x5091b19595b1b691b091b19595b1b19595b1))).map Grid.toRows)
private def box28022_1_gram8_run0 : Option (Grid 12) := box28022_1_gram8_run0Rows.map Grid.ofRows
private theorem box28022_1_gram8_run0_eq : (box28022_1_gram6_right.bind (run row28022Orientation.signs 9 0x5091b19595b1b691b091b19595b1b19595b1)) = box28022_1_gram8_run0 := by decide +kernel

private theorem box28022_1_gram8_run : box28022_1_gram6_right.bind (run row28022Orientation.signs 9 0x5091b19595b1b691b091b19595b1b19595b1) = box28022_1_gram8_run0 :=
  box28022_1_gram8_run0_eq

private def box28022_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram8_run0 0 0 3 11 (-62142239410325) false).map Grid.toRows)
private def box28022_1_gram8_left : Option (Grid 12) := box28022_1_gram8_leftRows.map Grid.ofRows
private theorem box28022_1_gram8_left_eq : splitChild? row28022Orientation.signs box28022_1_gram8_run0 0 0 3 11 (-62142239410325) false = box28022_1_gram8_left := by decide +kernel

private def box28022_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram8_run0 0 0 3 11 (-62142239410325) true).map Grid.toRows)
private def box28022_1_gram8_right : Option (Grid 12) := box28022_1_gram8_rightRows.map Grid.ofRows
private theorem box28022_1_gram8_right_eq : splitChild? row28022Orientation.signs box28022_1_gram8_run0 0 0 3 11 (-62142239410325) true = box28022_1_gram8_right := by decide +kernel

private def box28022_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram8_left.bind (run row28022Orientation.signs 3 0xb493b0835410))).map Grid.toRows)
private def box28022_1_gram9_run0 : Option (Grid 12) := box28022_1_gram9_run0Rows.map Grid.ofRows
private theorem box28022_1_gram9_run0_eq : (box28022_1_gram8_left.bind (run row28022Orientation.signs 3 0xb493b0835410)) = box28022_1_gram9_run0 := by decide +kernel

private theorem box28022_1_gram9_run : box28022_1_gram8_left.bind (run row28022Orientation.signs 3 0xb493b0835410) = box28022_1_gram9_run0 :=
  box28022_1_gram9_run0_eq

private def box28022_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram9_run0 0 0 1 11 (107703901491159) false).map Grid.toRows)
private def box28022_1_gram9_left : Option (Grid 12) := box28022_1_gram9_leftRows.map Grid.ofRows
private theorem box28022_1_gram9_left_eq : splitChild? row28022Orientation.signs box28022_1_gram9_run0 0 0 1 11 (107703901491159) false = box28022_1_gram9_left := by decide +kernel

private def box28022_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_1_gram9_run0 0 0 1 11 (107703901491159) true).map Grid.toRows)
private def box28022_1_gram9_right : Option (Grid 12) := box28022_1_gram9_rightRows.map Grid.ofRows
private theorem box28022_1_gram9_right_eq : splitChild? row28022Orientation.signs box28022_1_gram9_run0 0 0 1 11 (107703901491159) true = box28022_1_gram9_right := by decide +kernel

private def box28022_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram9_left.bind (run row28022Orientation.signs 28 0xa287a8b5ba64a264a653659182919261854195b054b06590b49042902190926063b460b484939083b053b04398b150b1b691b091b481b451))).map Grid.toRows)
private def box28022_1_gram10_run0 : Option (Grid 12) := box28022_1_gram10_run0Rows.map Grid.ofRows
private theorem box28022_1_gram10_run0_eq : (box28022_1_gram9_left.bind (run row28022Orientation.signs 28 0xa287a8b5ba64a264a653659182919261854195b054b06590b49042902190926063b460b484939083b053b04398b150b1b691b091b481b451)) = box28022_1_gram10_run0 := by decide +kernel

private theorem box28022_1_gram10_run : box28022_1_gram9_left.bind (run row28022Orientation.signs 28 0xa287a8b5ba64a264a653659182919261854195b054b06590b49042902190926063b460b484939083b053b04398b150b1b691b091b481b451) = box28022_1_gram10_run0 :=
  box28022_1_gram10_run0_eq

def box28022_1_gram10 : Tree 12 := .close 28 0xa287a8b5ba64a264a653659182919261854195b054b06590b49042902190926063b460b484939083b053b04398b150b1b691b091b481b451
private theorem box28022_1_gram10_checked : box28022_1_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box28022_1_gram10_run (by decide +kernel)

private def box28022_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram9_right.bind (run row28022Orientation.signs 32 0x60a5a09565a450a46092a0626591a2915091a96195b054b02160a195a6b460b4a964a6b3b493ba5395b1b6916391b09160915091ba51b451943154b0a1b591b5b19595b150b1b451b051))).map Grid.toRows)
private def box28022_1_gram11_run0 : Option (Grid 12) := box28022_1_gram11_run0Rows.map Grid.ofRows
private theorem box28022_1_gram11_run0_eq : (box28022_1_gram9_right.bind (run row28022Orientation.signs 32 0x60a5a09565a450a46092a0626591a2915091a96195b054b02160a195a6b460b4a964a6b3b493ba5395b1b6916391b09160915091ba51b451943154b0a1b591b5b19595b150b1b451b051)) = box28022_1_gram11_run0 := by decide +kernel

private def box28022_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram11_run0.bind (run row28022Orientation.signs 5 0x60a5a09565a450a46092))).map Grid.toRows)
private def box28022_1_gram11_run32 : Option (Grid 12) := box28022_1_gram11_run32Rows.map Grid.ofRows
private theorem box28022_1_gram11_run32_eq : (box28022_1_gram11_run0.bind (run row28022Orientation.signs 5 0x60a5a09565a450a46092)) = box28022_1_gram11_run32 := by decide +kernel

private theorem box28022_1_gram11_run : box28022_1_gram9_right.bind (run row28022Orientation.signs 37 0x60a5a09565a450a46092a0626591a2915091a96195b054b02160a195a6b460b4a964a6b3b493ba5395b1b6916391b09160915091ba51b451943154b0a1b591b5b19595b150b1b451b051) = box28022_1_gram11_run32 :=
  run_from_eq row28022Orientation.signs 32 5 0x60a5a09565a450a46092a0626591a2915091a96195b054b02160a195a6b460b4a964a6b3b493ba5395b1b6916391b09160915091ba51b451943154b0a1b591b5b19595b150b1b451b051 box28022_1_gram11_run0_eq (box28022_1_gram11_run32_eq)

def box28022_1_gram11 : Tree 12 := .close 37 0x60a5a09565a450a46092a0626591a2915091a96195b054b02160a195a6b460b4a964a6b3b493ba5395b1b6916391b09160915091ba51b451943154b0a1b591b5b19595b150b1b451b051
private theorem box28022_1_gram11_checked : box28022_1_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_1_gram11_run (by decide +kernel)

def box28022_1_gram9 : Tree 12 := .split 3 0xb493b0835410 1 11 (107703901491159) box28022_1_gram10 box28022_1_gram11
private theorem box28022_1_gram9_checked : box28022_1_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_1_gram9_run box28022_1_gram9_left_eq box28022_1_gram9_right_eq box28022_1_gram10_checked box28022_1_gram11_checked

private def box28022_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_1_gram8_right.bind (run row28022Orientation.signs 24 0xa087a0b4a864a8b3a6b380b3ba53b0538691b451b041504154a063b8b398a0b4b6a498b3a6b3b093b483ba53b4515410))).map Grid.toRows)
private def box28022_1_gram12_run0 : Option (Grid 12) := box28022_1_gram12_run0Rows.map Grid.ofRows
private theorem box28022_1_gram12_run0_eq : (box28022_1_gram8_right.bind (run row28022Orientation.signs 24 0xa087a0b4a864a8b3a6b380b3ba53b0538691b451b041504154a063b8b398a0b4b6a498b3a6b3b093b483ba53b4515410)) = box28022_1_gram12_run0 := by decide +kernel

private theorem box28022_1_gram12_run : box28022_1_gram8_right.bind (run row28022Orientation.signs 24 0xa087a0b4a864a8b3a6b380b3ba53b0538691b451b041504154a063b8b398a0b4b6a498b3a6b3b093b483ba53b4515410) = box28022_1_gram12_run0 :=
  box28022_1_gram12_run0_eq

def box28022_1_gram12 : Tree 12 := .close 24 0xa087a0b4a864a8b3a6b380b3ba53b0538691b451b041504154a063b8b398a0b4b6a498b3a6b3b093b483ba53b4515410
private theorem box28022_1_gram12_checked : box28022_1_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_1_gram12_run (by decide +kernel)

def box28022_1_gram8 : Tree 12 := .split 9 0x5091b19595b1b691b091b19595b1b19595b1 3 11 (-62142239410325) box28022_1_gram9 box28022_1_gram12
private theorem box28022_1_gram8_checked : box28022_1_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_1_gram8_run box28022_1_gram8_left_eq box28022_1_gram8_right_eq box28022_1_gram9_checked box28022_1_gram12_checked

def box28022_1_gram6 : Tree 12 := .split 0 0x0 1 11 (78666462167469) box28022_1_gram7 box28022_1_gram8
private theorem box28022_1_gram6_checked : box28022_1_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_1_gram6_run box28022_1_gram6_left_eq box28022_1_gram6_right_eq box28022_1_gram7_checked box28022_1_gram8_checked

def box28022_1_gram0 : Tree 12 := .split 10 0x926121606340b195a153a0436092869160918640 3 11 (-109603744591010) box28022_1_gram1 box28022_1_gram6
private theorem box28022_1_gram0_checked : box28022_1_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_1_start = true :=
  Tree.checkToFrom_split_eq box28022_1_gram0_run box28022_1_gram0_left_eq box28022_1_gram0_right_eq box28022_1_gram1_checked box28022_1_gram6_checked

def box28022_1 : CoherenceTree 12 := .box box28022_1_gram0

theorem box28022_1_checked : box28022_1.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box28022_1_gram0)
    box28022_1_start_eq box28022_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
