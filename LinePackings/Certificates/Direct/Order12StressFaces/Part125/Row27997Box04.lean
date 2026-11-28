module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27997_4_start : Option (Grid 12) := box27997_4_startRows.map Grid.ofRows
private theorem box27997_4_start_eq : (some (angleStart row27997Pattern row27997Cuts (205265626766245, 205635062673177))) = box27997_4_start := by decide +kernel

private def box27997_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_start.bind (run row27997Orientation.signs 9 0x97647032327076406340a083869160918640))).map Grid.toRows)
private def box27997_4_gram0_run0 : Option (Grid 12) := box27997_4_gram0_run0Rows.map Grid.ofRows
private theorem box27997_4_gram0_run0_eq : (box27997_4_start.bind (run row27997Orientation.signs 9 0x97647032327076406340a083869160918640)) = box27997_4_gram0_run0 := by decide +kernel

private theorem box27997_4_gram0_run : box27997_4_start.bind (run row27997Orientation.signs 9 0x97647032327076406340a083869160918640) = box27997_4_gram0_run0 :=
  box27997_4_gram0_run0_eq

private def box27997_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram0_run0 0 0 3 11 (-111770001300544) false).map Grid.toRows)
private def box27997_4_gram0_left : Option (Grid 12) := box27997_4_gram0_leftRows.map Grid.ofRows
private theorem box27997_4_gram0_left_eq : splitChild? row27997Orientation.signs box27997_4_gram0_run0 0 0 3 11 (-111770001300544) false = box27997_4_gram0_left := by decide +kernel

private def box27997_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram0_run0 0 0 3 11 (-111770001300544) true).map Grid.toRows)
private def box27997_4_gram0_right : Option (Grid 12) := box27997_4_gram0_rightRows.map Grid.ofRows
private theorem box27997_4_gram0_right_eq : splitChild? row27997Orientation.signs box27997_4_gram0_run0 0 0 3 11 (-111770001300544) true = box27997_4_gram0_right := by decide +kernel

private def box27997_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram0_left.bind (run row27997Orientation.signs 10 0xb043b4908793978387a3a3b8b493b183b083ba53))).map Grid.toRows)
private def box27997_4_gram1_run0 : Option (Grid 12) := box27997_4_gram1_run0Rows.map Grid.ofRows
private theorem box27997_4_gram1_run0_eq : (box27997_4_gram0_left.bind (run row27997Orientation.signs 10 0xb043b4908793978387a3a3b8b493b183b083ba53)) = box27997_4_gram1_run0 := by decide +kernel

private theorem box27997_4_gram1_run : box27997_4_gram0_left.bind (run row27997Orientation.signs 10 0xb043b4908793978387a3a3b8b493b183b083ba53) = box27997_4_gram1_run0 :=
  box27997_4_gram1_run0_eq

private def box27997_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram1_run0 0 0 1 11 (79611047062818) false).map Grid.toRows)
private def box27997_4_gram1_left : Option (Grid 12) := box27997_4_gram1_leftRows.map Grid.ofRows
private theorem box27997_4_gram1_left_eq : splitChild? row27997Orientation.signs box27997_4_gram1_run0 0 0 1 11 (79611047062818) false = box27997_4_gram1_left := by decide +kernel

private def box27997_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram1_run0 0 0 1 11 (79611047062818) true).map Grid.toRows)
private def box27997_4_gram1_right : Option (Grid 12) := box27997_4_gram1_rightRows.map Grid.ofRows
private theorem box27997_4_gram1_right_eq : splitChild? row27997Orientation.signs box27997_4_gram1_run0 0 0 1 11 (79611047062818) true = box27997_4_gram1_right := by decide +kernel

private def box27997_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram1_left.bind (run row27997Orientation.signs 27 0x976197b076b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384938193719397839183908398b186b1b691b091b490))).map Grid.toRows)
private def box27997_4_gram2_run0 : Option (Grid 12) := box27997_4_gram2_run0Rows.map Grid.ofRows
private theorem box27997_4_gram2_run0_eq : (box27997_4_gram1_left.bind (run row27997Orientation.signs 27 0x976197b076b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384938193719397839183908398b186b1b691b091b490)) = box27997_4_gram2_run0 := by decide +kernel

private theorem box27997_4_gram2_run : box27997_4_gram1_left.bind (run row27997Orientation.signs 27 0x976197b076b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384938193719397839183908398b186b1b691b091b490) = box27997_4_gram2_run0 :=
  box27997_4_gram2_run0_eq

def box27997_4_gram2 : Tree 12 := .close 27 0x976197b076b0b76076407140762070b9b7a8b09880b4b7846184b0846084879384938193719397839183908398b186b1b691b091b490
private theorem box27997_4_gram2_checked : box27997_4_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_4_gram2_run (by decide +kernel)

private def box27997_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram1_right.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381b19598b397839083957395b1b381b490b19598b397839573b04395b1b381b490b19598b387a375a39783b04395b1b381a3b8a1b5b19598b3b49395b1b381b051))).map Grid.toRows)
private def box27997_4_gram3_run0 : Option (Grid 12) := box27997_4_gram3_run0Rows.map Grid.ofRows
private theorem box27997_4_gram3_run0_eq : (box27997_4_gram1_right.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381b19598b397839083957395b1b381b490b19598b397839573b04395b1b381b490b19598b387a375a39783b04395b1b381a3b8a1b5b19598b3b49395b1b381b051)) = box27997_4_gram3_run0 := by decide +kernel

private def box27997_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram3_run0.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381))).map Grid.toRows)
private def box27997_4_gram3_run32 : Option (Grid 12) := box27997_4_gram3_run32Rows.map Grid.ofRows
private theorem box27997_4_gram3_run32_eq : (box27997_4_gram3_run0.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381)) = box27997_4_gram3_run32 := by decide +kernel

private def box27997_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram3_run32.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195))).map Grid.toRows)
private def box27997_4_gram3_run64 : Option (Grid 12) := box27997_4_gram3_run64Rows.map Grid.ofRows
private theorem box27997_4_gram3_run64_eq : (box27997_4_gram3_run32.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195)) = box27997_4_gram3_run64 := by decide +kernel

private def box27997_4_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram3_run64.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b0436092))).map Grid.toRows)
private def box27997_4_gram3_run96 : Option (Grid 12) := box27997_4_gram3_run96Rows.map Grid.ofRows
private theorem box27997_4_gram3_run96_eq : (box27997_4_gram3_run64.bind (run row27997Orientation.signs 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b0436092)) = box27997_4_gram3_run96 := by decide +kernel

private theorem box27997_4_gram3_run : box27997_4_gram1_right.bind (run row27997Orientation.signs 128 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381b19598b397839083957395b1b381b490b19598b397839573b04395b1b381b490b19598b387a375a39783b04395b1b381a3b8a1b5b19598b3b49395b1b381b051) = box27997_4_gram3_run96 :=
  run_from_eq row27997Orientation.signs 32 96 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381b19598b397839083957395b1b381b490b19598b397839573b04395b1b381b490b19598b387a375a39783b04395b1b381a3b8a1b5b19598b3b49395b1b381b051 box27997_4_gram3_run0_eq (run_from_eq row27997Orientation.signs 32 64 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381 box27997_4_gram3_run32_eq (run_from_eq row27997Orientation.signs 32 32 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195 box27997_4_gram3_run64_eq (box27997_4_gram3_run96_eq)))

private def box27997_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram3_run96 0 0 3 11 (-145668777208876) false).map Grid.toRows)
private def box27997_4_gram3_left : Option (Grid 12) := box27997_4_gram3_leftRows.map Grid.ofRows
private theorem box27997_4_gram3_left_eq : splitChild? row27997Orientation.signs box27997_4_gram3_run96 0 0 3 11 (-145668777208876) false = box27997_4_gram3_left := by decide +kernel

private def box27997_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram3_run96 0 0 3 11 (-145668777208876) true).map Grid.toRows)
private def box27997_4_gram3_right : Option (Grid 12) := box27997_4_gram3_rightRows.map Grid.ofRows
private theorem box27997_4_gram3_right_eq : splitChild? row27997Orientation.signs box27997_4_gram3_run96 0 0 3 11 (-145668777208876) true = box27997_4_gram3_right := by decide +kernel

private def box27997_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_4_gram4_run0 : Option (Grid 12) := box27997_4_gram4_run0Rows.map Grid.ofRows
private theorem box27997_4_gram4_run0_eq : (box27997_4_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_4_gram4_run0 := by decide +kernel

private theorem box27997_4_gram4_run : box27997_4_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_4_gram4_run0 :=
  box27997_4_gram4_run0_eq

def box27997_4_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_4_gram4_checked : box27997_4_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_4_gram4_run (by decide +kernel)

private def box27997_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram3_right.bind (run row27997Orientation.signs 32 0xa074a073705370627691a09160915091a48197b095b075907140a4b8b7a87186b7846184976487938493819397839183908376537053b043869165915091948195b06340b430a9b898b3b4938493b0839573b043609250b160919261b4902160))).map Grid.toRows)
private def box27997_4_gram5_run0 : Option (Grid 12) := box27997_4_gram5_run0Rows.map Grid.ofRows
private theorem box27997_4_gram5_run0_eq : (box27997_4_gram3_right.bind (run row27997Orientation.signs 32 0xa074a073705370627691a09160915091a48197b095b075907140a4b8b7a87186b7846184976487938493819397839183908376537053b043869165915091948195b06340b430a9b898b3b4938493b0839573b043609250b160919261b4902160)) = box27997_4_gram5_run0 := by decide +kernel

private def box27997_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram5_run0.bind (run row27997Orientation.signs 16 0xa074a073705370627691a09160915091a48197b095b075907140a4b8b7a87186))).map Grid.toRows)
private def box27997_4_gram5_run32 : Option (Grid 12) := box27997_4_gram5_run32Rows.map Grid.ofRows
private theorem box27997_4_gram5_run32_eq : (box27997_4_gram5_run0.bind (run row27997Orientation.signs 16 0xa074a073705370627691a09160915091a48197b095b075907140a4b8b7a87186)) = box27997_4_gram5_run32 := by decide +kernel

private theorem box27997_4_gram5_run : box27997_4_gram3_right.bind (run row27997Orientation.signs 48 0xa074a073705370627691a09160915091a48197b095b075907140a4b8b7a87186b7846184976487938493819397839183908376537053b043869165915091948195b06340b430a9b898b3b4938493b0839573b043609250b160919261b4902160) = box27997_4_gram5_run32 :=
  run_from_eq row27997Orientation.signs 32 16 0xa074a073705370627691a09160915091a48197b095b075907140a4b8b7a87186b7846184976487938493819397839183908376537053b043869165915091948195b06340b430a9b898b3b4938493b0839573b043609250b160919261b4902160 box27997_4_gram5_run0_eq (box27997_4_gram5_run32_eq)

def box27997_4_gram5 : Tree 12 := .close 48 0xa074a073705370627691a09160915091a48197b095b075907140a4b8b7a87186b7846184976487938493819397839183908376537053b043869165915091948195b06340b430a9b898b3b4938493b0839573b043609250b160919261b4902160
private theorem box27997_4_gram5_checked : box27997_4_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_4_gram5_run (by decide +kernel)

def box27997_4_gram3 : Tree 12 := .split 128 0xb1959764978390839573b043609295b1b4907640b195976498b3978390839573b04395b16091b3819261b49021607640b195976498b3978390839573b043609295b16091b3819261b49021607640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b195976498b3978390839573b04395b16091b381b4907640b19598b3978390839573b04395b16091b381b19598b397839083957395b1b381b490b19598b397839573b04395b1b381b490b19598b387a375a39783b04395b1b381a3b8a1b5b19598b3b49395b1b381b051 3 11 (-145668777208876) box27997_4_gram4 box27997_4_gram5
private theorem box27997_4_gram3_checked : box27997_4_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_4_gram3_run box27997_4_gram3_left_eq box27997_4_gram3_right_eq box27997_4_gram4_checked box27997_4_gram5_checked

def box27997_4_gram1 : Tree 12 := .split 10 0xb043b4908793978387a3a3b8b493b183b083ba53 1 11 (79611047062818) box27997_4_gram2 box27997_4_gram3
private theorem box27997_4_gram1_checked : box27997_4_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_4_gram1_run box27997_4_gram1_left_eq box27997_4_gram1_right_eq box27997_4_gram2_checked box27997_4_gram3_checked

private theorem box27997_4_gram6_run : box27997_4_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_4_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_4_gram0_right

private def box27997_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram0_right 0 0 1 11 (80509906179678) false).map Grid.toRows)
private def box27997_4_gram6_left : Option (Grid 12) := box27997_4_gram6_leftRows.map Grid.ofRows
private theorem box27997_4_gram6_left_eq : splitChild? row27997Orientation.signs box27997_4_gram0_right 0 0 1 11 (80509906179678) false = box27997_4_gram6_left := by decide +kernel

private def box27997_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram0_right 0 0 1 11 (80509906179678) true).map Grid.toRows)
private def box27997_4_gram6_right : Option (Grid 12) := box27997_4_gram6_rightRows.map Grid.ofRows
private theorem box27997_4_gram6_right_eq : splitChild? row27997Orientation.signs box27997_4_gram0_right 0 0 1 11 (80509906179678) true = box27997_4_gram6_right := by decide +kernel

private def box27997_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box27997_4_gram7_run0 : Option (Grid 12) := box27997_4_gram7_run0Rows.map Grid.ofRows
private theorem box27997_4_gram7_run0_eq : (box27997_4_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1)) = box27997_4_gram7_run0 := by decide +kernel

private theorem box27997_4_gram7_run : box27997_4_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1) = box27997_4_gram7_run0 :=
  box27997_4_gram7_run0_eq

def box27997_4_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box27997_4_gram7_checked : box27997_4_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_4_gram7_run (by decide +kernel)

private def box27997_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram6_right.bind (run row27997Orientation.signs 1 0xba81))).map Grid.toRows)
private def box27997_4_gram8_run0 : Option (Grid 12) := box27997_4_gram8_run0Rows.map Grid.ofRows
private theorem box27997_4_gram8_run0_eq : (box27997_4_gram6_right.bind (run row27997Orientation.signs 1 0xba81)) = box27997_4_gram8_run0 := by decide +kernel

private theorem box27997_4_gram8_run : box27997_4_gram6_right.bind (run row27997Orientation.signs 1 0xba81) = box27997_4_gram8_run0 :=
  box27997_4_gram8_run0_eq

private def box27997_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram8_run0 0 0 3 11 (-64837470614227) false).map Grid.toRows)
private def box27997_4_gram8_left : Option (Grid 12) := box27997_4_gram8_leftRows.map Grid.ofRows
private theorem box27997_4_gram8_left_eq : splitChild? row27997Orientation.signs box27997_4_gram8_run0 0 0 3 11 (-64837470614227) false = box27997_4_gram8_left := by decide +kernel

private def box27997_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram8_run0 0 0 3 11 (-64837470614227) true).map Grid.toRows)
private def box27997_4_gram8_right : Option (Grid 12) := box27997_4_gram8_rightRows.map Grid.ofRows
private theorem box27997_4_gram8_right_eq : splitChild? row27997Orientation.signs box27997_4_gram8_run0 0 0 3 11 (-64837470614227) true = box27997_4_gram8_right := by decide +kernel

private def box27997_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram8_left.bind (run row27997Orientation.signs 2 0xb195b493))).map Grid.toRows)
private def box27997_4_gram9_run0 : Option (Grid 12) := box27997_4_gram9_run0Rows.map Grid.ofRows
private theorem box27997_4_gram9_run0_eq : (box27997_4_gram8_left.bind (run row27997Orientation.signs 2 0xb195b493)) = box27997_4_gram9_run0 := by decide +kernel

private theorem box27997_4_gram9_run : box27997_4_gram8_left.bind (run row27997Orientation.signs 2 0xb195b493) = box27997_4_gram9_run0 :=
  box27997_4_gram9_run0_eq

private def box27997_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram9_run0 0 0 1 11 (108620884945477) false).map Grid.toRows)
private def box27997_4_gram9_left : Option (Grid 12) := box27997_4_gram9_leftRows.map Grid.ofRows
private theorem box27997_4_gram9_left_eq : splitChild? row27997Orientation.signs box27997_4_gram9_run0 0 0 1 11 (108620884945477) false = box27997_4_gram9_left := by decide +kernel

private def box27997_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_4_gram9_run0 0 0 1 11 (108620884945477) true).map Grid.toRows)
private def box27997_4_gram9_right : Option (Grid 12) := box27997_4_gram9_rightRows.map Grid.ofRows
private theorem box27997_4_gram9_right_eq : splitChild? row27997Orientation.signs box27997_4_gram9_run0 0 0 1 11 (108620884945477) true = box27997_4_gram9_right := by decide +kernel

private def box27997_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram9_left.bind (run row27997Orientation.signs 32 0x7540541075a885a787a570958793978370625091854195b0759087a560b4976475637653b053706254b15091854195b094b054b07590b490764063b460b4b053b04365b16591b0915091b481b45163b984935493908398b195b1b691))).map Grid.toRows)
private def box27997_4_gram10_run0 : Option (Grid 12) := box27997_4_gram10_run0Rows.map Grid.ofRows
private theorem box27997_4_gram10_run0_eq : (box27997_4_gram9_left.bind (run row27997Orientation.signs 32 0x7540541075a885a787a570958793978370625091854195b0759087a560b4976475637653b053706254b15091854195b094b054b07590b490764063b460b4b053b04365b16591b0915091b481b45163b984935493908398b195b1b691)) = box27997_4_gram10_run0 := by decide +kernel

private def box27997_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram10_run0.bind (run row27997Orientation.signs 14 0x7540541075a885a787a570958793978370625091854195b0759087a5))).map Grid.toRows)
private def box27997_4_gram10_run32 : Option (Grid 12) := box27997_4_gram10_run32Rows.map Grid.ofRows
private theorem box27997_4_gram10_run32_eq : (box27997_4_gram10_run0.bind (run row27997Orientation.signs 14 0x7540541075a885a787a570958793978370625091854195b0759087a5)) = box27997_4_gram10_run32 := by decide +kernel

private theorem box27997_4_gram10_run : box27997_4_gram9_left.bind (run row27997Orientation.signs 46 0x7540541075a885a787a570958793978370625091854195b0759087a560b4976475637653b053706254b15091854195b094b054b07590b490764063b460b4b053b04365b16591b0915091b481b45163b984935493908398b195b1b691) = box27997_4_gram10_run32 :=
  run_from_eq row27997Orientation.signs 32 14 0x7540541075a885a787a570958793978370625091854195b0759087a560b4976475637653b053706254b15091854195b094b054b07590b490764063b460b4b053b04365b16591b0915091b481b45163b984935493908398b195b1b691 box27997_4_gram10_run0_eq (box27997_4_gram10_run32_eq)

def box27997_4_gram10 : Tree 12 := .close 46 0x7540541075a885a787a570958793978370625091854195b0759087a560b4976475637653b053706254b15091854195b094b054b07590b490764063b460b4b053b04365b16591b0915091b481b45163b984935493908398b195b1b691
private theorem box27997_4_gram10_checked : box27997_4_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27997_4_gram10_run (by decide +kernel)

private def box27997_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram9_right.bind (run row27997Orientation.signs 32 0xa186a1b56184a674765365b186a1ba91b691a691869165916391a481a961a651759076406340b1956184a6749764849395b165b1b6918691659160915091a981a48198319431a9b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_4_gram11_run0 : Option (Grid 12) := box27997_4_gram11_run0Rows.map Grid.ofRows
private theorem box27997_4_gram11_run0_eq : (box27997_4_gram9_right.bind (run row27997Orientation.signs 32 0xa186a1b56184a674765365b186a1ba91b691a691869165916391a481a961a651759076406340b1956184a6749764849395b165b1b6918691659160915091a981a48198319431a9b8a1b591b5b19595b1ba81)) = box27997_4_gram11_run0 := by decide +kernel

private def box27997_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram11_run0.bind (run row27997Orientation.signs 9 0xa186a1b56184a674765365b186a1ba91b691))).map Grid.toRows)
private def box27997_4_gram11_run32 : Option (Grid 12) := box27997_4_gram11_run32Rows.map Grid.ofRows
private theorem box27997_4_gram11_run32_eq : (box27997_4_gram11_run0.bind (run row27997Orientation.signs 9 0xa186a1b56184a674765365b186a1ba91b691)) = box27997_4_gram11_run32 := by decide +kernel

private theorem box27997_4_gram11_run : box27997_4_gram9_right.bind (run row27997Orientation.signs 41 0xa186a1b56184a674765365b186a1ba91b691a691869165916391a481a961a651759076406340b1956184a6749764849395b165b1b6918691659160915091a981a48198319431a9b8a1b591b5b19595b1ba81) = box27997_4_gram11_run32 :=
  run_from_eq row27997Orientation.signs 32 9 0xa186a1b56184a674765365b186a1ba91b691a691869165916391a481a961a651759076406340b1956184a6749764849395b165b1b6918691659160915091a981a48198319431a9b8a1b591b5b19595b1ba81 box27997_4_gram11_run0_eq (box27997_4_gram11_run32_eq)

def box27997_4_gram11 : Tree 12 := .close 41 0xa186a1b56184a674765365b186a1ba91b691a691869165916391a481a961a651759076406340b1956184a6749764849395b165b1b6918691659160915091a981a48198319431a9b8a1b591b5b19595b1ba81
private theorem box27997_4_gram11_checked : box27997_4_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_4_gram11_run (by decide +kernel)

def box27997_4_gram9 : Tree 12 := .split 2 0xb195b493 1 11 (108620884945477) box27997_4_gram10 box27997_4_gram11
private theorem box27997_4_gram9_checked : box27997_4_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_4_gram9_run box27997_4_gram9_left_eq box27997_4_gram9_right_eq box27997_4_gram10_checked box27997_4_gram11_checked

private def box27997_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_4_gram8_right.bind (run row27997Orientation.signs 29 0x9240942042a7a486a672a6918691a2919261429021907640a9b8a1b5618486916091ba8192612160a698b1986184608498b38691a9b8b39898b3))).map Grid.toRows)
private def box27997_4_gram12_run0 : Option (Grid 12) := box27997_4_gram12_run0Rows.map Grid.ofRows
private theorem box27997_4_gram12_run0_eq : (box27997_4_gram8_right.bind (run row27997Orientation.signs 29 0x9240942042a7a486a672a6918691a2919261429021907640a9b8a1b5618486916091ba8192612160a698b1986184608498b38691a9b8b39898b3)) = box27997_4_gram12_run0 := by decide +kernel

private theorem box27997_4_gram12_run : box27997_4_gram8_right.bind (run row27997Orientation.signs 29 0x9240942042a7a486a672a6918691a2919261429021907640a9b8a1b5618486916091ba8192612160a698b1986184608498b38691a9b8b39898b3) = box27997_4_gram12_run0 :=
  box27997_4_gram12_run0_eq

def box27997_4_gram12 : Tree 12 := .close 29 0x9240942042a7a486a672a6918691a2919261429021907640a9b8a1b5618486916091ba8192612160a698b1986184608498b38691a9b8b39898b3
private theorem box27997_4_gram12_checked : box27997_4_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_4_gram12_run (by decide +kernel)

def box27997_4_gram8 : Tree 12 := .split 1 0xba81 3 11 (-64837470614227) box27997_4_gram9 box27997_4_gram12
private theorem box27997_4_gram8_checked : box27997_4_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_4_gram8_run box27997_4_gram8_left_eq box27997_4_gram8_right_eq box27997_4_gram9_checked box27997_4_gram12_checked

def box27997_4_gram6 : Tree 12 := .split 0 0x0 1 11 (80509906179678) box27997_4_gram7 box27997_4_gram8
private theorem box27997_4_gram6_checked : box27997_4_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_4_gram6_run box27997_4_gram6_left_eq box27997_4_gram6_right_eq box27997_4_gram7_checked box27997_4_gram8_checked

def box27997_4_gram0 : Tree 12 := .split 9 0x97647032327076406340a083869160918640 3 11 (-111770001300544) box27997_4_gram1 box27997_4_gram6
private theorem box27997_4_gram0_checked : box27997_4_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_4_start = true :=
  Tree.checkToFrom_split_eq box27997_4_gram0_run box27997_4_gram0_left_eq box27997_4_gram0_right_eq box27997_4_gram1_checked box27997_4_gram6_checked

def box27997_4 : CoherenceTree 12 := .box box27997_4_gram0

theorem box27997_4_checked : box27997_4.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27997_4_gram0)
    box27997_4_start_eq box27997_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
