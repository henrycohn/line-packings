module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27997_12_start : Option (Grid 12) := box27997_12_startRows.map Grid.ofRows
private theorem box27997_12_start_eq : (some (angleStart row27997Pattern row27997Cuts (208221114021707, 208590549928640))) = box27997_12_start := by decide +kernel

private def box27997_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_start.bind (run row27997Orientation.signs 7 0x9764a08370328691327086407640))).map Grid.toRows)
private def box27997_12_gram0_run0 : Option (Grid 12) := box27997_12_gram0_run0Rows.map Grid.ofRows
private theorem box27997_12_gram0_run0_eq : (box27997_12_start.bind (run row27997Orientation.signs 7 0x9764a08370328691327086407640)) = box27997_12_gram0_run0 := by decide +kernel

private theorem box27997_12_gram0_run : box27997_12_start.bind (run row27997Orientation.signs 7 0x9764a08370328691327086407640) = box27997_12_gram0_run0 :=
  box27997_12_gram0_run0_eq

private def box27997_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram0_run0 0 0 3 11 (-117589355706549) false).map Grid.toRows)
private def box27997_12_gram0_left : Option (Grid 12) := box27997_12_gram0_leftRows.map Grid.ofRows
private theorem box27997_12_gram0_left_eq : splitChild? row27997Orientation.signs box27997_12_gram0_run0 0 0 3 11 (-117589355706549) false = box27997_12_gram0_left := by decide +kernel

private def box27997_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram0_run0 0 0 3 11 (-117589355706549) true).map Grid.toRows)
private def box27997_12_gram0_right : Option (Grid 12) := box27997_12_gram0_rightRows.map Grid.ofRows
private theorem box27997_12_gram0_right_eq : splitChild? row27997Orientation.signs box27997_12_gram0_run0 0 0 3 11 (-117589355706549) true = box27997_12_gram0_right := by decide +kernel

private def box27997_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53))).map Grid.toRows)
private def box27997_12_gram1_run0 : Option (Grid 12) := box27997_12_gram1_run0Rows.map Grid.ofRows
private theorem box27997_12_gram1_run0_eq : (box27997_12_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53)) = box27997_12_gram1_run0 := by decide +kernel

private theorem box27997_12_gram1_run : box27997_12_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53) = box27997_12_gram1_run0 :=
  box27997_12_gram1_run0_eq

private def box27997_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram1_run0 0 0 1 11 (78845741490512) false).map Grid.toRows)
private def box27997_12_gram1_left : Option (Grid 12) := box27997_12_gram1_leftRows.map Grid.ofRows
private theorem box27997_12_gram1_left_eq : splitChild? row27997Orientation.signs box27997_12_gram1_run0 0 0 1 11 (78845741490512) false = box27997_12_gram1_left := by decide +kernel

private def box27997_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram1_run0 0 0 1 11 (78845741490512) true).map Grid.toRows)
private def box27997_12_gram1_right : Option (Grid 12) := box27997_12_gram1_rightRows.map Grid.ofRows
private theorem box27997_12_gram1_right_eq : splitChild? row27997Orientation.signs box27997_12_gram1_run0 0 0 1 11 (78845741490512) true = box27997_12_gram1_right := by decide +kernel

private def box27997_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram1_left.bind (run row27997Orientation.signs 32 0xb07676b470b460b4b084b76480437062b6917691b0916091b48197b0b4907140943070b9b7a8b7846184b08487938493819397839183908398b186b1b691b091))).map Grid.toRows)
private def box27997_12_gram2_run0 : Option (Grid 12) := box27997_12_gram2_run0Rows.map Grid.ofRows
private theorem box27997_12_gram2_run0_eq : (box27997_12_gram1_left.bind (run row27997Orientation.signs 32 0xb07676b470b460b4b084b76480437062b6917691b0916091b48197b0b4907140943070b9b7a8b7846184b08487938493819397839183908398b186b1b691b091)) = box27997_12_gram2_run0 := by decide +kernel

private theorem box27997_12_gram2_run : box27997_12_gram1_left.bind (run row27997Orientation.signs 32 0xb07676b470b460b4b084b76480437062b6917691b0916091b48197b0b4907140943070b9b7a8b7846184b08487938493819397839183908398b186b1b691b091) = box27997_12_gram2_run0 :=
  box27997_12_gram2_run0_eq

def box27997_12_gram2 : Tree 12 := .close 32 0xb07676b470b460b4b084b76480437062b6917691b0916091b48197b0b4907140943070b9b7a8b7846184b08487938493819397839183908398b186b1b691b091
private theorem box27997_12_gram2_checked : box27997_12_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_12_gram2_run (by decide +kernel)

private def box27997_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381))).map Grid.toRows)
private def box27997_12_gram3_run0 : Option (Grid 12) := box27997_12_gram3_run0Rows.map Grid.ofRows
private theorem box27997_12_gram3_run0_eq : (box27997_12_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381)) = box27997_12_gram3_run0 := by decide +kernel

private theorem box27997_12_gram3_run : box27997_12_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381) = box27997_12_gram3_run0 :=
  box27997_12_gram3_run0_eq

private def box27997_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram3_run0 0 0 3 11 (-148652697292726) false).map Grid.toRows)
private def box27997_12_gram3_left : Option (Grid 12) := box27997_12_gram3_leftRows.map Grid.ofRows
private theorem box27997_12_gram3_left_eq : splitChild? row27997Orientation.signs box27997_12_gram3_run0 0 0 3 11 (-148652697292726) false = box27997_12_gram3_left := by decide +kernel

private def box27997_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram3_run0 0 0 3 11 (-148652697292726) true).map Grid.toRows)
private def box27997_12_gram3_right : Option (Grid 12) := box27997_12_gram3_rightRows.map Grid.ofRows
private theorem box27997_12_gram3_right_eq : splitChild? row27997Orientation.signs box27997_12_gram3_run0 0 0 3 11 (-148652697292726) true = box27997_12_gram3_right := by decide +kernel

private def box27997_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_12_gram4_run0 : Option (Grid 12) := box27997_12_gram4_run0Rows.map Grid.ofRows
private theorem box27997_12_gram4_run0_eq : (box27997_12_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_12_gram4_run0 := by decide +kernel

private theorem box27997_12_gram4_run : box27997_12_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_12_gram4_run0 :=
  box27997_12_gram4_run0_eq

def box27997_12_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_12_gram4_checked : box27997_12_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_12_gram4_run (by decide +kernel)

private def box27997_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram3_right.bind (run row27997Orientation.signs 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083))).map Grid.toRows)
private def box27997_12_gram5_run0 : Option (Grid 12) := box27997_12_gram5_run0Rows.map Grid.ofRows
private theorem box27997_12_gram5_run0_eq : (box27997_12_gram3_right.bind (run row27997Orientation.signs 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083)) = box27997_12_gram5_run0 := by decide +kernel

private theorem box27997_12_gram5_run : box27997_12_gram3_right.bind (run row27997Orientation.signs 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083) = box27997_12_gram5_run0 :=
  box27997_12_gram5_run0_eq

def box27997_12_gram5 : Tree 12 := .close 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083
private theorem box27997_12_gram5_checked : box27997_12_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_12_gram5_run (by decide +kernel)

def box27997_12_gram3 : Tree 12 := .split 3 0x87a3a3b8b381 3 11 (-148652697292726) box27997_12_gram4 box27997_12_gram5
private theorem box27997_12_gram3_checked : box27997_12_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_12_gram3_run box27997_12_gram3_left_eq box27997_12_gram3_right_eq box27997_12_gram4_checked box27997_12_gram5_checked

def box27997_12_gram1 : Tree 12 := .split 4 0x87a3a3b8b493ba53 1 11 (78845741490512) box27997_12_gram2 box27997_12_gram3
private theorem box27997_12_gram1_checked : box27997_12_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_12_gram1_run box27997_12_gram1_left_eq box27997_12_gram1_right_eq box27997_12_gram2_checked box27997_12_gram3_checked

private theorem box27997_12_gram6_run : box27997_12_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_12_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_12_gram0_right

private def box27997_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram0_right 0 0 1 11 (85243520504161) false).map Grid.toRows)
private def box27997_12_gram6_left : Option (Grid 12) := box27997_12_gram6_leftRows.map Grid.ofRows
private theorem box27997_12_gram6_left_eq : splitChild? row27997Orientation.signs box27997_12_gram0_right 0 0 1 11 (85243520504161) false = box27997_12_gram6_left := by decide +kernel

private def box27997_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram0_right 0 0 1 11 (85243520504161) true).map Grid.toRows)
private def box27997_12_gram6_right : Option (Grid 12) := box27997_12_gram6_rightRows.map Grid.ofRows
private theorem box27997_12_gram6_right_eq : splitChild? row27997Orientation.signs box27997_12_gram0_right 0 0 1 11 (85243520504161) true = box27997_12_gram6_right := by decide +kernel

private def box27997_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram6_left.bind (run row27997Orientation.signs 32 0x70a8a09770b497648793a08390837062b091a09197b076b094b0b790b490a9b8b7a8976498b387938093ba5391436092706292607640b34060b49764b0438043b691b781b481b490b19094306184879384938193b09397839183908398b186b1b691b091))).map Grid.toRows)
private def box27997_12_gram7_run0 : Option (Grid 12) := box27997_12_gram7_run0Rows.map Grid.ofRows
private theorem box27997_12_gram7_run0_eq : (box27997_12_gram6_left.bind (run row27997Orientation.signs 32 0x70a8a09770b497648793a08390837062b091a09197b076b094b0b790b490a9b8b7a8976498b387938093ba5391436092706292607640b34060b49764b0438043b691b781b481b490b19094306184879384938193b09397839183908398b186b1b691b091)) = box27997_12_gram7_run0 := by decide +kernel

private def box27997_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram7_run0.bind (run row27997Orientation.signs 18 0x70a8a09770b497648793a08390837062b091a09197b076b094b0b790b490a9b8b7a89764))).map Grid.toRows)
private def box27997_12_gram7_run32 : Option (Grid 12) := box27997_12_gram7_run32Rows.map Grid.ofRows
private theorem box27997_12_gram7_run32_eq : (box27997_12_gram7_run0.bind (run row27997Orientation.signs 18 0x70a8a09770b497648793a08390837062b091a09197b076b094b0b790b490a9b8b7a89764)) = box27997_12_gram7_run32 := by decide +kernel

private theorem box27997_12_gram7_run : box27997_12_gram6_left.bind (run row27997Orientation.signs 50 0x70a8a09770b497648793a08390837062b091a09197b076b094b0b790b490a9b8b7a8976498b387938093ba5391436092706292607640b34060b49764b0438043b691b781b481b490b19094306184879384938193b09397839183908398b186b1b691b091) = box27997_12_gram7_run32 :=
  run_from_eq row27997Orientation.signs 32 18 0x70a8a09770b497648793a08390837062b091a09197b076b094b0b790b490a9b8b7a8976498b387938093ba5391436092706292607640b34060b49764b0438043b691b781b481b490b19094306184879384938193b09397839183908398b186b1b691b091 box27997_12_gram7_run0_eq (box27997_12_gram7_run32_eq)

def box27997_12_gram7 : Tree 12 := .close 50 0x70a8a09770b497648793a08390837062b091a09197b076b094b0b790b490a9b8b7a8976498b387938093ba5391436092706292607640b34060b49764b0438043b691b781b481b490b19094306184879384938193b09397839183908398b186b1b691b091
private theorem box27997_12_gram7_checked : box27997_12_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_12_gram7_run (by decide +kernel)

private def box27997_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram6_right.bind (run row27997Orientation.signs 3 0xa1b5ba81b051))).map Grid.toRows)
private def box27997_12_gram8_run0 : Option (Grid 12) := box27997_12_gram8_run0Rows.map Grid.ofRows
private theorem box27997_12_gram8_run0_eq : (box27997_12_gram6_right.bind (run row27997Orientation.signs 3 0xa1b5ba81b051)) = box27997_12_gram8_run0 := by decide +kernel

private theorem box27997_12_gram8_run : box27997_12_gram6_right.bind (run row27997Orientation.signs 3 0xa1b5ba81b051) = box27997_12_gram8_run0 :=
  box27997_12_gram8_run0_eq

private def box27997_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram8_run0 0 0 3 11 (-72088758595504) false).map Grid.toRows)
private def box27997_12_gram8_left : Option (Grid 12) := box27997_12_gram8_leftRows.map Grid.ofRows
private theorem box27997_12_gram8_left_eq : splitChild? row27997Orientation.signs box27997_12_gram8_run0 0 0 3 11 (-72088758595504) false = box27997_12_gram8_left := by decide +kernel

private def box27997_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram8_run0 0 0 3 11 (-72088758595504) true).map Grid.toRows)
private def box27997_12_gram8_right : Option (Grid 12) := box27997_12_gram8_rightRows.map Grid.ofRows
private theorem box27997_12_gram8_right_eq : splitChild? row27997Orientation.signs box27997_12_gram8_run0 0 0 3 11 (-72088758595504) true = box27997_12_gram8_right := by decide +kernel

private def box27997_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram8_left.bind (run row27997Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27997_12_gram9_run0 : Option (Grid 12) := box27997_12_gram9_run0Rows.map Grid.ofRows
private theorem box27997_12_gram9_run0_eq : (box27997_12_gram8_left.bind (run row27997Orientation.signs 1 0x9783)) = box27997_12_gram9_run0 := by decide +kernel

private theorem box27997_12_gram9_run : box27997_12_gram8_left.bind (run row27997Orientation.signs 1 0x9783) = box27997_12_gram9_run0 :=
  box27997_12_gram9_run0_eq

private def box27997_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram9_run0 0 0 1 11 (110623912893575) false).map Grid.toRows)
private def box27997_12_gram9_left : Option (Grid 12) := box27997_12_gram9_leftRows.map Grid.ofRows
private theorem box27997_12_gram9_left_eq : splitChild? row27997Orientation.signs box27997_12_gram9_run0 0 0 1 11 (110623912893575) false = box27997_12_gram9_left := by decide +kernel

private def box27997_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram9_run0 0 0 1 11 (110623912893575) true).map Grid.toRows)
private def box27997_12_gram9_right : Option (Grid 12) := box27997_12_gram9_rightRows.map Grid.ofRows
private theorem box27997_12_gram9_right_eq : splitChild? row27997Orientation.signs box27997_12_gram9_run0 0 0 1 11 (110623912893575) true = box27997_12_gram9_right := by decide +kernel

private def box27997_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram9_left.bind (run row27997Orientation.signs 11 0xa6b1a65165b16591b481b451541095b150b1b691b091))).map Grid.toRows)
private def box27997_12_gram10_run0 : Option (Grid 12) := box27997_12_gram10_run0Rows.map Grid.ofRows
private theorem box27997_12_gram10_run0_eq : (box27997_12_gram9_left.bind (run row27997Orientation.signs 11 0xa6b1a65165b16591b481b451541095b150b1b691b091)) = box27997_12_gram10_run0 := by decide +kernel

private theorem box27997_12_gram10_run : box27997_12_gram9_left.bind (run row27997Orientation.signs 11 0xa6b1a65165b16591b481b451541095b150b1b691b091) = box27997_12_gram10_run0 :=
  box27997_12_gram10_run0_eq

private def box27997_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram10_run0 0 0 3 11 (-94839057151027) false).map Grid.toRows)
private def box27997_12_gram10_left : Option (Grid 12) := box27997_12_gram10_leftRows.map Grid.ofRows
private theorem box27997_12_gram10_left_eq : splitChild? row27997Orientation.signs box27997_12_gram10_run0 0 0 3 11 (-94839057151027) false = box27997_12_gram10_left := by decide +kernel

private def box27997_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram10_run0 0 0 3 11 (-94839057151027) true).map Grid.toRows)
private def box27997_12_gram10_right : Option (Grid 12) := box27997_12_gram10_rightRows.map Grid.ofRows
private theorem box27997_12_gram10_right_eq : splitChild? row27997Orientation.signs box27997_12_gram10_run0 0 0 3 11 (-94839057151027) true = box27997_12_gram10_right := by decide +kernel

private def box27997_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram10_left.bind (run row27997Orientation.signs 20 0x8793976485417640634054109783804360915091943087a384939083b043a3b898b3b493b083ba53))).map Grid.toRows)
private def box27997_12_gram11_run0 : Option (Grid 12) := box27997_12_gram11_run0Rows.map Grid.ofRows
private theorem box27997_12_gram11_run0_eq : (box27997_12_gram10_left.bind (run row27997Orientation.signs 20 0x8793976485417640634054109783804360915091943087a384939083b043a3b898b3b493b083ba53)) = box27997_12_gram11_run0 := by decide +kernel

private theorem box27997_12_gram11_run : box27997_12_gram10_left.bind (run row27997Orientation.signs 20 0x8793976485417640634054109783804360915091943087a384939083b043a3b898b3b493b083ba53) = box27997_12_gram11_run0 :=
  box27997_12_gram11_run0_eq

private def box27997_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram11_run0 0 0 1 11 (97933716698868) false).map Grid.toRows)
private def box27997_12_gram11_left : Option (Grid 12) := box27997_12_gram11_leftRows.map Grid.ofRows
private theorem box27997_12_gram11_left_eq : splitChild? row27997Orientation.signs box27997_12_gram11_run0 0 0 1 11 (97933716698868) false = box27997_12_gram11_left := by decide +kernel

private def box27997_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram11_run0 0 0 1 11 (97933716698868) true).map Grid.toRows)
private def box27997_12_gram11_right : Option (Grid 12) := box27997_12_gram11_rightRows.map Grid.ofRows
private theorem box27997_12_gram11_right_eq : splitChild? row27997Orientation.signs box27997_12_gram11_run0 0 0 1 11 (97933716698868) true = box27997_12_gram11_right := by decide +kernel

private def box27997_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram11_left.bind (run row27997Orientation.signs 32 0x817671b561b587a58675617576b471b47154b7936573975376537590b7a875a885a787a563b4657487939753706295b165b1b6918691759075a88793ba537653914395b1854153415041759075a865749764879394837653914354b185417590541063b975a863b460b4976494b395b185b165b150b1b691b091b481))).map Grid.toRows)
private def box27997_12_gram12_run0 : Option (Grid 12) := box27997_12_gram12_run0Rows.map Grid.ofRows
private theorem box27997_12_gram12_run0_eq : (box27997_12_gram11_left.bind (run row27997Orientation.signs 32 0x817671b561b587a58675617576b471b47154b7936573975376537590b7a875a885a787a563b4657487939753706295b165b1b6918691759075a88793ba537653914395b1854153415041759075a865749764879394837653914354b185417590541063b975a863b460b4976494b395b185b165b150b1b691b091b481)) = box27997_12_gram12_run0 := by decide +kernel

private def box27997_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram12_run0.bind (run row27997Orientation.signs 30 0x817671b561b587a58675617576b471b47154b7936573975376537590b7a875a885a787a563b4657487939753706295b165b1b6918691759075a88793))).map Grid.toRows)
private def box27997_12_gram12_run32 : Option (Grid 12) := box27997_12_gram12_run32Rows.map Grid.ofRows
private theorem box27997_12_gram12_run32_eq : (box27997_12_gram12_run0.bind (run row27997Orientation.signs 30 0x817671b561b587a58675617576b471b47154b7936573975376537590b7a875a885a787a563b4657487939753706295b165b1b6918691759075a88793)) = box27997_12_gram12_run32 := by decide +kernel

private theorem box27997_12_gram12_run : box27997_12_gram11_left.bind (run row27997Orientation.signs 62 0x817671b561b587a58675617576b471b47154b7936573975376537590b7a875a885a787a563b4657487939753706295b165b1b6918691759075a88793ba537653914395b1854153415041759075a865749764879394837653914354b185417590541063b975a863b460b4976494b395b185b165b150b1b691b091b481) = box27997_12_gram12_run32 :=
  run_from_eq row27997Orientation.signs 32 30 0x817671b561b587a58675617576b471b47154b7936573975376537590b7a875a885a787a563b4657487939753706295b165b1b6918691759075a88793ba537653914395b1854153415041759075a865749764879394837653914354b185417590541063b975a863b460b4976494b395b185b165b150b1b691b091b481 box27997_12_gram12_run0_eq (box27997_12_gram12_run32_eq)

def box27997_12_gram12 : Tree 12 := .close 62 0x817671b561b587a58675617576b471b47154b7936573975376537590b7a875a885a787a563b4657487939753706295b165b1b6918691759075a88793ba537653914395b1854153415041759075a865749764879394837653914354b185417590541063b975a863b460b4976494b395b185b165b150b1b691b091b481
private theorem box27997_12_gram12_checked : box27997_12_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27997_12_gram12_run (by decide +kernel)

private def box27997_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram11_right.bind (run row27997Orientation.signs 32 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674976487a3765395b185b165b154b1b691a691869165916391b091a09160915091a481b451854154b07590a9b8a4b8a3b8a1b591b595b150b1ba81b781b451b051))).map Grid.toRows)
private def box27997_12_gram13_run0 : Option (Grid 12) := box27997_12_gram13_run0Rows.map Grid.ofRows
private theorem box27997_12_gram13_run0_eq : (box27997_12_gram11_right.bind (run row27997Orientation.signs 32 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674976487a3765395b185b165b154b1b691a691869165916391b091a09160915091a481b451854154b07590a9b8a4b8a3b8a1b591b595b150b1ba81b781b451b051)) = box27997_12_gram13_run0 := by decide +kernel

private def box27997_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram13_run0.bind (run row27997Orientation.signs 32 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674))).map Grid.toRows)
private def box27997_12_gram13_run32 : Option (Grid 12) := box27997_12_gram13_run32Rows.map Grid.ofRows
private theorem box27997_12_gram13_run32_eq : (box27997_12_gram13_run0.bind (run row27997Orientation.signs 32 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674)) = box27997_12_gram13_run32 := by decide +kernel

private def box27997_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram13_run32.bind (run row27997Orientation.signs 29 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a09561849764))).map Grid.toRows)
private def box27997_12_gram13_run64 : Option (Grid 12) := box27997_12_gram13_run64Rows.map Grid.ofRows
private theorem box27997_12_gram13_run64_eq : (box27997_12_gram13_run32.bind (run row27997Orientation.signs 29 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a09561849764)) = box27997_12_gram13_run64 := by decide +kernel

private theorem box27997_12_gram13_run : box27997_12_gram11_right.bind (run row27997Orientation.signs 93 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674976487a3765395b185b165b154b1b691a691869165916391b091a09160915091a481b451854154b07590a9b8a4b8a3b8a1b591b595b150b1ba81b781b451b051) = box27997_12_gram13_run64 :=
  run_from_eq row27997Orientation.signs 32 61 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674976487a3765395b185b165b154b1b691a691869165916391b091a09160915091a481b451854154b07590a9b8a4b8a3b8a1b591b595b150b1ba81b781b451b051 box27997_12_gram13_run0_eq (run_from_eq row27997Orientation.signs 32 29 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674 box27997_12_gram13_run32_eq (box27997_12_gram13_run64_eq))

def box27997_12_gram13 : Tree 12 := .close 93 0x706576b460b4b6746574b074507475a36072706276b165b1b69160915471b7517541714071a9a9b8a3b875a870a885a7a1b597a5a0956184976487a3b7938793765365b186a1ba61a96175906340a9b8a3b875a897a5a1956184a67497648793978386a15091ba61a961b451854176b07590a4b8b7a860b4a674976487a3765395b185b165b154b1b691a691869165916391b091a09160915091a481b451854154b07590a9b8a4b8a3b8a1b591b595b150b1ba81b781b451b051
private theorem box27997_12_gram13_checked : box27997_12_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27997_12_gram13_run (by decide +kernel)

def box27997_12_gram11 : Tree 12 := .split 20 0x8793976485417640634054109783804360915091943087a384939083b043a3b898b3b493b083ba53 1 11 (97933716698868) box27997_12_gram12 box27997_12_gram13
private theorem box27997_12_gram11_checked : box27997_12_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27997_12_gram11_run box27997_12_gram11_left_eq box27997_12_gram11_right_eq box27997_12_gram12_checked box27997_12_gram13_checked

private def box27997_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram10_right.bind (run row27997Orientation.signs 9 0x54b06184b0538691509198b395b3b493b083))).map Grid.toRows)
private def box27997_12_gram14_run0 : Option (Grid 12) := box27997_12_gram14_run0Rows.map Grid.ofRows
private theorem box27997_12_gram14_run0_eq : (box27997_12_gram10_right.bind (run row27997Orientation.signs 9 0x54b06184b0538691509198b395b3b493b083)) = box27997_12_gram14_run0 := by decide +kernel

private theorem box27997_12_gram14_run : box27997_12_gram10_right.bind (run row27997Orientation.signs 9 0x54b06184b0538691509198b395b3b493b083) = box27997_12_gram14_run0 :=
  box27997_12_gram14_run0_eq

private def box27997_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram14_run0 0 0 1 11 (97933716698868) false).map Grid.toRows)
private def box27997_12_gram14_left : Option (Grid 12) := box27997_12_gram14_leftRows.map Grid.ofRows
private theorem box27997_12_gram14_left_eq : splitChild? row27997Orientation.signs box27997_12_gram14_run0 0 0 1 11 (97933716698868) false = box27997_12_gram14_left := by decide +kernel

private def box27997_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_12_gram14_run0 0 0 1 11 (97933716698868) true).map Grid.toRows)
private def box27997_12_gram14_right : Option (Grid 12) := box27997_12_gram14_rightRows.map Grid.ofRows
private theorem box27997_12_gram14_right_eq : splitChild? row27997Orientation.signs box27997_12_gram14_run0 0 0 1 11 (97933716698868) true = box27997_12_gram14_right := by decide +kernel

private def box27997_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram14_left.bind (run row27997Orientation.signs 2 0xb091b031))).map Grid.toRows)
private def box27997_12_gram15_run0 : Option (Grid 12) := box27997_12_gram15_run0Rows.map Grid.ofRows
private theorem box27997_12_gram15_run0_eq : (box27997_12_gram14_left.bind (run row27997Orientation.signs 2 0xb091b031)) = box27997_12_gram15_run0 := by decide +kernel

private theorem box27997_12_gram15_run : box27997_12_gram14_left.bind (run row27997Orientation.signs 2 0xb091b031) = box27997_12_gram15_run0 :=
  box27997_12_gram15_run0_eq

def box27997_12_gram15 : Tree 12 := .close 2 0xb091b031
private theorem box27997_12_gram15_checked : box27997_12_gram15.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27997_12_gram15_run (by decide +kernel)

private def box27997_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram14_right.bind (run row27997Orientation.signs 32 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a6749764876475637653b05365b1b691869165915091a961759085b963b9a4b863b46184a67494b395b185b1b691a6918691b091a481b4518541a9b8a1b591b554b1ba81b451))).map Grid.toRows)
private def box27997_12_gram16_run0 : Option (Grid 12) := box27997_12_gram16_run0Rows.map Grid.ofRows
private theorem box27997_12_gram16_run0_eq : (box27997_12_gram14_right.bind (run row27997Orientation.signs 32 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a6749764876475637653b05365b1b691869165915091a961759085b963b9a4b863b46184a67494b395b185b1b691a6918691b091a481b4518541a9b8a1b591b554b1ba81b451)) = box27997_12_gram16_run0 := by decide +kernel

private def box27997_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram16_run0.bind (run row27997Orientation.signs 32 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a67497648764))).map Grid.toRows)
private def box27997_12_gram16_run32 : Option (Grid 12) := box27997_12_gram16_run32Rows.map Grid.ofRows
private theorem box27997_12_gram16_run32_eq : (box27997_12_gram16_run0.bind (run row27997Orientation.signs 32 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a67497648764)) = box27997_12_gram16_run32 := by decide +kernel

private def box27997_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram16_run32.bind (run row27997Orientation.signs 18 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a8))).map Grid.toRows)
private def box27997_12_gram16_run64 : Option (Grid 12) := box27997_12_gram16_run64Rows.map Grid.ofRows
private theorem box27997_12_gram16_run64_eq : (box27997_12_gram16_run32.bind (run row27997Orientation.signs 18 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a8)) = box27997_12_gram16_run64 := by decide +kernel

private theorem box27997_12_gram16_run : box27997_12_gram14_right.bind (run row27997Orientation.signs 82 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a6749764876475637653b05365b1b691869165915091a961759085b963b9a4b863b46184a67494b395b185b1b691a6918691b091a481b4518541a9b8a1b591b554b1ba81b451) = box27997_12_gram16_run64 :=
  run_from_eq row27997Orientation.signs 32 50 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a6749764876475637653b05365b1b691869165915091a961759085b963b9a4b863b46184a67494b395b185b1b691a6918691b091a481b4518541a9b8a1b591b554b1ba81b451 box27997_12_gram16_run0_eq (run_from_eq row27997Orientation.signs 32 18 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a67497648764 box27997_12_gram16_run32_eq (box27997_12_gram16_run64_eq))

def box27997_12_gram16 : Tree 12 := .close 82 0xb651657075a885a761a7719697a587a5719576b471b470b4657475b3b7536072706275a887a576b470b460b4876476b3b75375a8b7a587a585b38793b0535341759097a575b3706254b1a96176b463b460b4b764b790b430b7a597a5b784a6749764876475637653b05365b1b691869165915091a961759085b963b9a4b863b46184a67494b395b185b1b691a6918691b091a481b4518541a9b8a1b591b554b1ba81b451
private theorem box27997_12_gram16_checked : box27997_12_gram16.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27997_12_gram16_run (by decide +kernel)

def box27997_12_gram14 : Tree 12 := .split 9 0x54b06184b0538691509198b395b3b493b083 1 11 (97933716698868) box27997_12_gram15 box27997_12_gram16
private theorem box27997_12_gram14_checked : box27997_12_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27997_12_gram14_run box27997_12_gram14_left_eq box27997_12_gram14_right_eq box27997_12_gram15_checked box27997_12_gram16_checked

def box27997_12_gram10 : Tree 12 := .split 11 0xa6b1a65165b16591b481b451541095b150b1b691b091 3 11 (-94839057151027) box27997_12_gram11 box27997_12_gram14
private theorem box27997_12_gram10_checked : box27997_12_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_12_gram10_run box27997_12_gram10_left_eq box27997_12_gram10_right_eq box27997_12_gram11_checked box27997_12_gram14_checked

private def box27997_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram9_right.bind (run row27997Orientation.signs 14 0xa174a48171a9976484938193a981a9319431a9b8a1b591b5b195ba81))).map Grid.toRows)
private def box27997_12_gram17_run0 : Option (Grid 12) := box27997_12_gram17_run0Rows.map Grid.ofRows
private theorem box27997_12_gram17_run0_eq : (box27997_12_gram9_right.bind (run row27997Orientation.signs 14 0xa174a48171a9976484938193a981a9319431a9b8a1b591b5b195ba81)) = box27997_12_gram17_run0 := by decide +kernel

private theorem box27997_12_gram17_run : box27997_12_gram9_right.bind (run row27997Orientation.signs 14 0xa174a48171a9976484938193a981a9319431a9b8a1b591b5b195ba81) = box27997_12_gram17_run0 :=
  box27997_12_gram17_run0_eq

def box27997_12_gram17 : Tree 12 := .close 14 0xa174a48171a9976484938193a981a9319431a9b8a1b591b5b195ba81
private theorem box27997_12_gram17_checked : box27997_12_gram17.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_12_gram17_run (by decide +kernel)

def box27997_12_gram9 : Tree 12 := .split 1 0x9783 1 11 (110623912893575) box27997_12_gram10 box27997_12_gram17
private theorem box27997_12_gram9_checked : box27997_12_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_12_gram9_run box27997_12_gram9_left_eq box27997_12_gram9_right_eq box27997_12_gram10_checked box27997_12_gram17_checked

private def box27997_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_12_gram8_right.bind (run row27997Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27997_12_gram18_run0 : Option (Grid 12) := box27997_12_gram18_run0Rows.map Grid.ofRows
private theorem box27997_12_gram18_run0_eq : (box27997_12_gram8_right.bind (run row27997Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3)) = box27997_12_gram18_run0 := by decide +kernel

private theorem box27997_12_gram18_run : box27997_12_gram8_right.bind (run row27997Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3) = box27997_12_gram18_run0 :=
  box27997_12_gram18_run0_eq

def box27997_12_gram18 : Tree 12 := .close 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3
private theorem box27997_12_gram18_checked : box27997_12_gram18.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_12_gram18_run (by decide +kernel)

def box27997_12_gram8 : Tree 12 := .split 3 0xa1b5ba81b051 3 11 (-72088758595504) box27997_12_gram9 box27997_12_gram18
private theorem box27997_12_gram8_checked : box27997_12_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_12_gram8_run box27997_12_gram8_left_eq box27997_12_gram8_right_eq box27997_12_gram9_checked box27997_12_gram18_checked

def box27997_12_gram6 : Tree 12 := .split 0 0x0 1 11 (85243520504161) box27997_12_gram7 box27997_12_gram8
private theorem box27997_12_gram6_checked : box27997_12_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_12_gram6_run box27997_12_gram6_left_eq box27997_12_gram6_right_eq box27997_12_gram7_checked box27997_12_gram8_checked

def box27997_12_gram0 : Tree 12 := .split 7 0x9764a08370328691327086407640 3 11 (-117589355706549) box27997_12_gram1 box27997_12_gram6
private theorem box27997_12_gram0_checked : box27997_12_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_12_start = true :=
  Tree.checkToFrom_split_eq box27997_12_gram0_run box27997_12_gram0_left_eq box27997_12_gram0_right_eq box27997_12_gram1_checked box27997_12_gram6_checked

def box27997_12 : CoherenceTree 12 := .box box27997_12_gram0

theorem box27997_12_checked : box27997_12.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27997_12_gram0)
    box27997_12_start_eq box27997_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
