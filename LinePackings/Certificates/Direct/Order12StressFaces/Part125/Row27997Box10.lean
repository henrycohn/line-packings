module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27997_10_start : Option (Grid 12) := box27997_10_startRows.map Grid.ofRows
private theorem box27997_10_start_eq : (some (angleStart row27997Pattern row27997Cuts (207482242207841, 207851678114774))) = box27997_10_start := by decide +kernel

private def box27997_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_start.bind (run row27997Orientation.signs 8 0x63409764703286916391609186407640))).map Grid.toRows)
private def box27997_10_gram0_run0 : Option (Grid 12) := box27997_10_gram0_run0Rows.map Grid.ofRows
private theorem box27997_10_gram0_run0_eq : (box27997_10_start.bind (run row27997Orientation.signs 8 0x63409764703286916391609186407640)) = box27997_10_gram0_run0 := by decide +kernel

private theorem box27997_10_gram0_run : box27997_10_start.bind (run row27997Orientation.signs 8 0x63409764703286916391609186407640) = box27997_10_gram0_run0 :=
  box27997_10_gram0_run0_eq

private def box27997_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram0_run0 0 0 3 11 (-116128698489512) false).map Grid.toRows)
private def box27997_10_gram0_left : Option (Grid 12) := box27997_10_gram0_leftRows.map Grid.ofRows
private theorem box27997_10_gram0_left_eq : splitChild? row27997Orientation.signs box27997_10_gram0_run0 0 0 3 11 (-116128698489512) false = box27997_10_gram0_left := by decide +kernel

private def box27997_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram0_run0 0 0 3 11 (-116128698489512) true).map Grid.toRows)
private def box27997_10_gram0_right : Option (Grid 12) := box27997_10_gram0_rightRows.map Grid.ofRows
private theorem box27997_10_gram0_right_eq : splitChild? row27997Orientation.signs box27997_10_gram0_run0 0 0 3 11 (-116128698489512) true = box27997_10_gram0_right := by decide +kernel

private def box27997_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53))).map Grid.toRows)
private def box27997_10_gram1_run0 : Option (Grid 12) := box27997_10_gram1_run0Rows.map Grid.ofRows
private theorem box27997_10_gram1_run0_eq : (box27997_10_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53)) = box27997_10_gram1_run0 := by decide +kernel

private theorem box27997_10_gram1_run : box27997_10_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53) = box27997_10_gram1_run0 :=
  box27997_10_gram1_run0_eq

private def box27997_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram1_run0 0 0 1 11 (79053157013112) false).map Grid.toRows)
private def box27997_10_gram1_left : Option (Grid 12) := box27997_10_gram1_leftRows.map Grid.ofRows
private theorem box27997_10_gram1_left_eq : splitChild? row27997Orientation.signs box27997_10_gram1_run0 0 0 1 11 (79053157013112) false = box27997_10_gram1_left := by decide +kernel

private def box27997_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram1_run0 0 0 1 11 (79053157013112) true).map Grid.toRows)
private def box27997_10_gram1_right : Option (Grid 12) := box27997_10_gram1_rightRows.map Grid.ofRows
private theorem box27997_10_gram1_right_eq : splitChild? row27997Orientation.signs box27997_10_gram1_run0 0 0 1 11 (79053157013112) true = box27997_10_gram1_right := by decide +kernel

private def box27997_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram1_left.bind (run row27997Orientation.signs 20 0x90649483607276b1b691b7907140941070b9b7a8b098b784b0848793849397839183908398b1b091))).map Grid.toRows)
private def box27997_10_gram2_run0 : Option (Grid 12) := box27997_10_gram2_run0Rows.map Grid.ofRows
private theorem box27997_10_gram2_run0_eq : (box27997_10_gram1_left.bind (run row27997Orientation.signs 20 0x90649483607276b1b691b7907140941070b9b7a8b098b784b0848793849397839183908398b1b091)) = box27997_10_gram2_run0 := by decide +kernel

private theorem box27997_10_gram2_run : box27997_10_gram1_left.bind (run row27997Orientation.signs 20 0x90649483607276b1b691b7907140941070b9b7a8b098b784b0848793849397839183908398b1b091) = box27997_10_gram2_run0 :=
  box27997_10_gram2_run0_eq

def box27997_10_gram2 : Tree 12 := .close 20 0x90649483607276b1b691b7907140941070b9b7a8b098b784b0848793849397839183908398b1b091
private theorem box27997_10_gram2_checked : box27997_10_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_10_gram2_run (by decide +kernel)

private def box27997_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381))).map Grid.toRows)
private def box27997_10_gram3_run0 : Option (Grid 12) := box27997_10_gram3_run0Rows.map Grid.ofRows
private theorem box27997_10_gram3_run0_eq : (box27997_10_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381)) = box27997_10_gram3_run0 := by decide +kernel

private theorem box27997_10_gram3_run : box27997_10_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381) = box27997_10_gram3_run0 :=
  box27997_10_gram3_run0_eq

private def box27997_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram3_run0 0 0 3 11 (-148049138381603) false).map Grid.toRows)
private def box27997_10_gram3_left : Option (Grid 12) := box27997_10_gram3_leftRows.map Grid.ofRows
private theorem box27997_10_gram3_left_eq : splitChild? row27997Orientation.signs box27997_10_gram3_run0 0 0 3 11 (-148049138381603) false = box27997_10_gram3_left := by decide +kernel

private def box27997_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram3_run0 0 0 3 11 (-148049138381603) true).map Grid.toRows)
private def box27997_10_gram3_right : Option (Grid 12) := box27997_10_gram3_rightRows.map Grid.ofRows
private theorem box27997_10_gram3_right_eq : splitChild? row27997Orientation.signs box27997_10_gram3_run0 0 0 3 11 (-148049138381603) true = box27997_10_gram3_right := by decide +kernel

private def box27997_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_10_gram4_run0 : Option (Grid 12) := box27997_10_gram4_run0Rows.map Grid.ofRows
private theorem box27997_10_gram4_run0_eq : (box27997_10_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_10_gram4_run0 := by decide +kernel

private theorem box27997_10_gram4_run : box27997_10_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_10_gram4_run0 :=
  box27997_10_gram4_run0_eq

def box27997_10_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_10_gram4_checked : box27997_10_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_10_gram4_run (by decide +kernel)

private def box27997_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram3_right.bind (run row27997Orientation.signs 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083))).map Grid.toRows)
private def box27997_10_gram5_run0 : Option (Grid 12) := box27997_10_gram5_run0Rows.map Grid.ofRows
private theorem box27997_10_gram5_run0_eq : (box27997_10_gram3_right.bind (run row27997Orientation.signs 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083)) = box27997_10_gram5_run0 := by decide +kernel

private theorem box27997_10_gram5_run : box27997_10_gram3_right.bind (run row27997Orientation.signs 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083) = box27997_10_gram5_run0 :=
  box27997_10_gram5_run0_eq

def box27997_10_gram5 : Tree 12 := .close 20 0xb3979764b7939483769197b0b7909430b7a8b78497648793978391839083b043948198b3b493b083
private theorem box27997_10_gram5_checked : box27997_10_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_10_gram5_run (by decide +kernel)

def box27997_10_gram3 : Tree 12 := .split 3 0x87a3a3b8b381 3 11 (-148049138381603) box27997_10_gram4 box27997_10_gram5
private theorem box27997_10_gram3_checked : box27997_10_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_10_gram3_run box27997_10_gram3_left_eq box27997_10_gram3_right_eq box27997_10_gram4_checked box27997_10_gram5_checked

def box27997_10_gram1 : Tree 12 := .split 4 0x87a3a3b8b493ba53 1 11 (79053157013112) box27997_10_gram2 box27997_10_gram3
private theorem box27997_10_gram1_checked : box27997_10_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_10_gram1_run box27997_10_gram1_left_eq box27997_10_gram1_right_eq box27997_10_gram2_checked box27997_10_gram3_checked

private theorem box27997_10_gram6_run : box27997_10_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_10_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_10_gram0_right

private def box27997_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram0_right 0 0 1 11 (84083465432441) false).map Grid.toRows)
private def box27997_10_gram6_left : Option (Grid 12) := box27997_10_gram6_leftRows.map Grid.ofRows
private theorem box27997_10_gram6_left_eq : splitChild? row27997Orientation.signs box27997_10_gram0_right 0 0 1 11 (84083465432441) false = box27997_10_gram6_left := by decide +kernel

private def box27997_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram0_right 0 0 1 11 (84083465432441) true).map Grid.toRows)
private def box27997_10_gram6_right : Option (Grid 12) := box27997_10_gram6_rightRows.map Grid.ofRows
private theorem box27997_10_gram6_right_eq : splitChild? row27997Orientation.signs box27997_10_gram0_right 0 0 1 11 (84083465432441) true = box27997_10_gram6_right := by decide +kernel

private def box27997_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram6_left.bind (run row27997Orientation.signs 32 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b7846184976498b3879394839183ba53b143b04395b150b1b6918691b0916091b481b4908230b1309410b398618484938193b09397839183908398b186b1b691b091))).map Grid.toRows)
private def box27997_10_gram7_run0 : Option (Grid 12) := box27997_10_gram7_run0Rows.map Grid.ofRows
private theorem box27997_10_gram7_run0_eq : (box27997_10_gram6_left.bind (run row27997Orientation.signs 32 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b7846184976498b3879394839183ba53b143b04395b150b1b6918691b0916091b481b4908230b1309410b398618484938193b09397839183908398b186b1b691b091)) = box27997_10_gram7_run0 := by decide +kernel

private def box27997_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram7_run0.bind (run row27997Orientation.signs 32 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b784))).map Grid.toRows)
private def box27997_10_gram7_run32 : Option (Grid 12) := box27997_10_gram7_run32Rows.map Grid.ofRows
private theorem box27997_10_gram7_run32_eq : (box27997_10_gram7_run0.bind (run row27997Orientation.signs 32 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b784)) = box27997_10_gram7_run32 := by decide +kernel

private def box27997_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram7_run32.bind (run row27997Orientation.signs 8 0x86a5a6b3657375637653ba72a672ba32))).map Grid.toRows)
private def box27997_10_gram7_run64 : Option (Grid 12) := box27997_10_gram7_run64Rows.map Grid.ofRows
private theorem box27997_10_gram7_run64_eq : (box27997_10_gram7_run32.bind (run row27997Orientation.signs 8 0x86a5a6b3657375637653ba72a672ba32)) = box27997_10_gram7_run64 := by decide +kernel

private theorem box27997_10_gram7_run : box27997_10_gram6_left.bind (run row27997Orientation.signs 72 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b7846184976498b3879394839183ba53b143b04395b150b1b6918691b0916091b481b4908230b1309410b398618484938193b09397839183908398b186b1b691b091) = box27997_10_gram7_run64 :=
  run_from_eq row27997Orientation.signs 32 40 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b7846184976498b3879394839183ba53b143b04395b150b1b6918691b0916091b481b4908230b1309410b398618484938193b09397839183908398b186b1b691b091 box27997_10_gram7_run0_eq (run_from_eq row27997Orientation.signs 32 8 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b784 box27997_10_gram7_run32_eq (box27997_10_gram7_run64_eq))

def box27997_10_gram7 : Tree 12 := .close 72 0x86a5a6b3657375637653ba72a672ba3285b165b1b69186916591b291a291b28192618261854176b054b032b091b0b790b6906590b29021909260b130b31063b9a9b8a3b8b7a8b398a1b563b460b4b7846184976498b3879394839183ba53b143b04395b150b1b6918691b0916091b481b4908230b1309410b398618484938193b09397839183908398b186b1b691b091
private theorem box27997_10_gram7_checked : box27997_10_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_10_gram7_run (by decide +kernel)

private def box27997_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram6_right.bind (run row27997Orientation.signs 5 0xb19595b1a1b5b195ba81))).map Grid.toRows)
private def box27997_10_gram8_run0 : Option (Grid 12) := box27997_10_gram8_run0Rows.map Grid.ofRows
private theorem box27997_10_gram8_run0_eq : (box27997_10_gram6_right.bind (run row27997Orientation.signs 5 0xb19595b1a1b5b195ba81)) = box27997_10_gram8_run0 := by decide +kernel

private theorem box27997_10_gram8_run : box27997_10_gram6_right.bind (run row27997Orientation.signs 5 0xb19595b1a1b5b195ba81) = box27997_10_gram8_run0 :=
  box27997_10_gram8_run0_eq

private def box27997_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram8_run0 0 0 3 11 (-70267208676881) false).map Grid.toRows)
private def box27997_10_gram8_left : Option (Grid 12) := box27997_10_gram8_leftRows.map Grid.ofRows
private theorem box27997_10_gram8_left_eq : splitChild? row27997Orientation.signs box27997_10_gram8_run0 0 0 3 11 (-70267208676881) false = box27997_10_gram8_left := by decide +kernel

private def box27997_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram8_run0 0 0 3 11 (-70267208676881) true).map Grid.toRows)
private def box27997_10_gram8_right : Option (Grid 12) := box27997_10_gram8_rightRows.map Grid.ofRows
private theorem box27997_10_gram8_right_eq : splitChild? row27997Orientation.signs box27997_10_gram8_run0 0 0 3 11 (-70267208676881) true = box27997_10_gram8_right := by decide +kernel

private theorem box27997_10_gram9_run : box27997_10_gram8_left.bind (run row27997Orientation.signs 0 0x0) = box27997_10_gram8_left :=
  run_from_zero row27997Orientation.signs 0 box27997_10_gram8_left

private def box27997_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram8_left 0 0 1 11 (110310108990419) false).map Grid.toRows)
private def box27997_10_gram9_left : Option (Grid 12) := box27997_10_gram9_leftRows.map Grid.ofRows
private theorem box27997_10_gram9_left_eq : splitChild? row27997Orientation.signs box27997_10_gram8_left 0 0 1 11 (110310108990419) false = box27997_10_gram9_left := by decide +kernel

private def box27997_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram8_left 0 0 1 11 (110310108990419) true).map Grid.toRows)
private def box27997_10_gram9_right : Option (Grid 12) := box27997_10_gram9_rightRows.map Grid.ofRows
private theorem box27997_10_gram9_right_eq : splitChild? row27997Orientation.signs box27997_10_gram8_left 0 0 1 11 (110310108990419) true = box27997_10_gram9_right := by decide +kernel

private def box27997_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram9_left.bind (run row27997Orientation.signs 10 0xa6b1a65165b16591b481b451549395b1b691b091))).map Grid.toRows)
private def box27997_10_gram10_run0 : Option (Grid 12) := box27997_10_gram10_run0Rows.map Grid.ofRows
private theorem box27997_10_gram10_run0_eq : (box27997_10_gram9_left.bind (run row27997Orientation.signs 10 0xa6b1a65165b16591b481b451549395b1b691b091)) = box27997_10_gram10_run0 := by decide +kernel

private theorem box27997_10_gram10_run : box27997_10_gram9_left.bind (run row27997Orientation.signs 10 0xa6b1a65165b16591b481b451549395b1b691b091) = box27997_10_gram10_run0 :=
  box27997_10_gram10_run0_eq

private def box27997_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram10_run0 0 0 3 11 (-93197953583197) false).map Grid.toRows)
private def box27997_10_gram10_left : Option (Grid 12) := box27997_10_gram10_leftRows.map Grid.ofRows
private theorem box27997_10_gram10_left_eq : splitChild? row27997Orientation.signs box27997_10_gram10_run0 0 0 3 11 (-93197953583197) false = box27997_10_gram10_left := by decide +kernel

private def box27997_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram10_run0 0 0 3 11 (-93197953583197) true).map Grid.toRows)
private def box27997_10_gram10_right : Option (Grid 12) := box27997_10_gram10_rightRows.map Grid.ofRows
private theorem box27997_10_gram10_right_eq : splitChild? row27997Orientation.signs box27997_10_gram10_run0 0 0 3 11 (-93197953583197) true = box27997_10_gram10_right := by decide +kernel

private def box27997_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram10_left.bind (run row27997Orientation.signs 21 0xb7a8b78487939764854154b0764063409783b09160915091943087a384939083a3b898b3b493b083ba53))).map Grid.toRows)
private def box27997_10_gram11_run0 : Option (Grid 12) := box27997_10_gram11_run0Rows.map Grid.ofRows
private theorem box27997_10_gram11_run0_eq : (box27997_10_gram10_left.bind (run row27997Orientation.signs 21 0xb7a8b78487939764854154b0764063409783b09160915091943087a384939083a3b898b3b493b083ba53)) = box27997_10_gram11_run0 := by decide +kernel

private theorem box27997_10_gram11_run : box27997_10_gram10_left.bind (run row27997Orientation.signs 21 0xb7a8b78487939764854154b0764063409783b09160915091943087a384939083a3b898b3b493b083ba53) = box27997_10_gram11_run0 :=
  box27997_10_gram11_run0_eq

private def box27997_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram11_run0 0 0 1 11 (97196787211430) false).map Grid.toRows)
private def box27997_10_gram11_left : Option (Grid 12) := box27997_10_gram11_leftRows.map Grid.ofRows
private theorem box27997_10_gram11_left_eq : splitChild? row27997Orientation.signs box27997_10_gram11_run0 0 0 1 11 (97196787211430) false = box27997_10_gram11_left := by decide +kernel

private def box27997_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram11_run0 0 0 1 11 (97196787211430) true).map Grid.toRows)
private def box27997_10_gram11_right : Option (Grid 12) := box27997_10_gram11_rightRows.map Grid.ofRows
private theorem box27997_10_gram11_right_eq : splitChild? row27997Orientation.signs box27997_10_gram11_run0 0 0 1 11 (97196787211430) true = box27997_10_gram11_right := by decide +kernel

private def box27997_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram11_left.bind (run row27997Orientation.signs 32 0xb75075a885a787a5b764879375639753765370628541534150417590764063b975a863b460b46574976476b394b3759395b185b165b154b150b1b691b091b481))).map Grid.toRows)
private def box27997_10_gram12_run0 : Option (Grid 12) := box27997_10_gram12_run0Rows.map Grid.ofRows
private theorem box27997_10_gram12_run0_eq : (box27997_10_gram11_left.bind (run row27997Orientation.signs 32 0xb75075a885a787a5b764879375639753765370628541534150417590764063b975a863b460b46574976476b394b3759395b185b165b154b150b1b691b091b481)) = box27997_10_gram12_run0 := by decide +kernel

private theorem box27997_10_gram12_run : box27997_10_gram11_left.bind (run row27997Orientation.signs 32 0xb75075a885a787a5b764879375639753765370628541534150417590764063b975a863b460b46574976476b394b3759395b185b165b154b150b1b691b091b481) = box27997_10_gram12_run0 :=
  box27997_10_gram12_run0_eq

def box27997_10_gram12 : Tree 12 := .close 32 0xb75075a885a787a5b764879375639753765370628541534150417590764063b975a863b460b46574976476b394b3759395b185b165b154b150b1b691b091b481
private theorem box27997_10_gram12_checked : box27997_10_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27997_10_gram12_run (by decide +kernel)

private def box27997_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram11_right.bind (run row27997Orientation.signs 32 0x754175a971a9a9b875a8a1b59764879397537653ba61a961759075a863b4a674976487a3765395b165b1b691a691a48185415341a9b8a4b8a3b8a1b591b585b154b1ba81b451))).map Grid.toRows)
private def box27997_10_gram13_run0 : Option (Grid 12) := box27997_10_gram13_run0Rows.map Grid.ofRows
private theorem box27997_10_gram13_run0_eq : (box27997_10_gram11_right.bind (run row27997Orientation.signs 32 0x754175a971a9a9b875a8a1b59764879397537653ba61a961759075a863b4a674976487a3765395b165b1b691a691a48185415341a9b8a4b8a3b8a1b591b585b154b1ba81b451)) = box27997_10_gram13_run0 := by decide +kernel

private def box27997_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram13_run0.bind (run row27997Orientation.signs 3 0x754175a971a9))).map Grid.toRows)
private def box27997_10_gram13_run32 : Option (Grid 12) := box27997_10_gram13_run32Rows.map Grid.ofRows
private theorem box27997_10_gram13_run32_eq : (box27997_10_gram13_run0.bind (run row27997Orientation.signs 3 0x754175a971a9)) = box27997_10_gram13_run32 := by decide +kernel

private theorem box27997_10_gram13_run : box27997_10_gram11_right.bind (run row27997Orientation.signs 35 0x754175a971a9a9b875a8a1b59764879397537653ba61a961759075a863b4a674976487a3765395b165b1b691a691a48185415341a9b8a4b8a3b8a1b591b585b154b1ba81b451) = box27997_10_gram13_run32 :=
  run_from_eq row27997Orientation.signs 32 3 0x754175a971a9a9b875a8a1b59764879397537653ba61a961759075a863b4a674976487a3765395b165b1b691a691a48185415341a9b8a4b8a3b8a1b591b585b154b1ba81b451 box27997_10_gram13_run0_eq (box27997_10_gram13_run32_eq)

def box27997_10_gram13 : Tree 12 := .close 35 0x754175a971a9a9b875a8a1b59764879397537653ba61a961759075a863b4a674976487a3765395b165b1b691a691a48185415341a9b8a4b8a3b8a1b591b585b154b1ba81b451
private theorem box27997_10_gram13_checked : box27997_10_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box27997_10_gram13_run (by decide +kernel)

def box27997_10_gram11 : Tree 12 := .split 21 0xb7a8b78487939764854154b0764063409783b09160915091943087a384939083a3b898b3b493b083ba53 1 11 (97196787211430) box27997_10_gram12 box27997_10_gram13
private theorem box27997_10_gram11_checked : box27997_10_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27997_10_gram11_run box27997_10_gram11_left_eq box27997_10_gram11_right_eq box27997_10_gram12_checked box27997_10_gram13_checked

private def box27997_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram10_right.bind (run row27997Orientation.signs 12 0x659185416184869154b06184b0538691509198b3b493b043))).map Grid.toRows)
private def box27997_10_gram14_run0 : Option (Grid 12) := box27997_10_gram14_run0Rows.map Grid.ofRows
private theorem box27997_10_gram14_run0_eq : (box27997_10_gram10_right.bind (run row27997Orientation.signs 12 0x659185416184869154b06184b0538691509198b3b493b043)) = box27997_10_gram14_run0 := by decide +kernel

private theorem box27997_10_gram14_run : box27997_10_gram10_right.bind (run row27997Orientation.signs 12 0x659185416184869154b06184b0538691509198b3b493b043) = box27997_10_gram14_run0 :=
  box27997_10_gram14_run0_eq

private def box27997_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram14_run0 0 0 1 11 (97196787211430) false).map Grid.toRows)
private def box27997_10_gram14_left : Option (Grid 12) := box27997_10_gram14_leftRows.map Grid.ofRows
private theorem box27997_10_gram14_left_eq : splitChild? row27997Orientation.signs box27997_10_gram14_run0 0 0 1 11 (97196787211430) false = box27997_10_gram14_left := by decide +kernel

private def box27997_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_10_gram14_run0 0 0 1 11 (97196787211430) true).map Grid.toRows)
private def box27997_10_gram14_right : Option (Grid 12) := box27997_10_gram14_rightRows.map Grid.ofRows
private theorem box27997_10_gram14_right_eq : splitChild? row27997Orientation.signs box27997_10_gram14_run0 0 0 1 11 (97196787211430) true = box27997_10_gram14_right := by decide +kernel

private def box27997_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram14_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_10_gram15_run0 : Option (Grid 12) := box27997_10_gram15_run0Rows.map Grid.ofRows
private theorem box27997_10_gram15_run0_eq : (box27997_10_gram14_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_10_gram15_run0 := by decide +kernel

private theorem box27997_10_gram15_run : box27997_10_gram14_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_10_gram15_run0 :=
  box27997_10_gram15_run0_eq

def box27997_10_gram15 : Tree 12 := .close 1 0xb031
private theorem box27997_10_gram15_checked : box27997_10_gram15.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27997_10_gram15_run (by decide +kernel)

private def box27997_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram14_right.bind (run row27997Orientation.signs 32 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b460b461846574876485b375637653b053914395b165b150b1b6918691b0915341759063b991b563b4976494b37653b05395b185b165b154b150b1b691ba81b451))).map Grid.toRows)
private def box27997_10_gram16_run0 : Option (Grid 12) := box27997_10_gram16_run0Rows.map Grid.ofRows
private theorem box27997_10_gram16_run0_eq : (box27997_10_gram14_right.bind (run row27997Orientation.signs 32 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b460b461846574876485b375637653b053914395b165b150b1b6918691b0915341759063b991b563b4976494b37653b05395b185b165b154b150b1b691ba81b451)) = box27997_10_gram16_run0 := by decide +kernel

private def box27997_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram16_run0.bind (run row27997Orientation.signs 32 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b4))).map Grid.toRows)
private def box27997_10_gram16_run32 : Option (Grid 12) := box27997_10_gram16_run32Rows.map Grid.ofRows
private theorem box27997_10_gram16_run32_eq : (box27997_10_gram16_run0.bind (run row27997Orientation.signs 32 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b4)) = box27997_10_gram16_run32 := by decide +kernel

private def box27997_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram16_run32.bind (run row27997Orientation.signs 5 0xb07676b470b460b4b674))).map Grid.toRows)
private def box27997_10_gram16_run64 : Option (Grid 12) := box27997_10_gram16_run64Rows.map Grid.ofRows
private theorem box27997_10_gram16_run64_eq : (box27997_10_gram16_run32.bind (run row27997Orientation.signs 5 0xb07676b470b460b4b674)) = box27997_10_gram16_run64 := by decide +kernel

private theorem box27997_10_gram16_run : box27997_10_gram14_right.bind (run row27997Orientation.signs 69 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b460b461846574876485b375637653b053914395b165b150b1b6918691b0915341759063b991b563b4976494b37653b05395b185b165b154b150b1b691ba81b451) = box27997_10_gram16_run64 :=
  run_from_eq row27997Orientation.signs 32 37 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b460b461846574876485b375637653b053914395b165b150b1b6918691b0915341759063b991b563b4976494b37653b05395b185b165b154b150b1b691ba81b451 box27997_10_gram16_run0_eq (run_from_eq row27997Orientation.signs 32 5 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b4 box27997_10_gram16_run32_eq (box27997_10_gram16_run64_eq))

def box27997_10_gram16 : Tree 12 := .close 69 0xb07676b470b460b4b674b074b7537062534176b07590b750b43075a887a560b49764876475b3b7637653b053706265b154b1b6918691b09160915091b78195b0b43085b963b9b7a563b460b461846574876485b375637653b053914395b165b150b1b6918691b0915341759063b991b563b4976494b37653b05395b185b165b154b150b1b691ba81b451
private theorem box27997_10_gram16_checked : box27997_10_gram16.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27997_10_gram16_run (by decide +kernel)

def box27997_10_gram14 : Tree 12 := .split 12 0x659185416184869154b06184b0538691509198b3b493b043 1 11 (97196787211430) box27997_10_gram15 box27997_10_gram16
private theorem box27997_10_gram14_checked : box27997_10_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27997_10_gram14_run box27997_10_gram14_left_eq box27997_10_gram14_right_eq box27997_10_gram15_checked box27997_10_gram16_checked

def box27997_10_gram10 : Tree 12 := .split 10 0xa6b1a65165b16591b481b451549395b1b691b091 3 11 (-93197953583197) box27997_10_gram11 box27997_10_gram14
private theorem box27997_10_gram10_checked : box27997_10_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_10_gram10_run box27997_10_gram10_left_eq box27997_10_gram10_right_eq box27997_10_gram11_checked box27997_10_gram14_checked

private def box27997_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram9_right.bind (run row27997Orientation.signs 19 0xa174a48171a997648493765365b1b69165916391a981a9319431a9b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_10_gram17_run0 : Option (Grid 12) := box27997_10_gram17_run0Rows.map Grid.ofRows
private theorem box27997_10_gram17_run0_eq : (box27997_10_gram9_right.bind (run row27997Orientation.signs 19 0xa174a48171a997648493765365b1b69165916391a981a9319431a9b8a1b591b5b19595b1ba81)) = box27997_10_gram17_run0 := by decide +kernel

private theorem box27997_10_gram17_run : box27997_10_gram9_right.bind (run row27997Orientation.signs 19 0xa174a48171a997648493765365b1b69165916391a981a9319431a9b8a1b591b5b19595b1ba81) = box27997_10_gram17_run0 :=
  box27997_10_gram17_run0_eq

def box27997_10_gram17 : Tree 12 := .close 19 0xa174a48171a997648493765365b1b69165916391a981a9319431a9b8a1b591b5b19595b1ba81
private theorem box27997_10_gram17_checked : box27997_10_gram17.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_10_gram17_run (by decide +kernel)

def box27997_10_gram9 : Tree 12 := .split 0 0x0 1 11 (110310108990419) box27997_10_gram10 box27997_10_gram17
private theorem box27997_10_gram9_checked : box27997_10_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_10_gram9_run box27997_10_gram9_left_eq box27997_10_gram9_right_eq box27997_10_gram10_checked box27997_10_gram17_checked

private def box27997_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram8_right.bind (run row27997Orientation.signs 32 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691a2916091926121907640a9b8b39898b3b08392612190b398618498b38691609192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093))).map Grid.toRows)
private def box27997_10_gram18_run0 : Option (Grid 12) := box27997_10_gram18_run0Rows.map Grid.ofRows
private theorem box27997_10_gram18_run0_eq : (box27997_10_gram8_right.bind (run row27997Orientation.signs 32 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691a2916091926121907640a9b8b39898b3b08392612190b398618498b38691609192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093)) = box27997_10_gram18_run0 := by decide +kernel

private def box27997_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram18_run0.bind (run row27997Orientation.signs 32 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691))).map Grid.toRows)
private def box27997_10_gram18_run32 : Option (Grid 12) := box27997_10_gram18_run32Rows.map Grid.ofRows
private theorem box27997_10_gram18_run32_eq : (box27997_10_gram18_run0.bind (run row27997Orientation.signs 32 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691)) = box27997_10_gram18_run32 := by decide +kernel

private def box27997_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_10_gram18_run32.bind (run row27997Orientation.signs 16 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186))).map Grid.toRows)
private def box27997_10_gram18_run64 : Option (Grid 12) := box27997_10_gram18_run64Rows.map Grid.ofRows
private theorem box27997_10_gram18_run64_eq : (box27997_10_gram18_run32.bind (run row27997Orientation.signs 16 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186)) = box27997_10_gram18_run64 := by decide +kernel

private theorem box27997_10_gram18_run : box27997_10_gram8_right.bind (run row27997Orientation.signs 80 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691a2916091926121907640a9b8b39898b3b08392612190b398618498b38691609192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093) = box27997_10_gram18_run64 :=
  run_from_eq row27997Orientation.signs 32 48 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691a2916091926121907640a9b8b39898b3b08392612190b398618498b38691609192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093 box27997_10_gram18_run0_eq (run_from_eq row27997Orientation.signs 32 16 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691 box27997_10_gram18_run32_eq (box27997_10_gram18_run64_eq))

def box27997_10_gram18 : Tree 12 := .close 80 0xa186a19595b3a6727642a691a291a961926195b02140a9b8b39842a7a486a186a1b5618498b3b053a67250b1a6918691a291ba81926142902190b398b198a186b19598b3a672a261926195b021907640b398618498b3b083a67250b1a6918691a2916091926121907640a9b8b39898b3b08392612190b398618498b38691609192612160b398618498b386916091a698b398618498b38691a9b8b39898b3b093
private theorem box27997_10_gram18_checked : box27997_10_gram18.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_10_gram18_run (by decide +kernel)

def box27997_10_gram8 : Tree 12 := .split 5 0xb19595b1a1b5b195ba81 3 11 (-70267208676881) box27997_10_gram9 box27997_10_gram18
private theorem box27997_10_gram8_checked : box27997_10_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_10_gram8_run box27997_10_gram8_left_eq box27997_10_gram8_right_eq box27997_10_gram9_checked box27997_10_gram18_checked

def box27997_10_gram6 : Tree 12 := .split 0 0x0 1 11 (84083465432441) box27997_10_gram7 box27997_10_gram8
private theorem box27997_10_gram6_checked : box27997_10_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_10_gram6_run box27997_10_gram6_left_eq box27997_10_gram6_right_eq box27997_10_gram7_checked box27997_10_gram8_checked

def box27997_10_gram0 : Tree 12 := .split 8 0x63409764703286916391609186407640 3 11 (-116128698489512) box27997_10_gram1 box27997_10_gram6
private theorem box27997_10_gram0_checked : box27997_10_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_10_start = true :=
  Tree.checkToFrom_split_eq box27997_10_gram0_run box27997_10_gram0_left_eq box27997_10_gram0_right_eq box27997_10_gram1_checked box27997_10_gram6_checked

def box27997_10 : CoherenceTree 12 := .box box27997_10_gram0

theorem box27997_10_checked : box27997_10.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27997_10_gram0)
    box27997_10_start_eq box27997_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
