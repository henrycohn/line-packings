module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29512_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box29512_1_start : Option (Grid 12) := box29512_1_startRows.map Grid.ofRows
private theorem box29512_1_start_eq : (some (angleStart row29512Pattern row29512Cuts (204157319045446, 204526754952379))) = box29512_1_start := by decide +kernel

private def box29512_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_start.bind (run row29512Orientation.signs 11 0xa740632054a3a1539743a04342703270734071407310))).map Grid.toRows)
private def box29512_1_gram0_run0 : Option (Grid 12) := box29512_1_gram0_run0Rows.map Grid.ofRows
private theorem box29512_1_gram0_run0_eq : (box29512_1_start.bind (run row29512Orientation.signs 11 0xa740632054a3a1539743a04342703270734071407310)) = box29512_1_gram0_run0 := by decide +kernel

private theorem box29512_1_gram0_run : box29512_1_start.bind (run row29512Orientation.signs 11 0xa740632054a3a1539743a04342703270734071407310) = box29512_1_gram0_run0 :=
  box29512_1_gram0_run0_eq

private def box29512_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram0_run0 0 0 4 8 (-109603744591010) false).map Grid.toRows)
private def box29512_1_gram0_left : Option (Grid 12) := box29512_1_gram0_leftRows.map Grid.ofRows
private theorem box29512_1_gram0_left_eq : splitChild? row29512Orientation.signs box29512_1_gram0_run0 0 0 4 8 (-109603744591010) false = box29512_1_gram0_left := by decide +kernel

private def box29512_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram0_run0 0 0 4 8 (-109603744591010) true).map Grid.toRows)
private def box29512_1_gram0_right : Option (Grid 12) := box29512_1_gram0_rightRows.map Grid.ofRows
private theorem box29512_1_gram0_right_eq : splitChild? row29512Orientation.signs box29512_1_gram0_run0 0 0 4 8 (-109603744591010) true = box29512_1_gram0_right := by decide +kernel

private theorem box29512_1_gram1_run : box29512_1_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram0_left

private def box29512_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram0_left 0 0 0 8 (112005162850217) false).map Grid.toRows)
private def box29512_1_gram1_left : Option (Grid 12) := box29512_1_gram1_leftRows.map Grid.ofRows
private theorem box29512_1_gram1_left_eq : splitChild? row29512Orientation.signs box29512_1_gram0_left 0 0 0 8 (112005162850217) false = box29512_1_gram1_left := by decide +kernel

private def box29512_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram0_left 0 0 0 8 (112005162850217) true).map Grid.toRows)
private def box29512_1_gram1_right : Option (Grid 12) := box29512_1_gram1_rightRows.map Grid.ofRows
private theorem box29512_1_gram1_right_eq : splitChild? row29512Orientation.signs box29512_1_gram0_left 0 0 0 8 (112005162850217) true = box29512_1_gram1_right := by decide +kernel

private def box29512_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram1_left.bind (run row29512Orientation.signs 4 0xa082608283408720))).map Grid.toRows)
private def box29512_1_gram2_run0 : Option (Grid 12) := box29512_1_gram2_run0Rows.map Grid.ofRows
private theorem box29512_1_gram2_run0_eq : (box29512_1_gram1_left.bind (run row29512Orientation.signs 4 0xa082608283408720)) = box29512_1_gram2_run0 := by decide +kernel

private theorem box29512_1_gram2_run : box29512_1_gram1_left.bind (run row29512Orientation.signs 4 0xa082608283408720) = box29512_1_gram2_run0 :=
  box29512_1_gram2_run0_eq

private def box29512_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram2_run0 0 0 4 8 (-157065249771695) false).map Grid.toRows)
private def box29512_1_gram2_left : Option (Grid 12) := box29512_1_gram2_leftRows.map Grid.ofRows
private theorem box29512_1_gram2_left_eq : splitChild? row29512Orientation.signs box29512_1_gram2_run0 0 0 4 8 (-157065249771695) false = box29512_1_gram2_left := by decide +kernel

private def box29512_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram2_run0 0 0 4 8 (-157065249771695) true).map Grid.toRows)
private def box29512_1_gram2_right : Option (Grid 12) := box29512_1_gram2_rightRows.map Grid.ofRows
private theorem box29512_1_gram2_right_eq : splitChild? row29512Orientation.signs box29512_1_gram2_run0 0 0 4 8 (-157065249771695) true = box29512_1_gram2_right := by decide +kernel

private def box29512_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram2_left.bind (run row29512Orientation.signs 25 0x5062607170616051504154a07610541054a8618581a4a17485a360a352836183508383408130a6856385a78485a380438340))).map Grid.toRows)
private def box29512_1_gram3_run0 : Option (Grid 12) := box29512_1_gram3_run0Rows.map Grid.ofRows
private theorem box29512_1_gram3_run0_eq : (box29512_1_gram2_left.bind (run row29512Orientation.signs 25 0x5062607170616051504154a07610541054a8618581a4a17485a360a352836183508383408130a6856385a78485a380438340)) = box29512_1_gram3_run0 := by decide +kernel

private theorem box29512_1_gram3_run : box29512_1_gram2_left.bind (run row29512Orientation.signs 25 0x5062607170616051504154a07610541054a8618581a4a17485a360a352836183508383408130a6856385a78485a380438340) = box29512_1_gram3_run0 :=
  box29512_1_gram3_run0_eq

def box29512_1_gram3 : Tree 12 := .close 25 0x5062607170616051504154a07610541054a8618581a4a17485a360a352836183508383408130a6856385a78485a380438340
private theorem box29512_1_gram3_checked : box29512_1_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram3_run (by decide +kernel)

private def box29512_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram2_right.bind (run row29512Orientation.signs 10 0x814084308410831081a48041a140813081a4a084))).map Grid.toRows)
private def box29512_1_gram4_run0 : Option (Grid 12) := box29512_1_gram4_run0Rows.map Grid.ofRows
private theorem box29512_1_gram4_run0_eq : (box29512_1_gram2_right.bind (run row29512Orientation.signs 10 0x814084308410831081a48041a140813081a4a084)) = box29512_1_gram4_run0 := by decide +kernel

private theorem box29512_1_gram4_run : box29512_1_gram2_right.bind (run row29512Orientation.signs 10 0x814084308410831081a48041a140813081a4a084) = box29512_1_gram4_run0 :=
  box29512_1_gram4_run0_eq

def box29512_1_gram4 : Tree 12 := .close 10 0x814084308410831081a48041a140813081a4a084
private theorem box29512_1_gram4_checked : box29512_1_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram4_run (by decide +kernel)

def box29512_1_gram2 : Tree 12 := .split 4 0xa082608283408720 4 8 (-157065249771695) box29512_1_gram3 box29512_1_gram4
private theorem box29512_1_gram2_checked : box29512_1_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram2_run box29512_1_gram2_left_eq box29512_1_gram2_right_eq box29512_1_gram3_checked box29512_1_gram4_checked

private theorem box29512_1_gram5_run : box29512_1_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram1_right

private def box29512_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram1_right 0 0 4 8 (-157065249771695) false).map Grid.toRows)
private def box29512_1_gram5_left : Option (Grid 12) := box29512_1_gram5_leftRows.map Grid.ofRows
private theorem box29512_1_gram5_left_eq : splitChild? row29512Orientation.signs box29512_1_gram1_right 0 0 4 8 (-157065249771695) false = box29512_1_gram5_left := by decide +kernel

private def box29512_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram1_right 0 0 4 8 (-157065249771695) true).map Grid.toRows)
private def box29512_1_gram5_right : Option (Grid 12) := box29512_1_gram5_rightRows.map Grid.ofRows
private theorem box29512_1_gram5_right_eq : splitChild? row29512Orientation.signs box29512_1_gram1_right 0 0 4 8 (-157065249771695) true = box29512_1_gram5_right := by decide +kernel

private def box29512_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b38563858374b583b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4))).map Grid.toRows)
private def box29512_1_gram6_run0 : Option (Grid 12) := box29512_1_gram6_run0Rows.map Grid.ofRows
private theorem box29512_1_gram6_run0_eq : (box29512_1_gram5_left.bind (run row29512Orientation.signs 32 0x63b996b7b38563858374b583b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4)) = box29512_1_gram6_run0 := by decide +kernel

private def box29512_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram6_run0.bind (run row29512Orientation.signs 10 0x63b996b7b38563858374b583b872867287919781))).map Grid.toRows)
private def box29512_1_gram6_run32 : Option (Grid 12) := box29512_1_gram6_run32Rows.map Grid.ofRows
private theorem box29512_1_gram6_run32_eq : (box29512_1_gram6_run0.bind (run row29512Orientation.signs 10 0x63b996b7b38563858374b583b872867287919781)) = box29512_1_gram6_run32 := by decide +kernel

private theorem box29512_1_gram6_run : box29512_1_gram5_left.bind (run row29512Orientation.signs 42 0x63b996b7b38563858374b583b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4) = box29512_1_gram6_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0x63b996b7b38563858374b583b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4 box29512_1_gram6_run0_eq (box29512_1_gram6_run32_eq)

def box29512_1_gram6 : Tree 12 := .close 42 0x63b996b7b38563858374b583b872867287919781768196718761974071406185819485a394839083708280329781768183748761618581a48194a17485a394836183763263858194a784837485a3948387a483a4
private theorem box29512_1_gram6_checked : box29512_1_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram6_run (by decide +kernel)

private theorem box29512_1_gram7_run : box29512_1_gram5_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram5_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram5_right

private def box29512_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram5_right 0 0 0 8 (158265958901298) false).map Grid.toRows)
private def box29512_1_gram7_left : Option (Grid 12) := box29512_1_gram7_leftRows.map Grid.ofRows
private theorem box29512_1_gram7_left_eq : splitChild? row29512Orientation.signs box29512_1_gram5_right 0 0 0 8 (158265958901298) false = box29512_1_gram7_left := by decide +kernel

private def box29512_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram5_right 0 0 0 8 (158265958901298) true).map Grid.toRows)
private def box29512_1_gram7_right : Option (Grid 12) := box29512_1_gram7_rightRows.map Grid.ofRows
private theorem box29512_1_gram7_right_eq : splitChild? row29512Orientation.signs box29512_1_gram5_right 0 0 0 8 (158265958901298) true = box29512_1_gram7_right := by decide +kernel

private theorem box29512_1_gram8_run : box29512_1_gram7_left.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram7_left :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram7_left

private def box29512_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram7_left 0 0 4 8 (-133334497181353) false).map Grid.toRows)
private def box29512_1_gram8_left : Option (Grid 12) := box29512_1_gram8_leftRows.map Grid.ofRows
private theorem box29512_1_gram8_left_eq : splitChild? row29512Orientation.signs box29512_1_gram7_left 0 0 4 8 (-133334497181353) false = box29512_1_gram8_left := by decide +kernel

private def box29512_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram7_left 0 0 4 8 (-133334497181353) true).map Grid.toRows)
private def box29512_1_gram8_right : Option (Grid 12) := box29512_1_gram8_rightRows.map Grid.ofRows
private theorem box29512_1_gram8_right_eq : splitChild? row29512Orientation.signs box29512_1_gram7_left 0 0 4 8 (-133334497181353) true = box29512_1_gram8_right := by decide +kernel

private def box29512_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram8_left.bind (run row29512Orientation.signs 13 0x8740708470828761618581a4a17485a38140813085a4a7848340))).map Grid.toRows)
private def box29512_1_gram9_run0 : Option (Grid 12) := box29512_1_gram9_run0Rows.map Grid.ofRows
private theorem box29512_1_gram9_run0_eq : (box29512_1_gram8_left.bind (run row29512Orientation.signs 13 0x8740708470828761618581a4a17485a38140813085a4a7848340)) = box29512_1_gram9_run0 := by decide +kernel

private theorem box29512_1_gram9_run : box29512_1_gram8_left.bind (run row29512Orientation.signs 13 0x8740708470828761618581a4a17485a38140813085a4a7848340) = box29512_1_gram9_run0 :=
  box29512_1_gram9_run0_eq

def box29512_1_gram9 : Tree 12 := .close 13 0x8740708470828761618581a4a17485a38140813085a4a7848340
private theorem box29512_1_gram9_checked : box29512_1_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram9_run (by decide +kernel)

private def box29512_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram8_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_1_gram10_run0 : Option (Grid 12) := box29512_1_gram10_run0Rows.map Grid.ofRows
private theorem box29512_1_gram10_run0_eq : (box29512_1_gram8_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_1_gram10_run0 := by decide +kernel

private theorem box29512_1_gram10_run : box29512_1_gram8_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_1_gram10_run0 :=
  box29512_1_gram10_run0_eq

private def box29512_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram10_run0 0 0 0 8 (135135560875757) false).map Grid.toRows)
private def box29512_1_gram10_left : Option (Grid 12) := box29512_1_gram10_leftRows.map Grid.ofRows
private theorem box29512_1_gram10_left_eq : splitChild? row29512Orientation.signs box29512_1_gram10_run0 0 0 0 8 (135135560875757) false = box29512_1_gram10_left := by decide +kernel

private def box29512_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram10_run0 0 0 0 8 (135135560875757) true).map Grid.toRows)
private def box29512_1_gram10_right : Option (Grid 12) := box29512_1_gram10_rightRows.map Grid.ofRows
private theorem box29512_1_gram10_right_eq : splitChild? row29512Orientation.signs box29512_1_gram10_run0 0 0 0 8 (135135560875757) true = box29512_1_gram10_right := by decide +kernel

private def box29512_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340))).map Grid.toRows)
private def box29512_1_gram11_run0 : Option (Grid 12) := box29512_1_gram11_run0Rows.map Grid.ofRows
private theorem box29512_1_gram11_run0_eq : (box29512_1_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340)) = box29512_1_gram11_run0 := by decide +kernel

private theorem box29512_1_gram11_run : box29512_1_gram10_left.bind (run row29512Orientation.signs 7 0xa274a283a7804280328087408340) = box29512_1_gram11_run0 :=
  box29512_1_gram11_run0_eq

def box29512_1_gram11 : Tree 12 := .close 7 0xa274a283a7804280328087408340
private theorem box29512_1_gram11_checked : box29512_1_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram11_run (by decide +kernel)

private def box29512_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram10_right.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340))).map Grid.toRows)
private def box29512_1_gram12_run0 : Option (Grid 12) := box29512_1_gram12_run0Rows.map Grid.ofRows
private theorem box29512_1_gram12_run0_eq : (box29512_1_gram10_right.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340)) = box29512_1_gram12_run0 := by decide +kernel

private theorem box29512_1_gram12_run : box29512_1_gram10_right.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340) = box29512_1_gram12_run0 :=
  box29512_1_gram12_run0_eq

def box29512_1_gram12 : Tree 12 := .close 6 0x80a4a084a082a28332808340
private theorem box29512_1_gram12_checked : box29512_1_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram12_run (by decide +kernel)

def box29512_1_gram10 : Tree 12 := .split 1 0xa284 0 8 (135135560875757) box29512_1_gram11 box29512_1_gram12
private theorem box29512_1_gram10_checked : box29512_1_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram10_run box29512_1_gram10_left_eq box29512_1_gram10_right_eq box29512_1_gram11_checked box29512_1_gram12_checked

def box29512_1_gram8 : Tree 12 := .split 0 0x0 4 8 (-133334497181353) box29512_1_gram9 box29512_1_gram10
private theorem box29512_1_gram8_checked : box29512_1_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram8_run box29512_1_gram8_left_eq box29512_1_gram8_right_eq box29512_1_gram9_checked box29512_1_gram10_checked

private def box29512_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_1_gram13_run0 : Option (Grid 12) := box29512_1_gram13_run0Rows.map Grid.ofRows
private theorem box29512_1_gram13_run0_eq : (box29512_1_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_1_gram13_run0 := by decide +kernel

private theorem box29512_1_gram13_run : box29512_1_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_1_gram13_run0 :=
  box29512_1_gram13_run0_eq

private def box29512_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram13_run0 0 0 4 8 (-133334497181353) false).map Grid.toRows)
private def box29512_1_gram13_left : Option (Grid 12) := box29512_1_gram13_leftRows.map Grid.ofRows
private theorem box29512_1_gram13_left_eq : splitChild? row29512Orientation.signs box29512_1_gram13_run0 0 0 4 8 (-133334497181353) false = box29512_1_gram13_left := by decide +kernel

private def box29512_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram13_run0 0 0 4 8 (-133334497181353) true).map Grid.toRows)
private def box29512_1_gram13_right : Option (Grid 12) := box29512_1_gram13_rightRows.map Grid.ofRows
private theorem box29512_1_gram13_right_eq : splitChild? row29512Orientation.signs box29512_1_gram13_run0 0 0 4 8 (-133334497181353) true = box29512_1_gram13_right := by decide +kernel

private def box29512_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram13_left.bind (run row29512Orientation.signs 4 0x837487a485a4a284))).map Grid.toRows)
private def box29512_1_gram14_run0 : Option (Grid 12) := box29512_1_gram14_run0Rows.map Grid.ofRows
private theorem box29512_1_gram14_run0_eq : (box29512_1_gram13_left.bind (run row29512Orientation.signs 4 0x837487a485a4a284)) = box29512_1_gram14_run0 := by decide +kernel

private theorem box29512_1_gram14_run : box29512_1_gram13_left.bind (run row29512Orientation.signs 4 0x837487a485a4a284) = box29512_1_gram14_run0 :=
  box29512_1_gram14_run0_eq

private def box29512_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram14_run0 0 0 0 8 (181396356926838) false).map Grid.toRows)
private def box29512_1_gram14_left : Option (Grid 12) := box29512_1_gram14_leftRows.map Grid.ofRows
private theorem box29512_1_gram14_left_eq : splitChild? row29512Orientation.signs box29512_1_gram14_run0 0 0 0 8 (181396356926838) false = box29512_1_gram14_left := by decide +kernel

private def box29512_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram14_run0 0 0 0 8 (181396356926838) true).map Grid.toRows)
private def box29512_1_gram14_right : Option (Grid 12) := box29512_1_gram14_rightRows.map Grid.ofRows
private theorem box29512_1_gram14_right_eq : splitChild? row29512Orientation.signs box29512_1_gram14_run0 0 0 0 8 (181396356926838) true = box29512_1_gram14_right := by decide +kernel

private def box29512_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram14_left.bind (run row29512Orientation.signs 32 0x97619740714076b996b7618585a370828672879197817681948196718761974071408130618581a483747082a13287919781968176818761974081302130618585a3a283908394813280834081408130))).map Grid.toRows)
private def box29512_1_gram15_run0 : Option (Grid 12) := box29512_1_gram15_run0Rows.map Grid.ofRows
private theorem box29512_1_gram15_run0_eq : (box29512_1_gram14_left.bind (run row29512Orientation.signs 32 0x97619740714076b996b7618585a370828672879197817681948196718761974071408130618581a483747082a13287919781968176818761974081302130618585a3a283908394813280834081408130)) = box29512_1_gram15_run0 := by decide +kernel

private def box29512_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram15_run0.bind (run row29512Orientation.signs 8 0x97619740714076b996b7618585a37082))).map Grid.toRows)
private def box29512_1_gram15_run32 : Option (Grid 12) := box29512_1_gram15_run32Rows.map Grid.ofRows
private theorem box29512_1_gram15_run32_eq : (box29512_1_gram15_run0.bind (run row29512Orientation.signs 8 0x97619740714076b996b7618585a37082)) = box29512_1_gram15_run32 := by decide +kernel

private theorem box29512_1_gram15_run : box29512_1_gram14_left.bind (run row29512Orientation.signs 40 0x97619740714076b996b7618585a370828672879197817681948196718761974071408130618581a483747082a13287919781968176818761974081302130618585a3a283908394813280834081408130) = box29512_1_gram15_run32 :=
  run_from_eq row29512Orientation.signs 32 8 0x97619740714076b996b7618585a370828672879197817681948196718761974071408130618581a483747082a13287919781968176818761974081302130618585a3a283908394813280834081408130 box29512_1_gram15_run0_eq (box29512_1_gram15_run32_eq)

def box29512_1_gram15 : Tree 12 := .close 40 0x97619740714076b996b7618585a370828672879197817681948196718761974071408130618581a483747082a13287919781968176818761974081302130618585a3a283908394813280834081408130
private theorem box29512_1_gram15_checked : box29512_1_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram15_run (by decide +kernel)

private def box29512_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram14_right.bind (run row29512Orientation.signs 32 0x62717621213032106185216585a352a3a283617271622130321061852165837485a352a3a283617276818761213061858194837485a3218387918761328097409430618581949084837485a3948187408340814081308320))).map Grid.toRows)
private def box29512_1_gram16_run0 : Option (Grid 12) := box29512_1_gram16_run0Rows.map Grid.ofRows
private theorem box29512_1_gram16_run0_eq : (box29512_1_gram14_right.bind (run row29512Orientation.signs 32 0x62717621213032106185216585a352a3a283617271622130321061852165837485a352a3a283617276818761213061858194837485a3218387918761328097409430618581949084837485a3948187408340814081308320)) = box29512_1_gram16_run0 := by decide +kernel

private def box29512_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram16_run0.bind (run row29512Orientation.signs 12 0x62717621213032106185216585a352a3a283617271622130))).map Grid.toRows)
private def box29512_1_gram16_run32 : Option (Grid 12) := box29512_1_gram16_run32Rows.map Grid.ofRows
private theorem box29512_1_gram16_run32_eq : (box29512_1_gram16_run0.bind (run row29512Orientation.signs 12 0x62717621213032106185216585a352a3a283617271622130)) = box29512_1_gram16_run32 := by decide +kernel

private theorem box29512_1_gram16_run : box29512_1_gram14_right.bind (run row29512Orientation.signs 44 0x62717621213032106185216585a352a3a283617271622130321061852165837485a352a3a283617276818761213061858194837485a3218387918761328097409430618581949084837485a3948187408340814081308320) = box29512_1_gram16_run32 :=
  run_from_eq row29512Orientation.signs 32 12 0x62717621213032106185216585a352a3a283617271622130321061852165837485a352a3a283617276818761213061858194837485a3218387918761328097409430618581949084837485a3948187408340814081308320 box29512_1_gram16_run0_eq (box29512_1_gram16_run32_eq)

def box29512_1_gram16 : Tree 12 := .close 44 0x62717621213032106185216585a352a3a283617271622130321061852165837485a352a3a283617276818761213061858194837485a3218387918761328097409430618581949084837485a3948187408340814081308320
private theorem box29512_1_gram16_checked : box29512_1_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram16_run (by decide +kernel)

def box29512_1_gram14 : Tree 12 := .split 4 0x837487a485a4a284 0 8 (181396356926838) box29512_1_gram15 box29512_1_gram16
private theorem box29512_1_gram14_checked : box29512_1_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram14_run box29512_1_gram14_left_eq box29512_1_gram14_right_eq box29512_1_gram15_checked box29512_1_gram16_checked

private def box29512_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374))).map Grid.toRows)
private def box29512_1_gram17_run0 : Option (Grid 12) := box29512_1_gram17_run0Rows.map Grid.ofRows
private theorem box29512_1_gram17_run0_eq : (box29512_1_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374)) = box29512_1_gram17_run0 := by decide +kernel

private theorem box29512_1_gram17_run : box29512_1_gram13_right.bind (run row29512Orientation.signs 2 0x85a48374) = box29512_1_gram17_run0 :=
  box29512_1_gram17_run0_eq

private def box29512_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram17_run0 0 0 0 8 (181396356926838) false).map Grid.toRows)
private def box29512_1_gram17_left : Option (Grid 12) := box29512_1_gram17_leftRows.map Grid.ofRows
private theorem box29512_1_gram17_left_eq : splitChild? row29512Orientation.signs box29512_1_gram17_run0 0 0 0 8 (181396356926838) false = box29512_1_gram17_left := by decide +kernel

private def box29512_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram17_run0 0 0 0 8 (181396356926838) true).map Grid.toRows)
private def box29512_1_gram17_right : Option (Grid 12) := box29512_1_gram17_rightRows.map Grid.ofRows
private theorem box29512_1_gram17_right_eq : splitChild? row29512Orientation.signs box29512_1_gram17_run0 0 0 0 8 (181396356926838) true = box29512_1_gram17_right := by decide +kernel

private def box29512_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram17_left.bind (run row29512Orientation.signs 31 0x8410817661a5a68587a4618485a3a672647276816451a740a34061a5a685a084a28354a1a341a04181a4a184a132a2832130a28442803280834081408130))).map Grid.toRows)
private def box29512_1_gram18_run0 : Option (Grid 12) := box29512_1_gram18_run0Rows.map Grid.ofRows
private theorem box29512_1_gram18_run0_eq : (box29512_1_gram17_left.bind (run row29512Orientation.signs 31 0x8410817661a5a68587a4618485a3a672647276816451a740a34061a5a685a084a28354a1a341a04181a4a184a132a2832130a28442803280834081408130)) = box29512_1_gram18_run0 := by decide +kernel

private theorem box29512_1_gram18_run : box29512_1_gram17_left.bind (run row29512Orientation.signs 31 0x8410817661a5a68587a4618485a3a672647276816451a740a34061a5a685a084a28354a1a341a04181a4a184a132a2832130a28442803280834081408130) = box29512_1_gram18_run0 :=
  box29512_1_gram18_run0_eq

def box29512_1_gram18 : Tree 12 := .close 31 0x8410817661a5a68587a4618485a3a672647276816451a740a34061a5a685a084a28354a1a341a04181a4a184a132a2832130a28442803280834081408130
private theorem box29512_1_gram18_checked : box29512_1_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram18_run (by decide +kernel)

private def box29512_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram17_right.bind (run row29512Orientation.signs 4 0xa284428081308320))).map Grid.toRows)
private def box29512_1_gram19_run0 : Option (Grid 12) := box29512_1_gram19_run0Rows.map Grid.ofRows
private theorem box29512_1_gram19_run0_eq : (box29512_1_gram17_right.bind (run row29512Orientation.signs 4 0xa284428081308320)) = box29512_1_gram19_run0 := by decide +kernel

private theorem box29512_1_gram19_run : box29512_1_gram17_right.bind (run row29512Orientation.signs 4 0xa284428081308320) = box29512_1_gram19_run0 :=
  box29512_1_gram19_run0_eq

private def box29512_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram19_run0 0 0 4 8 (-121469120886182) false).map Grid.toRows)
private def box29512_1_gram19_left : Option (Grid 12) := box29512_1_gram19_leftRows.map Grid.ofRows
private theorem box29512_1_gram19_left_eq : splitChild? row29512Orientation.signs box29512_1_gram19_run0 0 0 4 8 (-121469120886182) false = box29512_1_gram19_left := by decide +kernel

private def box29512_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram19_run0 0 0 4 8 (-121469120886182) true).map Grid.toRows)
private def box29512_1_gram19_right : Option (Grid 12) := box29512_1_gram19_rightRows.map Grid.ofRows
private theorem box29512_1_gram19_right_eq : splitChild? row29512Orientation.signs box29512_1_gram19_run0 0 0 4 8 (-121469120886182) true = box29512_1_gram19_right := by decide +kernel

private def box29512_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram19_left.bind (run row29512Orientation.signs 17 0xa0986385618585a3a932a132928181302130632090848374a2833280874083408140))).map Grid.toRows)
private def box29512_1_gram20_run0 : Option (Grid 12) := box29512_1_gram20_run0Rows.map Grid.ofRows
private theorem box29512_1_gram20_run0_eq : (box29512_1_gram19_left.bind (run row29512Orientation.signs 17 0xa0986385618585a3a932a132928181302130632090848374a2833280874083408140)) = box29512_1_gram20_run0 := by decide +kernel

private theorem box29512_1_gram20_run : box29512_1_gram19_left.bind (run row29512Orientation.signs 17 0xa0986385618585a3a932a132928181302130632090848374a2833280874083408140) = box29512_1_gram20_run0 :=
  box29512_1_gram20_run0_eq

private def box29512_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram20_run0 0 0 0 8 (192961555939608) false).map Grid.toRows)
private def box29512_1_gram20_left : Option (Grid 12) := box29512_1_gram20_leftRows.map Grid.ofRows
private theorem box29512_1_gram20_left_eq : splitChild? row29512Orientation.signs box29512_1_gram20_run0 0 0 0 8 (192961555939608) false = box29512_1_gram20_left := by decide +kernel

private def box29512_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram20_run0 0 0 0 8 (192961555939608) true).map Grid.toRows)
private def box29512_1_gram20_right : Option (Grid 12) := box29512_1_gram20_rightRows.map Grid.ofRows
private theorem box29512_1_gram20_right_eq : splitChild? row29512Orientation.signs box29512_1_gram20_run0 0 0 0 8 (192961555939608) true = box29512_1_gram20_right := by decide +kernel

private def box29512_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram20_left.bind (run row29512Orientation.signs 12 0xa041a165a684a1846184a084647264327681428032808140))).map Grid.toRows)
private def box29512_1_gram21_run0 : Option (Grid 12) := box29512_1_gram21_run0Rows.map Grid.ofRows
private theorem box29512_1_gram21_run0_eq : (box29512_1_gram20_left.bind (run row29512Orientation.signs 12 0xa041a165a684a1846184a084647264327681428032808140)) = box29512_1_gram21_run0 := by decide +kernel

private theorem box29512_1_gram21_run : box29512_1_gram20_left.bind (run row29512Orientation.signs 12 0xa041a165a684a1846184a084647264327681428032808140) = box29512_1_gram21_run0 :=
  box29512_1_gram21_run0_eq

def box29512_1_gram21 : Tree 12 := .close 12 0xa041a165a684a1846184a084647264327681428032808140
private theorem box29512_1_gram21_checked : box29512_1_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram21_run (by decide +kernel)

private def box29512_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram20_right.bind (run row29512Orientation.signs 13 0x816561727681867187212130618585a321833280834081408320))).map Grid.toRows)
private def box29512_1_gram22_run0 : Option (Grid 12) := box29512_1_gram22_run0Rows.map Grid.ofRows
private theorem box29512_1_gram22_run0_eq : (box29512_1_gram20_right.bind (run row29512Orientation.signs 13 0x816561727681867187212130618585a321833280834081408320)) = box29512_1_gram22_run0 := by decide +kernel

private theorem box29512_1_gram22_run : box29512_1_gram20_right.bind (run row29512Orientation.signs 13 0x816561727681867187212130618585a321833280834081408320) = box29512_1_gram22_run0 :=
  box29512_1_gram22_run0_eq

def box29512_1_gram22 : Tree 12 := .close 13 0x816561727681867187212130618585a321833280834081408320
private theorem box29512_1_gram22_checked : box29512_1_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram22_run (by decide +kernel)

def box29512_1_gram20 : Tree 12 := .split 17 0xa0986385618585a3a932a132928181302130632090848374a2833280874083408140 0 8 (192961555939608) box29512_1_gram21 box29512_1_gram22
private theorem box29512_1_gram20_checked : box29512_1_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram20_run box29512_1_gram20_left_eq box29512_1_gram20_right_eq box29512_1_gram21_checked box29512_1_gram22_checked

private def box29512_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram19_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684768486726481876161a5a684a6516487618776816481645187406187618587a485a354a1a740a340a08464727681a04161a5a184a132213085a4a283328083408140))).map Grid.toRows)
private def box29512_1_gram23_run0 : Option (Grid 12) := box29512_1_gram23_run0Rows.map Grid.ofRows
private theorem box29512_1_gram23_run0_eq : (box29512_1_gram19_right.bind (run row29512Orientation.signs 32 0x817661a5a165a684768486726481876161a5a684a6516487618776816481645187406187618587a485a354a1a740a340a08464727681a04161a5a184a132213085a4a283328083408140)) = box29512_1_gram23_run0 := by decide +kernel

private def box29512_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram23_run0.bind (run row29512Orientation.signs 5 0x817661a5a165a6847684))).map Grid.toRows)
private def box29512_1_gram23_run32 : Option (Grid 12) := box29512_1_gram23_run32Rows.map Grid.ofRows
private theorem box29512_1_gram23_run32_eq : (box29512_1_gram23_run0.bind (run row29512Orientation.signs 5 0x817661a5a165a6847684)) = box29512_1_gram23_run32 := by decide +kernel

private theorem box29512_1_gram23_run : box29512_1_gram19_right.bind (run row29512Orientation.signs 37 0x817661a5a165a684768486726481876161a5a684a6516487618776816481645187406187618587a485a354a1a740a340a08464727681a04161a5a184a132213085a4a283328083408140) = box29512_1_gram23_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x817661a5a165a684768486726481876161a5a684a6516487618776816481645187406187618587a485a354a1a740a340a08464727681a04161a5a184a132213085a4a283328083408140 box29512_1_gram23_run0_eq (box29512_1_gram23_run32_eq)

def box29512_1_gram23 : Tree 12 := .close 37 0x817661a5a165a684768486726481876161a5a684a6516487618776816481645187406187618587a485a354a1a740a340a08464727681a04161a5a184a132213085a4a283328083408140
private theorem box29512_1_gram23_checked : box29512_1_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram23_run (by decide +kernel)

def box29512_1_gram19 : Tree 12 := .split 4 0xa284428081308320 4 8 (-121469120886182) box29512_1_gram20 box29512_1_gram23
private theorem box29512_1_gram19_checked : box29512_1_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram19_run box29512_1_gram19_left_eq box29512_1_gram19_right_eq box29512_1_gram20_checked box29512_1_gram23_checked

def box29512_1_gram17 : Tree 12 := .split 2 0x85a48374 0 8 (181396356926838) box29512_1_gram18 box29512_1_gram19
private theorem box29512_1_gram17_checked : box29512_1_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram17_run box29512_1_gram17_left_eq box29512_1_gram17_right_eq box29512_1_gram18_checked box29512_1_gram19_checked

def box29512_1_gram13 : Tree 12 := .split 1 0x8320 4 8 (-133334497181353) box29512_1_gram14 box29512_1_gram17
private theorem box29512_1_gram13_checked : box29512_1_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram13_run box29512_1_gram13_left_eq box29512_1_gram13_right_eq box29512_1_gram14_checked box29512_1_gram17_checked

def box29512_1_gram7 : Tree 12 := .split 0 0x0 0 8 (158265958901298) box29512_1_gram8 box29512_1_gram13
private theorem box29512_1_gram7_checked : box29512_1_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram7_run box29512_1_gram7_left_eq box29512_1_gram7_right_eq box29512_1_gram8_checked box29512_1_gram13_checked

def box29512_1_gram5 : Tree 12 := .split 0 0x0 4 8 (-157065249771695) box29512_1_gram6 box29512_1_gram7
private theorem box29512_1_gram5_checked : box29512_1_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram5_run box29512_1_gram5_left_eq box29512_1_gram5_right_eq box29512_1_gram6_checked box29512_1_gram7_checked

def box29512_1_gram1 : Tree 12 := .split 0 0x0 0 8 (112005162850217) box29512_1_gram2 box29512_1_gram5
private theorem box29512_1_gram1_checked : box29512_1_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram1_run box29512_1_gram1_left_eq box29512_1_gram1_right_eq box29512_1_gram2_checked box29512_1_gram5_checked

private theorem box29512_1_gram24_run : box29512_1_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram0_right

private def box29512_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram0_right 0 0 0 8 (112005162850217) false).map Grid.toRows)
private def box29512_1_gram24_left : Option (Grid 12) := box29512_1_gram24_leftRows.map Grid.ofRows
private theorem box29512_1_gram24_left_eq : splitChild? row29512Orientation.signs box29512_1_gram0_right 0 0 0 8 (112005162850217) false = box29512_1_gram24_left := by decide +kernel

private def box29512_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram0_right 0 0 0 8 (112005162850217) true).map Grid.toRows)
private def box29512_1_gram24_right : Option (Grid 12) := box29512_1_gram24_rightRows.map Grid.ofRows
private theorem box29512_1_gram24_right_eq : splitChild? row29512Orientation.signs box29512_1_gram0_right 0 0 0 8 (112005162850217) true = box29512_1_gram24_right := by decide +kernel

private def box29512_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram24_left.bind (run row29512Orientation.signs 17 0x40988093908394738043978183719071978087408340814081308174847083708740))).map Grid.toRows)
private def box29512_1_gram25_run0 : Option (Grid 12) := box29512_1_gram25_run0Rows.map Grid.ofRows
private theorem box29512_1_gram25_run0_eq : (box29512_1_gram24_left.bind (run row29512Orientation.signs 17 0x40988093908394738043978183719071978087408340814081308174847083708740)) = box29512_1_gram25_run0 := by decide +kernel

private theorem box29512_1_gram25_run : box29512_1_gram24_left.bind (run row29512Orientation.signs 17 0x40988093908394738043978183719071978087408340814081308174847083708740) = box29512_1_gram25_run0 :=
  box29512_1_gram25_run0_eq

def box29512_1_gram25 : Tree 12 := .close 17 0x40988093908394738043978183719071978087408340814081308174847083708740
private theorem box29512_1_gram25_checked : box29512_1_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram25_run (by decide +kernel)

private theorem box29512_1_gram26_run : box29512_1_gram24_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram24_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram24_right

private def box29512_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram24_right 0 0 4 8 (-62142239410325) false).map Grid.toRows)
private def box29512_1_gram26_left : Option (Grid 12) := box29512_1_gram26_leftRows.map Grid.ofRows
private theorem box29512_1_gram26_left_eq : splitChild? row29512Orientation.signs box29512_1_gram24_right 0 0 4 8 (-62142239410325) false = box29512_1_gram26_left := by decide +kernel

private def box29512_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram24_right 0 0 4 8 (-62142239410325) true).map Grid.toRows)
private def box29512_1_gram26_right : Option (Grid 12) := box29512_1_gram26_rightRows.map Grid.ofRows
private theorem box29512_1_gram26_right_eq : splitChild? row29512Orientation.signs box29512_1_gram24_right 0 0 4 8 (-62142239410325) true = box29512_1_gram26_right := by decide +kernel

private def box29512_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram26_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_1_gram27_run0 : Option (Grid 12) := box29512_1_gram27_run0Rows.map Grid.ofRows
private theorem box29512_1_gram27_run0_eq : (box29512_1_gram26_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_1_gram27_run0 := by decide +kernel

private theorem box29512_1_gram27_run : box29512_1_gram26_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_1_gram27_run0 :=
  box29512_1_gram27_run0_eq

private def box29512_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram27_run0 0 0 0 8 (158265958901298) false).map Grid.toRows)
private def box29512_1_gram27_left : Option (Grid 12) := box29512_1_gram27_leftRows.map Grid.ofRows
private theorem box29512_1_gram27_left_eq : splitChild? row29512Orientation.signs box29512_1_gram27_run0 0 0 0 8 (158265958901298) false = box29512_1_gram27_left := by decide +kernel

private def box29512_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram27_run0 0 0 0 8 (158265958901298) true).map Grid.toRows)
private def box29512_1_gram27_right : Option (Grid 12) := box29512_1_gram27_rightRows.map Grid.ofRows
private theorem box29512_1_gram27_right_eq : splitChild? row29512Orientation.signs box29512_1_gram27_run0 0 0 0 8 (158265958901298) true = box29512_1_gram27_right := by decide +kernel

private def box29512_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram27_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_1_gram28_run0 : Option (Grid 12) := box29512_1_gram28_run0Rows.map Grid.ofRows
private theorem box29512_1_gram28_run0_eq : (box29512_1_gram27_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_1_gram28_run0 := by decide +kernel

private theorem box29512_1_gram28_run : box29512_1_gram27_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_1_gram28_run0 :=
  box29512_1_gram28_run0_eq

private def box29512_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram28_run0 0 0 4 8 (-85872992000668) false).map Grid.toRows)
private def box29512_1_gram28_left : Option (Grid 12) := box29512_1_gram28_leftRows.map Grid.ofRows
private theorem box29512_1_gram28_left_eq : splitChild? row29512Orientation.signs box29512_1_gram28_run0 0 0 4 8 (-85872992000668) false = box29512_1_gram28_left := by decide +kernel

private def box29512_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram28_run0 0 0 4 8 (-85872992000668) true).map Grid.toRows)
private def box29512_1_gram28_right : Option (Grid 12) := box29512_1_gram28_rightRows.map Grid.ofRows
private theorem box29512_1_gram28_right_eq : splitChild? row29512Orientation.signs box29512_1_gram28_run0 0 0 4 8 (-85872992000668) true = box29512_1_gram28_right := by decide +kernel

private def box29512_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram28_left.bind (run row29512Orientation.signs 4 0x873181a483408140))).map Grid.toRows)
private def box29512_1_gram29_run0 : Option (Grid 12) := box29512_1_gram29_run0Rows.map Grid.ofRows
private theorem box29512_1_gram29_run0_eq : (box29512_1_gram28_left.bind (run row29512Orientation.signs 4 0x873181a483408140)) = box29512_1_gram29_run0 := by decide +kernel

private theorem box29512_1_gram29_run : box29512_1_gram28_left.bind (run row29512Orientation.signs 4 0x873181a483408140) = box29512_1_gram29_run0 :=
  box29512_1_gram29_run0_eq

private def box29512_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram29_run0 0 0 0 8 (135135560875757) false).map Grid.toRows)
private def box29512_1_gram29_left : Option (Grid 12) := box29512_1_gram29_leftRows.map Grid.ofRows
private theorem box29512_1_gram29_left_eq : splitChild? row29512Orientation.signs box29512_1_gram29_run0 0 0 0 8 (135135560875757) false = box29512_1_gram29_left := by decide +kernel

private def box29512_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram29_run0 0 0 0 8 (135135560875757) true).map Grid.toRows)
private def box29512_1_gram29_right : Option (Grid 12) := box29512_1_gram29_rightRows.map Grid.ofRows
private theorem box29512_1_gram29_right_eq : splitChild? row29512Orientation.signs box29512_1_gram29_run0 0 0 0 8 (135135560875757) true = box29512_1_gram29_right := by decide +kernel

private def box29512_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram29_left.bind (run row29512Orientation.signs 2 0x80728740))).map Grid.toRows)
private def box29512_1_gram30_run0 : Option (Grid 12) := box29512_1_gram30_run0Rows.map Grid.ofRows
private theorem box29512_1_gram30_run0_eq : (box29512_1_gram29_left.bind (run row29512Orientation.signs 2 0x80728740)) = box29512_1_gram30_run0 := by decide +kernel

private theorem box29512_1_gram30_run : box29512_1_gram29_left.bind (run row29512Orientation.signs 2 0x80728740) = box29512_1_gram30_run0 :=
  box29512_1_gram30_run0_eq

def box29512_1_gram30 : Tree 12 := .close 2 0x80728740
private theorem box29512_1_gram30_checked : box29512_1_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram30_run (by decide +kernel)

private def box29512_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram29_right.bind (run row29512Orientation.signs 6 0x70a4a784a084a074a7808740))).map Grid.toRows)
private def box29512_1_gram31_run0 : Option (Grid 12) := box29512_1_gram31_run0Rows.map Grid.ofRows
private theorem box29512_1_gram31_run0_eq : (box29512_1_gram29_right.bind (run row29512Orientation.signs 6 0x70a4a784a084a074a7808740)) = box29512_1_gram31_run0 := by decide +kernel

private theorem box29512_1_gram31_run : box29512_1_gram29_right.bind (run row29512Orientation.signs 6 0x70a4a784a084a074a7808740) = box29512_1_gram31_run0 :=
  box29512_1_gram31_run0_eq

def box29512_1_gram31 : Tree 12 := .close 6 0x70a4a784a084a074a7808740
private theorem box29512_1_gram31_checked : box29512_1_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram31_run (by decide +kernel)

def box29512_1_gram29 : Tree 12 := .split 4 0x873181a483408140 0 8 (135135560875757) box29512_1_gram30 box29512_1_gram31
private theorem box29512_1_gram29_checked : box29512_1_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram29_run box29512_1_gram29_left_eq box29512_1_gram29_right_eq box29512_1_gram30_checked box29512_1_gram31_checked

private def box29512_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram28_right.bind (run row29512Orientation.signs 5 0x80728740873183408140))).map Grid.toRows)
private def box29512_1_gram32_run0 : Option (Grid 12) := box29512_1_gram32_run0Rows.map Grid.ofRows
private theorem box29512_1_gram32_run0_eq : (box29512_1_gram28_right.bind (run row29512Orientation.signs 5 0x80728740873183408140)) = box29512_1_gram32_run0 := by decide +kernel

private theorem box29512_1_gram32_run : box29512_1_gram28_right.bind (run row29512Orientation.signs 5 0x80728740873183408140) = box29512_1_gram32_run0 :=
  box29512_1_gram32_run0_eq

def box29512_1_gram32 : Tree 12 := .close 5 0x80728740873183408140
private theorem box29512_1_gram32_checked : box29512_1_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram32_run (by decide +kernel)

def box29512_1_gram28 : Tree 12 := .split 1 0x8130 4 8 (-85872992000668) box29512_1_gram29 box29512_1_gram32
private theorem box29512_1_gram28_checked : box29512_1_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram28_run box29512_1_gram28_left_eq box29512_1_gram28_right_eq box29512_1_gram29_checked box29512_1_gram32_checked

private theorem box29512_1_gram33_run : box29512_1_gram27_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram27_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram27_right

private def box29512_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram27_right 0 0 4 8 (-85872992000668) false).map Grid.toRows)
private def box29512_1_gram33_left : Option (Grid 12) := box29512_1_gram33_leftRows.map Grid.ofRows
private theorem box29512_1_gram33_left_eq : splitChild? row29512Orientation.signs box29512_1_gram27_right 0 0 4 8 (-85872992000668) false = box29512_1_gram33_left := by decide +kernel

private def box29512_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram27_right 0 0 4 8 (-85872992000668) true).map Grid.toRows)
private def box29512_1_gram33_right : Option (Grid 12) := box29512_1_gram33_rightRows.map Grid.ofRows
private theorem box29512_1_gram33_right_eq : splitChild? row29512Orientation.signs box29512_1_gram27_right 0 0 4 8 (-85872992000668) true = box29512_1_gram33_right := by decide +kernel

private theorem box29512_1_gram34_run : box29512_1_gram33_left.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram33_left :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram33_left

private def box29512_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram33_left 0 0 0 8 (181396356926838) false).map Grid.toRows)
private def box29512_1_gram34_left : Option (Grid 12) := box29512_1_gram34_leftRows.map Grid.ofRows
private theorem box29512_1_gram34_left_eq : splitChild? row29512Orientation.signs box29512_1_gram33_left 0 0 0 8 (181396356926838) false = box29512_1_gram34_left := by decide +kernel

private def box29512_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram33_left 0 0 0 8 (181396356926838) true).map Grid.toRows)
private def box29512_1_gram34_right : Option (Grid 12) := box29512_1_gram34_rightRows.map Grid.ofRows
private theorem box29512_1_gram34_right_eq : splitChild? row29512Orientation.signs box29512_1_gram33_left 0 0 0 8 (181396356926838) true = box29512_1_gram34_right := by decide +kernel

private def box29512_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram34_left.bind (run row29512Orientation.signs 20 0xa165a6846481a14061a5a16581a46487a1876187a087a78464727681874087314280834081408130))).map Grid.toRows)
private def box29512_1_gram35_run0 : Option (Grid 12) := box29512_1_gram35_run0Rows.map Grid.ofRows
private theorem box29512_1_gram35_run0_eq : (box29512_1_gram34_left.bind (run row29512Orientation.signs 20 0xa165a6846481a14061a5a16581a46487a1876187a087a78464727681874087314280834081408130)) = box29512_1_gram35_run0 := by decide +kernel

private theorem box29512_1_gram35_run : box29512_1_gram34_left.bind (run row29512Orientation.signs 20 0xa165a6846481a14061a5a16581a46487a1876187a087a78464727681874087314280834081408130) = box29512_1_gram35_run0 :=
  box29512_1_gram35_run0_eq

def box29512_1_gram35 : Tree 12 := .close 20 0xa165a6846481a14061a5a16581a46487a1876187a087a78464727681874087314280834081408130
private theorem box29512_1_gram35_checked : box29512_1_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram35_run (by decide +kernel)

private def box29512_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram34_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_1_gram36_run0 : Option (Grid 12) := box29512_1_gram36_run0Rows.map Grid.ofRows
private theorem box29512_1_gram36_run0_eq : (box29512_1_gram34_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_1_gram36_run0 := by decide +kernel

private theorem box29512_1_gram36_run : box29512_1_gram34_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_1_gram36_run0 :=
  box29512_1_gram36_run0_eq

private def box29512_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram36_run0 0 0 4 8 (-97738368295839) false).map Grid.toRows)
private def box29512_1_gram36_left : Option (Grid 12) := box29512_1_gram36_leftRows.map Grid.ofRows
private theorem box29512_1_gram36_left_eq : splitChild? row29512Orientation.signs box29512_1_gram36_run0 0 0 4 8 (-97738368295839) false = box29512_1_gram36_left := by decide +kernel

private def box29512_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram36_run0 0 0 4 8 (-97738368295839) true).map Grid.toRows)
private def box29512_1_gram36_right : Option (Grid 12) := box29512_1_gram36_rightRows.map Grid.ofRows
private theorem box29512_1_gram36_right_eq : splitChild? row29512Orientation.signs box29512_1_gram36_run0 0 0 4 8 (-97738368295839) true = box29512_1_gram36_right := by decide +kernel

private def box29512_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram36_left.bind (run row29512Orientation.signs 5 0x2130a284428032808340))).map Grid.toRows)
private def box29512_1_gram37_run0 : Option (Grid 12) := box29512_1_gram37_run0Rows.map Grid.ofRows
private theorem box29512_1_gram37_run0_eq : (box29512_1_gram36_left.bind (run row29512Orientation.signs 5 0x2130a284428032808340)) = box29512_1_gram37_run0 := by decide +kernel

private theorem box29512_1_gram37_run : box29512_1_gram36_left.bind (run row29512Orientation.signs 5 0x2130a284428032808340) = box29512_1_gram37_run0 :=
  box29512_1_gram37_run0_eq

private def box29512_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram37_run0 0 0 0 8 (192961555939608) false).map Grid.toRows)
private def box29512_1_gram37_left : Option (Grid 12) := box29512_1_gram37_leftRows.map Grid.ofRows
private theorem box29512_1_gram37_left_eq : splitChild? row29512Orientation.signs box29512_1_gram37_run0 0 0 0 8 (192961555939608) false = box29512_1_gram37_left := by decide +kernel

private def box29512_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram37_run0 0 0 0 8 (192961555939608) true).map Grid.toRows)
private def box29512_1_gram37_right : Option (Grid 12) := box29512_1_gram37_rightRows.map Grid.ofRows
private theorem box29512_1_gram37_right_eq : splitChild? row29512Orientation.signs box29512_1_gram37_run0 0 0 0 8 (192961555939608) true = box29512_1_gram37_right := by decide +kernel

private def box29512_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram37_left.bind (run row29512Orientation.signs 17 0xa165a6846184647276816481a1846184648264728742a13276814280328083408140))).map Grid.toRows)
private def box29512_1_gram38_run0 : Option (Grid 12) := box29512_1_gram38_run0Rows.map Grid.ofRows
private theorem box29512_1_gram38_run0_eq : (box29512_1_gram37_left.bind (run row29512Orientation.signs 17 0xa165a6846184647276816481a1846184648264728742a13276814280328083408140)) = box29512_1_gram38_run0 := by decide +kernel

private theorem box29512_1_gram38_run : box29512_1_gram37_left.bind (run row29512Orientation.signs 17 0xa165a6846184647276816481a1846184648264728742a13276814280328083408140) = box29512_1_gram38_run0 :=
  box29512_1_gram38_run0_eq

def box29512_1_gram38 : Tree 12 := .close 17 0xa165a6846184647276816481a1846184648264728742a13276814280328083408140
private theorem box29512_1_gram38_checked : box29512_1_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram38_run (by decide +kernel)

private def box29512_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram37_right.bind (run row29512Orientation.signs 19 0x817661a5a165a6846184647276816481a6518740618761a5a18464828742a132428032808140))).map Grid.toRows)
private def box29512_1_gram39_run0 : Option (Grid 12) := box29512_1_gram39_run0Rows.map Grid.ofRows
private theorem box29512_1_gram39_run0_eq : (box29512_1_gram37_right.bind (run row29512Orientation.signs 19 0x817661a5a165a6846184647276816481a6518740618761a5a18464828742a132428032808140)) = box29512_1_gram39_run0 := by decide +kernel

private theorem box29512_1_gram39_run : box29512_1_gram37_right.bind (run row29512Orientation.signs 19 0x817661a5a165a6846184647276816481a6518740618761a5a18464828742a132428032808140) = box29512_1_gram39_run0 :=
  box29512_1_gram39_run0_eq

def box29512_1_gram39 : Tree 12 := .close 19 0x817661a5a165a6846184647276816481a6518740618761a5a18464828742a132428032808140
private theorem box29512_1_gram39_checked : box29512_1_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram39_run (by decide +kernel)

def box29512_1_gram37 : Tree 12 := .split 5 0x2130a284428032808340 0 8 (192961555939608) box29512_1_gram38 box29512_1_gram39
private theorem box29512_1_gram37_checked : box29512_1_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram37_run box29512_1_gram37_left_eq box29512_1_gram37_right_eq box29512_1_gram38_checked box29512_1_gram39_checked

private def box29512_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram36_right.bind (run row29512Orientation.signs 19 0xa165a684648161a5a1846487a1876187a7846472768187408721213087314280328083408140))).map Grid.toRows)
private def box29512_1_gram40_run0 : Option (Grid 12) := box29512_1_gram40_run0Rows.map Grid.ofRows
private theorem box29512_1_gram40_run0_eq : (box29512_1_gram36_right.bind (run row29512Orientation.signs 19 0xa165a684648161a5a1846487a1876187a7846472768187408721213087314280328083408140)) = box29512_1_gram40_run0 := by decide +kernel

private theorem box29512_1_gram40_run : box29512_1_gram36_right.bind (run row29512Orientation.signs 19 0xa165a684648161a5a1846487a1876187a7846472768187408721213087314280328083408140) = box29512_1_gram40_run0 :=
  box29512_1_gram40_run0_eq

def box29512_1_gram40 : Tree 12 := .close 19 0xa165a684648161a5a1846487a1876187a7846472768187408721213087314280328083408140
private theorem box29512_1_gram40_checked : box29512_1_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram40_run (by decide +kernel)

def box29512_1_gram36 : Tree 12 := .split 2 0x81308320 4 8 (-97738368295839) box29512_1_gram37 box29512_1_gram40
private theorem box29512_1_gram36_checked : box29512_1_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram36_run box29512_1_gram36_left_eq box29512_1_gram36_right_eq box29512_1_gram37_checked box29512_1_gram40_checked

def box29512_1_gram34 : Tree 12 := .split 0 0x0 0 8 (181396356926838) box29512_1_gram35 box29512_1_gram36
private theorem box29512_1_gram34_checked : box29512_1_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram34_run box29512_1_gram34_left_eq box29512_1_gram34_right_eq box29512_1_gram35_checked box29512_1_gram36_checked

private theorem box29512_1_gram41_run : box29512_1_gram33_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram33_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram33_right

private def box29512_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram33_right 0 0 0 8 (181396356926838) false).map Grid.toRows)
private def box29512_1_gram41_left : Option (Grid 12) := box29512_1_gram41_leftRows.map Grid.ofRows
private theorem box29512_1_gram41_left_eq : splitChild? row29512Orientation.signs box29512_1_gram33_right 0 0 0 8 (181396356926838) false = box29512_1_gram41_left := by decide +kernel

private def box29512_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram33_right 0 0 0 8 (181396356926838) true).map Grid.toRows)
private def box29512_1_gram41_right : Option (Grid 12) := box29512_1_gram41_rightRows.map Grid.ofRows
private theorem box29512_1_gram41_right_eq : splitChild? row29512Orientation.signs box29512_1_gram33_right 0 0 0 8 (181396356926838) true = box29512_1_gram41_right := by decide +kernel

private def box29512_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram41_left.bind (run row29512Orientation.signs 20 0xa165a653a1406310a18761876087a7847184a0847682a08270828740a28487314280834081408130))).map Grid.toRows)
private def box29512_1_gram42_run0 : Option (Grid 12) := box29512_1_gram42_run0Rows.map Grid.ofRows
private theorem box29512_1_gram42_run0_eq : (box29512_1_gram41_left.bind (run row29512Orientation.signs 20 0xa165a653a1406310a18761876087a7847184a0847682a08270828740a28487314280834081408130)) = box29512_1_gram42_run0 := by decide +kernel

private theorem box29512_1_gram42_run : box29512_1_gram41_left.bind (run row29512Orientation.signs 20 0xa165a653a1406310a18761876087a7847184a0847682a08270828740a28487314280834081408130) = box29512_1_gram42_run0 :=
  box29512_1_gram42_run0_eq

def box29512_1_gram42 : Tree 12 := .close 20 0xa165a653a1406310a18761876087a7847184a0847682a08270828740a28487314280834081408130
private theorem box29512_1_gram42_checked : box29512_1_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram42_run (by decide +kernel)

private def box29512_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram41_right.bind (run row29512Orientation.signs 23 0x76b996b797b697819681768161a5a165a184a1876187a78471847681874087212130873132808340814081308320))).map Grid.toRows)
private def box29512_1_gram43_run0 : Option (Grid 12) := box29512_1_gram43_run0Rows.map Grid.ofRows
private theorem box29512_1_gram43_run0_eq : (box29512_1_gram41_right.bind (run row29512Orientation.signs 23 0x76b996b797b697819681768161a5a165a184a1876187a78471847681874087212130873132808340814081308320)) = box29512_1_gram43_run0 := by decide +kernel

private theorem box29512_1_gram43_run : box29512_1_gram41_right.bind (run row29512Orientation.signs 23 0x76b996b797b697819681768161a5a165a184a1876187a78471847681874087212130873132808340814081308320) = box29512_1_gram43_run0 :=
  box29512_1_gram43_run0_eq

def box29512_1_gram43 : Tree 12 := .close 23 0x76b996b797b697819681768161a5a165a184a1876187a78471847681874087212130873132808340814081308320
private theorem box29512_1_gram43_checked : box29512_1_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram43_run (by decide +kernel)

def box29512_1_gram41 : Tree 12 := .split 0 0x0 0 8 (181396356926838) box29512_1_gram42 box29512_1_gram43
private theorem box29512_1_gram41_checked : box29512_1_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram41_run box29512_1_gram41_left_eq box29512_1_gram41_right_eq box29512_1_gram42_checked box29512_1_gram43_checked

def box29512_1_gram33 : Tree 12 := .split 0 0x0 4 8 (-85872992000668) box29512_1_gram34 box29512_1_gram41
private theorem box29512_1_gram33_checked : box29512_1_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram33_run box29512_1_gram33_left_eq box29512_1_gram33_right_eq box29512_1_gram34_checked box29512_1_gram41_checked

def box29512_1_gram27 : Tree 12 := .split 1 0x8374 0 8 (158265958901298) box29512_1_gram28 box29512_1_gram33
private theorem box29512_1_gram27_checked : box29512_1_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram27_run box29512_1_gram27_left_eq box29512_1_gram27_right_eq box29512_1_gram28_checked box29512_1_gram33_checked

private theorem box29512_1_gram44_run : box29512_1_gram26_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram26_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram26_right

private def box29512_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram26_right 0 0 0 8 (158265958901298) false).map Grid.toRows)
private def box29512_1_gram44_left : Option (Grid 12) := box29512_1_gram44_leftRows.map Grid.ofRows
private theorem box29512_1_gram44_left_eq : splitChild? row29512Orientation.signs box29512_1_gram26_right 0 0 0 8 (158265958901298) false = box29512_1_gram44_left := by decide +kernel

private def box29512_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram26_right 0 0 0 8 (158265958901298) true).map Grid.toRows)
private def box29512_1_gram44_right : Option (Grid 12) := box29512_1_gram44_rightRows.map Grid.ofRows
private theorem box29512_1_gram44_right_eq : splitChild? row29512Orientation.signs box29512_1_gram26_right 0 0 0 8 (158265958901298) true = box29512_1_gram44_right := by decide +kernel

private def box29512_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram44_left.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_1_gram45_run0 : Option (Grid 12) := box29512_1_gram45_run0Rows.map Grid.ofRows
private theorem box29512_1_gram45_run0_eq : (box29512_1_gram44_left.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_1_gram45_run0 := by decide +kernel

private theorem box29512_1_gram45_run : box29512_1_gram44_left.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_1_gram45_run0 :=
  box29512_1_gram45_run0_eq

def box29512_1_gram45 : Tree 12 := .close 3 0x847242808740
private theorem box29512_1_gram45_checked : box29512_1_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram45_run (by decide +kernel)

private theorem box29512_1_gram46_run : box29512_1_gram44_right.bind (run row29512Orientation.signs 0 0x0) = box29512_1_gram44_right :=
  run_from_zero row29512Orientation.signs 0 box29512_1_gram44_right

private def box29512_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram44_right 0 0 4 8 (-38411486819983) false).map Grid.toRows)
private def box29512_1_gram46_left : Option (Grid 12) := box29512_1_gram46_leftRows.map Grid.ofRows
private theorem box29512_1_gram46_left_eq : splitChild? row29512Orientation.signs box29512_1_gram44_right 0 0 4 8 (-38411486819983) false = box29512_1_gram46_left := by decide +kernel

private def box29512_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram44_right 0 0 4 8 (-38411486819983) true).map Grid.toRows)
private def box29512_1_gram46_right : Option (Grid 12) := box29512_1_gram46_rightRows.map Grid.ofRows
private theorem box29512_1_gram46_right_eq : splitChild? row29512Orientation.signs box29512_1_gram44_right 0 0 4 8 (-38411486819983) true = box29512_1_gram46_right := by decide +kernel

private def box29512_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram46_left.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_1_gram47_run0 : Option (Grid 12) := box29512_1_gram47_run0Rows.map Grid.ofRows
private theorem box29512_1_gram47_run0_eq : (box29512_1_gram46_left.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_1_gram47_run0 := by decide +kernel

private theorem box29512_1_gram47_run : box29512_1_gram46_left.bind (run row29512Orientation.signs 2 0x87424280) = box29512_1_gram47_run0 :=
  box29512_1_gram47_run0_eq

private def box29512_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram47_run0 0 0 0 8 (181396356926838) false).map Grid.toRows)
private def box29512_1_gram47_left : Option (Grid 12) := box29512_1_gram47_leftRows.map Grid.ofRows
private theorem box29512_1_gram47_left_eq : splitChild? row29512Orientation.signs box29512_1_gram47_run0 0 0 0 8 (181396356926838) false = box29512_1_gram47_left := by decide +kernel

private def box29512_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_1_gram47_run0 0 0 0 8 (181396356926838) true).map Grid.toRows)
private def box29512_1_gram47_right : Option (Grid 12) := box29512_1_gram47_rightRows.map Grid.ofRows
private theorem box29512_1_gram47_right_eq : splitChild? row29512Orientation.signs box29512_1_gram47_run0 0 0 0 8 (181396356926838) true = box29512_1_gram47_right := by decide +kernel

private def box29512_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram47_left.bind (run row29512Orientation.signs 2 0x84708740))).map Grid.toRows)
private def box29512_1_gram48_run0 : Option (Grid 12) := box29512_1_gram48_run0Rows.map Grid.ofRows
private theorem box29512_1_gram48_run0_eq : (box29512_1_gram47_left.bind (run row29512Orientation.signs 2 0x84708740)) = box29512_1_gram48_run0 := by decide +kernel

private theorem box29512_1_gram48_run : box29512_1_gram47_left.bind (run row29512Orientation.signs 2 0x84708740) = box29512_1_gram48_run0 :=
  box29512_1_gram48_run0_eq

def box29512_1_gram48 : Tree 12 := .close 2 0x84708740
private theorem box29512_1_gram48_checked : box29512_1_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box29512_1_gram48_run (by decide +kernel)

private def box29512_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram47_right.bind (run row29512Orientation.signs 32 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482b0726072978142702170a74073406310b497a18761872187a0876087b276a7847184708494737682647297817681874090439481873142808340814081308320))).map Grid.toRows)
private def box29512_1_gram49_run0 : Option (Grid 12) := box29512_1_gram49_run0Rows.map Grid.ofRows
private theorem box29512_1_gram49_run0_eq : (box29512_1_gram47_right.bind (run row29512Orientation.signs 32 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482b0726072978142702170a74073406310b497a18761872187a0876087b276a7847184708494737682647297817681874090439481873142808340814081308320)) = box29512_1_gram49_run0 := by decide +kernel

private def box29512_1_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram49_run0.bind (run row29512Orientation.signs 32 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482))).map Grid.toRows)
private def box29512_1_gram49_run32 : Option (Grid 12) := box29512_1_gram49_run32Rows.map Grid.ofRows
private theorem box29512_1_gram49_run32_eq : (box29512_1_gram49_run0.bind (run row29512Orientation.signs 32 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482)) = box29512_1_gram49_run32 := by decide +kernel

private def box29512_1_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram49_run32.bind (run row29512Orientation.signs 1 0xa196))).map Grid.toRows)
private def box29512_1_gram49_run64 : Option (Grid 12) := box29512_1_gram49_run64Rows.map Grid.ofRows
private theorem box29512_1_gram49_run64_eq : (box29512_1_gram49_run32.bind (run row29512Orientation.signs 1 0xa196)) = box29512_1_gram49_run64 := by decide +kernel

private theorem box29512_1_gram49_run : box29512_1_gram47_right.bind (run row29512Orientation.signs 65 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482b0726072978142702170a74073406310b497a18761872187a0876087b276a7847184708494737682647297817681874090439481873142808340814081308320) = box29512_1_gram49_run64 :=
  run_from_eq row29512Orientation.signs 32 33 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482b0726072978142702170a74073406310b497a18761872187a0876087b276a7847184708494737682647297817681874090439481873142808340814081308320 box29512_1_gram49_run0_eq (run_from_eq row29512Orientation.signs 32 1 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482 box29512_1_gram49_run32_eq (box29512_1_gram49_run64_eq))

def box29512_1_gram49 : Tree 12 := .close 65 0xa196a98661a5a16596b461a49463a653913253a1968164819281a341b470a1406310639896b781a76487a08761a5a165b094a184a08483743274b0649473a6536482b0726072978142702170a74073406310b497a18761872187a0876087b276a7847184708494737682647297817681874090439481873142808340814081308320
private theorem box29512_1_gram49_checked : box29512_1_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram49_run (by decide +kernel)

def box29512_1_gram47 : Tree 12 := .split 2 0x87424280 0 8 (181396356926838) box29512_1_gram48 box29512_1_gram49
private theorem box29512_1_gram47_checked : box29512_1_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box29512_1_gram47_run box29512_1_gram47_left_eq box29512_1_gram47_right_eq box29512_1_gram48_checked box29512_1_gram49_checked

private def box29512_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_1_gram46_right.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_1_gram50_run0 : Option (Grid 12) := box29512_1_gram50_run0Rows.map Grid.ofRows
private theorem box29512_1_gram50_run0_eq : (box29512_1_gram46_right.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_1_gram50_run0 := by decide +kernel

private theorem box29512_1_gram50_run : box29512_1_gram46_right.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_1_gram50_run0 :=
  box29512_1_gram50_run0_eq

def box29512_1_gram50 : Tree 12 := .close 3 0x847242808740
private theorem box29512_1_gram50_checked : box29512_1_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box29512_1_gram50_run (by decide +kernel)

def box29512_1_gram46 : Tree 12 := .split 0 0x0 4 8 (-38411486819983) box29512_1_gram47 box29512_1_gram50
private theorem box29512_1_gram46_checked : box29512_1_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram46_run box29512_1_gram46_left_eq box29512_1_gram46_right_eq box29512_1_gram47_checked box29512_1_gram50_checked

def box29512_1_gram44 : Tree 12 := .split 0 0x0 0 8 (158265958901298) box29512_1_gram45 box29512_1_gram46
private theorem box29512_1_gram44_checked : box29512_1_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram44_run box29512_1_gram44_left_eq box29512_1_gram44_right_eq box29512_1_gram45_checked box29512_1_gram46_checked

def box29512_1_gram26 : Tree 12 := .split 0 0x0 4 8 (-62142239410325) box29512_1_gram27 box29512_1_gram44
private theorem box29512_1_gram26_checked : box29512_1_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram26_run box29512_1_gram26_left_eq box29512_1_gram26_right_eq box29512_1_gram27_checked box29512_1_gram44_checked

def box29512_1_gram24 : Tree 12 := .split 0 0x0 0 8 (112005162850217) box29512_1_gram25 box29512_1_gram26
private theorem box29512_1_gram24_checked : box29512_1_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_1_gram24_run box29512_1_gram24_left_eq box29512_1_gram24_right_eq box29512_1_gram25_checked box29512_1_gram26_checked

def box29512_1_gram0 : Tree 12 := .split 11 0xa740632054a3a1539743a04342703270734071407310 4 8 (-109603744591010) box29512_1_gram1 box29512_1_gram24
private theorem box29512_1_gram0_checked : box29512_1_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_1_start = true :=
  Tree.checkToFrom_split_eq box29512_1_gram0_run box29512_1_gram0_left_eq box29512_1_gram0_right_eq box29512_1_gram1_checked box29512_1_gram24_checked

def box29512_1 : CoherenceTree 12 := .box box29512_1_gram0

theorem box29512_1_checked : box29512_1.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box29512_1_gram0)
    box29512_1_start_eq box29512_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
