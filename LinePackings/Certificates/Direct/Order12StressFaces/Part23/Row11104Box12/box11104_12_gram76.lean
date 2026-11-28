module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

/-! # Gram checks for row 11104 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram0_right.bind (run row11104Orientation.signs 4 0x43656543b3864365))).map Grid.toRows)
private def box11104_12_gram76_run0 : Option (Grid 12) := box11104_12_gram76_run0Rows.map Grid.ofRows
private theorem box11104_12_gram76_run0_eq : (box11104_12_gram0_right.bind (run row11104Orientation.signs 4 0x43656543b3864365)) = box11104_12_gram76_run0 := by decide +kernel

private theorem box11104_12_gram76_run : box11104_12_gram0_right.bind (run row11104Orientation.signs 4 0x43656543b3864365) = box11104_12_gram76_run0 :=
  box11104_12_gram76_run0_eq

private def box11104_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram76_run0 0 0 3 4 (59668261742870) false).map Grid.toRows)
private def box11104_12_gram76_left : Option (Grid 12) := box11104_12_gram76_leftRows.map Grid.ofRows
private theorem box11104_12_gram76_left_eq : splitChild? row11104Orientation.signs box11104_12_gram76_run0 0 0 3 4 (59668261742870) false = box11104_12_gram76_left := by decide +kernel

private def box11104_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram76_run0 0 0 3 4 (59668261742870) true).map Grid.toRows)
private def box11104_12_gram76_right : Option (Grid 12) := box11104_12_gram76_rightRows.map Grid.ofRows
private theorem box11104_12_gram76_right_eq : splitChild? row11104Orientation.signs box11104_12_gram76_run0 0 0 3 4 (59668261742870) true = box11104_12_gram76_right := by decide +kernel

private def box11104_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram76_left.bind (run row11104Orientation.signs 7 0x3210213095839364326484536543))).map Grid.toRows)
private def box11104_12_gram77_run0 : Option (Grid 12) := box11104_12_gram77_run0Rows.map Grid.ofRows
private theorem box11104_12_gram77_run0_eq : (box11104_12_gram76_left.bind (run row11104Orientation.signs 7 0x3210213095839364326484536543)) = box11104_12_gram77_run0 := by decide +kernel

private theorem box11104_12_gram77_run : box11104_12_gram76_left.bind (run row11104Orientation.signs 7 0x3210213095839364326484536543) = box11104_12_gram77_run0 :=
  box11104_12_gram77_run0_eq

private def box11104_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram77_run0 0 0 3 6 (134705720933940) false).map Grid.toRows)
private def box11104_12_gram77_left : Option (Grid 12) := box11104_12_gram77_leftRows.map Grid.ofRows
private theorem box11104_12_gram77_left_eq : splitChild? row11104Orientation.signs box11104_12_gram77_run0 0 0 3 6 (134705720933940) false = box11104_12_gram77_left := by decide +kernel

private def box11104_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram77_run0 0 0 3 6 (134705720933940) true).map Grid.toRows)
private def box11104_12_gram77_right : Option (Grid 12) := box11104_12_gram77_rightRows.map Grid.ofRows
private theorem box11104_12_gram77_right_eq : splitChild? row11104Orientation.signs box11104_12_gram77_run0 0 0 3 6 (134705720933940) true = box11104_12_gram77_right := by decide +kernel

private def box11104_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram77_left.bind (run row11104Orientation.signs 7 0x8753756375617562876372635163))).map Grid.toRows)
private def box11104_12_gram78_run0 : Option (Grid 12) := box11104_12_gram78_run0Rows.map Grid.ofRows
private theorem box11104_12_gram78_run0_eq : (box11104_12_gram77_left.bind (run row11104Orientation.signs 7 0x8753756375617562876372635163)) = box11104_12_gram78_run0 := by decide +kernel

private theorem box11104_12_gram78_run : box11104_12_gram77_left.bind (run row11104Orientation.signs 7 0x8753756375617562876372635163) = box11104_12_gram78_run0 :=
  box11104_12_gram78_run0_eq

private def box11104_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram78_run0 0 0 3 4 (43128211613664) false).map Grid.toRows)
private def box11104_12_gram78_left : Option (Grid 12) := box11104_12_gram78_leftRows.map Grid.ofRows
private theorem box11104_12_gram78_left_eq : splitChild? row11104Orientation.signs box11104_12_gram78_run0 0 0 3 4 (43128211613664) false = box11104_12_gram78_left := by decide +kernel

private def box11104_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram78_run0 0 0 3 4 (43128211613664) true).map Grid.toRows)
private def box11104_12_gram78_right : Option (Grid 12) := box11104_12_gram78_rightRows.map Grid.ofRows
private theorem box11104_12_gram78_right_eq : splitChild? row11104Orientation.signs box11104_12_gram78_run0 0 0 3 4 (43128211613664) true = box11104_12_gram78_right := by decide +kernel

private def box11104_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram78_left.bind (run row11104Orientation.signs 11 0x321075b8b573213075b8b39893643264b59395436543))).map Grid.toRows)
private def box11104_12_gram79_run0 : Option (Grid 12) := box11104_12_gram79_run0Rows.map Grid.ofRows
private theorem box11104_12_gram79_run0_eq : (box11104_12_gram78_left.bind (run row11104Orientation.signs 11 0x321075b8b573213075b8b39893643264b59395436543)) = box11104_12_gram79_run0 := by decide +kernel

private theorem box11104_12_gram79_run : box11104_12_gram78_left.bind (run row11104Orientation.signs 11 0x321075b8b573213075b8b39893643264b59395436543) = box11104_12_gram79_run0 :=
  box11104_12_gram79_run0_eq

private def box11104_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram79_run0 0 0 3 6 (123217209236475) false).map Grid.toRows)
private def box11104_12_gram79_left : Option (Grid 12) := box11104_12_gram79_leftRows.map Grid.ofRows
private theorem box11104_12_gram79_left_eq : splitChild? row11104Orientation.signs box11104_12_gram79_run0 0 0 3 6 (123217209236475) false = box11104_12_gram79_left := by decide +kernel

private def box11104_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram79_run0 0 0 3 6 (123217209236475) true).map Grid.toRows)
private def box11104_12_gram79_right : Option (Grid 12) := box11104_12_gram79_rightRows.map Grid.ofRows
private theorem box11104_12_gram79_right_eq : splitChild? row11104Orientation.signs box11104_12_gram79_run0 0 0 3 6 (123217209236475) true = box11104_12_gram79_right := by decide +kernel

private def box11104_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram79_left.bind (run row11104Orientation.signs 32 0xb375b365b673b573657375636532321075b853b853b7b386b376b6853265b673b573657375638753213075b853b8b376b6853265b57365738753864375b8b67375638753845353b8b3979364b57387637563))).map Grid.toRows)
private def box11104_12_gram80_run0 : Option (Grid 12) := box11104_12_gram80_run0Rows.map Grid.ofRows
private theorem box11104_12_gram80_run0_eq : (box11104_12_gram79_left.bind (run row11104Orientation.signs 32 0xb375b365b673b573657375636532321075b853b853b7b386b376b6853265b673b573657375638753213075b853b8b376b6853265b57365738753864375b8b67375638753845353b8b3979364b57387637563)) = box11104_12_gram80_run0 := by decide +kernel

private def box11104_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram80_run0.bind (run row11104Orientation.signs 9 0xb375b365b673b573657375636532321075b8))).map Grid.toRows)
private def box11104_12_gram80_run32 : Option (Grid 12) := box11104_12_gram80_run32Rows.map Grid.ofRows
private theorem box11104_12_gram80_run32_eq : (box11104_12_gram80_run0.bind (run row11104Orientation.signs 9 0xb375b365b673b573657375636532321075b8)) = box11104_12_gram80_run32 := by decide +kernel

private theorem box11104_12_gram80_run : box11104_12_gram79_left.bind (run row11104Orientation.signs 41 0xb375b365b673b573657375636532321075b853b853b7b386b376b6853265b673b573657375638753213075b853b8b376b6853265b57365738753864375b8b67375638753845353b8b3979364b57387637563) = box11104_12_gram80_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0xb375b365b673b573657375636532321075b853b853b7b386b376b6853265b673b573657375638753213075b853b8b376b6853265b57365738753864375b8b67375638753845353b8b3979364b57387637563 box11104_12_gram80_run0_eq (box11104_12_gram80_run32_eq)

def box11104_12_gram80 : Tree 12 := .close 41 0xb375b365b673b573657375636532321075b853b853b7b386b376b6853265b673b573657375638753213075b853b8b376b6853265b57365738753864375b8b67375638753845353b8b3979364b57387637563
private theorem box11104_12_gram80_checked : box11104_12_gram80.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram80_run (by decide +kernel)

private def box11104_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram79_right.bind (run row11104Orientation.signs 17 0xb375538475b35483b5737563845375b853b8b398b3979364b5738763756384636543))).map Grid.toRows)
private def box11104_12_gram81_run0 : Option (Grid 12) := box11104_12_gram81_run0Rows.map Grid.ofRows
private theorem box11104_12_gram81_run0_eq : (box11104_12_gram79_right.bind (run row11104Orientation.signs 17 0xb375538475b35483b5737563845375b853b8b398b3979364b5738763756384636543)) = box11104_12_gram81_run0 := by decide +kernel

private theorem box11104_12_gram81_run : box11104_12_gram79_right.bind (run row11104Orientation.signs 17 0xb375538475b35483b5737563845375b853b8b398b3979364b5738763756384636543) = box11104_12_gram81_run0 :=
  box11104_12_gram81_run0_eq

def box11104_12_gram81 : Tree 12 := .close 17 0xb375538475b35483b5737563845375b853b8b398b3979364b5738763756384636543
private theorem box11104_12_gram81_checked : box11104_12_gram81.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram81_run (by decide +kernel)

def box11104_12_gram79 : Tree 12 := .split 11 0x321075b8b573213075b8b39893643264b59395436543 3 6 (123217209236475) box11104_12_gram80 box11104_12_gram81
private theorem box11104_12_gram79_checked : box11104_12_gram79.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram79_run box11104_12_gram79_left_eq box11104_12_gram79_right_eq box11104_12_gram80_checked box11104_12_gram81_checked

private def box11104_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram78_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_12_gram82_run0 : Option (Grid 12) := box11104_12_gram82_run0Rows.map Grid.ofRows
private theorem box11104_12_gram82_run0_eq : (box11104_12_gram78_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_12_gram82_run0 := by decide +kernel

private theorem box11104_12_gram82_run : box11104_12_gram78_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_12_gram82_run0 :=
  box11104_12_gram82_run0_eq

def box11104_12_gram82 : Tree 12 := .close 3 0x432032644031
private theorem box11104_12_gram82_checked : box11104_12_gram82.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram82_run (by decide +kernel)

def box11104_12_gram78 : Tree 12 := .split 7 0x8753756375617562876372635163 3 4 (43128211613664) box11104_12_gram79 box11104_12_gram82
private theorem box11104_12_gram78_checked : box11104_12_gram78.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram78_run box11104_12_gram78_left_eq box11104_12_gram78_right_eq box11104_12_gram79_checked box11104_12_gram82_checked

private def box11104_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram77_right.bind (run row11104Orientation.signs 7 0x63b7b386b6858694b58484636543))).map Grid.toRows)
private def box11104_12_gram83_run0 : Option (Grid 12) := box11104_12_gram83_run0Rows.map Grid.ofRows
private theorem box11104_12_gram83_run0_eq : (box11104_12_gram77_right.bind (run row11104Orientation.signs 7 0x63b7b386b6858694b58484636543)) = box11104_12_gram83_run0 := by decide +kernel

private theorem box11104_12_gram83_run : box11104_12_gram77_right.bind (run row11104Orientation.signs 7 0x63b7b386b6858694b58484636543) = box11104_12_gram83_run0 :=
  box11104_12_gram83_run0_eq

def box11104_12_gram83 : Tree 12 := .close 7 0x63b7b386b6858694b58484636543
private theorem box11104_12_gram83_checked : box11104_12_gram83.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram83_run (by decide +kernel)

def box11104_12_gram77 : Tree 12 := .split 7 0x3210213095839364326484536543 3 6 (134705720933940) box11104_12_gram78 box11104_12_gram83
private theorem box11104_12_gram77_checked : box11104_12_gram77.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram77_run box11104_12_gram77_left_eq box11104_12_gram77_right_eq box11104_12_gram78_checked box11104_12_gram83_checked

private def box11104_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram76_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_12_gram84_run0 : Option (Grid 12) := box11104_12_gram84_run0Rows.map Grid.ofRows
private theorem box11104_12_gram84_run0_eq : (box11104_12_gram76_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_12_gram84_run0 := by decide +kernel

private theorem box11104_12_gram84_run : box11104_12_gram76_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_12_gram84_run0 :=
  box11104_12_gram84_run0_eq

def box11104_12_gram84 : Tree 12 := .close 3 0x432032644031
private theorem box11104_12_gram84_checked : box11104_12_gram84.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram84_run (by decide +kernel)

def box11104_12_gram76 : Tree 12 := .split 4 0x43656543b3864365 3 4 (59668261742870) box11104_12_gram77 box11104_12_gram84
theorem box11104_12_gram76_checked : box11104_12_gram76.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram76_run box11104_12_gram76_left_eq box11104_12_gram76_right_eq box11104_12_gram77_checked box11104_12_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
