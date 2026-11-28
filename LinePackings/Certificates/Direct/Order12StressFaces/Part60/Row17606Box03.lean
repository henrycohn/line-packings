module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box17606_3_start : Option (Grid 12) := box17606_3_startRows.map Grid.ofRows
private theorem box17606_3_start_eq : (some (angleStart row17606Pattern row17606Cuts (204896190859312, 205265626766245))) = box17606_3_start := by decide +kernel

private def box17606_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_start.bind (run row17606Orientation.signs 6 0x213032102130321021303210))).map Grid.toRows)
private def box17606_3_gram0_run0 : Option (Grid 12) := box17606_3_gram0_run0Rows.map Grid.ofRows
private theorem box17606_3_gram0_run0_eq : (box17606_3_start.bind (run row17606Orientation.signs 6 0x213032102130321021303210)) = box17606_3_gram0_run0 := by decide +kernel

private theorem box17606_3_gram0_run : box17606_3_start.bind (run row17606Orientation.signs 6 0x213032102130321021303210) = box17606_3_gram0_run0 :=
  box17606_3_gram0_run0_eq

private def box17606_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram0_run0 0 0 0 5 (113378073571005) false).map Grid.toRows)
private def box17606_3_gram0_left : Option (Grid 12) := box17606_3_gram0_leftRows.map Grid.ofRows
private theorem box17606_3_gram0_left_eq : splitChild? row17606Orientation.signs box17606_3_gram0_run0 0 0 0 5 (113378073571005) false = box17606_3_gram0_left := by decide +kernel

private def box17606_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram0_run0 0 0 0 5 (113378073571005) true).map Grid.toRows)
private def box17606_3_gram0_right : Option (Grid 12) := box17606_3_gram0_rightRows.map Grid.ofRows
private theorem box17606_3_gram0_right_eq : splitChild? row17606Orientation.signs box17606_3_gram0_run0 0 0 0 5 (113378073571005) true = box17606_3_gram0_right := by decide +kernel

private theorem box17606_3_gram1_run : box17606_3_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_3_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_3_gram0_left

private def box17606_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram0_left 0 0 1 5 (113378073571005) false).map Grid.toRows)
private def box17606_3_gram1_left : Option (Grid 12) := box17606_3_gram1_leftRows.map Grid.ofRows
private theorem box17606_3_gram1_left_eq : splitChild? row17606Orientation.signs box17606_3_gram0_left 0 0 1 5 (113378073571005) false = box17606_3_gram1_left := by decide +kernel

private def box17606_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram0_left 0 0 1 5 (113378073571005) true).map Grid.toRows)
private def box17606_3_gram1_right : Option (Grid 12) := box17606_3_gram1_rightRows.map Grid.ofRows
private theorem box17606_3_gram1_right_eq : splitChild? row17606Orientation.signs box17606_3_gram0_left 0 0 1 5 (113378073571005) true = box17606_3_gram1_right := by decide +kernel

private theorem box17606_3_gram2_run : box17606_3_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_3_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_3_gram1_left

private def box17606_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram1_left 0 0 0 5 (67434296973385) false).map Grid.toRows)
private def box17606_3_gram2_left : Option (Grid 12) := box17606_3_gram2_leftRows.map Grid.ofRows
private theorem box17606_3_gram2_left_eq : splitChild? row17606Orientation.signs box17606_3_gram1_left 0 0 0 5 (67434296973385) false = box17606_3_gram2_left := by decide +kernel

private def box17606_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram1_left 0 0 0 5 (67434296973385) true).map Grid.toRows)
private def box17606_3_gram2_right : Option (Grid 12) := box17606_3_gram2_rightRows.map Grid.ofRows
private theorem box17606_3_gram2_right_eq : splitChild? row17606Orientation.signs box17606_3_gram1_left 0 0 0 5 (67434296973385) true = box17606_3_gram2_right := by decide +kernel

private def box17606_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram2_left.bind (run row17606Orientation.signs 5 0x9750509797a570529560))).map Grid.toRows)
private def box17606_3_gram3_run0 : Option (Grid 12) := box17606_3_gram3_run0Rows.map Grid.ofRows
private theorem box17606_3_gram3_run0_eq : (box17606_3_gram2_left.bind (run row17606Orientation.signs 5 0x9750509797a570529560)) = box17606_3_gram3_run0 := by decide +kernel

private theorem box17606_3_gram3_run : box17606_3_gram2_left.bind (run row17606Orientation.signs 5 0x9750509797a570529560) = box17606_3_gram3_run0 :=
  box17606_3_gram3_run0_eq

def box17606_3_gram3 : Tree 12 := .close 5 0x9750509797a570529560
private theorem box17606_3_gram3_checked : box17606_3_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_3_gram3_run (by decide +kernel)

private def box17606_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram2_right.bind (run row17606Orientation.signs 8 0x509797a570957590975097a595606052))).map Grid.toRows)
private def box17606_3_gram4_run0 : Option (Grid 12) := box17606_3_gram4_run0Rows.map Grid.ofRows
private theorem box17606_3_gram4_run0_eq : (box17606_3_gram2_right.bind (run row17606Orientation.signs 8 0x509797a570957590975097a595606052)) = box17606_3_gram4_run0 := by decide +kernel

private theorem box17606_3_gram4_run : box17606_3_gram2_right.bind (run row17606Orientation.signs 8 0x509797a570957590975097a595606052) = box17606_3_gram4_run0 :=
  box17606_3_gram4_run0_eq

def box17606_3_gram4 : Tree 12 := .close 8 0x509797a570957590975097a595606052
private theorem box17606_3_gram4_checked : box17606_3_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box17606_3_gram4_run (by decide +kernel)

def box17606_3_gram2 : Tree 12 := .split 0 0x0 0 5 (67434296973385) box17606_3_gram3 box17606_3_gram4
private theorem box17606_3_gram2_checked : box17606_3_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_3_gram2_run box17606_3_gram2_left_eq box17606_3_gram2_right_eq box17606_3_gram3_checked box17606_3_gram4_checked

private def box17606_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram1_right.bind (run row17606Orientation.signs 32 0xa820a287a087a895a0959085a875985385b18521532182708130807282b17095b15497a595602150954053205120a041946021303210405150212150213051203210502121303210213032102150))).map Grid.toRows)
private def box17606_3_gram5_run0 : Option (Grid 12) := box17606_3_gram5_run0Rows.map Grid.ofRows
private theorem box17606_3_gram5_run0_eq : (box17606_3_gram1_right.bind (run row17606Orientation.signs 32 0xa820a287a087a895a0959085a875985385b18521532182708130807282b17095b15497a595602150954053205120a041946021303210405150212150213051203210502121303210213032102150)) = box17606_3_gram5_run0 := by decide +kernel

private def box17606_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram5_run0.bind (run row17606Orientation.signs 7 0xa820a287a087a895a0959085a875))).map Grid.toRows)
private def box17606_3_gram5_run32 : Option (Grid 12) := box17606_3_gram5_run32Rows.map Grid.ofRows
private theorem box17606_3_gram5_run32_eq : (box17606_3_gram5_run0.bind (run row17606Orientation.signs 7 0xa820a287a087a895a0959085a875)) = box17606_3_gram5_run32 := by decide +kernel

private theorem box17606_3_gram5_run : box17606_3_gram1_right.bind (run row17606Orientation.signs 39 0xa820a287a087a895a0959085a875985385b18521532182708130807282b17095b15497a595602150954053205120a041946021303210405150212150213051203210502121303210213032102150) = box17606_3_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 7 0xa820a287a087a895a0959085a875985385b18521532182708130807282b17095b15497a595602150954053205120a041946021303210405150212150213051203210502121303210213032102150 box17606_3_gram5_run0_eq (box17606_3_gram5_run32_eq)

def box17606_3_gram5 : Tree 12 := .close 39 0xa820a287a087a895a0959085a875985385b18521532182708130807282b17095b15497a595602150954053205120a041946021303210405150212150213051203210502121303210213032102150
private theorem box17606_3_gram5_checked : box17606_3_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17606_3_gram5_run (by decide +kernel)

def box17606_3_gram1 : Tree 12 := .split 0 0x0 1 5 (113378073571005) box17606_3_gram2 box17606_3_gram5
private theorem box17606_3_gram1_checked : box17606_3_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_3_gram1_run box17606_3_gram1_left_eq box17606_3_gram1_right_eq box17606_3_gram2_checked box17606_3_gram5_checked

private theorem box17606_3_gram6_run : box17606_3_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_3_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_3_gram0_right

private def box17606_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram0_right 0 0 1 5 (113378073571005) false).map Grid.toRows)
private def box17606_3_gram6_left : Option (Grid 12) := box17606_3_gram6_leftRows.map Grid.ofRows
private theorem box17606_3_gram6_left_eq : splitChild? row17606Orientation.signs box17606_3_gram0_right 0 0 1 5 (113378073571005) false = box17606_3_gram6_left := by decide +kernel

private def box17606_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram0_right 0 0 1 5 (113378073571005) true).map Grid.toRows)
private def box17606_3_gram6_right : Option (Grid 12) := box17606_3_gram6_rightRows.map Grid.ofRows
private theorem box17606_3_gram6_right_eq : splitChild? row17606Orientation.signs box17606_3_gram0_right 0 0 1 5 (113378073571005) true = box17606_3_gram6_right := by decide +kernel

private theorem box17606_3_gram7_run : box17606_3_gram6_left.bind (run row17606Orientation.signs 0 0x0) = box17606_3_gram6_left :=
  run_from_zero row17606Orientation.signs 0 box17606_3_gram6_left

private def box17606_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram6_left 0 0 1 5 (67434296973385) false).map Grid.toRows)
private def box17606_3_gram7_left : Option (Grid 12) := box17606_3_gram7_leftRows.map Grid.ofRows
private theorem box17606_3_gram7_left_eq : splitChild? row17606Orientation.signs box17606_3_gram6_left 0 0 1 5 (67434296973385) false = box17606_3_gram7_left := by decide +kernel

private def box17606_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram6_left 0 0 1 5 (67434296973385) true).map Grid.toRows)
private def box17606_3_gram7_right : Option (Grid 12) := box17606_3_gram7_rightRows.map Grid.ofRows
private theorem box17606_3_gram7_right_eq : splitChild? row17606Orientation.signs box17606_3_gram6_left 0 0 1 5 (67434296973385) true = box17606_3_gram7_right := by decide +kernel

private def box17606_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram7_left.bind (run row17606Orientation.signs 8 0x51a7518771a5a1857185a875715485b1))).map Grid.toRows)
private def box17606_3_gram8_run0 : Option (Grid 12) := box17606_3_gram8_run0Rows.map Grid.ofRows
private theorem box17606_3_gram8_run0_eq : (box17606_3_gram7_left.bind (run row17606Orientation.signs 8 0x51a7518771a5a1857185a875715485b1)) = box17606_3_gram8_run0 := by decide +kernel

private theorem box17606_3_gram8_run : box17606_3_gram7_left.bind (run row17606Orientation.signs 8 0x51a7518771a5a1857185a875715485b1) = box17606_3_gram8_run0 :=
  box17606_3_gram8_run0_eq

def box17606_3_gram8 : Tree 12 := .close 8 0x51a7518771a5a1857185a875715485b1
private theorem box17606_3_gram8_checked : box17606_3_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box17606_3_gram8_run (by decide +kernel)

private def box17606_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram7_right.bind (run row17606Orientation.signs 9 0xa87585b1a581a85151a881a5a87585b1b154))).map Grid.toRows)
private def box17606_3_gram9_run0 : Option (Grid 12) := box17606_3_gram9_run0Rows.map Grid.ofRows
private theorem box17606_3_gram9_run0_eq : (box17606_3_gram7_right.bind (run row17606Orientation.signs 9 0xa87585b1a581a85151a881a5a87585b1b154)) = box17606_3_gram9_run0 := by decide +kernel

private theorem box17606_3_gram9_run : box17606_3_gram7_right.bind (run row17606Orientation.signs 9 0xa87585b1a581a85151a881a5a87585b1b154) = box17606_3_gram9_run0 :=
  box17606_3_gram9_run0_eq

def box17606_3_gram9 : Tree 12 := .close 9 0xa87585b1a581a85151a881a5a87585b1b154
private theorem box17606_3_gram9_checked : box17606_3_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box17606_3_gram9_run (by decide +kernel)

def box17606_3_gram7 : Tree 12 := .split 0 0x0 1 5 (67434296973385) box17606_3_gram8 box17606_3_gram9
private theorem box17606_3_gram7_checked : box17606_3_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box17606_3_gram7_run box17606_3_gram7_left_eq box17606_3_gram7_right_eq box17606_3_gram8_checked box17606_3_gram9_checked

private theorem box17606_3_gram10_run : box17606_3_gram6_right.bind (run row17606Orientation.signs 0 0x0) = box17606_3_gram6_right :=
  run_from_zero row17606Orientation.signs 0 box17606_3_gram6_right

private def box17606_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram6_right 0 0 0 5 (159321850168625) false).map Grid.toRows)
private def box17606_3_gram10_left : Option (Grid 12) := box17606_3_gram10_leftRows.map Grid.ofRows
private theorem box17606_3_gram10_left_eq : splitChild? row17606Orientation.signs box17606_3_gram6_right 0 0 0 5 (159321850168625) false = box17606_3_gram10_left := by decide +kernel

private def box17606_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram6_right 0 0 0 5 (159321850168625) true).map Grid.toRows)
private def box17606_3_gram10_right : Option (Grid 12) := box17606_3_gram10_rightRows.map Grid.ofRows
private theorem box17606_3_gram10_right_eq : splitChild? row17606Orientation.signs box17606_3_gram6_right 0 0 0 5 (159321850168625) true = box17606_3_gram10_right := by decide +kernel

private def box17606_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram10_left.bind (run row17606Orientation.signs 3 0x956292606052))).map Grid.toRows)
private def box17606_3_gram11_run0 : Option (Grid 12) := box17606_3_gram11_run0Rows.map Grid.ofRows
private theorem box17606_3_gram11_run0_eq : (box17606_3_gram10_left.bind (run row17606Orientation.signs 3 0x956292606052)) = box17606_3_gram11_run0 := by decide +kernel

private theorem box17606_3_gram11_run : box17606_3_gram10_left.bind (run row17606Orientation.signs 3 0x956292606052) = box17606_3_gram11_run0 :=
  box17606_3_gram11_run0_eq

private def box17606_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram11_run0 0 0 1 5 (159321850168625) false).map Grid.toRows)
private def box17606_3_gram11_left : Option (Grid 12) := box17606_3_gram11_leftRows.map Grid.ofRows
private theorem box17606_3_gram11_left_eq : splitChild? row17606Orientation.signs box17606_3_gram11_run0 0 0 1 5 (159321850168625) false = box17606_3_gram11_left := by decide +kernel

private def box17606_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram11_run0 0 0 1 5 (159321850168625) true).map Grid.toRows)
private def box17606_3_gram11_right : Option (Grid 12) := box17606_3_gram11_rightRows.map Grid.ofRows
private theorem box17606_3_gram11_right_eq : splitChild? row17606Orientation.signs box17606_3_gram11_run0 0 0 1 5 (159321850168625) true = box17606_3_gram11_right := by decide +kernel

private def box17606_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram11_left.bind (run row17606Orientation.signs 5 0x82b19460b15440512150))).map Grid.toRows)
private def box17606_3_gram12_run0 : Option (Grid 12) := box17606_3_gram12_run0Rows.map Grid.ofRows
private theorem box17606_3_gram12_run0_eq : (box17606_3_gram11_left.bind (run row17606Orientation.signs 5 0x82b19460b15440512150)) = box17606_3_gram12_run0 := by decide +kernel

private theorem box17606_3_gram12_run : box17606_3_gram11_left.bind (run row17606Orientation.signs 5 0x82b19460b15440512150) = box17606_3_gram12_run0 :=
  box17606_3_gram12_run0_eq

private def box17606_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram12_run0 0 0 0 5 (136349961869815) false).map Grid.toRows)
private def box17606_3_gram12_left : Option (Grid 12) := box17606_3_gram12_leftRows.map Grid.ofRows
private theorem box17606_3_gram12_left_eq : splitChild? row17606Orientation.signs box17606_3_gram12_run0 0 0 0 5 (136349961869815) false = box17606_3_gram12_left := by decide +kernel

private def box17606_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram12_run0 0 0 0 5 (136349961869815) true).map Grid.toRows)
private def box17606_3_gram12_right : Option (Grid 12) := box17606_3_gram12_rightRows.map Grid.ofRows
private theorem box17606_3_gram12_right_eq : splitChild? row17606Orientation.signs box17606_3_gram12_run0 0 0 0 5 (136349961869815) true = box17606_3_gram12_right := by decide +kernel

private def box17606_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram12_left.bind (run row17606Orientation.signs 14 0xa297a287928797a5a89582959785985385b182b18521956021505310))).map Grid.toRows)
private def box17606_3_gram13_run0 : Option (Grid 12) := box17606_3_gram13_run0Rows.map Grid.ofRows
private theorem box17606_3_gram13_run0_eq : (box17606_3_gram12_left.bind (run row17606Orientation.signs 14 0xa297a287928797a5a89582959785985385b182b18521956021505310)) = box17606_3_gram13_run0 := by decide +kernel

private theorem box17606_3_gram13_run : box17606_3_gram12_left.bind (run row17606Orientation.signs 14 0xa297a287928797a5a89582959785985385b182b18521956021505310) = box17606_3_gram13_run0 :=
  box17606_3_gram13_run0_eq

def box17606_3_gram13 : Tree 12 := .close 14 0xa297a287928797a5a89582959785985385b182b18521956021505310
private theorem box17606_3_gram13_checked : box17606_3_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box17606_3_gram13_run (by decide +kernel)

private def box17606_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram12_right.bind (run row17606Orientation.signs 14 0x328773a5a39532419560425043a9a385a875605285b1852121505310))).map Grid.toRows)
private def box17606_3_gram14_run0 : Option (Grid 12) := box17606_3_gram14_run0Rows.map Grid.ofRows
private theorem box17606_3_gram14_run0_eq : (box17606_3_gram12_right.bind (run row17606Orientation.signs 14 0x328773a5a39532419560425043a9a385a875605285b1852121505310)) = box17606_3_gram14_run0 := by decide +kernel

private theorem box17606_3_gram14_run : box17606_3_gram12_right.bind (run row17606Orientation.signs 14 0x328773a5a39532419560425043a9a385a875605285b1852121505310) = box17606_3_gram14_run0 :=
  box17606_3_gram14_run0_eq

def box17606_3_gram14 : Tree 12 := .close 14 0x328773a5a39532419560425043a9a385a875605285b1852121505310
private theorem box17606_3_gram14_checked : box17606_3_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box17606_3_gram14_run (by decide +kernel)

def box17606_3_gram12 : Tree 12 := .split 5 0x82b19460b15440512150 0 5 (136349961869815) box17606_3_gram13 box17606_3_gram14
private theorem box17606_3_gram12_checked : box17606_3_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box17606_3_gram12_run box17606_3_gram12_left_eq box17606_3_gram12_right_eq box17606_3_gram13_checked box17606_3_gram14_checked

private def box17606_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram11_right.bind (run row17606Orientation.signs 32 0x4321213043a9328794b573a5a395a375753282b12130321073b85396b79521b4b354b983b34263424321b960956021303210b08342539052b942b642b342b042803282b19231432121305320321097a59265b35421544253914343219560213053203210215442539543432194604250213043203210b1542154b05440515310))).map Grid.toRows)
private def box17606_3_gram15_run0 : Option (Grid 12) := box17606_3_gram15_run0Rows.map Grid.ofRows
private theorem box17606_3_gram15_run0_eq : (box17606_3_gram11_right.bind (run row17606Orientation.signs 32 0x4321213043a9328794b573a5a395a375753282b12130321073b85396b79521b4b354b983b34263424321b960956021303210b08342539052b942b642b342b042803282b19231432121305320321097a59265b35421544253914343219560213053203210215442539543432194604250213043203210b1542154b05440515310)) = box17606_3_gram15_run0 := by decide +kernel

private def box17606_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram15_run0.bind (run row17606Orientation.signs 32 0x4321213043a9328794b573a5a395a375753282b12130321073b85396b79521b4b354b983b34263424321b960956021303210b08342539052b942b642b342b042))).map Grid.toRows)
private def box17606_3_gram15_run32 : Option (Grid 12) := box17606_3_gram15_run32Rows.map Grid.ofRows
private theorem box17606_3_gram15_run32_eq : (box17606_3_gram15_run0.bind (run row17606Orientation.signs 32 0x4321213043a9328794b573a5a395a375753282b12130321073b85396b79521b4b354b983b34263424321b960956021303210b08342539052b942b642b342b042)) = box17606_3_gram15_run32 := by decide +kernel

private theorem box17606_3_gram15_run : box17606_3_gram11_right.bind (run row17606Orientation.signs 64 0x4321213043a9328794b573a5a395a375753282b12130321073b85396b79521b4b354b983b34263424321b960956021303210b08342539052b942b642b342b042803282b19231432121305320321097a59265b35421544253914343219560213053203210215442539543432194604250213043203210b1542154b05440515310) = box17606_3_gram15_run32 :=
  run_from_eq row17606Orientation.signs 32 32 0x4321213043a9328794b573a5a395a375753282b12130321073b85396b79521b4b354b983b34263424321b960956021303210b08342539052b942b642b342b042803282b19231432121305320321097a59265b35421544253914343219560213053203210215442539543432194604250213043203210b1542154b05440515310 box17606_3_gram15_run0_eq (box17606_3_gram15_run32_eq)

def box17606_3_gram15 : Tree 12 := .close 64 0x4321213043a9328794b573a5a395a375753282b12130321073b85396b79521b4b354b983b34263424321b960956021303210b08342539052b942b642b342b042803282b19231432121305320321097a59265b35421544253914343219560213053203210215442539543432194604250213043203210b1542154b05440515310
private theorem box17606_3_gram15_checked : box17606_3_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box17606_3_gram15_run (by decide +kernel)

def box17606_3_gram11 : Tree 12 := .split 3 0x956292606052 1 5 (159321850168625) box17606_3_gram12 box17606_3_gram15
private theorem box17606_3_gram11_checked : box17606_3_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box17606_3_gram11_run box17606_3_gram11_left_eq box17606_3_gram11_right_eq box17606_3_gram12_checked box17606_3_gram15_checked

private def box17606_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram10_right.bind (run row17606Orientation.signs 32 0x425340524031324043104253405232405396425363403240431053964253403163403240431053964052403163404310403142504310405240314250431040314310605240525310))).map Grid.toRows)
private def box17606_3_gram16_run0 : Option (Grid 12) := box17606_3_gram16_run0Rows.map Grid.ofRows
private theorem box17606_3_gram16_run0_eq : (box17606_3_gram10_right.bind (run row17606Orientation.signs 32 0x425340524031324043104253405232405396425363403240431053964253403163403240431053964052403163404310403142504310405240314250431040314310605240525310)) = box17606_3_gram16_run0 := by decide +kernel

private def box17606_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram16_run0.bind (run row17606Orientation.signs 4 0x4253405240313240))).map Grid.toRows)
private def box17606_3_gram16_run32 : Option (Grid 12) := box17606_3_gram16_run32Rows.map Grid.ofRows
private theorem box17606_3_gram16_run32_eq : (box17606_3_gram16_run0.bind (run row17606Orientation.signs 4 0x4253405240313240)) = box17606_3_gram16_run32 := by decide +kernel

private theorem box17606_3_gram16_run : box17606_3_gram10_right.bind (run row17606Orientation.signs 36 0x425340524031324043104253405232405396425363403240431053964253403163403240431053964052403163404310403142504310405240314250431040314310605240525310) = box17606_3_gram16_run32 :=
  run_from_eq row17606Orientation.signs 32 4 0x425340524031324043104253405232405396425363403240431053964253403163403240431053964052403163404310403142504310405240314250431040314310605240525310 box17606_3_gram16_run0_eq (box17606_3_gram16_run32_eq)

private def box17606_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram16_run32 0 0 1 5 (159321850168625) false).map Grid.toRows)
private def box17606_3_gram16_left : Option (Grid 12) := box17606_3_gram16_leftRows.map Grid.ofRows
private theorem box17606_3_gram16_left_eq : splitChild? row17606Orientation.signs box17606_3_gram16_run32 0 0 1 5 (159321850168625) false = box17606_3_gram16_left := by decide +kernel

private def box17606_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram16_run32 0 0 1 5 (159321850168625) true).map Grid.toRows)
private def box17606_3_gram16_right : Option (Grid 12) := box17606_3_gram16_rightRows.map Grid.ofRows
private theorem box17606_3_gram16_right_eq : splitChild? row17606Orientation.signs box17606_3_gram16_run32 0 0 1 5 (159321850168625) true = box17606_3_gram16_right := by decide +kernel

private def box17606_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram16_left.bind (run row17606Orientation.signs 32 0x403143104253405240313240431053b884b54253405285b14031b3213240431053b8425340524031b3213240431042534052b041403132404310b15442534052853282b140312150324053104310))).map Grid.toRows)
private def box17606_3_gram17_run0 : Option (Grid 12) := box17606_3_gram17_run0Rows.map Grid.ofRows
private theorem box17606_3_gram17_run0_eq : (box17606_3_gram16_left.bind (run row17606Orientation.signs 32 0x403143104253405240313240431053b884b54253405285b14031b3213240431053b8425340524031b3213240431042534052b041403132404310b15442534052853282b140312150324053104310)) = box17606_3_gram17_run0 := by decide +kernel

private def box17606_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram17_run0.bind (run row17606Orientation.signs 7 0x4031431042534052403132404310))).map Grid.toRows)
private def box17606_3_gram17_run32 : Option (Grid 12) := box17606_3_gram17_run32Rows.map Grid.ofRows
private theorem box17606_3_gram17_run32_eq : (box17606_3_gram17_run0.bind (run row17606Orientation.signs 7 0x4031431042534052403132404310)) = box17606_3_gram17_run32 := by decide +kernel

private theorem box17606_3_gram17_run : box17606_3_gram16_left.bind (run row17606Orientation.signs 39 0x403143104253405240313240431053b884b54253405285b14031b3213240431053b8425340524031b3213240431042534052b041403132404310b15442534052853282b140312150324053104310) = box17606_3_gram17_run32 :=
  run_from_eq row17606Orientation.signs 32 7 0x403143104253405240313240431053b884b54253405285b14031b3213240431053b8425340524031b3213240431042534052b041403132404310b15442534052853282b140312150324053104310 box17606_3_gram17_run0_eq (box17606_3_gram17_run32_eq)

private def box17606_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram17_run32 0 0 0 5 (182293738467435) false).map Grid.toRows)
private def box17606_3_gram17_left : Option (Grid 12) := box17606_3_gram17_leftRows.map Grid.ofRows
private theorem box17606_3_gram17_left_eq : splitChild? row17606Orientation.signs box17606_3_gram17_run32 0 0 0 5 (182293738467435) false = box17606_3_gram17_left := by decide +kernel

private def box17606_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_3_gram17_run32 0 0 0 5 (182293738467435) true).map Grid.toRows)
private def box17606_3_gram17_right : Option (Grid 12) := box17606_3_gram17_rightRows.map Grid.ofRows
private theorem box17606_3_gram17_right_eq : splitChild? row17606Orientation.signs box17606_3_gram17_run32 0 0 0 5 (182293738467435) true = box17606_3_gram17_right := by decide +kernel

private def box17606_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram17_left.bind (run row17606Orientation.signs 21 0x43a9a385a875753285b14321946042603240738581549453425360524052403143214250215032405310))).map Grid.toRows)
private def box17606_3_gram18_run0 : Option (Grid 12) := box17606_3_gram18_run0Rows.map Grid.ofRows
private theorem box17606_3_gram18_run0_eq : (box17606_3_gram17_left.bind (run row17606Orientation.signs 21 0x43a9a385a875753285b14321946042603240738581549453425360524052403143214250215032405310)) = box17606_3_gram18_run0 := by decide +kernel

private theorem box17606_3_gram18_run : box17606_3_gram17_left.bind (run row17606Orientation.signs 21 0x43a9a385a875753285b14321946042603240738581549453425360524052403143214250215032405310) = box17606_3_gram18_run0 :=
  box17606_3_gram18_run0_eq

def box17606_3_gram18 : Tree 12 := .close 21 0x43a9a385a875753285b14321946042603240738581549453425360524052403143214250215032405310
private theorem box17606_3_gram18_checked : box17606_3_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box17606_3_gram18_run (by decide +kernel)

private def box17606_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram17_right.bind (run row17606Orientation.signs 19 0x5296924191b021b0b9604260b940b640943064204310b05440626052b0424031432194602150))).map Grid.toRows)
private def box17606_3_gram19_run0 : Option (Grid 12) := box17606_3_gram19_run0Rows.map Grid.ofRows
private theorem box17606_3_gram19_run0_eq : (box17606_3_gram17_right.bind (run row17606Orientation.signs 19 0x5296924191b021b0b9604260b940b640943064204310b05440626052b0424031432194602150)) = box17606_3_gram19_run0 := by decide +kernel

private theorem box17606_3_gram19_run : box17606_3_gram17_right.bind (run row17606Orientation.signs 19 0x5296924191b021b0b9604260b940b640943064204310b05440626052b0424031432194602150) = box17606_3_gram19_run0 :=
  box17606_3_gram19_run0_eq

def box17606_3_gram19 : Tree 12 := .close 19 0x5296924191b021b0b9604260b940b640943064204310b05440626052b0424031432194602150
private theorem box17606_3_gram19_checked : box17606_3_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box17606_3_gram19_run (by decide +kernel)

def box17606_3_gram17 : Tree 12 := .split 39 0x403143104253405240313240431053b884b54253405285b14031b3213240431053b8425340524031b3213240431042534052b041403132404310b15442534052853282b140312150324053104310 0 5 (182293738467435) box17606_3_gram18 box17606_3_gram19
private theorem box17606_3_gram17_checked : box17606_3_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box17606_3_gram17_run box17606_3_gram17_left_eq box17606_3_gram17_right_eq box17606_3_gram18_checked box17606_3_gram19_checked

private def box17606_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram16_right.bind (run row17606Orientation.signs 32 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421432121303210539684b5926521b4825342536342853282b143212130321053b821b4425395439143b3214321946021303210b1542154b0544253324021305310))).map Grid.toRows)
private def box17606_3_gram20_run0 : Option (Grid 12) := box17606_3_gram20_run0Rows.map Grid.ofRows
private theorem box17606_3_gram20_run0_eq : (box17606_3_gram16_right.bind (run row17606Orientation.signs 32 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421432121303210539684b5926521b4825342536342853282b143212130321053b821b4425395439143b3214321946021303210b1542154b0544253324021305310)) = box17606_3_gram20_run0 := by decide +kernel

private def box17606_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram20_run0.bind (run row17606Orientation.signs 32 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421))).map Grid.toRows)
private def box17606_3_gram20_run32 : Option (Grid 12) := box17606_3_gram20_run32Rows.map Grid.ofRows
private theorem box17606_3_gram20_run32_eq : (box17606_3_gram20_run0.bind (run row17606Orientation.signs 32 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421)) = box17606_3_gram20_run32 := by decide +kernel

private def box17606_3_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_3_gram20_run32.bind (run row17606Orientation.signs 11 0x3120328773a5a3959562753282b192b0b96053105396))).map Grid.toRows)
private def box17606_3_gram20_run64 : Option (Grid 12) := box17606_3_gram20_run64Rows.map Grid.ofRows
private theorem box17606_3_gram20_run64_eq : (box17606_3_gram20_run32.bind (run row17606Orientation.signs 11 0x3120328773a5a3959562753282b192b0b96053105396)) = box17606_3_gram20_run64 := by decide +kernel

private theorem box17606_3_gram20_run : box17606_3_gram16_right.bind (run row17606Orientation.signs 75 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421432121303210539684b5926521b4825342536342853282b143212130321053b821b4425395439143b3214321946021303210b1542154b0544253324021305310) = box17606_3_gram20_run64 :=
  run_from_eq row17606Orientation.signs 32 43 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421432121303210539684b5926521b4825342536342853282b143212130321053b821b4425395439143b3214321946021303210b1542154b0544253324021305310 box17606_3_gram20_run0_eq (run_from_eq row17606Orientation.signs 32 11 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421 box17606_3_gram20_run32_eq (box17606_3_gram20_run64_eq))

def box17606_3_gram20 : Tree 12 := .close 75 0x3120328773a5a3959562753282b192b0b960531053967385926585b4b054b983956250624062b942b642b3426342b0426042923140318421432121303210539684b5926585b421b48253425391439562634292318421432121303210539684b5926521b4825342536342853282b143212130321053b821b4425395439143b3214321946021303210b1542154b0544253324021305310
private theorem box17606_3_gram20_checked : box17606_3_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box17606_3_gram20_run (by decide +kernel)

def box17606_3_gram16 : Tree 12 := .split 36 0x425340524031324043104253405232405396425363403240431053964253403163403240431053964052403163404310403142504310405240314250431040314310605240525310 1 5 (159321850168625) box17606_3_gram17 box17606_3_gram20
private theorem box17606_3_gram16_checked : box17606_3_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box17606_3_gram16_run box17606_3_gram16_left_eq box17606_3_gram16_right_eq box17606_3_gram17_checked box17606_3_gram20_checked

def box17606_3_gram10 : Tree 12 := .split 0 0x0 0 5 (159321850168625) box17606_3_gram11 box17606_3_gram16
private theorem box17606_3_gram10_checked : box17606_3_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_3_gram10_run box17606_3_gram10_left_eq box17606_3_gram10_right_eq box17606_3_gram11_checked box17606_3_gram16_checked

def box17606_3_gram6 : Tree 12 := .split 0 0x0 1 5 (113378073571005) box17606_3_gram7 box17606_3_gram10
private theorem box17606_3_gram6_checked : box17606_3_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_3_gram6_run box17606_3_gram6_left_eq box17606_3_gram6_right_eq box17606_3_gram7_checked box17606_3_gram10_checked

def box17606_3_gram0 : Tree 12 := .split 6 0x213032102130321021303210 0 5 (113378073571005) box17606_3_gram1 box17606_3_gram6
private theorem box17606_3_gram0_checked : box17606_3_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_3_start = true :=
  Tree.checkToFrom_split_eq box17606_3_gram0_run box17606_3_gram0_left_eq box17606_3_gram0_right_eq box17606_3_gram1_checked box17606_3_gram6_checked

def box17606_3 : CoherenceTree 12 := .box box17606_3_gram0

theorem box17606_3_checked : box17606_3.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box17606_3_gram0)
    box17606_3_start_eq box17606_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
