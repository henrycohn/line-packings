module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14.Bounds

/-! # Gram checks for row 12271 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram0_left.bind (run row12271Orientation.signs 1 0x50b2))).map Grid.toRows)
private def box12271_14_gram1_run0 : Option (Grid 12) := box12271_14_gram1_run0Rows.map Grid.ofRows
private theorem box12271_14_gram1_run0_eq : (box12271_14_gram0_left.bind (run row12271Orientation.signs 1 0x50b2)) = box12271_14_gram1_run0 := by decide +kernel

private theorem box12271_14_gram1_run : box12271_14_gram0_left.bind (run row12271Orientation.signs 1 0x50b2) = box12271_14_gram1_run0 :=
  box12271_14_gram1_run0_eq

private def box12271_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram1_run0 0 0 0 11 (-73848662705989) false).map Grid.toRows)
private def box12271_14_gram1_left : Option (Grid 12) := box12271_14_gram1_leftRows.map Grid.ofRows
private theorem box12271_14_gram1_left_eq : splitChild? row12271Orientation.signs box12271_14_gram1_run0 0 0 0 11 (-73848662705989) false = box12271_14_gram1_left := by decide +kernel

private def box12271_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram1_run0 0 0 0 11 (-73848662705989) true).map Grid.toRows)
private def box12271_14_gram1_right : Option (Grid 12) := box12271_14_gram1_rightRows.map Grid.ofRows
private theorem box12271_14_gram1_right_eq : splitChild? row12271Orientation.signs box12271_14_gram1_run0 0 0 0 11 (-73848662705989) true = box12271_14_gram1_right := by decide +kernel

private theorem box12271_14_gram2_run : box12271_14_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram1_left

private def box12271_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram1_left 0 0 3 11 (-140430492343640) false).map Grid.toRows)
private def box12271_14_gram2_left : Option (Grid 12) := box12271_14_gram2_leftRows.map Grid.ofRows
private theorem box12271_14_gram2_left_eq : splitChild? row12271Orientation.signs box12271_14_gram1_left 0 0 3 11 (-140430492343640) false = box12271_14_gram2_left := by decide +kernel

private def box12271_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram1_left 0 0 3 11 (-140430492343640) true).map Grid.toRows)
private def box12271_14_gram2_right : Option (Grid 12) := box12271_14_gram2_rightRows.map Grid.ofRows
private theorem box12271_14_gram2_right_eq : splitChild? row12271Orientation.signs box12271_14_gram1_left 0 0 3 11 (-140430492343640) true = box12271_14_gram2_right := by decide +kernel

private theorem box12271_14_gram3_run : box12271_14_gram2_left.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram2_left :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram2_left

private def box12271_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram2_left 0 0 0 11 (-121045010114071) false).map Grid.toRows)
private def box12271_14_gram3_left : Option (Grid 12) := box12271_14_gram3_leftRows.map Grid.ofRows
private theorem box12271_14_gram3_left_eq : splitChild? row12271Orientation.signs box12271_14_gram2_left 0 0 0 11 (-121045010114071) false = box12271_14_gram3_left := by decide +kernel

private def box12271_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram2_left 0 0 0 11 (-121045010114071) true).map Grid.toRows)
private def box12271_14_gram3_right : Option (Grid 12) := box12271_14_gram3_rightRows.map Grid.ofRows
private theorem box12271_14_gram3_right_eq : splitChild? row12271Orientation.signs box12271_14_gram2_left 0 0 0 11 (-121045010114071) true = box12271_14_gram3_right := by decide +kernel

private def box12271_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram3_left.bind (run row12271Orientation.signs 13 0xb07370b272b121b0b1302130b2103210b07370b221b0b130b120))).map Grid.toRows)
private def box12271_14_gram4_run0 : Option (Grid 12) := box12271_14_gram4_run0Rows.map Grid.ofRows
private theorem box12271_14_gram4_run0_eq : (box12271_14_gram3_left.bind (run row12271Orientation.signs 13 0xb07370b272b121b0b1302130b2103210b07370b221b0b130b120)) = box12271_14_gram4_run0 := by decide +kernel

private theorem box12271_14_gram4_run : box12271_14_gram3_left.bind (run row12271Orientation.signs 13 0xb07370b272b121b0b1302130b2103210b07370b221b0b130b120) = box12271_14_gram4_run0 :=
  box12271_14_gram4_run0_eq

def box12271_14_gram4 : Tree 12 := .close 13 0xb07370b272b121b0b1302130b2103210b07370b221b0b130b120
private theorem box12271_14_gram4_checked : box12271_14_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram4_run (by decide +kernel)

private theorem box12271_14_gram5_run : box12271_14_gram3_right.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram3_right :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram3_right

private def box12271_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram3_right 0 0 3 11 (-174879957043073) false).map Grid.toRows)
private def box12271_14_gram5_left : Option (Grid 12) := box12271_14_gram5_leftRows.map Grid.ofRows
private theorem box12271_14_gram5_left_eq : splitChild? row12271Orientation.signs box12271_14_gram3_right 0 0 3 11 (-174879957043073) false = box12271_14_gram5_left := by decide +kernel

private def box12271_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram3_right 0 0 3 11 (-174879957043073) true).map Grid.toRows)
private def box12271_14_gram5_right : Option (Grid 12) := box12271_14_gram5_rightRows.map Grid.ofRows
private theorem box12271_14_gram5_right_eq : splitChild? row12271Orientation.signs box12271_14_gram3_right 0 0 3 11 (-174879957043073) true = box12271_14_gram5_right := by decide +kernel

private def box12271_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram5_left.bind (run row12271Orientation.signs 28 0x80b580a3a05350b2b052a5b0b25050b8a0b780a3a073705350b2b052b250b073507370b87083875350b2a041b21053b8a3b7a1b787b3b130))).map Grid.toRows)
private def box12271_14_gram6_run0 : Option (Grid 12) := box12271_14_gram6_run0Rows.map Grid.ofRows
private theorem box12271_14_gram6_run0_eq : (box12271_14_gram5_left.bind (run row12271Orientation.signs 28 0x80b580a3a05350b2b052a5b0b25050b8a0b780a3a073705350b2b052b250b073507370b87083875350b2a041b21053b8a3b7a1b787b3b130)) = box12271_14_gram6_run0 := by decide +kernel

private theorem box12271_14_gram6_run : box12271_14_gram5_left.bind (run row12271Orientation.signs 28 0x80b580a3a05350b2b052a5b0b25050b8a0b780a3a073705350b2b052b250b073507370b87083875350b2a041b21053b8a3b7a1b787b3b130) = box12271_14_gram6_run0 :=
  box12271_14_gram6_run0_eq

def box12271_14_gram6 : Tree 12 := .close 28 0x80b580a3a05350b2b052a5b0b25050b8a0b780a3a073705350b2b052b250b073507370b87083875350b2a041b21053b8a3b7a1b787b3b130
private theorem box12271_14_gram6_checked : box12271_14_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram6_run (by decide +kernel)

private def box12271_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3))).map Grid.toRows)
private def box12271_14_gram7_run0 : Option (Grid 12) := box12271_14_gram7_run0Rows.map Grid.ofRows
private theorem box12271_14_gram7_run0_eq : (box12271_14_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3)) = box12271_14_gram7_run0 := by decide +kernel

private theorem box12271_14_gram7_run : box12271_14_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3) = box12271_14_gram7_run0 :=
  box12271_14_gram7_run0_eq

def box12271_14_gram7 : Tree 12 := .close 4 0xb07370b8708387b3
private theorem box12271_14_gram7_checked : box12271_14_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram7_run (by decide +kernel)

def box12271_14_gram5 : Tree 12 := .split 0 0x0 3 11 (-174879957043073) box12271_14_gram6 box12271_14_gram7
private theorem box12271_14_gram5_checked : box12271_14_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram5_run box12271_14_gram5_left_eq box12271_14_gram5_right_eq box12271_14_gram6_checked box12271_14_gram7_checked

def box12271_14_gram3 : Tree 12 := .split 0 0x0 0 11 (-121045010114071) box12271_14_gram4 box12271_14_gram5
private theorem box12271_14_gram3_checked : box12271_14_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram3_run box12271_14_gram3_left_eq box12271_14_gram3_right_eq box12271_14_gram4_checked box12271_14_gram5_checked

private def box12271_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram2_right.bind (run row12271Orientation.signs 9 0xb06363b0b360b63060b3b38063b863b7b083))).map Grid.toRows)
private def box12271_14_gram8_run0 : Option (Grid 12) := box12271_14_gram8_run0Rows.map Grid.ofRows
private theorem box12271_14_gram8_run0_eq : (box12271_14_gram2_right.bind (run row12271Orientation.signs 9 0xb06363b0b360b63060b3b38063b863b7b083)) = box12271_14_gram8_run0 := by decide +kernel

private theorem box12271_14_gram8_run : box12271_14_gram2_right.bind (run row12271Orientation.signs 9 0xb06363b0b360b63060b3b38063b863b7b083) = box12271_14_gram8_run0 :=
  box12271_14_gram8_run0_eq

def box12271_14_gram8 : Tree 12 := .close 9 0xb06363b0b360b63060b3b38063b863b7b083
private theorem box12271_14_gram8_checked : box12271_14_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram8_run (by decide +kernel)

def box12271_14_gram2 : Tree 12 := .split 0 0x0 3 11 (-140430492343640) box12271_14_gram3 box12271_14_gram8
private theorem box12271_14_gram2_checked : box12271_14_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram2_run box12271_14_gram2_left_eq box12271_14_gram2_right_eq box12271_14_gram3_checked box12271_14_gram8_checked

private theorem box12271_14_gram9_run : box12271_14_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram1_right

private def box12271_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram1_right 0 0 3 11 (-133202044065257) false).map Grid.toRows)
private def box12271_14_gram9_left : Option (Grid 12) := box12271_14_gram9_leftRows.map Grid.ofRows
private theorem box12271_14_gram9_left_eq : splitChild? row12271Orientation.signs box12271_14_gram1_right 0 0 3 11 (-133202044065257) false = box12271_14_gram9_left := by decide +kernel

private def box12271_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram1_right 0 0 3 11 (-133202044065257) true).map Grid.toRows)
private def box12271_14_gram9_right : Option (Grid 12) := box12271_14_gram9_rightRows.map Grid.ofRows
private theorem box12271_14_gram9_right_eq : splitChild? row12271Orientation.signs box12271_14_gram1_right 0 0 3 11 (-133202044065257) true = box12271_14_gram9_right := by decide +kernel

private theorem box12271_14_gram10_run : box12271_14_gram9_left.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram9_left :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram9_left

private def box12271_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram9_left 0 0 0 11 (-26652315297907) false).map Grid.toRows)
private def box12271_14_gram10_left : Option (Grid 12) := box12271_14_gram10_leftRows.map Grid.ofRows
private theorem box12271_14_gram10_left_eq : splitChild? row12271Orientation.signs box12271_14_gram9_left 0 0 0 11 (-26652315297907) false = box12271_14_gram10_left := by decide +kernel

private def box12271_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram9_left 0 0 0 11 (-26652315297907) true).map Grid.toRows)
private def box12271_14_gram10_right : Option (Grid 12) := box12271_14_gram10_rightRows.map Grid.ofRows
private theorem box12271_14_gram10_right_eq : splitChild? row12271Orientation.signs box12271_14_gram9_left 0 0 0 11 (-26652315297907) true = box12271_14_gram10_right := by decide +kernel

private def box12271_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2))).map Grid.toRows)
private def box12271_14_gram11_run0 : Option (Grid 12) := box12271_14_gram11_run0Rows.map Grid.ofRows
private theorem box12271_14_gram11_run0_eq : (box12271_14_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2)) = box12271_14_gram11_run0 := by decide +kernel

private theorem box12271_14_gram11_run : box12271_14_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2) = box12271_14_gram11_run0 :=
  box12271_14_gram11_run0_eq

private def box12271_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram11_run0 0 0 3 11 (-171265732903882) false).map Grid.toRows)
private def box12271_14_gram11_left : Option (Grid 12) := box12271_14_gram11_leftRows.map Grid.ofRows
private theorem box12271_14_gram11_left_eq : splitChild? row12271Orientation.signs box12271_14_gram11_run0 0 0 3 11 (-171265732903882) false = box12271_14_gram11_left := by decide +kernel

private def box12271_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram11_run0 0 0 3 11 (-171265732903882) true).map Grid.toRows)
private def box12271_14_gram11_right : Option (Grid 12) := box12271_14_gram11_rightRows.map Grid.ofRows
private theorem box12271_14_gram11_right_eq : splitChild? row12271Orientation.signs box12271_14_gram11_run0 0 0 3 11 (-171265732903882) true = box12271_14_gram11_right := by decide +kernel

private def box12271_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram11_left.bind (run row12271Orientation.signs 4 0x8173875353b887b3))).map Grid.toRows)
private def box12271_14_gram12_run0 : Option (Grid 12) := box12271_14_gram12_run0Rows.map Grid.ofRows
private theorem box12271_14_gram12_run0_eq : (box12271_14_gram11_left.bind (run row12271Orientation.signs 4 0x8173875353b887b3)) = box12271_14_gram12_run0 := by decide +kernel

private theorem box12271_14_gram12_run : box12271_14_gram11_left.bind (run row12271Orientation.signs 4 0x8173875353b887b3) = box12271_14_gram12_run0 :=
  box12271_14_gram12_run0_eq

private def box12271_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram12_run0 0 0 0 11 (-50250489001948) false).map Grid.toRows)
private def box12271_14_gram12_left : Option (Grid 12) := box12271_14_gram12_leftRows.map Grid.ofRows
private theorem box12271_14_gram12_left_eq : splitChild? row12271Orientation.signs box12271_14_gram12_run0 0 0 0 11 (-50250489001948) false = box12271_14_gram12_left := by decide +kernel

private def box12271_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram12_run0 0 0 0 11 (-50250489001948) true).map Grid.toRows)
private def box12271_14_gram12_right : Option (Grid 12) := box12271_14_gram12_rightRows.map Grid.ofRows
private theorem box12271_14_gram12_right_eq : splitChild? row12271Orientation.signs box12271_14_gram12_run0 0 0 0 11 (-50250489001948) true = box12271_14_gram12_right := by decide +kernel

private def box12271_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram12_left.bind (run row12271Orientation.signs 7 0x50b2b25050b2b2505073a04170b8))).map Grid.toRows)
private def box12271_14_gram13_run0 : Option (Grid 12) := box12271_14_gram13_run0Rows.map Grid.ofRows
private theorem box12271_14_gram13_run0_eq : (box12271_14_gram12_left.bind (run row12271Orientation.signs 7 0x50b2b25050b2b2505073a04170b8)) = box12271_14_gram13_run0 := by decide +kernel

private theorem box12271_14_gram13_run : box12271_14_gram12_left.bind (run row12271Orientation.signs 7 0x50b2b25050b2b2505073a04170b8) = box12271_14_gram13_run0 :=
  box12271_14_gram13_run0_eq

private def box12271_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram13_run0 0 0 3 11 (-190297577323194) false).map Grid.toRows)
private def box12271_14_gram13_left : Option (Grid 12) := box12271_14_gram13_leftRows.map Grid.ofRows
private theorem box12271_14_gram13_left_eq : splitChild? row12271Orientation.signs box12271_14_gram13_run0 0 0 3 11 (-190297577323194) false = box12271_14_gram13_left := by decide +kernel

private def box12271_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram13_run0 0 0 3 11 (-190297577323194) true).map Grid.toRows)
private def box12271_14_gram13_right : Option (Grid 12) := box12271_14_gram13_rightRows.map Grid.ofRows
private theorem box12271_14_gram13_right_eq : splitChild? row12271Orientation.signs box12271_14_gram13_run0 0 0 3 11 (-190297577323194) true = box12271_14_gram13_right := by decide +kernel

private def box12271_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram13_left.bind (run row12271Orientation.signs 32 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b0b25075b882b580a3a07350738753705350b2b25053b8a3b7a08787b370b350b2b250))).map Grid.toRows)
private def box12271_14_gram14_run0 : Option (Grid 12) := box12271_14_gram14_run0Rows.map Grid.ofRows
private theorem box12271_14_gram14_run0_eq : (box12271_14_gram13_left.bind (run row12271Orientation.signs 32 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b0b25075b882b580a3a07350738753705350b2b25053b8a3b7a08787b370b350b2b250)) = box12271_14_gram14_run0 := by decide +kernel

private theorem box12271_14_gram14_run : box12271_14_gram13_left.bind (run row12271Orientation.signs 32 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b0b25075b882b580a3a07350738753705350b2b25053b8a3b7a08787b370b350b2b250) = box12271_14_gram14_run0 :=
  box12271_14_gram14_run0_eq

def box12271_14_gram14 : Tree 12 := .close 32 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b0b25075b882b580a3a07350738753705350b2b25053b8a3b7a08787b370b350b2b250
private theorem box12271_14_gram14_checked : box12271_14_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram14_run (by decide +kernel)

private def box12271_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram13_right.bind (run row12271Orientation.signs 16 0x20b882b5b28580a3a07382b0b25050b8a3b7a08782b580b370b3b07350b2b250))).map Grid.toRows)
private def box12271_14_gram15_run0 : Option (Grid 12) := box12271_14_gram15_run0Rows.map Grid.ofRows
private theorem box12271_14_gram15_run0_eq : (box12271_14_gram13_right.bind (run row12271Orientation.signs 16 0x20b882b5b28580a3a07382b0b25050b8a3b7a08782b580b370b3b07350b2b250)) = box12271_14_gram15_run0 := by decide +kernel

private theorem box12271_14_gram15_run : box12271_14_gram13_right.bind (run row12271Orientation.signs 16 0x20b882b5b28580a3a07382b0b25050b8a3b7a08782b580b370b3b07350b2b250) = box12271_14_gram15_run0 :=
  box12271_14_gram15_run0_eq

def box12271_14_gram15 : Tree 12 := .close 16 0x20b882b5b28580a3a07382b0b25050b8a3b7a08782b580b370b3b07350b2b250
private theorem box12271_14_gram15_checked : box12271_14_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram15_run (by decide +kernel)

def box12271_14_gram13 : Tree 12 := .split 7 0x50b2b25050b2b2505073a04170b8 3 11 (-190297577323194) box12271_14_gram14 box12271_14_gram15
private theorem box12271_14_gram13_checked : box12271_14_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram13_run box12271_14_gram13_left_eq box12271_14_gram13_right_eq box12271_14_gram14_checked box12271_14_gram15_checked

private def box12271_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram12_right.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b18391b292b1b980b18081302130321032b892b690b680b260b290b1903182b0938082b5b285b18391b281b290b280b292b182b02130321032b892b682b5b285b183906282b081b02130321032b892b682b5b285b18360b282b081b021b082b5b285b18382b0b25050b882b550b2b250b130))).map Grid.toRows)
private def box12271_14_gram16_run0 : Option (Grid 12) := box12271_14_gram16_run0Rows.map Grid.ofRows
private theorem box12271_14_gram16_run0_eq : (box12271_14_gram12_right.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b18391b292b1b980b18081302130321032b892b690b680b260b290b1903182b0938082b5b285b18391b281b290b280b292b182b02130321032b892b682b5b285b183906282b081b02130321032b892b682b5b285b18360b282b081b021b082b5b285b18382b0b25050b882b550b2b250b130)) = box12271_14_gram16_run0 := by decide +kernel

private def box12271_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram16_run0.bind (run row12271Orientation.signs 31 0x321021b932b892b682b5b285b18391b292b1b980b18081302130321032b892b690b680b260b290b1903182b0938082b5b285b18391b281b290b280b292b1))).map Grid.toRows)
private def box12271_14_gram16_run32 : Option (Grid 12) := box12271_14_gram16_run32Rows.map Grid.ofRows
private theorem box12271_14_gram16_run32_eq : (box12271_14_gram16_run0.bind (run row12271Orientation.signs 31 0x321021b932b892b682b5b285b18391b292b1b980b18081302130321032b892b690b680b260b290b1903182b0938082b5b285b18391b281b290b280b292b1)) = box12271_14_gram16_run32 := by decide +kernel

private theorem box12271_14_gram16_run : box12271_14_gram12_right.bind (run row12271Orientation.signs 63 0x321021b932b892b682b5b285b18391b292b1b980b18081302130321032b892b690b680b260b290b1903182b0938082b5b285b18391b281b290b280b292b182b02130321032b892b682b5b285b183906282b081b02130321032b892b682b5b285b18360b282b081b021b082b5b285b18382b0b25050b882b550b2b250b130) = box12271_14_gram16_run32 :=
  run_from_eq row12271Orientation.signs 32 31 0x321021b932b892b682b5b285b18391b292b1b980b18081302130321032b892b690b680b260b290b1903182b0938082b5b285b18391b281b290b280b292b182b02130321032b892b682b5b285b183906282b081b02130321032b892b682b5b285b18360b282b081b021b082b5b285b18382b0b25050b882b550b2b250b130 box12271_14_gram16_run0_eq (box12271_14_gram16_run32_eq)

def box12271_14_gram16 : Tree 12 := .close 63 0x321021b932b892b682b5b285b18391b292b1b980b18081302130321032b892b690b680b260b290b1903182b0938082b5b285b18391b281b290b280b292b182b02130321032b892b682b5b285b183906282b081b02130321032b892b682b5b285b18360b282b081b021b082b5b285b18382b0b25050b882b550b2b250b130
private theorem box12271_14_gram16_checked : box12271_14_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram16_run (by decide +kernel)

def box12271_14_gram12 : Tree 12 := .split 4 0x8173875353b887b3 0 11 (-50250489001948) box12271_14_gram13 box12271_14_gram16
private theorem box12271_14_gram12_checked : box12271_14_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram12_run box12271_14_gram12_left_eq box12271_14_gram12_right_eq box12271_14_gram13_checked box12271_14_gram16_checked

private def box12271_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram11_right.bind (run row12271Orientation.signs 13 0x807350b2b052b25070b3b0735073875363b853b870b863b787b3))).map Grid.toRows)
private def box12271_14_gram17_run0 : Option (Grid 12) := box12271_14_gram17_run0Rows.map Grid.ofRows
private theorem box12271_14_gram17_run0_eq : (box12271_14_gram11_right.bind (run row12271Orientation.signs 13 0x807350b2b052b25070b3b0735073875363b853b870b863b787b3)) = box12271_14_gram17_run0 := by decide +kernel

private theorem box12271_14_gram17_run : box12271_14_gram11_right.bind (run row12271Orientation.signs 13 0x807350b2b052b25070b3b0735073875363b853b870b863b787b3) = box12271_14_gram17_run0 :=
  box12271_14_gram17_run0_eq

private def box12271_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram17_run0 0 0 3 11 (-152233888484570) false).map Grid.toRows)
private def box12271_14_gram17_left : Option (Grid 12) := box12271_14_gram17_leftRows.map Grid.ofRows
private theorem box12271_14_gram17_left_eq : splitChild? row12271Orientation.signs box12271_14_gram17_run0 0 0 3 11 (-152233888484570) false = box12271_14_gram17_left := by decide +kernel

private def box12271_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram17_run0 0 0 3 11 (-152233888484570) true).map Grid.toRows)
private def box12271_14_gram17_right : Option (Grid 12) := box12271_14_gram17_rightRows.map Grid.ofRows
private theorem box12271_14_gram17_right_eq : splitChild? row12271Orientation.signs box12271_14_gram17_run0 0 0 3 11 (-152233888484570) true = box12271_14_gram17_right := by decide +kernel

private def box12271_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram17_left.bind (run row12271Orientation.signs 22 0xb280b23032b882b5b28580a3a073705382b0b25075b853b850b8a8b7a3b7a08782b587b370b3b07350b2b250))).map Grid.toRows)
private def box12271_14_gram18_run0 : Option (Grid 12) := box12271_14_gram18_run0Rows.map Grid.ofRows
private theorem box12271_14_gram18_run0_eq : (box12271_14_gram17_left.bind (run row12271Orientation.signs 22 0xb280b23032b882b5b28580a3a073705382b0b25075b853b850b8a8b7a3b7a08782b587b370b3b07350b2b250)) = box12271_14_gram18_run0 := by decide +kernel

private theorem box12271_14_gram18_run : box12271_14_gram17_left.bind (run row12271Orientation.signs 22 0xb280b23032b882b5b28580a3a073705382b0b25075b853b850b8a8b7a3b7a08782b587b370b3b07350b2b250) = box12271_14_gram18_run0 :=
  box12271_14_gram18_run0_eq

def box12271_14_gram18 : Tree 12 := .close 22 0xb280b23032b882b5b28580a3a073705382b0b25075b853b850b8a8b7a3b7a08782b587b370b3b07350b2b250
private theorem box12271_14_gram18_checked : box12271_14_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram18_run (by decide +kernel)

private def box12271_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram17_right.bind (run row12271Orientation.signs 18 0x63b56375653232b0b2506520321063b853b850b863b7b0736073705350b221b0b250b130))).map Grid.toRows)
private def box12271_14_gram19_run0 : Option (Grid 12) := box12271_14_gram19_run0Rows.map Grid.ofRows
private theorem box12271_14_gram19_run0_eq : (box12271_14_gram17_right.bind (run row12271Orientation.signs 18 0x63b56375653232b0b2506520321063b853b850b863b7b0736073705350b221b0b250b130)) = box12271_14_gram19_run0 := by decide +kernel

private theorem box12271_14_gram19_run : box12271_14_gram17_right.bind (run row12271Orientation.signs 18 0x63b56375653232b0b2506520321063b853b850b863b7b0736073705350b221b0b250b130) = box12271_14_gram19_run0 :=
  box12271_14_gram19_run0_eq

def box12271_14_gram19 : Tree 12 := .close 18 0x63b56375653232b0b2506520321063b853b850b863b7b0736073705350b221b0b250b130
private theorem box12271_14_gram19_checked : box12271_14_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram19_run (by decide +kernel)

def box12271_14_gram17 : Tree 12 := .split 13 0x807350b2b052b25070b3b0735073875363b853b870b863b787b3 3 11 (-152233888484570) box12271_14_gram18 box12271_14_gram19
private theorem box12271_14_gram17_checked : box12271_14_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram17_run box12271_14_gram17_left_eq box12271_14_gram17_right_eq box12271_14_gram18_checked box12271_14_gram19_checked

def box12271_14_gram11 : Tree 12 := .split 2 0x50b850b2 3 11 (-171265732903882) box12271_14_gram12 box12271_14_gram17
private theorem box12271_14_gram11_checked : box12271_14_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram11_run box12271_14_gram11_left_eq box12271_14_gram11_right_eq box12271_14_gram12_checked box12271_14_gram17_checked

private def box12271_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram10_right.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_14_gram20_run0 : Option (Grid 12) := box12271_14_gram20_run0Rows.map Grid.ofRows
private theorem box12271_14_gram20_run0_eq : (box12271_14_gram10_right.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_14_gram20_run0 := by decide +kernel

private theorem box12271_14_gram20_run : box12271_14_gram10_right.bind (run row12271Orientation.signs 1 0x50b8) = box12271_14_gram20_run0 :=
  box12271_14_gram20_run0_eq

private def box12271_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram20_run0 0 0 3 11 (-171265732903882) false).map Grid.toRows)
private def box12271_14_gram20_left : Option (Grid 12) := box12271_14_gram20_leftRows.map Grid.ofRows
private theorem box12271_14_gram20_left_eq : splitChild? row12271Orientation.signs box12271_14_gram20_run0 0 0 3 11 (-171265732903882) false = box12271_14_gram20_left := by decide +kernel

private def box12271_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram20_run0 0 0 3 11 (-171265732903882) true).map Grid.toRows)
private def box12271_14_gram20_right : Option (Grid 12) := box12271_14_gram20_rightRows.map Grid.ofRows
private theorem box12271_14_gram20_right_eq : splitChild? row12271Orientation.signs box12271_14_gram20_run0 0 0 3 11 (-171265732903882) true = box12271_14_gram20_right := by decide +kernel

private def box12271_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram20_left.bind (run row12271Orientation.signs 4 0xa0838173a3b787b3))).map Grid.toRows)
private def box12271_14_gram21_run0 : Option (Grid 12) := box12271_14_gram21_run0Rows.map Grid.ofRows
private theorem box12271_14_gram21_run0_eq : (box12271_14_gram20_left.bind (run row12271Orientation.signs 4 0xa0838173a3b787b3)) = box12271_14_gram21_run0 := by decide +kernel

private theorem box12271_14_gram21_run : box12271_14_gram20_left.bind (run row12271Orientation.signs 4 0xa0838173a3b787b3) = box12271_14_gram21_run0 :=
  box12271_14_gram21_run0_eq

private def box12271_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram21_run0 0 0 0 11 (-3054141593866) false).map Grid.toRows)
private def box12271_14_gram21_left : Option (Grid 12) := box12271_14_gram21_leftRows.map Grid.ofRows
private theorem box12271_14_gram21_left_eq : splitChild? row12271Orientation.signs box12271_14_gram21_run0 0 0 0 11 (-3054141593866) false = box12271_14_gram21_left := by decide +kernel

private def box12271_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram21_run0 0 0 0 11 (-3054141593866) true).map Grid.toRows)
private def box12271_14_gram21_right : Option (Grid 12) := box12271_14_gram21_rightRows.map Grid.ofRows
private theorem box12271_14_gram21_right_eq : splitChild? row12271Orientation.signs box12271_14_gram21_run0 0 0 0 11 (-3054141593866) true = box12271_14_gram21_right := by decide +kernel

private def box12271_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram21_left.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b290b292b182b02130b120321032b892b682b5b28582b082b5b28582b021b082b5b285b18382b081b082b5b285b18382b081b0b25050b882b5b18350b2b250b130))).map Grid.toRows)
private def box12271_14_gram22_run0 : Option (Grid 12) := box12271_14_gram22_run0Rows.map Grid.ofRows
private theorem box12271_14_gram22_run0_eq : (box12271_14_gram21_left.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b290b292b182b02130b120321032b892b682b5b28582b082b5b28582b021b082b5b285b18382b081b082b5b285b18382b081b0b25050b882b5b18350b2b250b130)) = box12271_14_gram22_run0 := by decide +kernel

private def box12271_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram22_run0.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b2))).map Grid.toRows)
private def box12271_14_gram22_run32 : Option (Grid 12) := box12271_14_gram22_run32Rows.map Grid.ofRows
private theorem box12271_14_gram22_run32_eq : (box12271_14_gram22_run0.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b2)) = box12271_14_gram22_run32 := by decide +kernel

private def box12271_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram22_run32.bind (run row12271Orientation.signs 16 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120))).map Grid.toRows)
private def box12271_14_gram22_run64 : Option (Grid 12) := box12271_14_gram22_run64Rows.map Grid.ofRows
private theorem box12271_14_gram22_run64_eq : (box12271_14_gram22_run32.bind (run row12271Orientation.signs 16 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120)) = box12271_14_gram22_run64 := by decide +kernel

private theorem box12271_14_gram22_run : box12271_14_gram21_left.bind (run row12271Orientation.signs 80 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b290b292b182b02130b120321032b892b682b5b28582b082b5b28582b021b082b5b285b18382b081b082b5b285b18382b081b0b25050b882b5b18350b2b250b130) = box12271_14_gram22_run64 :=
  run_from_eq row12271Orientation.signs 32 48 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b290b292b182b02130b120321032b892b682b5b28582b082b5b28582b021b082b5b285b18382b081b082b5b285b18382b081b0b25050b882b5b18350b2b250b130 box12271_14_gram22_run0_eq (run_from_eq row12271Orientation.signs 32 16 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b2 box12271_14_gram22_run32_eq (box12271_14_gram22_run64_eq))

def box12271_14_gram22 : Tree 12 := .close 80 0x321021b932b892b682b5b285b1a4a18391b281b282b0b690b490b9802130b120321021b932b892b690b682b5b285b18391b281b280b260b290b192b082b0b9802130321032b882b5b285b18381b290b280b290b192b682b5b285b18391b281b290b292b182b02130b120321032b892b682b5b28582b082b5b28582b021b082b5b285b18382b081b082b5b285b18382b081b0b25050b882b5b18350b2b250b130
private theorem box12271_14_gram22_checked : box12271_14_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram22_run (by decide +kernel)

private def box12271_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram21_right.bind (run row12271Orientation.signs 32 0x21b992b6b19691a4a183a9b092b091b081b061b0b9806130b12060b990b6b28560b290b182b0b120b28591b290b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b5a0b3b250b130))).map Grid.toRows)
private def box12271_14_gram23_run0 : Option (Grid 12) := box12271_14_gram23_run0Rows.map Grid.ofRows
private theorem box12271_14_gram23_run0_eq : (box12271_14_gram21_right.bind (run row12271Orientation.signs 32 0x21b992b6b19691a4a183a9b092b091b081b061b0b9806130b12060b990b6b28560b290b182b0b120b28591b290b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b5a0b3b250b130)) = box12271_14_gram23_run0 := by decide +kernel

private def box12271_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram23_run0.bind (run row12271Orientation.signs 23 0x21b992b6b19691a4a183a9b092b091b081b061b0b9806130b12060b990b6b28560b290b182b0b120b28591b290b2))).map Grid.toRows)
private def box12271_14_gram23_run32 : Option (Grid 12) := box12271_14_gram23_run32Rows.map Grid.ofRows
private theorem box12271_14_gram23_run32_eq : (box12271_14_gram23_run0.bind (run row12271Orientation.signs 23 0x21b992b6b19691a4a183a9b092b091b081b061b0b9806130b12060b990b6b28560b290b182b0b120b28591b290b2)) = box12271_14_gram23_run32 := by decide +kernel

private theorem box12271_14_gram23_run : box12271_14_gram21_right.bind (run row12271Orientation.signs 55 0x21b992b6b19691a4a183a9b092b091b081b061b0b9806130b12060b990b6b28560b290b182b0b120b28591b290b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b5a0b3b250b130) = box12271_14_gram23_run32 :=
  run_from_eq row12271Orientation.signs 32 23 0x21b992b6b19691a4a183a9b092b091b081b061b0b9806130b12060b990b6b28560b290b182b0b120b28591b290b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b5a0b3b250b130 box12271_14_gram23_run0_eq (box12271_14_gram23_run32_eq)

def box12271_14_gram23 : Tree 12 := .close 55 0x21b992b6b19691a4a183a9b092b091b081b061b0b9806130b12060b990b6b28560b290b182b0b120b28591b290b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b5a0b3b250b130
private theorem box12271_14_gram23_checked : box12271_14_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram23_run (by decide +kernel)

def box12271_14_gram21 : Tree 12 := .split 4 0xa0838173a3b787b3 0 11 (-3054141593866) box12271_14_gram22 box12271_14_gram23
private theorem box12271_14_gram21_checked : box12271_14_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram21_run box12271_14_gram21_left_eq box12271_14_gram21_right_eq box12271_14_gram22_checked box12271_14_gram23_checked

private def box12271_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram20_right.bind (run row12271Orientation.signs 8 0xb1838173875393b853b8a3b763b787b3))).map Grid.toRows)
private def box12271_14_gram24_run0 : Option (Grid 12) := box12271_14_gram24_run0Rows.map Grid.ofRows
private theorem box12271_14_gram24_run0_eq : (box12271_14_gram20_right.bind (run row12271Orientation.signs 8 0xb1838173875393b853b8a3b763b787b3)) = box12271_14_gram24_run0 := by decide +kernel

private theorem box12271_14_gram24_run : box12271_14_gram20_right.bind (run row12271Orientation.signs 8 0xb1838173875393b853b8a3b763b787b3) = box12271_14_gram24_run0 :=
  box12271_14_gram24_run0_eq

private def box12271_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram24_run0 0 0 0 11 (-3054141593866) false).map Grid.toRows)
private def box12271_14_gram24_left : Option (Grid 12) := box12271_14_gram24_leftRows.map Grid.ofRows
private theorem box12271_14_gram24_left_eq : splitChild? row12271Orientation.signs box12271_14_gram24_run0 0 0 0 11 (-3054141593866) false = box12271_14_gram24_left := by decide +kernel

private def box12271_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram24_run0 0 0 0 11 (-3054141593866) true).map Grid.toRows)
private def box12271_14_gram24_right : Option (Grid 12) := box12271_14_gram24_rightRows.map Grid.ofRows
private theorem box12271_14_gram24_right_eq : splitChild? row12271Orientation.signs box12271_14_gram24_run0 0 0 0 11 (-3054141593866) true = box12271_14_gram24_right := by decide +kernel

private def box12271_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram24_left.bind (run row12271Orientation.signs 32 0xa194a983a1838163815393b263b291b261b2513286b032b051b02130632032b893b792b682b5b28560b282b032b06120321082b5b285807360b282b0213032b882b5b28570b382b0b25070b850b882b550b2b250b130))).map Grid.toRows)
private def box12271_14_gram25_run0 : Option (Grid 12) := box12271_14_gram25_run0Rows.map Grid.ofRows
private theorem box12271_14_gram25_run0_eq : (box12271_14_gram24_left.bind (run row12271Orientation.signs 32 0xa194a983a1838163815393b263b291b261b2513286b032b051b02130632032b893b792b682b5b28560b282b032b06120321082b5b285807360b282b0213032b882b5b28570b382b0b25070b850b882b550b2b250b130)) = box12271_14_gram25_run0 := by decide +kernel

private def box12271_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram25_run0.bind (run row12271Orientation.signs 11 0xa194a983a1838163815393b263b291b261b2513286b0))).map Grid.toRows)
private def box12271_14_gram25_run32 : Option (Grid 12) := box12271_14_gram25_run32Rows.map Grid.ofRows
private theorem box12271_14_gram25_run32_eq : (box12271_14_gram25_run0.bind (run row12271Orientation.signs 11 0xa194a983a1838163815393b263b291b261b2513286b0)) = box12271_14_gram25_run32 := by decide +kernel

private theorem box12271_14_gram25_run : box12271_14_gram24_left.bind (run row12271Orientation.signs 43 0xa194a983a1838163815393b263b291b261b2513286b032b051b02130632032b893b792b682b5b28560b282b032b06120321082b5b285807360b282b0213032b882b5b28570b382b0b25070b850b882b550b2b250b130) = box12271_14_gram25_run32 :=
  run_from_eq row12271Orientation.signs 32 11 0xa194a983a1838163815393b263b291b261b2513286b032b051b02130632032b893b792b682b5b28560b282b032b06120321082b5b285807360b282b0213032b882b5b28570b382b0b25070b850b882b550b2b250b130 box12271_14_gram25_run0_eq (box12271_14_gram25_run32_eq)

def box12271_14_gram25 : Tree 12 := .close 43 0xa194a983a1838163815393b263b291b261b2513286b032b051b02130632032b893b792b682b5b28560b282b032b06120321082b5b285807360b282b0213032b882b5b28570b382b0b25070b850b882b550b2b250b130
private theorem box12271_14_gram25_checked : box12271_14_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram25_run (by decide +kernel)

private def box12271_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram24_right.bind (run row12271Orientation.signs 32 0x63b832b882b5b28560b282b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b021b082b5b28582b0b250512050b882b5b250b130))).map Grid.toRows)
private def box12271_14_gram26_run0 : Option (Grid 12) := box12271_14_gram26_run0Rows.map Grid.ofRows
private theorem box12271_14_gram26_run0_eq : (box12271_14_gram24_right.bind (run row12271Orientation.signs 32 0x63b832b882b5b28560b282b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b021b082b5b28582b0b250512050b882b5b250b130)) = box12271_14_gram26_run0 := by decide +kernel

private def box12271_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram26_run0.bind (run row12271Orientation.signs 19 0x63b832b882b5b28560b282b5b28582b02130321032b882b5b28582b02130321032b882b5b285))).map Grid.toRows)
private def box12271_14_gram26_run32 : Option (Grid 12) := box12271_14_gram26_run32Rows.map Grid.ofRows
private theorem box12271_14_gram26_run32_eq : (box12271_14_gram26_run0.bind (run row12271Orientation.signs 19 0x63b832b882b5b28560b282b5b28582b02130321032b882b5b28582b02130321032b882b5b285)) = box12271_14_gram26_run32 := by decide +kernel

private theorem box12271_14_gram26_run : box12271_14_gram24_right.bind (run row12271Orientation.signs 51 0x63b832b882b5b28560b282b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b021b082b5b28582b0b250512050b882b5b250b130) = box12271_14_gram26_run32 :=
  run_from_eq row12271Orientation.signs 32 19 0x63b832b882b5b28560b282b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b021b082b5b28582b0b250512050b882b5b250b130 box12271_14_gram26_run0_eq (box12271_14_gram26_run32_eq)

private def box12271_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram26_run32 0 0 3 11 (-152233888484570) false).map Grid.toRows)
private def box12271_14_gram26_left : Option (Grid 12) := box12271_14_gram26_leftRows.map Grid.ofRows
private theorem box12271_14_gram26_left_eq : splitChild? row12271Orientation.signs box12271_14_gram26_run32 0 0 3 11 (-152233888484570) false = box12271_14_gram26_left := by decide +kernel

private def box12271_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram26_run32 0 0 3 11 (-152233888484570) true).map Grid.toRows)
private def box12271_14_gram26_right : Option (Grid 12) := box12271_14_gram26_rightRows.map Grid.ofRows
private theorem box12271_14_gram26_right_eq : splitChild? row12271Orientation.signs box12271_14_gram26_run32 0 0 3 11 (-152233888484570) true = box12271_14_gram26_right := by decide +kernel

private def box12271_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram26_left.bind (run row12271Orientation.signs 32 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b59785b285b183a08382b081b061302130321075b8a8b782b5b285a0b3b183875382b081b02130321053b832b8a3b782b5b28587b3b18382b081b021b0b130b120))).map Grid.toRows)
private def box12271_14_gram27_run0 : Option (Grid 12) := box12271_14_gram27_run0Rows.map Grid.ofRows
private theorem box12271_14_gram27_run0_eq : (box12271_14_gram26_left.bind (run row12271Orientation.signs 32 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b59785b285b183a08382b081b061302130321075b8a8b782b5b285a0b3b183875382b081b02130321053b832b8a3b782b5b28587b3b18382b081b021b0b130b120)) = box12271_14_gram27_run0 := by decide +kernel

private def box12271_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram27_run0.bind (run row12271Orientation.signs 32 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b5))).map Grid.toRows)
private def box12271_14_gram27_run32 : Option (Grid 12) := box12271_14_gram27_run32Rows.map Grid.ofRows
private theorem box12271_14_gram27_run32_eq : (box12271_14_gram27_run0.bind (run row12271Orientation.signs 32 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b5)) = box12271_14_gram27_run32 := by decide +kernel

private def box12271_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram27_run32.bind (run row12271Orientation.signs 25 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b1838153))).map Grid.toRows)
private def box12271_14_gram27_run64 : Option (Grid 12) := box12271_14_gram27_run64Rows.map Grid.ofRows
private theorem box12271_14_gram27_run64_eq : (box12271_14_gram27_run32.bind (run row12271Orientation.signs 25 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b1838153)) = box12271_14_gram27_run64 := by decide +kernel

private theorem box12271_14_gram27_run : box12271_14_gram26_left.bind (run row12271Orientation.signs 89 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b59785b285b183a08382b081b061302130321075b8a8b782b5b285a0b3b183875382b081b02130321053b832b8a3b782b5b28587b3b18382b081b021b0b130b120) = box12271_14_gram27_run64 :=
  run_from_eq row12271Orientation.signs 32 57 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b59785b285b183a08382b081b061302130321075b8a8b782b5b285a0b3b183875382b081b02130321053b832b8a3b782b5b28587b3b18382b081b021b0b130b120 box12271_14_gram27_run0_eq (run_from_eq row12271Orientation.signs 32 25 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b5 box12271_14_gram27_run32_eq (box12271_14_gram27_run64_eq))

def box12271_14_gram27 : Tree 12 := .close 89 0x321021b992b6b19691a4b980a98090b19031b183a183815391b2513292b181b02130321032b892b690b682b5b285b18381535132903182b081b061b02130321032b882b5b285b1838153513282b081b02130321032b882b5b285b183815391b2513282b081b02130321032b893b792b682b59785b285b183a08382b081b061302130321075b8a8b782b5b285a0b3b183875382b081b02130321053b832b8a3b782b5b28587b3b18382b081b021b0b130b120
private theorem box12271_14_gram27_checked : box12271_14_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram27_run (by decide +kernel)

private def box12271_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram26_right.bind (run row12271Orientation.signs 13 0x32b882b5b26363b2b671632132b061b0b13061302130b1203210))).map Grid.toRows)
private def box12271_14_gram28_run0 : Option (Grid 12) := box12271_14_gram28_run0Rows.map Grid.ofRows
private theorem box12271_14_gram28_run0_eq : (box12271_14_gram26_right.bind (run row12271Orientation.signs 13 0x32b882b5b26363b2b671632132b061b0b13061302130b1203210)) = box12271_14_gram28_run0 := by decide +kernel

private theorem box12271_14_gram28_run : box12271_14_gram26_right.bind (run row12271Orientation.signs 13 0x32b882b5b26363b2b671632132b061b0b13061302130b1203210) = box12271_14_gram28_run0 :=
  box12271_14_gram28_run0_eq

def box12271_14_gram28 : Tree 12 := .close 13 0x32b882b5b26363b2b671632132b061b0b13061302130b1203210
private theorem box12271_14_gram28_checked : box12271_14_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram28_run (by decide +kernel)

def box12271_14_gram26 : Tree 12 := .split 51 0x63b832b882b5b28560b282b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b02130321032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b021b082b5b28582b0b250512050b882b5b250b130 3 11 (-152233888484570) box12271_14_gram27 box12271_14_gram28
private theorem box12271_14_gram26_checked : box12271_14_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram26_run box12271_14_gram26_left_eq box12271_14_gram26_right_eq box12271_14_gram27_checked box12271_14_gram28_checked

def box12271_14_gram24 : Tree 12 := .split 8 0xb1838173875393b853b8a3b763b787b3 0 11 (-3054141593866) box12271_14_gram25 box12271_14_gram26
private theorem box12271_14_gram24_checked : box12271_14_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram24_run box12271_14_gram24_left_eq box12271_14_gram24_right_eq box12271_14_gram25_checked box12271_14_gram26_checked

def box12271_14_gram20 : Tree 12 := .split 1 0x50b8 3 11 (-171265732903882) box12271_14_gram21 box12271_14_gram24
private theorem box12271_14_gram20_checked : box12271_14_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram20_run box12271_14_gram20_left_eq box12271_14_gram20_right_eq box12271_14_gram21_checked box12271_14_gram24_checked

def box12271_14_gram10 : Tree 12 := .split 0 0x0 0 11 (-26652315297907) box12271_14_gram11 box12271_14_gram20
private theorem box12271_14_gram10_checked : box12271_14_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram10_run box12271_14_gram10_left_eq box12271_14_gram10_right_eq box12271_14_gram11_checked box12271_14_gram20_checked

private def box12271_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram9_right.bind (run row12271Orientation.signs 7 0x607370b8b38687b363b863b7b173))).map Grid.toRows)
private def box12271_14_gram29_run0 : Option (Grid 12) := box12271_14_gram29_run0Rows.map Grid.ofRows
private theorem box12271_14_gram29_run0_eq : (box12271_14_gram9_right.bind (run row12271Orientation.signs 7 0x607370b8b38687b363b863b7b173)) = box12271_14_gram29_run0 := by decide +kernel

private theorem box12271_14_gram29_run : box12271_14_gram9_right.bind (run row12271Orientation.signs 7 0x607370b8b38687b363b863b7b173) = box12271_14_gram29_run0 :=
  box12271_14_gram29_run0_eq

private def box12271_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram29_run0 0 0 0 11 (-26652315297907) false).map Grid.toRows)
private def box12271_14_gram29_left : Option (Grid 12) := box12271_14_gram29_leftRows.map Grid.ofRows
private theorem box12271_14_gram29_left_eq : splitChild? row12271Orientation.signs box12271_14_gram29_run0 0 0 0 11 (-26652315297907) false = box12271_14_gram29_left := by decide +kernel

private def box12271_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram29_run0 0 0 0 11 (-26652315297907) true).map Grid.toRows)
private def box12271_14_gram29_right : Option (Grid 12) := box12271_14_gram29_rightRows.map Grid.ofRows
private theorem box12271_14_gram29_right_eq : splitChild? row12271Orientation.signs box12271_14_gram29_run0 0 0 0 11 (-26652315297907) true = box12271_14_gram29_right := by decide +kernel

private def box12271_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram29_left.bind (run row12271Orientation.signs 17 0x632032a8a3b7b376a276a2b582b5a6b360b3b26363b0b360b630321060b321b0b130))).map Grid.toRows)
private def box12271_14_gram30_run0 : Option (Grid 12) := box12271_14_gram30_run0Rows.map Grid.ofRows
private theorem box12271_14_gram30_run0_eq : (box12271_14_gram29_left.bind (run row12271Orientation.signs 17 0x632032a8a3b7b376a276a2b582b5a6b360b3b26363b0b360b630321060b321b0b130)) = box12271_14_gram30_run0 := by decide +kernel

private theorem box12271_14_gram30_run : box12271_14_gram29_left.bind (run row12271Orientation.signs 17 0x632032a8a3b7b376a276a2b582b5a6b360b3b26363b0b360b630321060b321b0b130) = box12271_14_gram30_run0 :=
  box12271_14_gram30_run0_eq

def box12271_14_gram30 : Tree 12 := .close 17 0x632032a8a3b7b376a276a2b582b5a6b360b3b26363b0b360b630321060b321b0b130
private theorem box12271_14_gram30_checked : box12271_14_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram30_run (by decide +kernel)

private def box12271_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram29_right.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_14_gram31_run0 : Option (Grid 12) := box12271_14_gram31_run0Rows.map Grid.ofRows
private theorem box12271_14_gram31_run0_eq : (box12271_14_gram29_right.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_14_gram31_run0 := by decide +kernel

private theorem box12271_14_gram31_run : box12271_14_gram29_right.bind (run row12271Orientation.signs 1 0x50b8) = box12271_14_gram31_run0 :=
  box12271_14_gram31_run0_eq

private def box12271_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram31_run0 0 0 3 11 (-99721014603215) false).map Grid.toRows)
private def box12271_14_gram31_left : Option (Grid 12) := box12271_14_gram31_leftRows.map Grid.ofRows
private theorem box12271_14_gram31_left_eq : splitChild? row12271Orientation.signs box12271_14_gram31_run0 0 0 3 11 (-99721014603215) false = box12271_14_gram31_left := by decide +kernel

private def box12271_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram31_run0 0 0 3 11 (-99721014603215) true).map Grid.toRows)
private def box12271_14_gram31_right : Option (Grid 12) := box12271_14_gram31_rightRows.map Grid.ofRows
private theorem box12271_14_gram31_right_eq : splitChild? row12271Orientation.signs box12271_14_gram31_run0 0 0 3 11 (-99721014603215) true = box12271_14_gram31_right := by decide +kernel

private def box12271_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram31_left.bind (run row12271Orientation.signs 9 0x605350626052652053b865a7a6b3a5b360b3))).map Grid.toRows)
private def box12271_14_gram32_run0 : Option (Grid 12) := box12271_14_gram32_run0Rows.map Grid.ofRows
private theorem box12271_14_gram32_run0_eq : (box12271_14_gram31_left.bind (run row12271Orientation.signs 9 0x605350626052652053b865a7a6b3a5b360b3)) = box12271_14_gram32_run0 := by decide +kernel

private theorem box12271_14_gram32_run : box12271_14_gram31_left.bind (run row12271Orientation.signs 9 0x605350626052652053b865a7a6b3a5b360b3) = box12271_14_gram32_run0 :=
  box12271_14_gram32_run0_eq

def box12271_14_gram32 : Tree 12 := .close 9 0x605350626052652053b865a7a6b3a5b360b3
private theorem box12271_14_gram32_checked : box12271_14_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram32_run (by decide +kernel)

private def box12271_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram31_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3))).map Grid.toRows)
private def box12271_14_gram33_run0 : Option (Grid 12) := box12271_14_gram33_run0Rows.map Grid.ofRows
private theorem box12271_14_gram33_run0_eq : (box12271_14_gram31_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3)) = box12271_14_gram33_run0 := by decide +kernel

private theorem box12271_14_gram33_run : box12271_14_gram31_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3) = box12271_14_gram33_run0 :=
  box12271_14_gram33_run0_eq

def box12271_14_gram33 : Tree 12 := .close 5 0x63b863b7b6a7a68787b3
private theorem box12271_14_gram33_checked : box12271_14_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram33_run (by decide +kernel)

def box12271_14_gram31 : Tree 12 := .split 1 0x50b8 3 11 (-99721014603215) box12271_14_gram32 box12271_14_gram33
private theorem box12271_14_gram31_checked : box12271_14_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram31_run box12271_14_gram31_left_eq box12271_14_gram31_right_eq box12271_14_gram32_checked box12271_14_gram33_checked

def box12271_14_gram29 : Tree 12 := .split 7 0x607370b8b38687b363b863b7b173 0 11 (-26652315297907) box12271_14_gram30 box12271_14_gram31
private theorem box12271_14_gram29_checked : box12271_14_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram29_run box12271_14_gram29_left_eq box12271_14_gram29_right_eq box12271_14_gram30_checked box12271_14_gram31_checked

def box12271_14_gram9 : Tree 12 := .split 0 0x0 3 11 (-133202044065257) box12271_14_gram10 box12271_14_gram29
private theorem box12271_14_gram9_checked : box12271_14_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram9_run box12271_14_gram9_left_eq box12271_14_gram9_right_eq box12271_14_gram10_checked box12271_14_gram29_checked

def box12271_14_gram1 : Tree 12 := .split 1 0x50b2 0 11 (-73848662705989) box12271_14_gram2 box12271_14_gram9
theorem box12271_14_gram1_checked : box12271_14_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram1_run box12271_14_gram1_left_eq box12271_14_gram1_right_eq box12271_14_gram2_checked box12271_14_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
