module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box12.Bounds

/-! # Gram checks for row 12898 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram1_left.bind (run row12898Orientation.signs 3 0x87a197b88173))).map Grid.toRows)
private def box12898_12_gram2_run0 : Option (Grid 12) := box12898_12_gram2_run0Rows.map Grid.ofRows
private theorem box12898_12_gram2_run0_eq : (box12898_12_gram1_left.bind (run row12898Orientation.signs 3 0x87a197b88173)) = box12898_12_gram2_run0 := by decide +kernel

private theorem box12898_12_gram2_run : box12898_12_gram1_left.bind (run row12898Orientation.signs 3 0x87a197b88173) = box12898_12_gram2_run0 :=
  box12898_12_gram2_run0_eq

private def box12898_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram2_run0 0 0 6 7 (72088758595503) false).map Grid.toRows)
private def box12898_12_gram2_left : Option (Grid 12) := box12898_12_gram2_leftRows.map Grid.ofRows
private theorem box12898_12_gram2_left_eq : splitChild? row12898Orientation.signs box12898_12_gram2_run0 0 0 6 7 (72088758595503) false = box12898_12_gram2_left := by decide +kernel

private def box12898_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram2_run0 0 0 6 7 (72088758595503) true).map Grid.toRows)
private def box12898_12_gram2_right : Option (Grid 12) := box12898_12_gram2_rightRows.map Grid.ofRows
private theorem box12898_12_gram2_right_eq : splitChild? row12898Orientation.signs box12898_12_gram2_run0 0 0 6 7 (72088758595503) true = box12898_12_gram2_right := by decide +kernel

private theorem box12898_12_gram3_run : box12898_12_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram2_left

private def box12898_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram2_left 0 0 7 8 (75103159600818) false).map Grid.toRows)
private def box12898_12_gram3_left : Option (Grid 12) := box12898_12_gram3_leftRows.map Grid.ofRows
private theorem box12898_12_gram3_left_eq : splitChild? row12898Orientation.signs box12898_12_gram2_left 0 0 7 8 (75103159600818) false = box12898_12_gram3_left := by decide +kernel

private def box12898_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram2_left 0 0 7 8 (75103159600818) true).map Grid.toRows)
private def box12898_12_gram3_right : Option (Grid 12) := box12898_12_gram3_rightRows.map Grid.ofRows
private theorem box12898_12_gram3_right_eq : splitChild? row12898Orientation.signs box12898_12_gram2_left 0 0 7 8 (75103159600818) true = box12898_12_gram3_right := by decide +kernel

private def box12898_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram3_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871))).map Grid.toRows)
private def box12898_12_gram4_run0 : Option (Grid 12) := box12898_12_gram4_run0Rows.map Grid.ofRows
private theorem box12898_12_gram4_run0_eq : (box12898_12_gram3_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871)) = box12898_12_gram4_run0 := by decide +kernel

private theorem box12898_12_gram4_run : box12898_12_gram3_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871) = box12898_12_gram4_run0 :=
  box12898_12_gram4_run0_eq

def box12898_12_gram4 : Tree 12 := .close 6 0xa87171a881a7a1878173a871
private theorem box12898_12_gram4_checked : box12898_12_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram4_run (by decide +kernel)

private theorem box12898_12_gram5_run : box12898_12_gram3_right.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram3_right :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram3_right

private def box12898_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram3_right 0 0 6 7 (49338460039980) false).map Grid.toRows)
private def box12898_12_gram5_left : Option (Grid 12) := box12898_12_gram5_leftRows.map Grid.ofRows
private theorem box12898_12_gram5_left_eq : splitChild? row12898Orientation.signs box12898_12_gram3_right 0 0 6 7 (49338460039980) false = box12898_12_gram5_left := by decide +kernel

private def box12898_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram3_right 0 0 6 7 (49338460039980) true).map Grid.toRows)
private def box12898_12_gram5_right : Option (Grid 12) := box12898_12_gram5_rightRows.map Grid.ofRows
private theorem box12898_12_gram5_right_eq : splitChild? row12898Orientation.signs box12898_12_gram3_right 0 0 6 7 (49338460039980) true = box12898_12_gram5_right := by decide +kernel

private def box12898_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram5_left.bind (run row12898Orientation.signs 1 0x97a6))).map Grid.toRows)
private def box12898_12_gram6_run0 : Option (Grid 12) := box12898_12_gram6_run0Rows.map Grid.ofRows
private theorem box12898_12_gram6_run0_eq : (box12898_12_gram5_left.bind (run row12898Orientation.signs 1 0x97a6)) = box12898_12_gram6_run0 := by decide +kernel

private theorem box12898_12_gram6_run : box12898_12_gram5_left.bind (run row12898Orientation.signs 1 0x97a6) = box12898_12_gram6_run0 :=
  box12898_12_gram6_run0_eq

private def box12898_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram6_run0 0 0 7 8 (96134813382074) false).map Grid.toRows)
private def box12898_12_gram6_left : Option (Grid 12) := box12898_12_gram6_leftRows.map Grid.ofRows
private theorem box12898_12_gram6_left_eq : splitChild? row12898Orientation.signs box12898_12_gram6_run0 0 0 7 8 (96134813382074) false = box12898_12_gram6_left := by decide +kernel

private def box12898_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram6_run0 0 0 7 8 (96134813382074) true).map Grid.toRows)
private def box12898_12_gram6_right : Option (Grid 12) := box12898_12_gram6_rightRows.map Grid.ofRows
private theorem box12898_12_gram6_right_eq : splitChild? row12898Orientation.signs box12898_12_gram6_run0 0 0 7 8 (96134813382074) true = box12898_12_gram6_right := by decide +kernel

private def box12898_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram6_left.bind (run row12898Orientation.signs 32 0x726321303210213032102176726321303210217664a37263321021b991a66187a39693762130321021b963b8619891a7b687a9769176b183b673723061a8619881a7b38797867083))).map Grid.toRows)
private def box12898_12_gram7_run0 : Option (Grid 12) := box12898_12_gram7_run0Rows.map Grid.ofRows
private theorem box12898_12_gram7_run0_eq : (box12898_12_gram6_left.bind (run row12898Orientation.signs 32 0x726321303210213032102176726321303210217664a37263321021b991a66187a39693762130321021b963b8619891a7b687a9769176b183b673723061a8619881a7b38797867083)) = box12898_12_gram7_run0 := by decide +kernel

private def box12898_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram7_run0.bind (run row12898Orientation.signs 4 0x7263213032102130))).map Grid.toRows)
private def box12898_12_gram7_run32 : Option (Grid 12) := box12898_12_gram7_run32Rows.map Grid.ofRows
private theorem box12898_12_gram7_run32_eq : (box12898_12_gram7_run0.bind (run row12898Orientation.signs 4 0x7263213032102130)) = box12898_12_gram7_run32 := by decide +kernel

private theorem box12898_12_gram7_run : box12898_12_gram6_left.bind (run row12898Orientation.signs 36 0x726321303210213032102176726321303210217664a37263321021b991a66187a39693762130321021b963b8619891a7b687a9769176b183b673723061a8619881a7b38797867083) = box12898_12_gram7_run32 :=
  run_from_eq row12898Orientation.signs 32 4 0x726321303210213032102176726321303210217664a37263321021b991a66187a39693762130321021b963b8619891a7b687a9769176b183b673723061a8619881a7b38797867083 box12898_12_gram7_run0_eq (box12898_12_gram7_run32_eq)

private def box12898_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram7_run32 0 0 6 7 (37963310762219) false).map Grid.toRows)
private def box12898_12_gram7_left : Option (Grid 12) := box12898_12_gram7_leftRows.map Grid.ofRows
private theorem box12898_12_gram7_left_eq : splitChild? row12898Orientation.signs box12898_12_gram7_run32 0 0 6 7 (37963310762219) false = box12898_12_gram7_left := by decide +kernel

private def box12898_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram7_run32 0 0 6 7 (37963310762219) true).map Grid.toRows)
private def box12898_12_gram7_right : Option (Grid 12) := box12898_12_gram7_rightRows.map Grid.ofRows
private theorem box12898_12_gram7_right_eq : splitChild? row12898Orientation.signs box12898_12_gram7_run32 0 0 6 7 (37963310762219) true = box12898_12_gram7_right := by decide +kernel

private def box12898_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram7_left.bind (run row12898Orientation.signs 23 0x4396937664a3649343212130321064a9a3b842a8ba87a89684969786a286ba76a976827621767163617221303210))).map Grid.toRows)
private def box12898_12_gram8_run0 : Option (Grid 12) := box12898_12_gram8_run0Rows.map Grid.ofRows
private theorem box12898_12_gram8_run0_eq : (box12898_12_gram7_left.bind (run row12898Orientation.signs 23 0x4396937664a3649343212130321064a9a3b842a8ba87a89684969786a286ba76a976827621767163617221303210)) = box12898_12_gram8_run0 := by decide +kernel

private theorem box12898_12_gram8_run : box12898_12_gram7_left.bind (run row12898Orientation.signs 23 0x4396937664a3649343212130321064a9a3b842a8ba87a89684969786a286ba76a976827621767163617221303210) = box12898_12_gram8_run0 :=
  box12898_12_gram8_run0_eq

def box12898_12_gram8 : Tree 12 := .close 23 0x4396937664a3649343212130321064a9a3b842a8ba87a89684969786a286ba76a976827621767163617221303210
private theorem box12898_12_gram8_checked : box12898_12_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram8_run (by decide +kernel)

private def box12898_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram7_right.bind (run row12898Orientation.signs 1 0x97a6))).map Grid.toRows)
private def box12898_12_gram9_run0 : Option (Grid 12) := box12898_12_gram9_run0Rows.map Grid.ofRows
private theorem box12898_12_gram9_run0_eq : (box12898_12_gram7_right.bind (run row12898Orientation.signs 1 0x97a6)) = box12898_12_gram9_run0 := by decide +kernel

private theorem box12898_12_gram9_run : box12898_12_gram7_right.bind (run row12898Orientation.signs 1 0x97a6) = box12898_12_gram9_run0 :=
  box12898_12_gram9_run0_eq

def box12898_12_gram9 : Tree 12 := .close 1 0x97a6
private theorem box12898_12_gram9_checked : box12898_12_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram9_run (by decide +kernel)

def box12898_12_gram7 : Tree 12 := .split 36 0x726321303210213032102176726321303210217664a37263321021b991a66187a39693762130321021b963b8619891a7b687a9769176b183b673723061a8619881a7b38797867083 6 7 (37963310762219) box12898_12_gram8 box12898_12_gram9
private theorem box12898_12_gram7_checked : box12898_12_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram7_run box12898_12_gram7_left_eq box12898_12_gram7_right_eq box12898_12_gram8_checked box12898_12_gram9_checked

private def box12898_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram6_right.bind (run row12898Orientation.signs 8 0x706363b8b67363b8b687b673b3879786))).map Grid.toRows)
private def box12898_12_gram10_run0 : Option (Grid 12) := box12898_12_gram10_run0Rows.map Grid.ofRows
private theorem box12898_12_gram10_run0_eq : (box12898_12_gram6_right.bind (run row12898Orientation.signs 8 0x706363b8b67363b8b687b673b3879786)) = box12898_12_gram10_run0 := by decide +kernel

private theorem box12898_12_gram10_run : box12898_12_gram6_right.bind (run row12898Orientation.signs 8 0x706363b8b67363b8b687b673b3879786) = box12898_12_gram10_run0 :=
  box12898_12_gram10_run0_eq

private def box12898_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram10_run0 0 0 6 7 (37963310762219) false).map Grid.toRows)
private def box12898_12_gram10_left : Option (Grid 12) := box12898_12_gram10_leftRows.map Grid.ofRows
private theorem box12898_12_gram10_left_eq : splitChild? row12898Orientation.signs box12898_12_gram10_run0 0 0 6 7 (37963310762219) false = box12898_12_gram10_left := by decide +kernel

private def box12898_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram10_run0 0 0 6 7 (37963310762219) true).map Grid.toRows)
private def box12898_12_gram10_right : Option (Grid 12) := box12898_12_gram10_rightRows.map Grid.ofRows
private theorem box12898_12_gram10_right_eq : splitChild? row12898Orientation.signs box12898_12_gram10_run0 0 0 6 7 (37963310762219) true = box12898_12_gram10_right := by decide +kernel

private def box12898_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram10_left.bind (run row12898Orientation.signs 21 0x76947483847374a8a8968496a96464a36493649843b784967496a376937664a363b897a69786a376b673))).map Grid.toRows)
private def box12898_12_gram11_run0 : Option (Grid 12) := box12898_12_gram11_run0Rows.map Grid.ofRows
private theorem box12898_12_gram11_run0_eq : (box12898_12_gram10_left.bind (run row12898Orientation.signs 21 0x76947483847374a8a8968496a96464a36493649843b784967496a376937664a363b897a69786a376b673)) = box12898_12_gram11_run0 := by decide +kernel

private theorem box12898_12_gram11_run : box12898_12_gram10_left.bind (run row12898Orientation.signs 21 0x76947483847374a8a8968496a96464a36493649843b784967496a376937664a363b897a69786a376b673) = box12898_12_gram11_run0 :=
  box12898_12_gram11_run0_eq

def box12898_12_gram11 : Tree 12 := .close 21 0x76947483847374a8a8968496a96464a36493649843b784967496a376937664a363b897a69786a376b673
private theorem box12898_12_gram11_checked : box12898_12_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram11_run (by decide +kernel)

private def box12898_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram10_right.bind (run row12898Orientation.signs 16 0x312021979276327672957263326075b963b8b697b987b687608797a69786a976))).map Grid.toRows)
private def box12898_12_gram12_run0 : Option (Grid 12) := box12898_12_gram12_run0Rows.map Grid.ofRows
private theorem box12898_12_gram12_run0_eq : (box12898_12_gram10_right.bind (run row12898Orientation.signs 16 0x312021979276327672957263326075b963b8b697b987b687608797a69786a976)) = box12898_12_gram12_run0 := by decide +kernel

private theorem box12898_12_gram12_run : box12898_12_gram10_right.bind (run row12898Orientation.signs 16 0x312021979276327672957263326075b963b8b697b987b687608797a69786a976) = box12898_12_gram12_run0 :=
  box12898_12_gram12_run0_eq

def box12898_12_gram12 : Tree 12 := .close 16 0x312021979276327672957263326075b963b8b697b987b687608797a69786a976
private theorem box12898_12_gram12_checked : box12898_12_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram12_run (by decide +kernel)

def box12898_12_gram10 : Tree 12 := .split 8 0x706363b8b67363b8b687b673b3879786 6 7 (37963310762219) box12898_12_gram11 box12898_12_gram12
private theorem box12898_12_gram10_checked : box12898_12_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram10_run box12898_12_gram10_left_eq box12898_12_gram10_right_eq box12898_12_gram11_checked box12898_12_gram12_checked

def box12898_12_gram6 : Tree 12 := .split 1 0x97a6 7 8 (96134813382074) box12898_12_gram7 box12898_12_gram10
private theorem box12898_12_gram6_checked : box12898_12_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram6_run box12898_12_gram6_left_eq box12898_12_gram6_right_eq box12898_12_gram7_checked box12898_12_gram10_checked

private theorem box12898_12_gram13_run : box12898_12_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram5_right

private def box12898_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram5_right 0 0 7 8 (96134813382074) false).map Grid.toRows)
private def box12898_12_gram13_left : Option (Grid 12) := box12898_12_gram13_leftRows.map Grid.ofRows
private theorem box12898_12_gram13_left_eq : splitChild? row12898Orientation.signs box12898_12_gram5_right 0 0 7 8 (96134813382074) false = box12898_12_gram13_left := by decide +kernel

private def box12898_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram5_right 0 0 7 8 (96134813382074) true).map Grid.toRows)
private def box12898_12_gram13_right : Option (Grid 12) := box12898_12_gram13_rightRows.map Grid.ofRows
private theorem box12898_12_gram13_right_eq : splitChild? row12898Orientation.signs box12898_12_gram5_right 0 0 7 8 (96134813382074) true = box12898_12_gram13_right := by decide +kernel

private def box12898_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram13_left.bind (run row12898Orientation.signs 4 0x817371a881a7a876))).map Grid.toRows)
private def box12898_12_gram14_run0 : Option (Grid 12) := box12898_12_gram14_run0Rows.map Grid.ofRows
private theorem box12898_12_gram14_run0_eq : (box12898_12_gram13_left.bind (run row12898Orientation.signs 4 0x817371a881a7a876)) = box12898_12_gram14_run0 := by decide +kernel

private theorem box12898_12_gram14_run : box12898_12_gram13_left.bind (run row12898Orientation.signs 4 0x817371a881a7a876) = box12898_12_gram14_run0 :=
  box12898_12_gram14_run0_eq

def box12898_12_gram14 : Tree 12 := .close 4 0x817371a881a7a876
private theorem box12898_12_gram14_checked : box12898_12_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram14_run (by decide +kernel)

private def box12898_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram13_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_12_gram15_run0 : Option (Grid 12) := box12898_12_gram15_run0Rows.map Grid.ofRows
private theorem box12898_12_gram15_run0_eq : (box12898_12_gram13_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_12_gram15_run0 := by decide +kernel

private theorem box12898_12_gram15_run : box12898_12_gram13_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_12_gram15_run0 :=
  box12898_12_gram15_run0_eq

private def box12898_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram15_run0 0 0 6 7 (60713609317741) false).map Grid.toRows)
private def box12898_12_gram15_left : Option (Grid 12) := box12898_12_gram15_leftRows.map Grid.ofRows
private theorem box12898_12_gram15_left_eq : splitChild? row12898Orientation.signs box12898_12_gram15_run0 0 0 6 7 (60713609317741) false = box12898_12_gram15_left := by decide +kernel

private def box12898_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram15_run0 0 0 6 7 (60713609317741) true).map Grid.toRows)
private def box12898_12_gram15_right : Option (Grid 12) := box12898_12_gram15_rightRows.map Grid.ofRows
private theorem box12898_12_gram15_right_eq : splitChild? row12898Orientation.signs box12898_12_gram15_run0 0 0 6 7 (60713609317741) true = box12898_12_gram15_right := by decide +kernel

private def box12898_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram15_left.bind (run row12898Orientation.signs 32 0xa28782a6a8968796a286a976a276827672958273a9637263a971321075b963b8b6972197b987938797a693a6a976a3767295726375b963b8b687b387879697869783b67393b7638797a6))).map Grid.toRows)
private def box12898_12_gram16_run0 : Option (Grid 12) := box12898_12_gram16_run0Rows.map Grid.ofRows
private theorem box12898_12_gram16_run0_eq : (box12898_12_gram15_left.bind (run row12898Orientation.signs 32 0xa28782a6a8968796a286a976a276827672958273a9637263a971321075b963b8b6972197b987938797a693a6a976a3767295726375b963b8b687b387879697869783b67393b7638797a6)) = box12898_12_gram16_run0 := by decide +kernel

private def box12898_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram16_run0.bind (run row12898Orientation.signs 5 0xa28782a6a8968796a286))).map Grid.toRows)
private def box12898_12_gram16_run32 : Option (Grid 12) := box12898_12_gram16_run32Rows.map Grid.ofRows
private theorem box12898_12_gram16_run32_eq : (box12898_12_gram16_run0.bind (run row12898Orientation.signs 5 0xa28782a6a8968796a286)) = box12898_12_gram16_run32 := by decide +kernel

private theorem box12898_12_gram16_run : box12898_12_gram15_left.bind (run row12898Orientation.signs 37 0xa28782a6a8968796a286a976a276827672958273a9637263a971321075b963b8b6972197b987938797a693a6a976a3767295726375b963b8b687b387879697869783b67393b7638797a6) = box12898_12_gram16_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0xa28782a6a8968796a286a976a276827672958273a9637263a971321075b963b8b6972197b987938797a693a6a976a3767295726375b963b8b687b387879697869783b67393b7638797a6 box12898_12_gram16_run0_eq (box12898_12_gram16_run32_eq)

def box12898_12_gram16 : Tree 12 := .close 37 0xa28782a6a8968796a286a976a276827672958273a9637263a971321075b963b8b6972197b987938797a693a6a976a3767295726375b963b8b687b387879697869783b67393b7638797a6
private theorem box12898_12_gram16_checked : box12898_12_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram16_run (by decide +kernel)

private def box12898_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram15_right.bind (run row12898Orientation.signs 6 0xb18381a3a37693b7638797a6))).map Grid.toRows)
private def box12898_12_gram17_run0 : Option (Grid 12) := box12898_12_gram17_run0Rows.map Grid.ofRows
private theorem box12898_12_gram17_run0_eq : (box12898_12_gram15_right.bind (run row12898Orientation.signs 6 0xb18381a3a37693b7638797a6)) = box12898_12_gram17_run0 := by decide +kernel

private theorem box12898_12_gram17_run : box12898_12_gram15_right.bind (run row12898Orientation.signs 6 0xb18381a3a37693b7638797a6) = box12898_12_gram17_run0 :=
  box12898_12_gram17_run0_eq

private def box12898_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram17_run0 0 0 7 8 (106650640272702) false).map Grid.toRows)
private def box12898_12_gram17_left : Option (Grid 12) := box12898_12_gram17_leftRows.map Grid.ofRows
private theorem box12898_12_gram17_left_eq : splitChild? row12898Orientation.signs box12898_12_gram17_run0 0 0 7 8 (106650640272702) false = box12898_12_gram17_left := by decide +kernel

private def box12898_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram17_run0 0 0 7 8 (106650640272702) true).map Grid.toRows)
private def box12898_12_gram17_right : Option (Grid 12) := box12898_12_gram17_rightRows.map Grid.ofRows
private theorem box12898_12_gram17_right_eq : splitChild? row12898Orientation.signs box12898_12_gram17_run0 0 0 7 8 (106650640272702) true = box12898_12_gram17_right := by decide +kernel

private def box12898_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram17_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783))).map Grid.toRows)
private def box12898_12_gram18_run0 : Option (Grid 12) := box12898_12_gram18_run0Rows.map Grid.ofRows
private theorem box12898_12_gram18_run0_eq : (box12898_12_gram17_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783)) = box12898_12_gram18_run0 := by decide +kernel

private theorem box12898_12_gram18_run : box12898_12_gram17_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783) = box12898_12_gram18_run0 :=
  box12898_12_gram18_run0_eq

def box12898_12_gram18 : Tree 12 := .close 5 0x97a6a9869786a8769783
private theorem box12898_12_gram18_checked : box12898_12_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram18_run (by decide +kernel)

private def box12898_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram17_right.bind (run row12898Orientation.signs 32 0x97527261613021307210321075b997a6b986a97692762176729561a3618372637063603270812130321075b921b963b8b68797869783b183b67391b293b7b387a3876387))).map Grid.toRows)
private def box12898_12_gram19_run0 : Option (Grid 12) := box12898_12_gram19_run0Rows.map Grid.ofRows
private theorem box12898_12_gram19_run0_eq : (box12898_12_gram17_right.bind (run row12898Orientation.signs 32 0x97527261613021307210321075b997a6b986a97692762176729561a3618372637063603270812130321075b921b963b8b68797869783b183b67391b293b7b387a3876387)) = box12898_12_gram19_run0 := by decide +kernel

private def box12898_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram19_run0.bind (run row12898Orientation.signs 2 0x97527261))).map Grid.toRows)
private def box12898_12_gram19_run32 : Option (Grid 12) := box12898_12_gram19_run32Rows.map Grid.ofRows
private theorem box12898_12_gram19_run32_eq : (box12898_12_gram19_run0.bind (run row12898Orientation.signs 2 0x97527261)) = box12898_12_gram19_run32 := by decide +kernel

private theorem box12898_12_gram19_run : box12898_12_gram17_right.bind (run row12898Orientation.signs 34 0x97527261613021307210321075b997a6b986a97692762176729561a3618372637063603270812130321075b921b963b8b68797869783b183b67391b293b7b387a3876387) = box12898_12_gram19_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x97527261613021307210321075b997a6b986a97692762176729561a3618372637063603270812130321075b921b963b8b68797869783b183b67391b293b7b387a3876387 box12898_12_gram19_run0_eq (box12898_12_gram19_run32_eq)

def box12898_12_gram19 : Tree 12 := .close 34 0x97527261613021307210321075b997a6b986a97692762176729561a3618372637063603270812130321075b921b963b8b68797869783b183b67391b293b7b387a3876387
private theorem box12898_12_gram19_checked : box12898_12_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram19_run (by decide +kernel)

def box12898_12_gram17 : Tree 12 := .split 6 0xb18381a3a37693b7638797a6 7 8 (106650640272702) box12898_12_gram18 box12898_12_gram19
private theorem box12898_12_gram17_checked : box12898_12_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram17_run box12898_12_gram17_left_eq box12898_12_gram17_right_eq box12898_12_gram18_checked box12898_12_gram19_checked

def box12898_12_gram15 : Tree 12 := .split 1 0xb387 6 7 (60713609317741) box12898_12_gram16 box12898_12_gram17
private theorem box12898_12_gram15_checked : box12898_12_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram15_run box12898_12_gram15_left_eq box12898_12_gram15_right_eq box12898_12_gram16_checked box12898_12_gram17_checked

def box12898_12_gram13 : Tree 12 := .split 0 0x0 7 8 (96134813382074) box12898_12_gram14 box12898_12_gram15
private theorem box12898_12_gram13_checked : box12898_12_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram13_run box12898_12_gram13_left_eq box12898_12_gram13_right_eq box12898_12_gram14_checked box12898_12_gram15_checked

def box12898_12_gram5 : Tree 12 := .split 0 0x0 6 7 (49338460039980) box12898_12_gram6 box12898_12_gram13
private theorem box12898_12_gram5_checked : box12898_12_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram5_run box12898_12_gram5_left_eq box12898_12_gram5_right_eq box12898_12_gram6_checked box12898_12_gram13_checked

def box12898_12_gram3 : Tree 12 := .split 0 0x0 7 8 (75103159600818) box12898_12_gram4 box12898_12_gram5
private theorem box12898_12_gram3_checked : box12898_12_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram3_run box12898_12_gram3_left_eq box12898_12_gram3_right_eq box12898_12_gram4_checked box12898_12_gram5_checked

private def box12898_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram2_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_12_gram20_run0 : Option (Grid 12) := box12898_12_gram20_run0Rows.map Grid.ofRows
private theorem box12898_12_gram20_run0_eq : (box12898_12_gram2_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_12_gram20_run0 := by decide +kernel

private theorem box12898_12_gram20_run : box12898_12_gram2_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_12_gram20_run0 :=
  box12898_12_gram20_run0_eq

private def box12898_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram20_run0 0 0 7 8 (75103159600818) false).map Grid.toRows)
private def box12898_12_gram20_left : Option (Grid 12) := box12898_12_gram20_leftRows.map Grid.ofRows
private theorem box12898_12_gram20_left_eq : splitChild? row12898Orientation.signs box12898_12_gram20_run0 0 0 7 8 (75103159600818) false = box12898_12_gram20_left := by decide +kernel

private def box12898_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram20_run0 0 0 7 8 (75103159600818) true).map Grid.toRows)
private def box12898_12_gram20_right : Option (Grid 12) := box12898_12_gram20_rightRows.map Grid.ofRows
private theorem box12898_12_gram20_right_eq : splitChild? row12898Orientation.signs box12898_12_gram20_run0 0 0 7 8 (75103159600818) true = box12898_12_gram20_right := by decide +kernel

private def box12898_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram20_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871))).map Grid.toRows)
private def box12898_12_gram21_run0 : Option (Grid 12) := box12898_12_gram21_run0Rows.map Grid.ofRows
private theorem box12898_12_gram21_run0_eq : (box12898_12_gram20_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871)) = box12898_12_gram21_run0 := by decide +kernel

private theorem box12898_12_gram21_run : box12898_12_gram20_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871) = box12898_12_gram21_run0 :=
  box12898_12_gram21_run0_eq

def box12898_12_gram21 : Tree 12 := .close 6 0xa87171a881a7a1878173a871
private theorem box12898_12_gram21_checked : box12898_12_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram21_run (by decide +kernel)

private theorem box12898_12_gram22_run : box12898_12_gram20_right.bind (run row12898Orientation.signs 0 0x0) = box12898_12_gram20_right :=
  run_from_zero row12898Orientation.signs 0 box12898_12_gram20_right

private def box12898_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram20_right 0 0 6 7 (94839057151026) false).map Grid.toRows)
private def box12898_12_gram22_left : Option (Grid 12) := box12898_12_gram22_leftRows.map Grid.ofRows
private theorem box12898_12_gram22_left_eq : splitChild? row12898Orientation.signs box12898_12_gram20_right 0 0 6 7 (94839057151026) false = box12898_12_gram22_left := by decide +kernel

private def box12898_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram20_right 0 0 6 7 (94839057151026) true).map Grid.toRows)
private def box12898_12_gram22_right : Option (Grid 12) := box12898_12_gram22_rightRows.map Grid.ofRows
private theorem box12898_12_gram22_right_eq : splitChild? row12898Orientation.signs box12898_12_gram20_right 0 0 6 7 (94839057151026) true = box12898_12_gram22_right := by decide +kernel

private def box12898_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram22_left.bind (run row12898Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12898_12_gram23_run0 : Option (Grid 12) := box12898_12_gram23_run0Rows.map Grid.ofRows
private theorem box12898_12_gram23_run0_eq : (box12898_12_gram22_left.bind (run row12898Orientation.signs 1 0xa376)) = box12898_12_gram23_run0 := by decide +kernel

private theorem box12898_12_gram23_run : box12898_12_gram22_left.bind (run row12898Orientation.signs 1 0xa376) = box12898_12_gram23_run0 :=
  box12898_12_gram23_run0_eq

private def box12898_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram23_run0 0 0 7 8 (96134813382074) false).map Grid.toRows)
private def box12898_12_gram23_left : Option (Grid 12) := box12898_12_gram23_leftRows.map Grid.ofRows
private theorem box12898_12_gram23_left_eq : splitChild? row12898Orientation.signs box12898_12_gram23_run0 0 0 7 8 (96134813382074) false = box12898_12_gram23_left := by decide +kernel

private def box12898_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram23_run0 0 0 7 8 (96134813382074) true).map Grid.toRows)
private def box12898_12_gram23_right : Option (Grid 12) := box12898_12_gram23_rightRows.map Grid.ofRows
private theorem box12898_12_gram23_right_eq : splitChild? row12898Orientation.signs box12898_12_gram23_run0 0 0 7 8 (96134813382074) true = box12898_12_gram23_right := by decide +kernel

private def box12898_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram23_left.bind (run row12898Orientation.signs 5 0x81a7a18781a381a7a387))).map Grid.toRows)
private def box12898_12_gram24_run0 : Option (Grid 12) := box12898_12_gram24_run0Rows.map Grid.ofRows
private theorem box12898_12_gram24_run0_eq : (box12898_12_gram23_left.bind (run row12898Orientation.signs 5 0x81a7a18781a381a7a387)) = box12898_12_gram24_run0 := by decide +kernel

private theorem box12898_12_gram24_run : box12898_12_gram23_left.bind (run row12898Orientation.signs 5 0x81a7a18781a381a7a387) = box12898_12_gram24_run0 :=
  box12898_12_gram24_run0_eq

def box12898_12_gram24 : Tree 12 := .close 5 0x81a7a18781a381a7a387
private theorem box12898_12_gram24_checked : box12898_12_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram24_run (by decide +kernel)

private def box12898_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram23_right.bind (run row12898Orientation.signs 2 0xb183b387))).map Grid.toRows)
private def box12898_12_gram25_run0 : Option (Grid 12) := box12898_12_gram25_run0Rows.map Grid.ofRows
private theorem box12898_12_gram25_run0_eq : (box12898_12_gram23_right.bind (run row12898Orientation.signs 2 0xb183b387)) = box12898_12_gram25_run0 := by decide +kernel

private theorem box12898_12_gram25_run : box12898_12_gram23_right.bind (run row12898Orientation.signs 2 0xb183b387) = box12898_12_gram25_run0 :=
  box12898_12_gram25_run0_eq

private def box12898_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram25_run0 0 0 6 7 (83463907873264) false).map Grid.toRows)
private def box12898_12_gram25_left : Option (Grid 12) := box12898_12_gram25_leftRows.map Grid.ofRows
private theorem box12898_12_gram25_left_eq : splitChild? row12898Orientation.signs box12898_12_gram25_run0 0 0 6 7 (83463907873264) false = box12898_12_gram25_left := by decide +kernel

private def box12898_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram25_run0 0 0 6 7 (83463907873264) true).map Grid.toRows)
private def box12898_12_gram25_right : Option (Grid 12) := box12898_12_gram25_rightRows.map Grid.ofRows
private theorem box12898_12_gram25_right_eq : splitChild? row12898Orientation.signs box12898_12_gram25_run0 0 0 6 7 (83463907873264) true = box12898_12_gram25_right := by decide +kernel

private def box12898_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram25_left.bind (run row12898Orientation.signs 5 0x619891b2b18781a3a376))).map Grid.toRows)
private def box12898_12_gram26_run0 : Option (Grid 12) := box12898_12_gram26_run0Rows.map Grid.ofRows
private theorem box12898_12_gram26_run0_eq : (box12898_12_gram25_left.bind (run row12898Orientation.signs 5 0x619891b2b18781a3a376)) = box12898_12_gram26_run0 := by decide +kernel

private theorem box12898_12_gram26_run : box12898_12_gram25_left.bind (run row12898Orientation.signs 5 0x619891b2b18781a3a376) = box12898_12_gram26_run0 :=
  box12898_12_gram26_run0_eq

private def box12898_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram26_run0 0 0 7 8 (106650640272702) false).map Grid.toRows)
private def box12898_12_gram26_left : Option (Grid 12) := box12898_12_gram26_leftRows.map Grid.ofRows
private theorem box12898_12_gram26_left_eq : splitChild? row12898Orientation.signs box12898_12_gram26_run0 0 0 7 8 (106650640272702) false = box12898_12_gram26_left := by decide +kernel

private def box12898_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram26_run0 0 0 7 8 (106650640272702) true).map Grid.toRows)
private def box12898_12_gram26_right : Option (Grid 12) := box12898_12_gram26_rightRows.map Grid.ofRows
private theorem box12898_12_gram26_right_eq : splitChild? row12898Orientation.signs box12898_12_gram26_run0 0 0 7 8 (106650640272702) true = box12898_12_gram26_right := by decide +kernel

private def box12898_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram26_left.bind (run row12898Orientation.signs 2 0x81a7a876))).map Grid.toRows)
private def box12898_12_gram27_run0 : Option (Grid 12) := box12898_12_gram27_run0Rows.map Grid.ofRows
private theorem box12898_12_gram27_run0_eq : (box12898_12_gram26_left.bind (run row12898Orientation.signs 2 0x81a7a876)) = box12898_12_gram27_run0 := by decide +kernel

private theorem box12898_12_gram27_run : box12898_12_gram26_left.bind (run row12898Orientation.signs 2 0x81a7a876) = box12898_12_gram27_run0 :=
  box12898_12_gram27_run0_eq

def box12898_12_gram27 : Tree 12 := .close 2 0x81a7a876
private theorem box12898_12_gram27_checked : box12898_12_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram27_run (by decide +kernel)

private def box12898_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram26_right.bind (run row12898Orientation.signs 18 0x632121306120321021767263603260312130321021767263321021b9b18361a7b3877183))).map Grid.toRows)
private def box12898_12_gram28_run0 : Option (Grid 12) := box12898_12_gram28_run0Rows.map Grid.ofRows
private theorem box12898_12_gram28_run0_eq : (box12898_12_gram26_right.bind (run row12898Orientation.signs 18 0x632121306120321021767263603260312130321021767263321021b9b18361a7b3877183)) = box12898_12_gram28_run0 := by decide +kernel

private theorem box12898_12_gram28_run : box12898_12_gram26_right.bind (run row12898Orientation.signs 18 0x632121306120321021767263603260312130321021767263321021b9b18361a7b3877183) = box12898_12_gram28_run0 :=
  box12898_12_gram28_run0_eq

def box12898_12_gram28 : Tree 12 := .close 18 0x632121306120321021767263603260312130321021767263321021b9b18361a7b3877183
private theorem box12898_12_gram28_checked : box12898_12_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram28_run (by decide +kernel)

def box12898_12_gram26 : Tree 12 := .split 5 0x619891b2b18781a3a376 7 8 (106650640272702) box12898_12_gram27 box12898_12_gram28
private theorem box12898_12_gram26_checked : box12898_12_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram26_run box12898_12_gram26_left_eq box12898_12_gram26_right_eq box12898_12_gram27_checked box12898_12_gram28_checked

private def box12898_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram25_right.bind (run row12898Orientation.signs 16 0x60212130612032102176726332102176603161a77183619881a3a37661737263))).map Grid.toRows)
private def box12898_12_gram29_run0 : Option (Grid 12) := box12898_12_gram29_run0Rows.map Grid.ofRows
private theorem box12898_12_gram29_run0_eq : (box12898_12_gram25_right.bind (run row12898Orientation.signs 16 0x60212130612032102176726332102176603161a77183619881a3a37661737263)) = box12898_12_gram29_run0 := by decide +kernel

private theorem box12898_12_gram29_run : box12898_12_gram25_right.bind (run row12898Orientation.signs 16 0x60212130612032102176726332102176603161a77183619881a3a37661737263) = box12898_12_gram29_run0 :=
  box12898_12_gram29_run0_eq

def box12898_12_gram29 : Tree 12 := .close 16 0x60212130612032102176726332102176603161a77183619881a3a37661737263
private theorem box12898_12_gram29_checked : box12898_12_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram29_run (by decide +kernel)

def box12898_12_gram25 : Tree 12 := .split 2 0xb183b387 6 7 (83463907873264) box12898_12_gram26 box12898_12_gram29
private theorem box12898_12_gram25_checked : box12898_12_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram25_run box12898_12_gram25_left_eq box12898_12_gram25_right_eq box12898_12_gram26_checked box12898_12_gram29_checked

def box12898_12_gram23 : Tree 12 := .split 1 0xa376 7 8 (96134813382074) box12898_12_gram24 box12898_12_gram25
private theorem box12898_12_gram23_checked : box12898_12_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram23_run box12898_12_gram23_left_eq box12898_12_gram23_right_eq box12898_12_gram24_checked box12898_12_gram25_checked

private def box12898_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram22_right.bind (run row12898Orientation.signs 3 0xa37663a76173))).map Grid.toRows)
private def box12898_12_gram30_run0 : Option (Grid 12) := box12898_12_gram30_run0Rows.map Grid.ofRows
private theorem box12898_12_gram30_run0_eq : (box12898_12_gram22_right.bind (run row12898Orientation.signs 3 0xa37663a76173)) = box12898_12_gram30_run0 := by decide +kernel

private theorem box12898_12_gram30_run : box12898_12_gram22_right.bind (run row12898Orientation.signs 3 0xa37663a76173) = box12898_12_gram30_run0 :=
  box12898_12_gram30_run0_eq

private def box12898_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram30_run0 0 0 7 8 (96134813382074) false).map Grid.toRows)
private def box12898_12_gram30_left : Option (Grid 12) := box12898_12_gram30_leftRows.map Grid.ofRows
private theorem box12898_12_gram30_left_eq : splitChild? row12898Orientation.signs box12898_12_gram30_run0 0 0 7 8 (96134813382074) false = box12898_12_gram30_left := by decide +kernel

private def box12898_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram30_run0 0 0 7 8 (96134813382074) true).map Grid.toRows)
private def box12898_12_gram30_right : Option (Grid 12) := box12898_12_gram30_rightRows.map Grid.ofRows
private theorem box12898_12_gram30_right_eq : splitChild? row12898Orientation.signs box12898_12_gram30_run0 0 0 7 8 (96134813382074) true = box12898_12_gram30_right := by decide +kernel

private def box12898_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram30_left.bind (run row12898Orientation.signs 5 0x81a7a18781a381a7a387))).map Grid.toRows)
private def box12898_12_gram31_run0 : Option (Grid 12) := box12898_12_gram31_run0Rows.map Grid.ofRows
private theorem box12898_12_gram31_run0_eq : (box12898_12_gram30_left.bind (run row12898Orientation.signs 5 0x81a7a18781a381a7a387)) = box12898_12_gram31_run0 := by decide +kernel

private theorem box12898_12_gram31_run : box12898_12_gram30_left.bind (run row12898Orientation.signs 5 0x81a7a18781a381a7a387) = box12898_12_gram31_run0 :=
  box12898_12_gram31_run0_eq

def box12898_12_gram31 : Tree 12 := .close 5 0x81a7a18781a381a7a387
private theorem box12898_12_gram31_checked : box12898_12_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram31_run (by decide +kernel)

private def box12898_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram30_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_12_gram32_run0 : Option (Grid 12) := box12898_12_gram32_run0Rows.map Grid.ofRows
private theorem box12898_12_gram32_run0_eq : (box12898_12_gram30_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_12_gram32_run0 := by decide +kernel

private theorem box12898_12_gram32_run : box12898_12_gram30_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_12_gram32_run0 :=
  box12898_12_gram32_run0_eq

private def box12898_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram32_run0 0 0 6 7 (106214206428787) false).map Grid.toRows)
private def box12898_12_gram32_left : Option (Grid 12) := box12898_12_gram32_leftRows.map Grid.ofRows
private theorem box12898_12_gram32_left_eq : splitChild? row12898Orientation.signs box12898_12_gram32_run0 0 0 6 7 (106214206428787) false = box12898_12_gram32_left := by decide +kernel

private def box12898_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_12_gram32_run0 0 0 6 7 (106214206428787) true).map Grid.toRows)
private def box12898_12_gram32_right : Option (Grid 12) := box12898_12_gram32_rightRows.map Grid.ofRows
private theorem box12898_12_gram32_right_eq : splitChild? row12898Orientation.signs box12898_12_gram32_run0 0 0 6 7 (106214206428787) true = box12898_12_gram32_right := by decide +kernel

private def box12898_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram32_left.bind (run row12898Orientation.signs 16 0x216021306120321021767295603161a797a672a6a983619893b681a3b687a376))).map Grid.toRows)
private def box12898_12_gram33_run0 : Option (Grid 12) := box12898_12_gram33_run0Rows.map Grid.ofRows
private theorem box12898_12_gram33_run0_eq : (box12898_12_gram32_left.bind (run row12898Orientation.signs 16 0x216021306120321021767295603161a797a672a6a983619893b681a3b687a376)) = box12898_12_gram33_run0 := by decide +kernel

private theorem box12898_12_gram33_run : box12898_12_gram32_left.bind (run row12898Orientation.signs 16 0x216021306120321021767295603161a797a672a6a983619893b681a3b687a376) = box12898_12_gram33_run0 :=
  box12898_12_gram33_run0_eq

def box12898_12_gram33 : Tree 12 := .close 16 0x216021306120321021767295603161a797a672a6a983619893b681a3b687a376
private theorem box12898_12_gram33_checked : box12898_12_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box12898_12_gram33_run (by decide +kernel)

private def box12898_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_12_gram32_right.bind (run row12898Orientation.signs 7 0x6194918364a193b761a761879786))).map Grid.toRows)
private def box12898_12_gram34_run0 : Option (Grid 12) := box12898_12_gram34_run0Rows.map Grid.ofRows
private theorem box12898_12_gram34_run0_eq : (box12898_12_gram32_right.bind (run row12898Orientation.signs 7 0x6194918364a193b761a761879786)) = box12898_12_gram34_run0 := by decide +kernel

private theorem box12898_12_gram34_run : box12898_12_gram32_right.bind (run row12898Orientation.signs 7 0x6194918364a193b761a761879786) = box12898_12_gram34_run0 :=
  box12898_12_gram34_run0_eq

def box12898_12_gram34 : Tree 12 := .close 7 0x6194918364a193b761a761879786
private theorem box12898_12_gram34_checked : box12898_12_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box12898_12_gram34_run (by decide +kernel)

def box12898_12_gram32 : Tree 12 := .split 1 0xb387 6 7 (106214206428787) box12898_12_gram33 box12898_12_gram34
private theorem box12898_12_gram32_checked : box12898_12_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram32_run box12898_12_gram32_left_eq box12898_12_gram32_right_eq box12898_12_gram33_checked box12898_12_gram34_checked

def box12898_12_gram30 : Tree 12 := .split 3 0xa37663a76173 7 8 (96134813382074) box12898_12_gram31 box12898_12_gram32
private theorem box12898_12_gram30_checked : box12898_12_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram30_run box12898_12_gram30_left_eq box12898_12_gram30_right_eq box12898_12_gram31_checked box12898_12_gram32_checked

def box12898_12_gram22 : Tree 12 := .split 0 0x0 6 7 (94839057151026) box12898_12_gram23 box12898_12_gram30
private theorem box12898_12_gram22_checked : box12898_12_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram22_run box12898_12_gram22_left_eq box12898_12_gram22_right_eq box12898_12_gram23_checked box12898_12_gram30_checked

def box12898_12_gram20 : Tree 12 := .split 1 0x6173 7 8 (75103159600818) box12898_12_gram21 box12898_12_gram22
private theorem box12898_12_gram20_checked : box12898_12_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_12_gram20_run box12898_12_gram20_left_eq box12898_12_gram20_right_eq box12898_12_gram21_checked box12898_12_gram22_checked

def box12898_12_gram2 : Tree 12 := .split 3 0x87a197b88173 6 7 (72088758595503) box12898_12_gram3 box12898_12_gram20
theorem box12898_12_gram2_checked : box12898_12_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_12_gram2_run box12898_12_gram2_left_eq box12898_12_gram2_right_eq box12898_12_gram3_checked box12898_12_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
