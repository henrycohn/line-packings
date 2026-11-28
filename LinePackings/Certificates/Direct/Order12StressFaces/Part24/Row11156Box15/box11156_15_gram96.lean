module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

/-! # Gram checks for row 11156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365))).map Grid.toRows)
private def box11156_15_gram96_run0 : Option (Grid 12) := box11156_15_gram96_run0Rows.map Grid.ofRows
private theorem box11156_15_gram96_run0_eq : (box11156_15_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365)) = box11156_15_gram96_run0 := by decide +kernel

private theorem box11156_15_gram96_run : box11156_15_gram0_right.bind (run row11156Orientation.signs 3 0x436565434365) = box11156_15_gram96_run0 :=
  box11156_15_gram96_run0_eq

private def box11156_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram96_run0 0 0 3 4 (56247516997803) false).map Grid.toRows)
private def box11156_15_gram96_left : Option (Grid 12) := box11156_15_gram96_leftRows.map Grid.ofRows
private theorem box11156_15_gram96_left_eq : splitChild? row11156Orientation.signs box11156_15_gram96_run0 0 0 3 4 (56247516997803) false = box11156_15_gram96_left := by decide +kernel

private def box11156_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram96_run0 0 0 3 4 (56247516997803) true).map Grid.toRows)
private def box11156_15_gram96_right : Option (Grid 12) := box11156_15_gram96_rightRows.map Grid.ofRows
private theorem box11156_15_gram96_right_eq : splitChild? row11156Orientation.signs box11156_15_gram96_run0 0 0 3 4 (56247516997803) true = box11156_15_gram96_right := by decide +kernel

private def box11156_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram96_left.bind (run row11156Orientation.signs 2 0x32106394))).map Grid.toRows)
private def box11156_15_gram97_run0 : Option (Grid 12) := box11156_15_gram97_run0Rows.map Grid.ofRows
private theorem box11156_15_gram97_run0_eq : (box11156_15_gram96_left.bind (run row11156Orientation.signs 2 0x32106394)) = box11156_15_gram97_run0 := by decide +kernel

private theorem box11156_15_gram97_run : box11156_15_gram96_left.bind (run row11156Orientation.signs 2 0x32106394) = box11156_15_gram97_run0 :=
  box11156_15_gram97_run0_eq

private def box11156_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram97_run0 0 0 3 6 (132589117991123) false).map Grid.toRows)
private def box11156_15_gram97_left : Option (Grid 12) := box11156_15_gram97_leftRows.map Grid.ofRows
private theorem box11156_15_gram97_left_eq : splitChild? row11156Orientation.signs box11156_15_gram97_run0 0 0 3 6 (132589117991123) false = box11156_15_gram97_left := by decide +kernel

private def box11156_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram97_run0 0 0 3 6 (132589117991123) true).map Grid.toRows)
private def box11156_15_gram97_right : Option (Grid 12) := box11156_15_gram97_rightRows.map Grid.ofRows
private theorem box11156_15_gram97_right_eq : splitChild? row11156Orientation.signs box11156_15_gram97_run0 0 0 3 6 (132589117991123) true = box11156_15_gram97_right := by decide +kernel

private theorem box11156_15_gram98_run : box11156_15_gram97_left.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram97_left :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram97_left

private def box11156_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram97_left 0 0 3 4 (43061944475702) false).map Grid.toRows)
private def box11156_15_gram98_left : Option (Grid 12) := box11156_15_gram98_leftRows.map Grid.ofRows
private theorem box11156_15_gram98_left_eq : splitChild? row11156Orientation.signs box11156_15_gram97_left 0 0 3 4 (43061944475702) false = box11156_15_gram98_left := by decide +kernel

private def box11156_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram97_left 0 0 3 4 (43061944475702) true).map Grid.toRows)
private def box11156_15_gram98_right : Option (Grid 12) := box11156_15_gram98_rightRows.map Grid.ofRows
private theorem box11156_15_gram98_right_eq : splitChild? row11156Orientation.signs box11156_15_gram97_left 0 0 3 4 (43061944475702) true = box11156_15_gram98_right := by decide +kernel

private def box11156_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram98_left.bind (run row11156Orientation.signs 12 0x743232107263924321303210213032102130936432648431))).map Grid.toRows)
private def box11156_15_gram99_run0 : Option (Grid 12) := box11156_15_gram99_run0Rows.map Grid.ofRows
private theorem box11156_15_gram99_run0_eq : (box11156_15_gram98_left.bind (run row11156Orientation.signs 12 0x743232107263924321303210213032102130936432648431)) = box11156_15_gram99_run0 := by decide +kernel

private theorem box11156_15_gram99_run : box11156_15_gram98_left.bind (run row11156Orientation.signs 12 0x743232107263924321303210213032102130936432648431) = box11156_15_gram99_run0 :=
  box11156_15_gram99_run0_eq

private def box11156_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram99_run0 0 0 3 6 (122215408793217) false).map Grid.toRows)
private def box11156_15_gram99_left : Option (Grid 12) := box11156_15_gram99_leftRows.map Grid.ofRows
private theorem box11156_15_gram99_left_eq : splitChild? row11156Orientation.signs box11156_15_gram99_run0 0 0 3 6 (122215408793217) false = box11156_15_gram99_left := by decide +kernel

private def box11156_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram99_run0 0 0 3 6 (122215408793217) true).map Grid.toRows)
private def box11156_15_gram99_right : Option (Grid 12) := box11156_15_gram99_rightRows.map Grid.ofRows
private theorem box11156_15_gram99_right_eq : splitChild? row11156Orientation.signs box11156_15_gram99_run0 0 0 3 6 (122215408793217) true = box11156_15_gram99_right := by decide +kernel

private def box11156_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram99_left.bind (run row11156Orientation.signs 1 0x9062))).map Grid.toRows)
private def box11156_15_gram100_run0 : Option (Grid 12) := box11156_15_gram100_run0Rows.map Grid.ofRows
private theorem box11156_15_gram100_run0_eq : (box11156_15_gram99_left.bind (run row11156Orientation.signs 1 0x9062)) = box11156_15_gram100_run0 := by decide +kernel

private theorem box11156_15_gram100_run : box11156_15_gram99_left.bind (run row11156Orientation.signs 1 0x9062) = box11156_15_gram100_run0 :=
  box11156_15_gram100_run0_eq

private def box11156_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram100_run0 0 0 3 4 (36469158214652) false).map Grid.toRows)
private def box11156_15_gram100_left : Option (Grid 12) := box11156_15_gram100_leftRows.map Grid.ofRows
private theorem box11156_15_gram100_left_eq : splitChild? row11156Orientation.signs box11156_15_gram100_run0 0 0 3 4 (36469158214652) false = box11156_15_gram100_left := by decide +kernel

private def box11156_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram100_run0 0 0 3 4 (36469158214652) true).map Grid.toRows)
private def box11156_15_gram100_right : Option (Grid 12) := box11156_15_gram100_rightRows.map Grid.ofRows
private theorem box11156_15_gram100_right_eq : splitChild? row11156Orientation.signs box11156_15_gram100_run0 0 0 3 4 (36469158214652) true = box11156_15_gram100_right := by decide +kernel

private def box11156_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram100_left.bind (run row11156Orientation.signs 11 0x72638493714390432170936474637063654360434031))).map Grid.toRows)
private def box11156_15_gram101_run0 : Option (Grid 12) := box11156_15_gram101_run0Rows.map Grid.ofRows
private theorem box11156_15_gram101_run0_eq : (box11156_15_gram100_left.bind (run row11156Orientation.signs 11 0x72638493714390432170936474637063654360434031)) = box11156_15_gram101_run0 := by decide +kernel

private theorem box11156_15_gram101_run : box11156_15_gram100_left.bind (run row11156Orientation.signs 11 0x72638493714390432170936474637063654360434031) = box11156_15_gram101_run0 :=
  box11156_15_gram101_run0_eq

private def box11156_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram101_run0 0 0 3 6 (117028554194264) false).map Grid.toRows)
private def box11156_15_gram101_left : Option (Grid 12) := box11156_15_gram101_leftRows.map Grid.ofRows
private theorem box11156_15_gram101_left_eq : splitChild? row11156Orientation.signs box11156_15_gram101_run0 0 0 3 6 (117028554194264) false = box11156_15_gram101_left := by decide +kernel

private def box11156_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram101_run0 0 0 3 6 (117028554194264) true).map Grid.toRows)
private def box11156_15_gram101_right : Option (Grid 12) := box11156_15_gram101_rightRows.map Grid.ofRows
private theorem box11156_15_gram101_right_eq : splitChild? row11156Orientation.signs box11156_15_gram101_run0 0 0 3 6 (117028554194264) true = box11156_15_gram101_right := by decide +kernel

private def box11156_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram101_left.bind (run row11156Orientation.signs 27 0x764374b2b47242b7b476b685b87372638643b34272613261321061948793914387902170b4a597649364746354637263706360433210))).map Grid.toRows)
private def box11156_15_gram102_run0 : Option (Grid 12) := box11156_15_gram102_run0Rows.map Grid.ofRows
private theorem box11156_15_gram102_run0_eq : (box11156_15_gram101_left.bind (run row11156Orientation.signs 27 0x764374b2b47242b7b476b685b87372638643b34272613261321061948793914387902170b4a597649364746354637263706360433210)) = box11156_15_gram102_run0 := by decide +kernel

private theorem box11156_15_gram102_run : box11156_15_gram101_left.bind (run row11156Orientation.signs 27 0x764374b2b47242b7b476b685b87372638643b34272613261321061948793914387902170b4a597649364746354637263706360433210) = box11156_15_gram102_run0 :=
  box11156_15_gram102_run0_eq

def box11156_15_gram102 : Tree 12 := .close 27 0x764374b2b47242b7b476b685b87372638643b34272613261321061948793914387902170b4a597649364746354637263706360433210
private theorem box11156_15_gram102_checked : box11156_15_gram102.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram101_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram102_run (by decide +kernel)

private def box11156_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram101_right.bind (run row11156Orientation.signs 29 0x74b2b472726142b7b476b68561947263864365439143b842823121703210b4a55384326482548463746354637263426381637063604321703210))).map Grid.toRows)
private def box11156_15_gram103_run0 : Option (Grid 12) := box11156_15_gram103_run0Rows.map Grid.ofRows
private theorem box11156_15_gram103_run0_eq : (box11156_15_gram101_right.bind (run row11156Orientation.signs 29 0x74b2b472726142b7b476b68561947263864365439143b842823121703210b4a55384326482548463746354637263426381637063604321703210)) = box11156_15_gram103_run0 := by decide +kernel

private theorem box11156_15_gram103_run : box11156_15_gram101_right.bind (run row11156Orientation.signs 29 0x74b2b472726142b7b476b68561947263864365439143b842823121703210b4a55384326482548463746354637263426381637063604321703210) = box11156_15_gram103_run0 :=
  box11156_15_gram103_run0_eq

def box11156_15_gram103 : Tree 12 := .close 29 0x74b2b472726142b7b476b68561947263864365439143b842823121703210b4a55384326482548463746354637263426381637063604321703210
private theorem box11156_15_gram103_checked : box11156_15_gram103.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram101_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram103_run (by decide +kernel)

def box11156_15_gram101 : Tree 12 := .split 11 0x72638493714390432170936474637063654360434031 3 6 (117028554194264) box11156_15_gram102 box11156_15_gram103
private theorem box11156_15_gram101_checked : box11156_15_gram101.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram100_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram101_run box11156_15_gram101_left_eq box11156_15_gram101_right_eq box11156_15_gram102_checked box11156_15_gram103_checked

private def box11156_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram100_right.bind (run row11156Orientation.signs 22 0xa7427432423032b7a7b5a2b5a254b27375637263b342756132404230b4a56194536432645463654391434031))).map Grid.toRows)
private def box11156_15_gram104_run0 : Option (Grid 12) := box11156_15_gram104_run0Rows.map Grid.ofRows
private theorem box11156_15_gram104_run0_eq : (box11156_15_gram100_right.bind (run row11156Orientation.signs 22 0xa7427432423032b7a7b5a2b5a254b27375637263b342756132404230b4a56194536432645463654391434031)) = box11156_15_gram104_run0 := by decide +kernel

private theorem box11156_15_gram104_run : box11156_15_gram100_right.bind (run row11156Orientation.signs 22 0xa7427432423032b7a7b5a2b5a254b27375637263b342756132404230b4a56194536432645463654391434031) = box11156_15_gram104_run0 :=
  box11156_15_gram104_run0_eq

def box11156_15_gram104 : Tree 12 := .close 22 0xa7427432423032b7a7b5a2b5a254b27375637263b342756132404230b4a56194536432645463654391434031
private theorem box11156_15_gram104_checked : box11156_15_gram104.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram104_run (by decide +kernel)

def box11156_15_gram100 : Tree 12 := .split 1 0x9062 3 4 (36469158214652) box11156_15_gram101 box11156_15_gram104
private theorem box11156_15_gram100_checked : box11156_15_gram100.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram100_run box11156_15_gram100_left_eq box11156_15_gram100_right_eq box11156_15_gram101_checked box11156_15_gram104_checked

private def box11156_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram99_right.bind (run row11156Orientation.signs 32 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496a386a7b5b4a5a28586945384b354a254a793756354638231752121308496a3865186b4a5a3858694538497649364536432648254846374635463426381636543))).map Grid.toRows)
private def box11156_15_gram105_run0 : Option (Grid 12) := box11156_15_gram105_run0Rows.map Grid.ofRows
private theorem box11156_15_gram105_run0_eq : (box11156_15_gram99_right.bind (run row11156Orientation.signs 32 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496a386a7b5b4a5a28586945384b354a254a793756354638231752121308496a3865186b4a5a3858694538497649364536432648254846374635463426381636543)) = box11156_15_gram105_run0 := by decide +kernel

private def box11156_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram105_run0.bind (run row11156Orientation.signs 32 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496))).map Grid.toRows)
private def box11156_15_gram105_run32 : Option (Grid 12) := box11156_15_gram105_run32Rows.map Grid.ofRows
private theorem box11156_15_gram105_run32_eq : (box11156_15_gram105_run0.bind (run row11156Orientation.signs 32 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496)) = box11156_15_gram105_run32 := by decide +kernel

private def box11156_15_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram105_run32.bind (run row11156Orientation.signs 9 0x217575a451a47563546372636543a7b274b2))).map Grid.toRows)
private def box11156_15_gram105_run64 : Option (Grid 12) := box11156_15_gram105_run64Rows.map Grid.ofRows
private theorem box11156_15_gram105_run64_eq : (box11156_15_gram105_run32.bind (run row11156Orientation.signs 9 0x217575a451a47563546372636543a7b274b2)) = box11156_15_gram105_run64 := by decide +kernel

private theorem box11156_15_gram105_run : box11156_15_gram99_right.bind (run row11156Orientation.signs 73 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496a386a7b5b4a5a28586945384b354a254a793756354638231752121308496a3865186b4a5a3858694538497649364536432648254846374635463426381636543) = box11156_15_gram105_run64 :=
  run_from_eq row11156Orientation.signs 32 41 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496a386a7b5b4a5a28586945384b354a254a793756354638231752121308496a3865186b4a5a3858694538497649364536432648254846374635463426381636543 box11156_15_gram105_run0_eq (run_from_eq row11156Orientation.signs 32 9 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496 box11156_15_gram105_run32_eq (box11156_15_gram105_run64_eq))

def box11156_15_gram105 : Tree 12 := .close 73 0x217575a451a47563546372636543a7b274b2a1725342713251322130321053b732b7b4a7b376a7b5b4a5b2a5b68575a48694b354a254a793b67375635463726342636543a243b8a2823121303210a3978496a386a7b5b4a5a28586945384b354a254a793756354638231752121308496a3865186b4a5a3858694538497649364536432648254846374635463426381636543
private theorem box11156_15_gram105_checked : box11156_15_gram105.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram105_run (by decide +kernel)

def box11156_15_gram99 : Tree 12 := .split 12 0x743232107263924321303210213032102130936432648431 3 6 (122215408793217) box11156_15_gram100 box11156_15_gram105
private theorem box11156_15_gram99_checked : box11156_15_gram99.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram99_run box11156_15_gram99_left_eq box11156_15_gram99_right_eq box11156_15_gram100_checked box11156_15_gram105_checked

private def box11156_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram98_right.bind (run row11156Orientation.signs 9 0xb2737263b34232404230b4a5326454634031))).map Grid.toRows)
private def box11156_15_gram106_run0 : Option (Grid 12) := box11156_15_gram106_run0Rows.map Grid.ofRows
private theorem box11156_15_gram106_run0_eq : (box11156_15_gram98_right.bind (run row11156Orientation.signs 9 0xb2737263b34232404230b4a5326454634031)) = box11156_15_gram106_run0 := by decide +kernel

private theorem box11156_15_gram106_run : box11156_15_gram98_right.bind (run row11156Orientation.signs 9 0xb2737263b34232404230b4a5326454634031) = box11156_15_gram106_run0 :=
  box11156_15_gram106_run0_eq

def box11156_15_gram106 : Tree 12 := .close 9 0xb2737263b34232404230b4a5326454634031
private theorem box11156_15_gram106_checked : box11156_15_gram106.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram106_run (by decide +kernel)

def box11156_15_gram98 : Tree 12 := .split 0 0x0 3 4 (43061944475702) box11156_15_gram99 box11156_15_gram106
private theorem box11156_15_gram98_checked : box11156_15_gram98.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram98_run box11156_15_gram98_left_eq box11156_15_gram98_right_eq box11156_15_gram99_checked box11156_15_gram106_checked

private def box11156_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram97_right.bind (run row11156Orientation.signs 23 0xb376b68586946394b354548384536543b8a2823121305386b4a5436553643264a254825484635463816365438631))).map Grid.toRows)
private def box11156_15_gram107_run0 : Option (Grid 12) := box11156_15_gram107_run0Rows.map Grid.ofRows
private theorem box11156_15_gram107_run0_eq : (box11156_15_gram97_right.bind (run row11156Orientation.signs 23 0xb376b68586946394b354548384536543b8a2823121305386b4a5436553643264a254825484635463816365438631)) = box11156_15_gram107_run0 := by decide +kernel

private theorem box11156_15_gram107_run : box11156_15_gram97_right.bind (run row11156Orientation.signs 23 0xb376b68586946394b354548384536543b8a2823121305386b4a5436553643264a254825484635463816365438631) = box11156_15_gram107_run0 :=
  box11156_15_gram107_run0_eq

def box11156_15_gram107 : Tree 12 := .close 23 0xb376b68586946394b354548384536543b8a2823121305386b4a5436553643264a254825484635463816365438631
private theorem box11156_15_gram107_checked : box11156_15_gram107.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram107_run (by decide +kernel)

def box11156_15_gram97 : Tree 12 := .split 2 0x32106394 3 6 (132589117991123) box11156_15_gram98 box11156_15_gram107
private theorem box11156_15_gram97_checked : box11156_15_gram97.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram97_run box11156_15_gram97_left_eq box11156_15_gram97_right_eq box11156_15_gram98_checked box11156_15_gram107_checked

private def box11156_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram96_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_15_gram108_run0 : Option (Grid 12) := box11156_15_gram108_run0Rows.map Grid.ofRows
private theorem box11156_15_gram108_run0_eq : (box11156_15_gram96_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_15_gram108_run0 := by decide +kernel

private theorem box11156_15_gram108_run : box11156_15_gram96_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_15_gram108_run0 :=
  box11156_15_gram108_run0_eq

def box11156_15_gram108 : Tree 12 := .close 3 0x432032644031
private theorem box11156_15_gram108_checked : box11156_15_gram108.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram108_run (by decide +kernel)

def box11156_15_gram96 : Tree 12 := .split 3 0x436565434365 3 4 (56247516997803) box11156_15_gram97 box11156_15_gram108
theorem box11156_15_gram96_checked : box11156_15_gram96.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram96_run box11156_15_gram96_left_eq box11156_15_gram96_right_eq box11156_15_gram97_checked box11156_15_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
