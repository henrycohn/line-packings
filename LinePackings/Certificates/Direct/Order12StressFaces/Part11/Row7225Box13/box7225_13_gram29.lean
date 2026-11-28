module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.Bounds

/-! # Gram checks for row 7225 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram28_left.bind (run row7225Orientation.signs 3 0x405175835163))).map Grid.toRows)
private def box7225_13_gram29_run0 : Option (Grid 12) := box7225_13_gram29_run0Rows.map Grid.ofRows
private theorem box7225_13_gram29_run0_eq : (box7225_13_gram28_left.bind (run row7225Orientation.signs 3 0x405175835163)) = box7225_13_gram29_run0 := by decide +kernel

private theorem box7225_13_gram29_run : box7225_13_gram28_left.bind (run row7225Orientation.signs 3 0x405175835163) = box7225_13_gram29_run0 :=
  box7225_13_gram29_run0_eq

private def box7225_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram29_run0 0 0 3 10 (-69011827155408) false).map Grid.toRows)
private def box7225_13_gram29_left : Option (Grid 12) := box7225_13_gram29_leftRows.map Grid.ofRows
private theorem box7225_13_gram29_left_eq : splitChild? row7225Orientation.signs box7225_13_gram29_run0 0 0 3 10 (-69011827155408) false = box7225_13_gram29_left := by decide +kernel

private def box7225_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram29_run0 0 0 3 10 (-69011827155408) true).map Grid.toRows)
private def box7225_13_gram29_right : Option (Grid 12) := box7225_13_gram29_rightRows.map Grid.ofRows
private theorem box7225_13_gram29_right_eq : splitChild? row7225Orientation.signs box7225_13_gram29_run0 0 0 3 10 (-69011827155408) true = box7225_13_gram29_right := by decide +kernel

private def box7225_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram29_left.bind (run row7225Orientation.signs 6 0x513053a7a38575a3a873a853))).map Grid.toRows)
private def box7225_13_gram30_run0 : Option (Grid 12) := box7225_13_gram30_run0Rows.map Grid.ofRows
private theorem box7225_13_gram30_run0_eq : (box7225_13_gram29_left.bind (run row7225Orientation.signs 6 0x513053a7a38575a3a873a853)) = box7225_13_gram30_run0 := by decide +kernel

private theorem box7225_13_gram30_run : box7225_13_gram29_left.bind (run row7225Orientation.signs 6 0x513053a7a38575a3a873a853) = box7225_13_gram30_run0 :=
  box7225_13_gram30_run0_eq

def box7225_13_gram30 : Tree 12 := .close 6 0x513053a7a38575a3a873a853
private theorem box7225_13_gram30_checked : box7225_13_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram30_run (by decide +kernel)

private def box7225_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram29_right.bind (run row7225Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box7225_13_gram31_run0 : Option (Grid 12) := box7225_13_gram31_run0Rows.map Grid.ofRows
private theorem box7225_13_gram31_run0_eq : (box7225_13_gram29_right.bind (run row7225Orientation.signs 2 0x40314310)) = box7225_13_gram31_run0 := by decide +kernel

private theorem box7225_13_gram31_run : box7225_13_gram29_right.bind (run row7225Orientation.signs 2 0x40314310) = box7225_13_gram31_run0 :=
  box7225_13_gram31_run0_eq

private def box7225_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram31_run0 0 0 0 5 (134200971780652) false).map Grid.toRows)
private def box7225_13_gram31_left : Option (Grid 12) := box7225_13_gram31_leftRows.map Grid.ofRows
private theorem box7225_13_gram31_left_eq : splitChild? row7225Orientation.signs box7225_13_gram31_run0 0 0 0 5 (134200971780652) false = box7225_13_gram31_left := by decide +kernel

private def box7225_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram31_run0 0 0 0 5 (134200971780652) true).map Grid.toRows)
private def box7225_13_gram31_right : Option (Grid 12) := box7225_13_gram31_rightRows.map Grid.ofRows
private theorem box7225_13_gram31_right_eq : splitChild? row7225Orientation.signs box7225_13_gram31_run0 0 0 0 5 (134200971780652) true = box7225_13_gram31_right := by decide +kernel

private theorem box7225_13_gram32_run : box7225_13_gram31_left.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram31_left :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram31_left

private def box7225_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram31_left 0 0 3 5 (-95661427252296) false).map Grid.toRows)
private def box7225_13_gram32_left : Option (Grid 12) := box7225_13_gram32_leftRows.map Grid.ofRows
private theorem box7225_13_gram32_left_eq : splitChild? row7225Orientation.signs box7225_13_gram31_left 0 0 3 5 (-95661427252296) false = box7225_13_gram32_left := by decide +kernel

private def box7225_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram31_left 0 0 3 5 (-95661427252296) true).map Grid.toRows)
private def box7225_13_gram32_right : Option (Grid 12) := box7225_13_gram32_rightRows.map Grid.ofRows
private theorem box7225_13_gram32_right_eq : splitChild? row7225Orientation.signs box7225_13_gram31_left 0 0 3 5 (-95661427252296) true = box7225_13_gram32_right := by decide +kernel

private def box7225_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram32_left.bind (run row7225Orientation.signs 32 0x654154605130652064b5b46554a35062b57140314321536075306430423051302130652053204210b586b1657183875386535062b571425140516431403165214321b17053603260216061305130652054104210b187b586b08686735163216350638753605342513250753065305130))).map Grid.toRows)
private def box7225_13_gram33_run0 : Option (Grid 12) := box7225_13_gram33_run0Rows.map Grid.ofRows
private theorem box7225_13_gram33_run0_eq : (box7225_13_gram32_left.bind (run row7225Orientation.signs 32 0x654154605130652064b5b46554a35062b57140314321536075306430423051302130652053204210b586b1657183875386535062b571425140516431403165214321b17053603260216061305130652054104210b187b586b08686735163216350638753605342513250753065305130)) = box7225_13_gram33_run0 := by decide +kernel

private def box7225_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram33_run0.bind (run row7225Orientation.signs 24 0x654154605130652064b5b46554a35062b57140314321536075306430423051302130652053204210b586b16571838753))).map Grid.toRows)
private def box7225_13_gram33_run32 : Option (Grid 12) := box7225_13_gram33_run32Rows.map Grid.ofRows
private theorem box7225_13_gram33_run32_eq : (box7225_13_gram33_run0.bind (run row7225Orientation.signs 24 0x654154605130652064b5b46554a35062b57140314321536075306430423051302130652053204210b586b16571838753)) = box7225_13_gram33_run32 := by decide +kernel

private theorem box7225_13_gram33_run : box7225_13_gram32_left.bind (run row7225Orientation.signs 56 0x654154605130652064b5b46554a35062b57140314321536075306430423051302130652053204210b586b1657183875386535062b571425140516431403165214321b17053603260216061305130652054104210b187b586b08686735163216350638753605342513250753065305130) = box7225_13_gram33_run32 :=
  run_from_eq row7225Orientation.signs 32 24 0x654154605130652064b5b46554a35062b57140314321536075306430423051302130652053204210b586b1657183875386535062b571425140516431403165214321b17053603260216061305130652054104210b187b586b08686735163216350638753605342513250753065305130 box7225_13_gram33_run0_eq (box7225_13_gram33_run32_eq)

def box7225_13_gram33 : Tree 12 := .close 56 0x654154605130652064b5b46554a35062b57140314321536075306430423051302130652053204210b586b1657183875386535062b571425140516431403165214321b17053603260216061305130652054104210b187b586b08686735163216350638753605342513250753065305130
private theorem box7225_13_gram33_checked : box7225_13_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram33_run (by decide +kernel)

private def box7225_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram32_right.bind (run row7225Orientation.signs 9 0x403143104031431061534051b18751838153))).map Grid.toRows)
private def box7225_13_gram34_run0 : Option (Grid 12) := box7225_13_gram34_run0Rows.map Grid.ofRows
private theorem box7225_13_gram34_run0_eq : (box7225_13_gram32_right.bind (run row7225Orientation.signs 9 0x403143104031431061534051b18751838153)) = box7225_13_gram34_run0 := by decide +kernel

private theorem box7225_13_gram34_run : box7225_13_gram32_right.bind (run row7225Orientation.signs 9 0x403143104031431061534051b18751838153) = box7225_13_gram34_run0 :=
  box7225_13_gram34_run0_eq

private def box7225_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram34_run0 0 0 3 10 (-48347059628868) false).map Grid.toRows)
private def box7225_13_gram34_left : Option (Grid 12) := box7225_13_gram34_leftRows.map Grid.ofRows
private theorem box7225_13_gram34_left_eq : splitChild? row7225Orientation.signs box7225_13_gram34_run0 0 0 3 10 (-48347059628868) false = box7225_13_gram34_left := by decide +kernel

private def box7225_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram34_run0 0 0 3 10 (-48347059628868) true).map Grid.toRows)
private def box7225_13_gram34_right : Option (Grid 12) := box7225_13_gram34_rightRows.map Grid.ofRows
private theorem box7225_13_gram34_right_eq : splitChild? row7225Orientation.signs box7225_13_gram34_run0 0 0 3 10 (-48347059628868) true = box7225_13_gram34_right := by decide +kernel

private def box7225_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram34_left.bind (run row7225Orientation.signs 32 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a0217042103210817380738163a063a653a261725142516521217096b8b8a7b187718370836083a8738673b5738073a16372617251a63187a375a3a183a673a853a053))).map Grid.toRows)
private def box7225_13_gram35_run0 : Option (Grid 12) := box7225_13_gram35_run0Rows.map Grid.ofRows
private theorem box7225_13_gram35_run0_eq : (box7225_13_gram34_left.bind (run row7225Orientation.signs 32 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a0217042103210817380738163a063a653a261725142516521217096b8b8a7b187718370836083a8738673b5738073a16372617251a63187a375a3a183a673a853a053)) = box7225_13_gram35_run0 := by decide +kernel

private def box7225_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram35_run0.bind (run row7225Orientation.signs 32 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a02170))).map Grid.toRows)
private def box7225_13_gram35_run32 : Option (Grid 12) := box7225_13_gram35_run32Rows.map Grid.ofRows
private theorem box7225_13_gram35_run32_eq : (box7225_13_gram35_run0.bind (run row7225Orientation.signs 32 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a02170)) = box7225_13_gram35_run32 := by decide +kernel

private def box7225_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram35_run32.bind (run row7225Orientation.signs 32 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3))).map Grid.toRows)
private def box7225_13_gram35_run64 : Option (Grid 12) := box7225_13_gram35_run64Rows.map Grid.ofRows
private theorem box7225_13_gram35_run64_eq : (box7225_13_gram35_run32.bind (run row7225Orientation.signs 32 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3)) = box7225_13_gram35_run64 := by decide +kernel

private def box7225_13_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram35_run64.bind (run row7225Orientation.signs 20 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271))).map Grid.toRows)
private def box7225_13_gram35_run96 : Option (Grid 12) := box7225_13_gram35_run96Rows.map Grid.ofRows
private theorem box7225_13_gram35_run96_eq : (box7225_13_gram35_run64.bind (run row7225Orientation.signs 20 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271)) = box7225_13_gram35_run96 := by decide +kernel

private theorem box7225_13_gram35_run : box7225_13_gram34_left.bind (run row7225Orientation.signs 116 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a0217042103210817380738163a063a653a261725142516521217096b8b8a7b187718370836083a8738673b5738073a16372617251a63187a375a3a183a673a853a053) = box7225_13_gram35_run96 :=
  run_from_eq row7225Orientation.signs 32 84 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a0217042103210817380738163a063a653a261725142516521217096b8b8a7b187718370836083a8738673b5738073a16372617251a63187a375a3a183a673a853a053 box7225_13_gram35_run0_eq (run_from_eq row7225Orientation.signs 32 52 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a02170 box7225_13_gram35_run32_eq (run_from_eq row7225Orientation.signs 32 20 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3 box7225_13_gram35_run64_eq (box7225_13_gram35_run96_eq)))

def box7225_13_gram35 : Tree 12 := .close 116 0x6541652154b0b570217061b764b551b4b154b05454a37063b453b372b172b06276b172b1b571b271b561b2617261435172514031762165212170b2868265b165b19454a3718370838673807343517251b48021703210b8a784a691a6b586b08687a364a354a340a3a983a063a653b0717261435172514031652143212170645042504210321093a6a865b16554a342a340a3a063a653326172518431643140316521432154a0217042103210817380738163a063a653a261725142516521217096b8b8a7b187718370836083a8738673b5738073a16372617251a63187a375a3a183a673a853a053
private theorem box7225_13_gram35_checked : box7225_13_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram35_run (by decide +kernel)

private def box7225_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram34_right.bind (run row7225Orientation.signs 5 0x40314310a67340314310))).map Grid.toRows)
private def box7225_13_gram36_run0 : Option (Grid 12) := box7225_13_gram36_run0Rows.map Grid.ofRows
private theorem box7225_13_gram36_run0_eq : (box7225_13_gram34_right.bind (run row7225Orientation.signs 5 0x40314310a67340314310)) = box7225_13_gram36_run0 := by decide +kernel

private theorem box7225_13_gram36_run : box7225_13_gram34_right.bind (run row7225Orientation.signs 5 0x40314310a67340314310) = box7225_13_gram36_run0 :=
  box7225_13_gram36_run0_eq

private def box7225_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram36_run0 0 0 0 5 (118917370511915) false).map Grid.toRows)
private def box7225_13_gram36_left : Option (Grid 12) := box7225_13_gram36_leftRows.map Grid.ofRows
private theorem box7225_13_gram36_left_eq : splitChild? row7225Orientation.signs box7225_13_gram36_run0 0 0 0 5 (118917370511915) false = box7225_13_gram36_left := by decide +kernel

private def box7225_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram36_run0 0 0 0 5 (118917370511915) true).map Grid.toRows)
private def box7225_13_gram36_right : Option (Grid 12) := box7225_13_gram36_rightRows.map Grid.ofRows
private theorem box7225_13_gram36_right_eq : splitChild? row7225Orientation.signs box7225_13_gram36_run0 0 0 0 5 (118917370511915) true = box7225_13_gram36_right := by decide +kernel

private theorem box7225_13_gram37_run : box7225_13_gram36_left.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram36_left :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram36_left

private def box7225_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram36_left 0 0 3 5 (-84331571393968) false).map Grid.toRows)
private def box7225_13_gram37_left : Option (Grid 12) := box7225_13_gram37_leftRows.map Grid.ofRows
private theorem box7225_13_gram37_left_eq : splitChild? row7225Orientation.signs box7225_13_gram36_left 0 0 3 5 (-84331571393968) false = box7225_13_gram37_left := by decide +kernel

private def box7225_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram36_left 0 0 3 5 (-84331571393968) true).map Grid.toRows)
private def box7225_13_gram37_right : Option (Grid 12) := box7225_13_gram37_rightRows.map Grid.ofRows
private theorem box7225_13_gram37_right_eq : splitChild? row7225Orientation.signs box7225_13_gram36_left 0 0 3 5 (-84331571393968) true = box7225_13_gram37_right := by decide +kernel

private def box7225_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram37_left.bind (run row7225Orientation.signs 32 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b07132614351403165214310b586b16586a354a3a653615354a1b571405165212150b586a15475a3a183518386735163a8538753615360533250))).map Grid.toRows)
private def box7225_13_gram38_run0 : Option (Grid 12) := box7225_13_gram38_run0Rows.map Grid.ofRows
private theorem box7225_13_gram38_run0_eq : (box7225_13_gram37_left.bind (run row7225Orientation.signs 32 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b07132614351403165214310b586b16586a354a3a653615354a1b571405165212150b586a15475a3a183518386735163a8538753615360533250)) = box7225_13_gram38_run0 := by decide +kernel

private def box7225_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram38_run0.bind (run row7225Orientation.signs 18 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b065))).map Grid.toRows)
private def box7225_13_gram38_run32 : Option (Grid 12) := box7225_13_gram38_run32Rows.map Grid.ofRows
private theorem box7225_13_gram38_run32_eq : (box7225_13_gram38_run0.bind (run row7225Orientation.signs 18 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b065)) = box7225_13_gram38_run32 := by decide +kernel

private theorem box7225_13_gram38_run : box7225_13_gram37_left.bind (run row7225Orientation.signs 50 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b07132614351403165214310b586b16586a354a3a653615354a1b571405165212150b586a15475a3a183518386735163a8538753615360533250) = box7225_13_gram38_run32 :=
  run_from_eq row7225Orientation.signs 32 18 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b07132614351403165214310b586b16586a354a3a653615354a1b571405165212150b586a15475a3a183518386735163a8538753615360533250 box7225_13_gram38_run0_eq (box7225_13_gram38_run32_eq)

def box7225_13_gram38 : Tree 12 := .close 50 0x65416521215051b664b561b5b15454a3b45164514351b5416521b4502130b5a7b165b06554a3ba71b571b07132614351403165214310b586b16586a354a3a653615354a1b571405165212150b586a15475a3a183518386735163a8538753615360533250
private theorem box7225_13_gram38_checked : box7225_13_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram38_run (by decide +kernel)

private def box7225_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram37_right.bind (run row7225Orientation.signs 13 0x326140312130431032103261213061533261405151836153a053))).map Grid.toRows)
private def box7225_13_gram39_run0 : Option (Grid 12) := box7225_13_gram39_run0Rows.map Grid.ofRows
private theorem box7225_13_gram39_run0_eq : (box7225_13_gram37_right.bind (run row7225Orientation.signs 13 0x326140312130431032103261213061533261405151836153a053)) = box7225_13_gram39_run0 := by decide +kernel

private theorem box7225_13_gram39_run : box7225_13_gram37_right.bind (run row7225Orientation.signs 13 0x326140312130431032103261213061533261405151836153a053) = box7225_13_gram39_run0 :=
  box7225_13_gram39_run0_eq

private def box7225_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram39_run0 0 0 3 10 (-38014675865598) false).map Grid.toRows)
private def box7225_13_gram39_left : Option (Grid 12) := box7225_13_gram39_leftRows.map Grid.ofRows
private theorem box7225_13_gram39_left_eq : splitChild? row7225Orientation.signs box7225_13_gram39_run0 0 0 3 10 (-38014675865598) false = box7225_13_gram39_left := by decide +kernel

private def box7225_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram39_run0 0 0 3 10 (-38014675865598) true).map Grid.toRows)
private def box7225_13_gram39_right : Option (Grid 12) := box7225_13_gram39_rightRows.map Grid.ofRows
private theorem box7225_13_gram39_right_eq : splitChild? row7225Orientation.signs box7225_13_gram39_run0 0 0 3 10 (-38014675865598) true = box7225_13_gram39_right := by decide +kernel

private def box7225_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram39_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541752165212170b165b19454a37261435172516521b57051702170b450b586b086916554a371837083608386738073b0624031652154a0517021707250431096b895a8b8a7b28687a386a375a364a3a673a063a853a6537261725164316521))).map Grid.toRows)
private def box7225_13_gram40_run0 : Option (Grid 12) := box7225_13_gram40_run0Rows.map Grid.ofRows
private theorem box7225_13_gram40_run0_eq : (box7225_13_gram39_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541752165212170b165b19454a37261435172516521b57051702170b450b586b086916554a371837083608386738073b0624031652154a0517021707250431096b895a8b8a7b28687a386a375a364a3a673a063a853a6537261725164316521)) = box7225_13_gram40_run0 := by decide +kernel

private def box7225_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram40_run0.bind (run row7225Orientation.signs 23 0x65b4b56454a3b571b45164514351b541752165212170b165b19454a37261435172516521b57051702170b450b586))).map Grid.toRows)
private def box7225_13_gram40_run32 : Option (Grid 12) := box7225_13_gram40_run32Rows.map Grid.ofRows
private theorem box7225_13_gram40_run32_eq : (box7225_13_gram40_run0.bind (run row7225Orientation.signs 23 0x65b4b56454a3b571b45164514351b541752165212170b165b19454a37261435172516521b57051702170b450b586)) = box7225_13_gram40_run32 := by decide +kernel

private theorem box7225_13_gram40_run : box7225_13_gram39_left.bind (run row7225Orientation.signs 55 0x65b4b56454a3b571b45164514351b541752165212170b165b19454a37261435172516521b57051702170b450b586b086916554a371837083608386738073b0624031652154a0517021707250431096b895a8b8a7b28687a386a375a364a3a673a063a853a6537261725164316521) = box7225_13_gram40_run32 :=
  run_from_eq row7225Orientation.signs 32 23 0x65b4b56454a3b571b45164514351b541752165212170b165b19454a37261435172516521b57051702170b450b586b086916554a371837083608386738073b0624031652154a0517021707250431096b895a8b8a7b28687a386a375a364a3a673a063a853a6537261725164316521 box7225_13_gram40_run0_eq (box7225_13_gram40_run32_eq)

def box7225_13_gram40 : Tree 12 := .close 55 0x65b4b56454a3b571b45164514351b541752165212170b165b19454a37261435172516521b57051702170b450b586b086916554a371837083608386738073b0624031652154a0517021707250431096b895a8b8a7b28687a386a375a364a3a673a063a853a6537261725164316521
private theorem box7225_13_gram40_checked : box7225_13_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram40_run (by decide +kernel)

private def box7225_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram39_right.bind (run row7225Orientation.signs 32 0xb651b5416521215051b661b5b165b15454a34351b541b450b5a7b19454a3ba714351b450b5a7b086b165916554a36083ba73b06354a0431096b895a8b3a8b8a7b5a7b3a7b187b58687a386a375a3a183a063a853a65340316521213043103210))).map Grid.toRows)
private def box7225_13_gram41_run0 : Option (Grid 12) := box7225_13_gram41_run0Rows.map Grid.ofRows
private theorem box7225_13_gram41_run0_eq : (box7225_13_gram39_right.bind (run row7225Orientation.signs 32 0xb651b5416521215051b661b5b165b15454a34351b541b450b5a7b19454a3ba714351b450b5a7b086b165916554a36083ba73b06354a0431096b895a8b3a8b8a7b5a7b3a7b187b58687a386a375a3a183a063a853a65340316521213043103210)) = box7225_13_gram41_run0 := by decide +kernel

private def box7225_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram41_run0.bind (run row7225Orientation.signs 16 0xb651b5416521215051b661b5b165b15454a34351b541b450b5a7b19454a3ba71))).map Grid.toRows)
private def box7225_13_gram41_run32 : Option (Grid 12) := box7225_13_gram41_run32Rows.map Grid.ofRows
private theorem box7225_13_gram41_run32_eq : (box7225_13_gram41_run0.bind (run row7225Orientation.signs 16 0xb651b5416521215051b661b5b165b15454a34351b541b450b5a7b19454a3ba71)) = box7225_13_gram41_run32 := by decide +kernel

private theorem box7225_13_gram41_run : box7225_13_gram39_right.bind (run row7225Orientation.signs 48 0xb651b5416521215051b661b5b165b15454a34351b541b450b5a7b19454a3ba714351b450b5a7b086b165916554a36083ba73b06354a0431096b895a8b3a8b8a7b5a7b3a7b187b58687a386a375a3a183a063a853a65340316521213043103210) = box7225_13_gram41_run32 :=
  run_from_eq row7225Orientation.signs 32 16 0xb651b5416521215051b661b5b165b15454a34351b541b450b5a7b19454a3ba714351b450b5a7b086b165916554a36083ba73b06354a0431096b895a8b3a8b8a7b5a7b3a7b187b58687a386a375a3a183a063a853a65340316521213043103210 box7225_13_gram41_run0_eq (box7225_13_gram41_run32_eq)

def box7225_13_gram41 : Tree 12 := .close 48 0xb651b5416521215051b661b5b165b15454a34351b541b450b5a7b19454a3ba714351b450b5a7b086b165916554a36083ba73b06354a0431096b895a8b3a8b8a7b5a7b3a7b187b58687a386a375a3a183a063a853a65340316521213043103210
private theorem box7225_13_gram41_checked : box7225_13_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram41_run (by decide +kernel)

def box7225_13_gram39 : Tree 12 := .split 13 0x326140312130431032103261213061533261405151836153a053 3 10 (-38014675865598) box7225_13_gram40 box7225_13_gram41
private theorem box7225_13_gram39_checked : box7225_13_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram39_run box7225_13_gram39_left_eq box7225_13_gram39_right_eq box7225_13_gram40_checked box7225_13_gram41_checked

def box7225_13_gram37 : Tree 12 := .split 0 0x0 3 5 (-84331571393968) box7225_13_gram38 box7225_13_gram39
private theorem box7225_13_gram37_checked : box7225_13_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram37_run box7225_13_gram37_left_eq box7225_13_gram37_right_eq box7225_13_gram38_checked box7225_13_gram39_checked

private def box7225_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram36_right.bind (run row7225Orientation.signs 32 0x5042426164514031425064b5b46554a3b453b5716451b35143514251b16554a35163b571643154a07530613065204310a0637063a653a053605360524051652121505120))).map Grid.toRows)
private def box7225_13_gram42_run0 : Option (Grid 12) := box7225_13_gram42_run0Rows.map Grid.ofRows
private theorem box7225_13_gram42_run0_eq : (box7225_13_gram36_right.bind (run row7225Orientation.signs 32 0x5042426164514031425064b5b46554a3b453b5716451b35143514251b16554a35163b571643154a07530613065204310a0637063a653a053605360524051652121505120)) = box7225_13_gram42_run0 := by decide +kernel

private def box7225_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram42_run0.bind (run row7225Orientation.signs 2 0x50424261))).map Grid.toRows)
private def box7225_13_gram42_run32 : Option (Grid 12) := box7225_13_gram42_run32Rows.map Grid.ofRows
private theorem box7225_13_gram42_run32_eq : (box7225_13_gram42_run0.bind (run row7225Orientation.signs 2 0x50424261)) = box7225_13_gram42_run32 := by decide +kernel

private theorem box7225_13_gram42_run : box7225_13_gram36_right.bind (run row7225Orientation.signs 34 0x5042426164514031425064b5b46554a3b453b5716451b35143514251b16554a35163b571643154a07530613065204310a0637063a653a053605360524051652121505120) = box7225_13_gram42_run32 :=
  run_from_eq row7225Orientation.signs 32 2 0x5042426164514031425064b5b46554a3b453b5716451b35143514251b16554a35163b571643154a07530613065204310a0637063a653a053605360524051652121505120 box7225_13_gram42_run0_eq (box7225_13_gram42_run32_eq)

def box7225_13_gram42 : Tree 12 := .close 34 0x5042426164514031425064b5b46554a3b453b5716451b35143514251b16554a35163b571643154a07530613065204310a0637063a653a053605360524051652121505120
private theorem box7225_13_gram42_checked : box7225_13_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram42_run (by decide +kernel)

def box7225_13_gram36 : Tree 12 := .split 5 0x40314310a67340314310 0 5 (118917370511915) box7225_13_gram37 box7225_13_gram42
private theorem box7225_13_gram36_checked : box7225_13_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram36_run box7225_13_gram36_left_eq box7225_13_gram36_right_eq box7225_13_gram37_checked box7225_13_gram42_checked

def box7225_13_gram34 : Tree 12 := .split 9 0x403143104031431061534051b18751838153 3 10 (-48347059628868) box7225_13_gram35 box7225_13_gram36
private theorem box7225_13_gram34_checked : box7225_13_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram34_run box7225_13_gram34_left_eq box7225_13_gram34_right_eq box7225_13_gram35_checked box7225_13_gram36_checked

def box7225_13_gram32 : Tree 12 := .split 0 0x0 3 5 (-95661427252296) box7225_13_gram33 box7225_13_gram34
private theorem box7225_13_gram32_checked : box7225_13_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram32_run box7225_13_gram32_left_eq box7225_13_gram32_right_eq box7225_13_gram33_checked box7225_13_gram34_checked

private def box7225_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram31_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_13_gram43_run0 : Option (Grid 12) := box7225_13_gram43_run0Rows.map Grid.ofRows
private theorem box7225_13_gram43_run0_eq : (box7225_13_gram31_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_13_gram43_run0 := by decide +kernel

private theorem box7225_13_gram43_run : box7225_13_gram31_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_13_gram43_run0 :=
  box7225_13_gram43_run0_eq

def box7225_13_gram43 : Tree 12 := .close 1 0x5130
private theorem box7225_13_gram43_checked : box7225_13_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram43_run (by decide +kernel)

def box7225_13_gram31 : Tree 12 := .split 2 0x40314310 0 5 (134200971780652) box7225_13_gram32 box7225_13_gram43
private theorem box7225_13_gram31_checked : box7225_13_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram31_run box7225_13_gram31_left_eq box7225_13_gram31_right_eq box7225_13_gram32_checked box7225_13_gram43_checked

def box7225_13_gram29 : Tree 12 := .split 3 0x405175835163 3 10 (-69011827155408) box7225_13_gram30 box7225_13_gram31
theorem box7225_13_gram29_checked : box7225_13_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram29_run box7225_13_gram29_left_eq box7225_13_gram29_right_eq box7225_13_gram30_checked box7225_13_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
