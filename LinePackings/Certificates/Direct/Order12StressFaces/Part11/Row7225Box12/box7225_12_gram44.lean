module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

/-! # Gram checks for row 7225 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_12_gram44_run : box7225_12_gram26_right.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram26_right :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram26_right

private def box7225_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram26_right 0 0 3 10 (-68424420833263) false).map Grid.toRows)
private def box7225_12_gram44_left : Option (Grid 12) := box7225_12_gram44_leftRows.map Grid.ofRows
private theorem box7225_12_gram44_left_eq : splitChild? row7225Orientation.signs box7225_12_gram26_right 0 0 3 10 (-68424420833263) false = box7225_12_gram44_left := by decide +kernel

private def box7225_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram26_right 0 0 3 10 (-68424420833263) true).map Grid.toRows)
private def box7225_12_gram44_right : Option (Grid 12) := box7225_12_gram44_rightRows.map Grid.ofRows
private theorem box7225_12_gram44_right_eq : splitChild? row7225Orientation.signs box7225_12_gram26_right 0 0 3 10 (-68424420833263) true = box7225_12_gram44_right := by decide +kernel

private def box7225_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram44_left.bind (run row7225Orientation.signs 32 0x706576a375a365a3a67375637063a653536260526032652150212130321051a632a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673))).map Grid.toRows)
private def box7225_12_gram45_run0 : Option (Grid 12) := box7225_12_gram45_run0Rows.map Grid.ofRows
private theorem box7225_12_gram45_run0_eq : (box7225_12_gram44_left.bind (run row7225Orientation.signs 32 0x706576a375a365a3a67375637063a653536260526032652150212130321051a632a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673)) = box7225_12_gram45_run0 := by decide +kernel

private def box7225_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram45_run0.bind (run row7225Orientation.signs 3 0x706576a375a3))).map Grid.toRows)
private def box7225_12_gram45_run32 : Option (Grid 12) := box7225_12_gram45_run32Rows.map Grid.ofRows
private theorem box7225_12_gram45_run32_eq : (box7225_12_gram45_run0.bind (run row7225Orientation.signs 3 0x706576a375a3)) = box7225_12_gram45_run32 := by decide +kernel

private theorem box7225_12_gram45_run : box7225_12_gram44_left.bind (run row7225Orientation.signs 35 0x706576a375a365a3a67375637063a653536260526032652150212130321051a632a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673) = box7225_12_gram45_run32 :=
  run_from_eq row7225Orientation.signs 32 3 0x706576a375a365a3a67375637063a653536260526032652150212130321051a632a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673 box7225_12_gram45_run0_eq (box7225_12_gram45_run32_eq)

def box7225_12_gram45 : Tree 12 := .close 35 0x706576a375a365a3a67375637063a653536260526032652150212130321051a632a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673
private theorem box7225_12_gram45_checked : box7225_12_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram45_run (by decide +kernel)

private def box7225_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram44_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_12_gram46_run0 : Option (Grid 12) := box7225_12_gram46_run0Rows.map Grid.ofRows
private theorem box7225_12_gram46_run0_eq : (box7225_12_gram44_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_12_gram46_run0 := by decide +kernel

private theorem box7225_12_gram46_run : box7225_12_gram44_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_12_gram46_run0 :=
  box7225_12_gram46_run0_eq

private def box7225_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram46_run0 0 0 0 5 (140819126304492) false).map Grid.toRows)
private def box7225_12_gram46_left : Option (Grid 12) := box7225_12_gram46_leftRows.map Grid.ofRows
private theorem box7225_12_gram46_left_eq : splitChild? row7225Orientation.signs box7225_12_gram46_run0 0 0 0 5 (140819126304492) false = box7225_12_gram46_left := by decide +kernel

private def box7225_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram46_run0 0 0 0 5 (140819126304492) true).map Grid.toRows)
private def box7225_12_gram46_right : Option (Grid 12) := box7225_12_gram46_rightRows.map Grid.ofRows
private theorem box7225_12_gram46_right_eq : splitChild? row7225Orientation.signs box7225_12_gram46_run0 0 0 0 5 (140819126304492) true = box7225_12_gram46_right := by decide +kernel

private theorem box7225_12_gram47_run : box7225_12_gram46_left.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram46_left :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram46_left

private def box7225_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram46_left 0 0 3 5 (-49338460039981) false).map Grid.toRows)
private def box7225_12_gram47_left : Option (Grid 12) := box7225_12_gram47_leftRows.map Grid.ofRows
private theorem box7225_12_gram47_left_eq : splitChild? row7225Orientation.signs box7225_12_gram46_left 0 0 3 5 (-49338460039981) false = box7225_12_gram47_left := by decide +kernel

private def box7225_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram46_left 0 0 3 5 (-49338460039981) true).map Grid.toRows)
private def box7225_12_gram47_right : Option (Grid 12) := box7225_12_gram47_rightRows.map Grid.ofRows
private theorem box7225_12_gram47_right_eq : splitChild? row7225Orientation.signs box7225_12_gram46_left 0 0 3 5 (-49338460039981) true = box7225_12_gram47_right := by decide +kernel

private def box7225_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram47_left.bind (run row7225Orientation.signs 1 0x5163))).map Grid.toRows)
private def box7225_12_gram48_run0 : Option (Grid 12) := box7225_12_gram48_run0Rows.map Grid.ofRows
private theorem box7225_12_gram48_run0_eq : (box7225_12_gram47_left.bind (run row7225Orientation.signs 1 0x5163)) = box7225_12_gram48_run0 := by decide +kernel

private theorem box7225_12_gram48_run : box7225_12_gram47_left.bind (run row7225Orientation.signs 1 0x5163) = box7225_12_gram48_run0 :=
  box7225_12_gram48_run0_eq

private def box7225_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram48_run0 0 0 3 10 (-47506291158861) false).map Grid.toRows)
private def box7225_12_gram48_left : Option (Grid 12) := box7225_12_gram48_leftRows.map Grid.ofRows
private theorem box7225_12_gram48_left_eq : splitChild? row7225Orientation.signs box7225_12_gram48_run0 0 0 3 10 (-47506291158861) false = box7225_12_gram48_left := by decide +kernel

private def box7225_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram48_run0 0 0 3 10 (-47506291158861) true).map Grid.toRows)
private def box7225_12_gram48_right : Option (Grid 12) := box7225_12_gram48_rightRows.map Grid.ofRows
private theorem box7225_12_gram48_right_eq : splitChild? row7225Orientation.signs box7225_12_gram48_run0 0 0 3 10 (-47506291158861) true = box7225_12_gram48_right := by decide +kernel

private def box7225_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram48_left.bind (run row7225Orientation.signs 20 0x608565a38063a65350626052652151702170a68571836083a673867365737251652187a375a3a853))).map Grid.toRows)
private def box7225_12_gram49_run0 : Option (Grid 12) := box7225_12_gram49_run0Rows.map Grid.ofRows
private theorem box7225_12_gram49_run0_eq : (box7225_12_gram48_left.bind (run row7225Orientation.signs 20 0x608565a38063a65350626052652151702170a68571836083a673867365737251652187a375a3a853)) = box7225_12_gram49_run0 := by decide +kernel

private theorem box7225_12_gram49_run : box7225_12_gram48_left.bind (run row7225Orientation.signs 20 0x608565a38063a65350626052652151702170a68571836083a673867365737251652187a375a3a853) = box7225_12_gram49_run0 :=
  box7225_12_gram49_run0_eq

def box7225_12_gram49 : Tree 12 := .close 20 0x608565a38063a65350626052652151702170a68571836083a673867365737251652187a375a3a853
private theorem box7225_12_gram49_checked : box7225_12_gram49.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram49_run (by decide +kernel)

private def box7225_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram48_right.bind (run row7225Orientation.signs 5 0xb8a7b3a775a3a673a853))).map Grid.toRows)
private def box7225_12_gram50_run0 : Option (Grid 12) := box7225_12_gram50_run0Rows.map Grid.ofRows
private theorem box7225_12_gram50_run0_eq : (box7225_12_gram48_right.bind (run row7225Orientation.signs 5 0xb8a7b3a775a3a673a853)) = box7225_12_gram50_run0 := by decide +kernel

private theorem box7225_12_gram50_run : box7225_12_gram48_right.bind (run row7225Orientation.signs 5 0xb8a7b3a775a3a673a853) = box7225_12_gram50_run0 :=
  box7225_12_gram50_run0_eq

private def box7225_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram50_run0 0 0 0 5 (121780632167819) false).map Grid.toRows)
private def box7225_12_gram50_left : Option (Grid 12) := box7225_12_gram50_leftRows.map Grid.ofRows
private theorem box7225_12_gram50_left_eq : splitChild? row7225Orientation.signs box7225_12_gram50_run0 0 0 0 5 (121780632167819) false = box7225_12_gram50_left := by decide +kernel

private def box7225_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram50_run0 0 0 0 5 (121780632167819) true).map Grid.toRows)
private def box7225_12_gram50_right : Option (Grid 12) := box7225_12_gram50_rightRows.map Grid.ofRows
private theorem box7225_12_gram50_right_eq : splitChild? row7225Orientation.signs box7225_12_gram50_run0 0 0 0 5 (121780632167819) true = box7225_12_gram50_right := by decide +kernel

private def box7225_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram50_left.bind (run row7225Orientation.signs 32 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b4824351325140314250213043103210826554a38453405343513251403165212130321054a34351425132512130321054a33251643121305410431032514051215051305170))).map Grid.toRows)
private def box7225_12_gram51_run0 : Option (Grid 12) := box7225_12_gram51_run0Rows.map Grid.ofRows
private theorem box7225_12_gram51_run0_eq : (box7225_12_gram50_left.bind (run row7225Orientation.signs 32 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b4824351325140314250213043103210826554a38453405343513251403165212130321054a34351425132512130321054a33251643121305410431032514051215051305170)) = box7225_12_gram51_run0 := by decide +kernel

private def box7225_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram51_run0.bind (run row7225Orientation.signs 32 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b48243513251))).map Grid.toRows)
private def box7225_12_gram51_run32 : Option (Grid 12) := box7225_12_gram51_run32Rows.map Grid.ofRows
private theorem box7225_12_gram51_run32_eq : (box7225_12_gram51_run0.bind (run row7225Orientation.signs 32 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b48243513251)) = box7225_12_gram51_run32 := by decide +kernel

private def box7225_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram51_run32.bind (run row7225Orientation.signs 24 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453))).map Grid.toRows)
private def box7225_12_gram51_run64 : Option (Grid 12) := box7225_12_gram51_run64Rows.map Grid.ofRows
private theorem box7225_12_gram51_run64_eq : (box7225_12_gram51_run32.bind (run row7225Orientation.signs 24 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453)) = box7225_12_gram51_run64 := by decide +kernel

private theorem box7225_12_gram51_run : box7225_12_gram50_left.bind (run row7225Orientation.signs 88 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b4824351325140314250213043103210826554a38453405343513251403165212130321054a34351425132512130321054a33251643121305410431032514051215051305170) = box7225_12_gram51_run64 :=
  run_from_eq row7225Orientation.signs 32 56 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b4824351325140314250213043103210826554a38453405343513251403165212130321054a34351425132512130321054a33251643121305410431032514051215051305170 box7225_12_gram51_run0_eq (run_from_eq row7225Orientation.signs 32 24 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b48243513251 box7225_12_gram51_run32_eq (box7225_12_gram51_run64_eq))

def box7225_12_gram51 : Tree 12 := .close 88 0xb571b561b541652121305120b165b1945043b5713251b54151305120b465b165b194918454a35183b573756384536453815340535043403165214350534064305130213043103210b465b39454a3b5737563645340533251403165214350534064302130431032104053b4824351325140314250213043103210826554a38453405343513251403165212130321054a34351425132512130321054a33251643121305410431032514051215051305170
private theorem box7225_12_gram51_checked : box7225_12_gram51.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram51_run (by decide +kernel)

private def box7225_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram50_right.bind (run row7225Orientation.signs 9 0xa2508730a0637063a6536052725165215120))).map Grid.toRows)
private def box7225_12_gram52_run0 : Option (Grid 12) := box7225_12_gram52_run0Rows.map Grid.ofRows
private theorem box7225_12_gram52_run0_eq : (box7225_12_gram50_right.bind (run row7225Orientation.signs 9 0xa2508730a0637063a6536052725165215120)) = box7225_12_gram52_run0 := by decide +kernel

private theorem box7225_12_gram52_run : box7225_12_gram50_right.bind (run row7225Orientation.signs 9 0xa2508730a0637063a6536052725165215120) = box7225_12_gram52_run0 :=
  box7225_12_gram52_run0_eq

private def box7225_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram52_run0 0 0 3 5 (-60713609317743) false).map Grid.toRows)
private def box7225_12_gram52_left : Option (Grid 12) := box7225_12_gram52_leftRows.map Grid.ofRows
private theorem box7225_12_gram52_left_eq : splitChild? row7225Orientation.signs box7225_12_gram52_run0 0 0 3 5 (-60713609317743) false = box7225_12_gram52_left := by decide +kernel

private def box7225_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram52_run0 0 0 3 5 (-60713609317743) true).map Grid.toRows)
private def box7225_12_gram52_right : Option (Grid 12) := box7225_12_gram52_rightRows.map Grid.ofRows
private theorem box7225_12_gram52_right_eq : splitChild? row7225Orientation.signs box7225_12_gram52_run0 0 0 3 5 (-60713609317743) true = box7225_12_gram52_right := by decide +kernel

private def box7225_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram52_left.bind (run row7225Orientation.signs 32 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b0627261725142514051403121704310b28682a5a28582655163a063a65386537653a25381537261326172514051613065203210b8a775a35163a853615360532170))).map Grid.toRows)
private def box7225_12_gram53_run0 : Option (Grid 12) := box7225_12_gram53_run0Rows.map Grid.ofRows
private theorem box7225_12_gram53_run0_eq : (box7225_12_gram52_left.bind (run row7225Orientation.signs 32 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b0627261725142514051403121704310b28682a5a28582655163a063a65386537653a25381537261326172514051613065203210b8a775a35163a853615360532170)) = box7225_12_gram53_run0 := by decide +kernel

private def box7225_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram53_run0.bind (run row7225Orientation.signs 32 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b062))).map Grid.toRows)
private def box7225_12_gram53_run32 : Option (Grid 12) := box7225_12_gram53_run32Rows.map Grid.ofRows
private theorem box7225_12_gram53_run32_eq : (box7225_12_gram53_run0.bind (run row7225Orientation.signs 32 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b062)) = box7225_12_gram53_run32 := by decide +kernel

private def box7225_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram53_run32.bind (run row7225Orientation.signs 6 0x51b6b15454a3b453b5714351))).map Grid.toRows)
private def box7225_12_gram53_run64 : Option (Grid 12) := box7225_12_gram53_run64Rows.map Grid.ofRows
private theorem box7225_12_gram53_run64_eq : (box7225_12_gram53_run32.bind (run row7225Orientation.signs 6 0x51b6b15454a3b453b5714351)) = box7225_12_gram53_run64 := by decide +kernel

private theorem box7225_12_gram53_run : box7225_12_gram52_left.bind (run row7225Orientation.signs 70 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b0627261725142514051403121704310b28682a5a28582655163a063a65386537653a25381537261326172514051613065203210b8a775a35163a853615360532170) = box7225_12_gram53_run64 :=
  run_from_eq row7225Orientation.signs 32 38 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b0627261725142514051403121704310b28682a5a28582655163a063a65386537653a25381537261326172514051613065203210b8a775a35163a853615360532170 box7225_12_gram53_run0_eq (run_from_eq row7225Orientation.signs 32 6 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b062 box7225_12_gram53_run32_eq (box7225_12_gram53_run64_eq))

def box7225_12_gram53 : Tree 12 := .close 70 0x51b6b15454a3b453b5714351b541b465b365b16554a37563645143516521b480b5702170b586b08654a3756386538453b1727261725164316521432154a042a0217043103210b3a8b187b0627261725142514051403121704310b28682a5a28582655163a063a65386537653a25381537261326172514051613065203210b8a775a35163a853615360532170
private theorem box7225_12_gram53_checked : box7225_12_gram53.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram53_run (by decide +kernel)

private def box7225_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram52_right.bind (run row7225Orientation.signs 32 0xa6b7a6537653a253603272613261403165213210ba73765321704310b365b57375637261725142514031652121704310b37676537251405165215170217072a5a285826575a3a853a2536153))).map Grid.toRows)
private def box7225_12_gram54_run0 : Option (Grid 12) := box7225_12_gram54_run0Rows.map Grid.ofRows
private theorem box7225_12_gram54_run0_eq : (box7225_12_gram52_right.bind (run row7225Orientation.signs 32 0xa6b7a6537653a253603272613261403165213210ba73765321704310b365b57375637261725142514031652121704310b37676537251405165215170217072a5a285826575a3a853a2536153)) = box7225_12_gram54_run0 := by decide +kernel

private def box7225_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram54_run0.bind (run row7225Orientation.signs 6 0xa6b7a6537653a25360327261))).map Grid.toRows)
private def box7225_12_gram54_run32 : Option (Grid 12) := box7225_12_gram54_run32Rows.map Grid.ofRows
private theorem box7225_12_gram54_run32_eq : (box7225_12_gram54_run0.bind (run row7225Orientation.signs 6 0xa6b7a6537653a25360327261)) = box7225_12_gram54_run32 := by decide +kernel

private theorem box7225_12_gram54_run : box7225_12_gram52_right.bind (run row7225Orientation.signs 38 0xa6b7a6537653a253603272613261403165213210ba73765321704310b365b57375637261725142514031652121704310b37676537251405165215170217072a5a285826575a3a853a2536153) = box7225_12_gram54_run32 :=
  run_from_eq row7225Orientation.signs 32 6 0xa6b7a6537653a253603272613261403165213210ba73765321704310b365b57375637261725142514031652121704310b37676537251405165215170217072a5a285826575a3a853a2536153 box7225_12_gram54_run0_eq (box7225_12_gram54_run32_eq)

private def box7225_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram54_run32 0 0 3 10 (-37047226321660) false).map Grid.toRows)
private def box7225_12_gram54_left : Option (Grid 12) := box7225_12_gram54_leftRows.map Grid.ofRows
private theorem box7225_12_gram54_left_eq : splitChild? row7225Orientation.signs box7225_12_gram54_run32 0 0 3 10 (-37047226321660) false = box7225_12_gram54_left := by decide +kernel

private def box7225_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram54_run32 0 0 3 10 (-37047226321660) true).map Grid.toRows)
private def box7225_12_gram54_right : Option (Grid 12) := box7225_12_gram54_rightRows.map Grid.ofRows
private theorem box7225_12_gram54_right_eq : splitChild? row7225Orientation.signs box7225_12_gram54_run32 0 0 3 10 (-37047226321660) true = box7225_12_gram54_right := by decide +kernel

private def box7225_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram54_left.bind (run row7225Orientation.signs 10 0xa28682a5a265826586a365a3a673a853a653a253))).map Grid.toRows)
private def box7225_12_gram55_run0 : Option (Grid 12) := box7225_12_gram55_run0Rows.map Grid.ofRows
private theorem box7225_12_gram55_run0_eq : (box7225_12_gram54_left.bind (run row7225Orientation.signs 10 0xa28682a5a265826586a365a3a673a853a653a253)) = box7225_12_gram55_run0 := by decide +kernel

private theorem box7225_12_gram55_run : box7225_12_gram54_left.bind (run row7225Orientation.signs 10 0xa28682a5a265826586a365a3a673a853a653a253) = box7225_12_gram55_run0 :=
  box7225_12_gram55_run0_eq

def box7225_12_gram55 : Tree 12 := .close 10 0xa28682a5a265826586a365a3a673a853a653a253
private theorem box7225_12_gram55_checked : box7225_12_gram55.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram55_run (by decide +kernel)

private def box7225_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram54_right.bind (run row7225Orientation.signs 32 0x21b6b284b15484a354a342a3b563b4538453a253326143516521b8702170321082a5b3658265b16586a354a3b083b563b063a6537261725142516521432154a042a05170217072504310b5a7b3a7a285826587a386a375a340a3a063a85340314310))).map Grid.toRows)
private def box7225_12_gram56_run0 : Option (Grid 12) := box7225_12_gram56_run0Rows.map Grid.ofRows
private theorem box7225_12_gram56_run0_eq : (box7225_12_gram54_right.bind (run row7225Orientation.signs 32 0x21b6b284b15484a354a342a3b563b4538453a253326143516521b8702170321082a5b3658265b16586a354a3b083b563b063a6537261725142516521432154a042a05170217072504310b5a7b3a7a285826587a386a375a340a3a063a85340314310)) = box7225_12_gram56_run0 := by decide +kernel

private def box7225_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram56_run0.bind (run row7225Orientation.signs 17 0x21b6b284b15484a354a342a3b563b4538453a253326143516521b8702170321082a5))).map Grid.toRows)
private def box7225_12_gram56_run32 : Option (Grid 12) := box7225_12_gram56_run32Rows.map Grid.ofRows
private theorem box7225_12_gram56_run32_eq : (box7225_12_gram56_run0.bind (run row7225Orientation.signs 17 0x21b6b284b15484a354a342a3b563b4538453a253326143516521b8702170321082a5)) = box7225_12_gram56_run32 := by decide +kernel

private theorem box7225_12_gram56_run : box7225_12_gram54_right.bind (run row7225Orientation.signs 49 0x21b6b284b15484a354a342a3b563b4538453a253326143516521b8702170321082a5b3658265b16586a354a3b083b563b063a6537261725142516521432154a042a05170217072504310b5a7b3a7a285826587a386a375a340a3a063a85340314310) = box7225_12_gram56_run32 :=
  run_from_eq row7225Orientation.signs 32 17 0x21b6b284b15484a354a342a3b563b4538453a253326143516521b8702170321082a5b3658265b16586a354a3b083b563b063a6537261725142516521432154a042a05170217072504310b5a7b3a7a285826587a386a375a340a3a063a85340314310 box7225_12_gram56_run0_eq (box7225_12_gram56_run32_eq)

def box7225_12_gram56 : Tree 12 := .close 49 0x21b6b284b15484a354a342a3b563b4538453a253326143516521b8702170321082a5b3658265b16586a354a3b083b563b063a6537261725142516521432154a042a05170217072504310b5a7b3a7a285826587a386a375a340a3a063a85340314310
private theorem box7225_12_gram56_checked : box7225_12_gram56.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram56_run (by decide +kernel)

def box7225_12_gram54 : Tree 12 := .split 38 0xa6b7a6537653a253603272613261403165213210ba73765321704310b365b57375637261725142514031652121704310b37676537251405165215170217072a5a285826575a3a853a2536153 3 10 (-37047226321660) box7225_12_gram55 box7225_12_gram56
private theorem box7225_12_gram54_checked : box7225_12_gram54.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram54_run box7225_12_gram54_left_eq box7225_12_gram54_right_eq box7225_12_gram55_checked box7225_12_gram56_checked

def box7225_12_gram52 : Tree 12 := .split 9 0xa2508730a0637063a6536052725165215120 3 5 (-60713609317743) box7225_12_gram53 box7225_12_gram54
private theorem box7225_12_gram52_checked : box7225_12_gram52.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram52_run box7225_12_gram52_left_eq box7225_12_gram52_right_eq box7225_12_gram53_checked box7225_12_gram54_checked

def box7225_12_gram50 : Tree 12 := .split 5 0xb8a7b3a775a3a673a853 0 5 (121780632167819) box7225_12_gram51 box7225_12_gram52
private theorem box7225_12_gram50_checked : box7225_12_gram50.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram50_run box7225_12_gram50_left_eq box7225_12_gram50_right_eq box7225_12_gram51_checked box7225_12_gram52_checked

def box7225_12_gram48 : Tree 12 := .split 1 0x5163 3 10 (-47506291158861) box7225_12_gram49 box7225_12_gram50
private theorem box7225_12_gram48_checked : box7225_12_gram48.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram48_run box7225_12_gram48_left_eq box7225_12_gram48_right_eq box7225_12_gram49_checked box7225_12_gram50_checked

private def box7225_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram47_right.bind (run row7225Orientation.signs 1 0x6521))).map Grid.toRows)
private def box7225_12_gram57_run0 : Option (Grid 12) := box7225_12_gram57_run0Rows.map Grid.ofRows
private theorem box7225_12_gram57_run0_eq : (box7225_12_gram47_right.bind (run row7225Orientation.signs 1 0x6521)) = box7225_12_gram57_run0 := by decide +kernel

private theorem box7225_12_gram57_run : box7225_12_gram47_right.bind (run row7225Orientation.signs 1 0x6521) = box7225_12_gram57_run0 :=
  box7225_12_gram57_run0_eq

private def box7225_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram57_run0 0 0 3 10 (-47506291158861) false).map Grid.toRows)
private def box7225_12_gram57_left : Option (Grid 12) := box7225_12_gram57_leftRows.map Grid.ofRows
private theorem box7225_12_gram57_left_eq : splitChild? row7225Orientation.signs box7225_12_gram57_run0 0 0 3 10 (-47506291158861) false = box7225_12_gram57_left := by decide +kernel

private def box7225_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram57_run0 0 0 3 10 (-47506291158861) true).map Grid.toRows)
private def box7225_12_gram57_right : Option (Grid 12) := box7225_12_gram57_rightRows.map Grid.ofRows
private theorem box7225_12_gram57_right_eq : splitChild? row7225Orientation.signs box7225_12_gram57_run0 0 0 3 10 (-47506291158861) true = box7225_12_gram57_right := by decide +kernel

private def box7225_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram57_left.bind (run row7225Orientation.signs 11 0x3120216565a3a653325165215170a68575a3a673a853))).map Grid.toRows)
private def box7225_12_gram58_run0 : Option (Grid 12) := box7225_12_gram58_run0Rows.map Grid.ofRows
private theorem box7225_12_gram58_run0_eq : (box7225_12_gram57_left.bind (run row7225Orientation.signs 11 0x3120216565a3a653325165215170a68575a3a673a853)) = box7225_12_gram58_run0 := by decide +kernel

private theorem box7225_12_gram58_run : box7225_12_gram57_left.bind (run row7225Orientation.signs 11 0x3120216565a3a653325165215170a68575a3a673a853) = box7225_12_gram58_run0 :=
  box7225_12_gram58_run0_eq

def box7225_12_gram58 : Tree 12 := .close 11 0x3120216565a3a653325165215170a68575a3a673a853
private theorem box7225_12_gram58_checked : box7225_12_gram58.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram58_run (by decide +kernel)

private def box7225_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram57_right.bind (run row7225Orientation.signs 7 0xa063a653a6856521517075a3a853))).map Grid.toRows)
private def box7225_12_gram59_run0 : Option (Grid 12) := box7225_12_gram59_run0Rows.map Grid.ofRows
private theorem box7225_12_gram59_run0_eq : (box7225_12_gram57_right.bind (run row7225Orientation.signs 7 0xa063a653a6856521517075a3a853)) = box7225_12_gram59_run0 := by decide +kernel

private theorem box7225_12_gram59_run : box7225_12_gram57_right.bind (run row7225Orientation.signs 7 0xa063a653a6856521517075a3a853) = box7225_12_gram59_run0 :=
  box7225_12_gram59_run0_eq

private def box7225_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram59_run0 0 0 0 5 (121780632167819) false).map Grid.toRows)
private def box7225_12_gram59_left : Option (Grid 12) := box7225_12_gram59_leftRows.map Grid.ofRows
private theorem box7225_12_gram59_left_eq : splitChild? row7225Orientation.signs box7225_12_gram59_run0 0 0 0 5 (121780632167819) false = box7225_12_gram59_left := by decide +kernel

private def box7225_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram59_run0 0 0 0 5 (121780632167819) true).map Grid.toRows)
private def box7225_12_gram59_right : Option (Grid 12) := box7225_12_gram59_rightRows.map Grid.ofRows
private theorem box7225_12_gram59_right_eq : splitChild? row7225Orientation.signs box7225_12_gram59_run0 0 0 0 5 (121780632167819) true = box7225_12_gram59_right := by decide +kernel

private def box7225_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram59_left.bind (run row7225Orientation.signs 3 0x513232515130))).map Grid.toRows)
private def box7225_12_gram60_run0 : Option (Grid 12) := box7225_12_gram60_run0Rows.map Grid.ofRows
private theorem box7225_12_gram60_run0_eq : (box7225_12_gram59_left.bind (run row7225Orientation.signs 3 0x513232515130)) = box7225_12_gram60_run0 := by decide +kernel

private theorem box7225_12_gram60_run : box7225_12_gram59_left.bind (run row7225Orientation.signs 3 0x513232515130) = box7225_12_gram60_run0 :=
  box7225_12_gram60_run0_eq

def box7225_12_gram60 : Tree 12 := .close 3 0x513232515130
private theorem box7225_12_gram60_checked : box7225_12_gram60.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram60_run (by decide +kernel)

private def box7225_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram59_right.bind (run row7225Orientation.signs 32 0xb751b5417521b4805130213053203210b8a7ba87b086a865b16554a3b873b573876375637263b06380635063865376538453615360535132603240316521432142a0325051302130532043103210b187b586b376a0638753a65386537653a2536153215360534251325140516521a250215051305120))).map Grid.toRows)
private def box7225_12_gram61_run0 : Option (Grid 12) := box7225_12_gram61_run0Rows.map Grid.ofRows
private theorem box7225_12_gram61_run0_eq : (box7225_12_gram59_right.bind (run row7225Orientation.signs 32 0xb751b5417521b4805130213053203210b8a7ba87b086a865b16554a3b873b573876375637263b06380635063865376538453615360535132603240316521432142a0325051302130532043103210b187b586b376a0638753a65386537653a2536153215360534251325140516521a250215051305120)) = box7225_12_gram61_run0 := by decide +kernel

private def box7225_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram61_run0.bind (run row7225Orientation.signs 27 0xb751b5417521b4805130213053203210b8a7ba87b086a865b16554a3b873b573876375637263b0638063506386537653845361536053))).map Grid.toRows)
private def box7225_12_gram61_run32 : Option (Grid 12) := box7225_12_gram61_run32Rows.map Grid.ofRows
private theorem box7225_12_gram61_run32_eq : (box7225_12_gram61_run0.bind (run row7225Orientation.signs 27 0xb751b5417521b4805130213053203210b8a7ba87b086a865b16554a3b873b573876375637263b0638063506386537653845361536053)) = box7225_12_gram61_run32 := by decide +kernel

private theorem box7225_12_gram61_run : box7225_12_gram59_right.bind (run row7225Orientation.signs 59 0xb751b5417521b4805130213053203210b8a7ba87b086a865b16554a3b873b573876375637263b06380635063865376538453615360535132603240316521432142a0325051302130532043103210b187b586b376a0638753a65386537653a2536153215360534251325140516521a250215051305120) = box7225_12_gram61_run32 :=
  run_from_eq row7225Orientation.signs 32 27 0xb751b5417521b4805130213053203210b8a7ba87b086a865b16554a3b873b573876375637263b06380635063865376538453615360535132603240316521432142a0325051302130532043103210b187b586b376a0638753a65386537653a2536153215360534251325140516521a250215051305120 box7225_12_gram61_run0_eq (box7225_12_gram61_run32_eq)

def box7225_12_gram61 : Tree 12 := .close 59 0xb751b5417521b4805130213053203210b8a7ba87b086a865b16554a3b873b573876375637263b06380635063865376538453615360535132603240316521432142a0325051302130532043103210b187b586b376a0638753a65386537653a2536153215360534251325140516521a250215051305120
private theorem box7225_12_gram61_checked : box7225_12_gram61.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram61_run (by decide +kernel)

def box7225_12_gram59 : Tree 12 := .split 7 0xa063a653a6856521517075a3a853 0 5 (121780632167819) box7225_12_gram60 box7225_12_gram61
private theorem box7225_12_gram59_checked : box7225_12_gram59.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram59_run box7225_12_gram59_left_eq box7225_12_gram59_right_eq box7225_12_gram60_checked box7225_12_gram61_checked

def box7225_12_gram57 : Tree 12 := .split 1 0x6521 3 10 (-47506291158861) box7225_12_gram58 box7225_12_gram59
private theorem box7225_12_gram57_checked : box7225_12_gram57.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram57_run box7225_12_gram57_left_eq box7225_12_gram57_right_eq box7225_12_gram58_checked box7225_12_gram59_checked

def box7225_12_gram47 : Tree 12 := .split 0 0x0 3 5 (-49338460039981) box7225_12_gram48 box7225_12_gram57
private theorem box7225_12_gram47_checked : box7225_12_gram47.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram47_run box7225_12_gram47_left_eq box7225_12_gram47_right_eq box7225_12_gram48_checked box7225_12_gram57_checked

private def box7225_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram46_right.bind (run row7225Orientation.signs 32 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b57172613261403175216521b87043707230213061203210b165a1534031652143702130b187b586b086516340316521b87043703260516087306130761080637063b06260525120))).map Grid.toRows)
private def box7225_12_gram62_run0 : Option (Grid 12) := box7225_12_gram62_run0Rows.map Grid.ofRows
private theorem box7225_12_gram62_run0_eq : (box7225_12_gram46_right.bind (run row7225Orientation.signs 32 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b57172613261403175216521b87043707230213061203210b165a1534031652143702130b187b586b086516340316521b87043703260516087306130761080637063b06260525120)) = box7225_12_gram62_run0 := by decide +kernel

private def box7225_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram62_run0.bind (run row7225Orientation.signs 32 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b571726132614031))).map Grid.toRows)
private def box7225_12_gram62_run32 : Option (Grid 12) := box7225_12_gram62_run32Rows.map Grid.ofRows
private theorem box7225_12_gram62_run32_eq : (box7225_12_gram62_run0.bind (run row7225Orientation.signs 32 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b571726132614031)) = box7225_12_gram62_run32 := by decide +kernel

private def box7225_12_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram62_run32.bind (run row7225Orientation.signs 32 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165))).map Grid.toRows)
private def box7225_12_gram62_run64 : Option (Grid 12) := box7225_12_gram62_run64Rows.map Grid.ofRows
private theorem box7225_12_gram62_run64_eq : (box7225_12_gram62_run32.bind (run row7225Orientation.signs 32 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165)) = box7225_12_gram62_run64 := by decide +kernel

private def box7225_12_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram62_run64.bind (run row7225Orientation.signs 12 0x543254b142b142a1b561b261b451425154a0a25061302130))).map Grid.toRows)
private def box7225_12_gram62_run96 : Option (Grid 12) := box7225_12_gram62_run96Rows.map Grid.ofRows
private theorem box7225_12_gram62_run96_eq : (box7225_12_gram62_run64.bind (run row7225Orientation.signs 12 0x543254b142b142a1b561b261b451425154a0a25061302130)) = box7225_12_gram62_run96 := by decide +kernel

private theorem box7225_12_gram62_run : box7225_12_gram46_right.bind (run row7225Orientation.signs 108 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b57172613261403175216521b87043707230213061203210b165a1534031652143702130b187b586b086516340316521b87043703260516087306130761080637063b06260525120) = box7225_12_gram62_run96 :=
  run_from_eq row7225Orientation.signs 32 76 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b57172613261403175216521b87043707230213061203210b165a1534031652143702130b187b586b086516340316521b87043703260516087306130761080637063b06260525120 box7225_12_gram62_run0_eq (run_from_eq row7225Orientation.signs 32 44 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b571726132614031 box7225_12_gram62_run32_eq (run_from_eq row7225Orientation.signs 32 12 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165 box7225_12_gram62_run64_eq (box7225_12_gram62_run96_eq)))

def box7225_12_gram62 : Tree 12 := .close 108 0x543254b142b142a1b561b261b451425154a0a2506130213061203210b165a165a065b1a4a1838163a063a853a653536250626032ba71b5714051403175216521b480b870b270326051606130213043103210a6b7b086b165a16550626032ba71b5714051403175216521b8704370326051608730723071306130213076103210a6b7b086b1655163706350626032ba71b57172613261403175216521b87043707230213061203210b165a1534031652143702130b187b586b086516340316521b87043703260516087306130761080637063b06260525120
private theorem box7225_12_gram62_checked : box7225_12_gram62.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram62_run (by decide +kernel)

def box7225_12_gram46 : Tree 12 := .split 1 0xa073 0 5 (140819126304492) box7225_12_gram47 box7225_12_gram62
private theorem box7225_12_gram46_checked : box7225_12_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram46_run box7225_12_gram46_left_eq box7225_12_gram46_right_eq box7225_12_gram47_checked box7225_12_gram62_checked

def box7225_12_gram44 : Tree 12 := .split 0 0x0 3 10 (-68424420833263) box7225_12_gram45 box7225_12_gram46
theorem box7225_12_gram44_checked : box7225_12_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram44_run box7225_12_gram44_left_eq box7225_12_gram44_right_eq box7225_12_gram45_checked box7225_12_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
