module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram410_left.bind (run row17503Orientation.signs 6 0x403143104031438170818731))).map Grid.toRows)
private def box17503_5_gram411_run0 : Option (Grid 11) := box17503_5_gram411_run0Rows.map Grid.ofRows
private theorem box17503_5_gram411_run0_eq : (box17503_5_gram410_left.bind (run row17503Orientation.signs 6 0x403143104031438170818731)) = box17503_5_gram411_run0 := by decide +kernel

private theorem box17503_5_gram411_run : box17503_5_gram410_left.bind (run row17503Orientation.signs 6 0x403143104031438170818731) = box17503_5_gram411_run0 :=
  box17503_5_gram411_run0_eq

private def box17503_5_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram411_run0 0 0 1 10 (171261116067000) false).map Grid.toRows)
private def box17503_5_gram411_left : Option (Grid 11) := box17503_5_gram411_leftRows.map Grid.ofRows
private theorem box17503_5_gram411_left_eq : splitChild? row17503Orientation.signs box17503_5_gram411_run0 0 0 1 10 (171261116067000) false = box17503_5_gram411_left := by decide +kernel

private def box17503_5_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram411_run0 0 0 1 10 (171261116067000) true).map Grid.toRows)
private def box17503_5_gram411_right : Option (Grid 11) := box17503_5_gram411_rightRows.map Grid.ofRows
private theorem box17503_5_gram411_right_eq : splitChild? row17503Orientation.signs box17503_5_gram411_run0 0 0 1 10 (171261116067000) true = box17503_5_gram411_right := by decide +kernel

private def box17503_5_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram411_left.bind (run row17503Orientation.signs 3 0x904191a4a071))).map Grid.toRows)
private def box17503_5_gram412_run0 : Option (Grid 11) := box17503_5_gram412_run0Rows.map Grid.ofRows
private theorem box17503_5_gram412_run0_eq : (box17503_5_gram411_left.bind (run row17503Orientation.signs 3 0x904191a4a071)) = box17503_5_gram412_run0 := by decide +kernel

private theorem box17503_5_gram412_run : box17503_5_gram411_left.bind (run row17503Orientation.signs 3 0x904191a4a071) = box17503_5_gram412_run0 :=
  box17503_5_gram412_run0_eq

private def box17503_5_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram412_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram412_left : Option (Grid 11) := box17503_5_gram412_leftRows.map Grid.ofRows
private theorem box17503_5_gram412_left_eq : splitChild? row17503Orientation.signs box17503_5_gram412_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram412_left := by decide +kernel

private def box17503_5_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram412_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram412_right : Option (Grid 11) := box17503_5_gram412_rightRows.map Grid.ofRows
private theorem box17503_5_gram412_right_eq : splitChild? row17503Orientation.signs box17503_5_gram412_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram412_right := by decide +kernel

private def box17503_5_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram412_left.bind (run row17503Orientation.signs 8 0x431091a484314031a980431082a5a285))).map Grid.toRows)
private def box17503_5_gram413_run0 : Option (Grid 11) := box17503_5_gram413_run0Rows.map Grid.ofRows
private theorem box17503_5_gram413_run0_eq : (box17503_5_gram412_left.bind (run row17503Orientation.signs 8 0x431091a484314031a980431082a5a285)) = box17503_5_gram413_run0 := by decide +kernel

private theorem box17503_5_gram413_run : box17503_5_gram412_left.bind (run row17503Orientation.signs 8 0x431091a484314031a980431082a5a285) = box17503_5_gram413_run0 :=
  box17503_5_gram413_run0_eq

private def box17503_5_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram413_run0 0 0 1 8 (23704802140143) false).map Grid.toRows)
private def box17503_5_gram413_left : Option (Grid 11) := box17503_5_gram413_leftRows.map Grid.ofRows
private theorem box17503_5_gram413_left_eq : splitChild? row17503Orientation.signs box17503_5_gram413_run0 0 0 1 8 (23704802140143) false = box17503_5_gram413_left := by decide +kernel

private def box17503_5_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram413_run0 0 0 1 8 (23704802140143) true).map Grid.toRows)
private def box17503_5_gram413_right : Option (Grid 11) := box17503_5_gram413_rightRows.map Grid.ofRows
private theorem box17503_5_gram413_right_eq : splitChild? row17503Orientation.signs box17503_5_gram413_run0 0 0 1 8 (23704802140143) true = box17503_5_gram413_right := by decide +kernel

private def box17503_5_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram413_left.bind (run row17503Orientation.signs 8 0xa92121a0a280a180a250a940a14050a890769184908450a284a180a19781a08190817081408180418431))).map Grid.toRows)
private def box17503_5_gram414_run0 : Option (Grid 11) := box17503_5_gram414_run0Rows.map Grid.ofRows
private theorem box17503_5_gram414_run0_eq : (box17503_5_gram413_left.bind (run row17503Orientation.signs 8 0xa92121a0a280a180a250a940a14050a890769184908450a284a180a19781a08190817081408180418431)) = box17503_5_gram414_run0 := by decide +kernel

private def box17503_5_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram414_run0.bind (run row17503Orientation.signs 8 0xa92121a0a280a180a250a940a14050a890769184908450a284a1))).map Grid.toRows)
private def box17503_5_gram414_run8 : Option (Grid 11) := box17503_5_gram414_run8Rows.map Grid.ofRows
private theorem box17503_5_gram414_run8_eq : (box17503_5_gram414_run0.bind (run row17503Orientation.signs 8 0xa92121a0a280a180a250a940a14050a890769184908450a284a1)) = box17503_5_gram414_run8 := by decide +kernel

private def box17503_5_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram414_run8.bind (run row17503Orientation.signs 5 0xa92121a0a280a180a250))).map Grid.toRows)
private def box17503_5_gram414_run16 : Option (Grid 11) := box17503_5_gram414_run16Rows.map Grid.ofRows
private theorem box17503_5_gram414_run16_eq : (box17503_5_gram414_run8.bind (run row17503Orientation.signs 5 0xa92121a0a280a180a250)) = box17503_5_gram414_run16 := by decide +kernel

private theorem box17503_5_gram414_run : box17503_5_gram413_left.bind (run row17503Orientation.signs 21 0xa92121a0a280a180a250a940a14050a890769184908450a284a180a19781a08190817081408180418431) = box17503_5_gram414_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa92121a0a280a180a250a940a14050a890769184908450a284a180a19781a08190817081408180418431 box17503_5_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa92121a0a280a180a250a940a14050a890769184908450a284a1 box17503_5_gram414_run8_eq (box17503_5_gram414_run16_eq))

def box17503_5_gram414 : Tree 11 := .close 21 0xa92121a0a280a180a250a940a14050a890769184908450a284a180a19781a08190817081408180418431
private theorem box17503_5_gram414_checked : box17503_5_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram413_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram414_run (by decide +kernel)

private def box17503_5_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram413_right.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a89781a081908140818031))).map Grid.toRows)
private def box17503_5_gram415_run0 : Option (Grid 11) := box17503_5_gram415_run0Rows.map Grid.ofRows
private theorem box17503_5_gram415_run0_eq : (box17503_5_gram413_right.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a89781a081908140818031)) = box17503_5_gram415_run0 := by decide +kernel

private def box17503_5_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram415_run0.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a042a0))).map Grid.toRows)
private def box17503_5_gram415_run8 : Option (Grid 11) := box17503_5_gram415_run8Rows.map Grid.ofRows
private theorem box17503_5_gram415_run8_eq : (box17503_5_gram415_run0.bind (run row17503Orientation.signs 8 0xa9209076a28592a49084605242814081804184a082a042a0)) = box17503_5_gram415_run8 := by decide +kernel

private def box17503_5_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram415_run8.bind (run row17503Orientation.signs 4 0xa9209076a28592a4))).map Grid.toRows)
private def box17503_5_gram415_run16 : Option (Grid 11) := box17503_5_gram415_run16Rows.map Grid.ofRows
private theorem box17503_5_gram415_run16_eq : (box17503_5_gram415_run8.bind (run row17503Orientation.signs 4 0xa9209076a28592a4)) = box17503_5_gram415_run16 := by decide +kernel

private theorem box17503_5_gram415_run : box17503_5_gram413_right.bind (run row17503Orientation.signs 20 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a89781a081908140818031) = box17503_5_gram415_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a89781a081908140818031 box17503_5_gram415_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa9209076a28592a49084605242814081804184a082a042a0 box17503_5_gram415_run8_eq (box17503_5_gram415_run16_eq))

def box17503_5_gram415 : Tree 11 := .close 20 0xa9209076a28592a49084605242814081804184a082a042a0a980218050a89781a081908140818031
private theorem box17503_5_gram415_checked : box17503_5_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram413_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram415_run (by decide +kernel)

def box17503_5_gram413 : Tree 11 := .split 8 0x431091a484314031a980431082a5a285 1 8 (23704802140143) box17503_5_gram414 box17503_5_gram415
private theorem box17503_5_gram413_checked : box17503_5_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram412_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram413_run box17503_5_gram413_left_eq box17503_5_gram413_right_eq box17503_5_gram414_checked box17503_5_gram415_checked

private def box17503_5_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram412_right.bind (run row17503Orientation.signs 8 0x4098907670a4748360529781438140818041843184a081a0431050a880a140a1a081))).map Grid.toRows)
private def box17503_5_gram416_run0 : Option (Grid 11) := box17503_5_gram416_run0Rows.map Grid.ofRows
private theorem box17503_5_gram416_run0_eq : (box17503_5_gram412_right.bind (run row17503Orientation.signs 8 0x4098907670a4748360529781438140818041843184a081a0431050a880a140a1a081)) = box17503_5_gram416_run0 := by decide +kernel

private def box17503_5_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram416_run0.bind (run row17503Orientation.signs 8 0x4098907670a4748360529781438140818041))).map Grid.toRows)
private def box17503_5_gram416_run8 : Option (Grid 11) := box17503_5_gram416_run8Rows.map Grid.ofRows
private theorem box17503_5_gram416_run8_eq : (box17503_5_gram416_run0.bind (run row17503Orientation.signs 8 0x4098907670a4748360529781438140818041)) = box17503_5_gram416_run8 := by decide +kernel

private def box17503_5_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram416_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_5_gram416_run16 : Option (Grid 11) := box17503_5_gram416_run16Rows.map Grid.ofRows
private theorem box17503_5_gram416_run16_eq : (box17503_5_gram416_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_5_gram416_run16 := by decide +kernel

private theorem box17503_5_gram416_run : box17503_5_gram412_right.bind (run row17503Orientation.signs 17 0x4098907670a4748360529781438140818041843184a081a0431050a880a140a1a081) = box17503_5_gram416_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4098907670a4748360529781438140818041843184a081a0431050a880a140a1a081 box17503_5_gram416_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4098907670a4748360529781438140818041 box17503_5_gram416_run8_eq (box17503_5_gram416_run16_eq))

def box17503_5_gram416 : Tree 11 := .close 17 0x4098907670a4748360529781438140818041843184a081a0431050a880a140a1a081
private theorem box17503_5_gram416_checked : box17503_5_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram412_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram416_run (by decide +kernel)

def box17503_5_gram412 : Tree 11 := .split 3 0x904191a4a071 8 10 (-120189499548354) box17503_5_gram413 box17503_5_gram416
private theorem box17503_5_gram412_checked : box17503_5_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram411_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram412_run box17503_5_gram412_left_eq box17503_5_gram412_right_eq box17503_5_gram413_checked box17503_5_gram416_checked

private def box17503_5_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram411_right.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310904191a4a071a041))).map Grid.toRows)
private def box17503_5_gram417_run0 : Option (Grid 11) := box17503_5_gram417_run0Rows.map Grid.ofRows
private theorem box17503_5_gram417_run0_eq : (box17503_5_gram411_right.bind (run row17503Orientation.signs 8 0x904191a440818431a9804310904191a4a071a041)) = box17503_5_gram417_run0 := by decide +kernel

private def box17503_5_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram417_run0.bind (run row17503Orientation.signs 2 0x904191a4))).map Grid.toRows)
private def box17503_5_gram417_run8 : Option (Grid 11) := box17503_5_gram417_run8Rows.map Grid.ofRows
private theorem box17503_5_gram417_run8_eq : (box17503_5_gram417_run0.bind (run row17503Orientation.signs 2 0x904191a4)) = box17503_5_gram417_run8 := by decide +kernel

private theorem box17503_5_gram417_run : box17503_5_gram411_right.bind (run row17503Orientation.signs 10 0x904191a440818431a9804310904191a4a071a041) = box17503_5_gram417_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904191a440818431a9804310904191a4a071a041 box17503_5_gram417_run0_eq (box17503_5_gram417_run8_eq)

private def box17503_5_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram417_run8 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram417_left : Option (Grid 11) := box17503_5_gram417_leftRows.map Grid.ofRows
private theorem box17503_5_gram417_left_eq : splitChild? row17503Orientation.signs box17503_5_gram417_run8 0 0 8 10 (-120189499548354) false = box17503_5_gram417_left := by decide +kernel

private def box17503_5_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram417_run8 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram417_right : Option (Grid 11) := box17503_5_gram417_rightRows.map Grid.ofRows
private theorem box17503_5_gram417_right_eq : splitChild? row17503Orientation.signs box17503_5_gram417_run8 0 0 8 10 (-120189499548354) true = box17503_5_gram417_right := by decide +kernel

private def box17503_5_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram417_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_5_gram418_run0 : Option (Grid 11) := box17503_5_gram418_run0Rows.map Grid.ofRows
private theorem box17503_5_gram418_run0_eq : (box17503_5_gram417_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_5_gram418_run0 := by decide +kernel

private theorem box17503_5_gram418_run : box17503_5_gram417_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_5_gram418_run0 :=
  box17503_5_gram418_run0_eq

private def box17503_5_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram418_run0 0 0 1 8 (23704802140143) false).map Grid.toRows)
private def box17503_5_gram418_left : Option (Grid 11) := box17503_5_gram418_leftRows.map Grid.ofRows
private theorem box17503_5_gram418_left_eq : splitChild? row17503Orientation.signs box17503_5_gram418_run0 0 0 1 8 (23704802140143) false = box17503_5_gram418_left := by decide +kernel

private def box17503_5_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram418_run0 0 0 1 8 (23704802140143) true).map Grid.toRows)
private def box17503_5_gram418_right : Option (Grid 11) := box17503_5_gram418_rightRows.map Grid.ofRows
private theorem box17503_5_gram418_right_eq : splitChild? row17503Orientation.signs box17503_5_gram418_run0 0 0 1 8 (23704802140143) true = box17503_5_gram418_right := by decide +kernel

private def box17503_5_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram418_left.bind (run row17503Orientation.signs 4 0x1083804184a0a081))).map Grid.toRows)
private def box17503_5_gram419_run0 : Option (Grid 11) := box17503_5_gram419_run0Rows.map Grid.ofRows
private theorem box17503_5_gram419_run0_eq : (box17503_5_gram418_left.bind (run row17503Orientation.signs 4 0x1083804184a0a081)) = box17503_5_gram419_run0 := by decide +kernel

private theorem box17503_5_gram419_run : box17503_5_gram418_left.bind (run row17503Orientation.signs 4 0x1083804184a0a081) = box17503_5_gram419_run0 :=
  box17503_5_gram419_run0_eq

def box17503_5_gram419 : Tree 11 := .close 4 0x1083804184a0a081
private theorem box17503_5_gram419_checked : box17503_5_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram418_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram419_run (by decide +kernel)

private def box17503_5_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram418_right.bind (run row17503Orientation.signs 8 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a042a0a98050a8a0819081408180312180))).map Grid.toRows)
private def box17503_5_gram420_run0 : Option (Grid 11) := box17503_5_gram420_run0Rows.map Grid.ofRows
private theorem box17503_5_gram420_run0_eq : (box17503_5_gram418_right.bind (run row17503Orientation.signs 8 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a042a0a98050a8a0819081408180312180)) = box17503_5_gram420_run0 := by decide +kernel

private def box17503_5_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram420_run0.bind (run row17503Orientation.signs 8 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a0))).map Grid.toRows)
private def box17503_5_gram420_run8 : Option (Grid 11) := box17503_5_gram420_run8Rows.map Grid.ofRows
private theorem box17503_5_gram420_run8_eq : (box17503_5_gram420_run0.bind (run row17503Orientation.signs 8 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a0)) = box17503_5_gram420_run8 := by decide +kernel

private def box17503_5_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram420_run8.bind (run row17503Orientation.signs 8 0x609490a2928190814081843164802180a94043109076a28592a4))).map Grid.toRows)
private def box17503_5_gram420_run16 : Option (Grid 11) := box17503_5_gram420_run16Rows.map Grid.ofRows
private theorem box17503_5_gram420_run16_eq : (box17503_5_gram420_run8.bind (run row17503Orientation.signs 8 0x609490a2928190814081843164802180a94043109076a28592a4)) = box17503_5_gram420_run16 := by decide +kernel

private def box17503_5_gram420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram420_run16.bind (run row17503Orientation.signs 5 0x609490a2928190814081))).map Grid.toRows)
private def box17503_5_gram420_run24 : Option (Grid 11) := box17503_5_gram420_run24Rows.map Grid.ofRows
private theorem box17503_5_gram420_run24_eq : (box17503_5_gram420_run16.bind (run row17503Orientation.signs 5 0x609490a2928190814081)) = box17503_5_gram420_run24 := by decide +kernel

private theorem box17503_5_gram420_run : box17503_5_gram418_right.bind (run row17503Orientation.signs 29 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a042a0a98050a8a0819081408180312180) = box17503_5_gram420_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a042a0a98050a8a0819081408180312180 box17503_5_gram420_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a0 box17503_5_gram420_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x609490a2928190814081843164802180a94043109076a28592a4 box17503_5_gram420_run16_eq (box17503_5_gram420_run24_eq)))

def box17503_5_gram420 : Tree 11 := .close 29 0x609490a2928190814081843164802180a94043109076a28592a491a46052978142814081867184a082a042a0a98050a8a0819081408180312180
private theorem box17503_5_gram420_checked : box17503_5_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram418_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram420_run (by decide +kernel)

def box17503_5_gram418 : Tree 11 := .split 2 0x82a5a285 1 8 (23704802140143) box17503_5_gram419 box17503_5_gram420
private theorem box17503_5_gram418_checked : box17503_5_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram417_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram418_run box17503_5_gram418_left_eq box17503_5_gram418_right_eq box17503_5_gram419_checked box17503_5_gram420_checked

private def box17503_5_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram417_right.bind (run row17503Orientation.signs 8 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250a310431053a850a840a19781a381a081))).map Grid.toRows)
private def box17503_5_gram421_run0 : Option (Grid 11) := box17503_5_gram421_run0Rows.map Grid.ofRows
private theorem box17503_5_gram421_run0_eq : (box17503_5_gram417_right.bind (run row17503Orientation.signs 8 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250a310431053a850a840a19781a381a081)) = box17503_5_gram421_run0 := by decide +kernel

private def box17503_5_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram421_run0.bind (run row17503Orientation.signs 8 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250))).map Grid.toRows)
private def box17503_5_gram421_run8 : Option (Grid 11) := box17503_5_gram421_run8Rows.map Grid.ofRows
private theorem box17503_5_gram421_run8_eq : (box17503_5_gram421_run0.bind (run row17503Orientation.signs 8 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250)) = box17503_5_gram421_run8 := by decide +kernel

private def box17503_5_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram421_run8.bind (run row17503Orientation.signs 8 0x829192a021a0a9409076a2859184908482a3a253))).map Grid.toRows)
private def box17503_5_gram421_run16 : Option (Grid 11) := box17503_5_gram421_run16Rows.map Grid.ofRows
private theorem box17503_5_gram421_run16_eq : (box17503_5_gram421_run8.bind (run row17503Orientation.signs 8 0x829192a021a0a9409076a2859184908482a3a253)) = box17503_5_gram421_run16 := by decide +kernel

private def box17503_5_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram421_run16.bind (run row17503Orientation.signs 2 0x829192a0))).map Grid.toRows)
private def box17503_5_gram421_run24 : Option (Grid 11) := box17503_5_gram421_run24Rows.map Grid.ofRows
private theorem box17503_5_gram421_run24_eq : (box17503_5_gram421_run16.bind (run row17503Orientation.signs 2 0x829192a0)) = box17503_5_gram421_run24 := by decide +kernel

private theorem box17503_5_gram421_run : box17503_5_gram417_right.bind (run row17503Orientation.signs 26 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250a310431053a850a840a19781a381a081) = box17503_5_gram421_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250a310431053a850a840a19781a381a081 box17503_5_gram421_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250 box17503_5_gram421_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x829192a021a0a9409076a2859184908482a3a253 box17503_5_gram421_run16_eq (box17503_5_gram421_run24_eq)))

def box17503_5_gram421 : Tree 11 := .close 26 0x829192a021a0a9409076a2859184908482a3a253605240818041843184a032a0a980a250a310431053a850a840a19781a381a081
private theorem box17503_5_gram421_checked : box17503_5_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram417_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram421_run (by decide +kernel)

def box17503_5_gram417 : Tree 11 := .split 10 0x904191a440818431a9804310904191a4a071a041 8 10 (-120189499548354) box17503_5_gram418 box17503_5_gram421
private theorem box17503_5_gram417_checked : box17503_5_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram411_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram417_run box17503_5_gram417_left_eq box17503_5_gram417_right_eq box17503_5_gram418_checked box17503_5_gram421_checked

def box17503_5_gram411 : Tree 11 := .split 6 0x403143104031438170818731 1 10 (171261116067000) box17503_5_gram412 box17503_5_gram417
theorem box17503_5_gram411_checked : box17503_5_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram410_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram411_run box17503_5_gram411_left_eq box17503_5_gram411_right_eq box17503_5_gram412_checked box17503_5_gram417_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
