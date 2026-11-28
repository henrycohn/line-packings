module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram574_run : box17503_1_gram542_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram542_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram542_right

private def box17503_1_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram542_right 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram574_left : Option (Grid 11) := box17503_1_gram574_leftRows.map Grid.ofRows
private theorem box17503_1_gram574_left_eq : splitChild? row17503Orientation.signs box17503_1_gram542_right 0 0 8 10 (-117323378788146) false = box17503_1_gram574_left := by decide +kernel

private def box17503_1_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram542_right 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram574_right : Option (Grid 11) := box17503_1_gram574_rightRows.map Grid.ofRows
private theorem box17503_1_gram574_right_eq : splitChild? row17503Orientation.signs box17503_1_gram542_right 0 0 8 10 (-117323378788146) true = box17503_1_gram574_right := by decide +kernel

private def box17503_1_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram574_left.bind (run row17503Orientation.signs 8 0x54a354a153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1))).map Grid.toRows)
private def box17503_1_gram575_run0 : Option (Grid 11) := box17503_1_gram575_run0Rows.map Grid.ofRows
private theorem box17503_1_gram575_run0_eq : (box17503_1_gram574_left.bind (run row17503Orientation.signs 8 0x54a354a153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1)) = box17503_1_gram575_run0 := by decide +kernel

private def box17503_1_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram575_run0.bind (run row17503Orientation.signs 8 0x54a354a153a891a451a454a14381a371a941))).map Grid.toRows)
private def box17503_1_gram575_run8 : Option (Grid 11) := box17503_1_gram575_run8Rows.map Grid.ofRows
private theorem box17503_1_gram575_run8_eq : (box17503_1_gram575_run0.bind (run row17503Orientation.signs 8 0x54a354a153a891a451a454a14381a371a941)) = box17503_1_gram575_run8 := by decide +kernel

private def box17503_1_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram575_run8.bind (run row17503Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box17503_1_gram575_run16 : Option (Grid 11) := box17503_1_gram575_run16Rows.map Grid.ofRows
private theorem box17503_1_gram575_run16_eq : (box17503_1_gram575_run8.bind (run row17503Orientation.signs 1 0x54a3)) = box17503_1_gram575_run16 := by decide +kernel

private theorem box17503_1_gram575_run : box17503_1_gram574_left.bind (run row17503Orientation.signs 17 0x54a354a153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1) = box17503_1_gram575_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x54a354a153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1 box17503_1_gram575_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x54a354a153a891a451a454a14381a371a941 box17503_1_gram575_run8_eq (box17503_1_gram575_run16_eq))

private def box17503_1_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram575_run16 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram575_left : Option (Grid 11) := box17503_1_gram575_leftRows.map Grid.ofRows
private theorem box17503_1_gram575_left_eq : splitChild? row17503Orientation.signs box17503_1_gram575_run16 0 0 1 8 (119903842321146) false = box17503_1_gram575_left := by decide +kernel

private def box17503_1_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram575_run16 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram575_right : Option (Grid 11) := box17503_1_gram575_rightRows.map Grid.ofRows
private theorem box17503_1_gram575_right_eq : splitChild? row17503Orientation.signs box17503_1_gram575_run16 0 0 1 8 (119903842321146) true = box17503_1_gram575_right := by decide +kernel

private def box17503_1_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram575_left.bind (run row17503Orientation.signs 8 0x938191a4a981425191a85198a98591a495a354a36052a9819381438150a891a4504384a1a981a08140818031))).map Grid.toRows)
private def box17503_1_gram576_run0 : Option (Grid 11) := box17503_1_gram576_run0Rows.map Grid.ofRows
private theorem box17503_1_gram576_run0_eq : (box17503_1_gram575_left.bind (run row17503Orientation.signs 8 0x938191a4a981425191a85198a98591a495a354a36052a9819381438150a891a4504384a1a981a08140818031)) = box17503_1_gram576_run0 := by decide +kernel

private def box17503_1_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram576_run0.bind (run row17503Orientation.signs 8 0x938191a4a981425191a85198a98591a495a354a36052a98193814381))).map Grid.toRows)
private def box17503_1_gram576_run8 : Option (Grid 11) := box17503_1_gram576_run8Rows.map Grid.ofRows
private theorem box17503_1_gram576_run8_eq : (box17503_1_gram576_run0.bind (run row17503Orientation.signs 8 0x938191a4a981425191a85198a98591a495a354a36052a98193814381)) = box17503_1_gram576_run8 := by decide +kernel

private def box17503_1_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram576_run8.bind (run row17503Orientation.signs 6 0x938191a4a981425191a85198))).map Grid.toRows)
private def box17503_1_gram576_run16 : Option (Grid 11) := box17503_1_gram576_run16Rows.map Grid.ofRows
private theorem box17503_1_gram576_run16_eq : (box17503_1_gram576_run8.bind (run row17503Orientation.signs 6 0x938191a4a981425191a85198)) = box17503_1_gram576_run16 := by decide +kernel

private theorem box17503_1_gram576_run : box17503_1_gram575_left.bind (run row17503Orientation.signs 22 0x938191a4a981425191a85198a98591a495a354a36052a9819381438150a891a4504384a1a981a08140818031) = box17503_1_gram576_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x938191a4a981425191a85198a98591a495a354a36052a9819381438150a891a4504384a1a981a08140818031 box17503_1_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x938191a4a981425191a85198a98591a495a354a36052a98193814381 box17503_1_gram576_run8_eq (box17503_1_gram576_run16_eq))

private def box17503_1_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram576_run16 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram576_left : Option (Grid 11) := box17503_1_gram576_leftRows.map Grid.ofRows
private theorem box17503_1_gram576_left_eq : splitChild? row17503Orientation.signs box17503_1_gram576_run16 0 0 1 10 (182118449849976) false = box17503_1_gram576_left := by decide +kernel

private def box17503_1_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram576_run16 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram576_right : Option (Grid 11) := box17503_1_gram576_rightRows.map Grid.ofRows
private theorem box17503_1_gram576_right_eq : splitChild? row17503Orientation.signs box17503_1_gram576_run16 0 0 1 10 (182118449849976) true = box17503_1_gram576_right := by decide +kernel

private def box17503_1_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram576_left.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a495a3718387a184a154a140a1a371a941))).map Grid.toRows)
private def box17503_1_gram577_run0 : Option (Grid 11) := box17503_1_gram577_run0Rows.map Grid.ofRows
private theorem box17503_1_gram577_run0_eq : (box17503_1_gram576_left.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a495a3718387a184a154a140a1a371a941)) = box17503_1_gram577_run0 := by decide +kernel

private def box17503_1_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram577_run0.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a4))).map Grid.toRows)
private def box17503_1_gram577_run8 : Option (Grid 11) := box17503_1_gram577_run8Rows.map Grid.ofRows
private theorem box17503_1_gram577_run8_eq : (box17503_1_gram577_run0.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a4)) = box17503_1_gram577_run8 := by decide +kernel

private def box17503_1_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram577_run8.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3))).map Grid.toRows)
private def box17503_1_gram577_run16 : Option (Grid 11) := box17503_1_gram577_run16Rows.map Grid.ofRows
private theorem box17503_1_gram577_run16_eq : (box17503_1_gram577_run8.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3)) = box17503_1_gram577_run16 := by decide +kernel

private def box17503_1_gram577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram577_run16.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a86052))).map Grid.toRows)
private def box17503_1_gram577_run24 : Option (Grid 11) := box17503_1_gram577_run24Rows.map Grid.ofRows
private theorem box17503_1_gram577_run24_eq : (box17503_1_gram577_run16.bind (run row17503Orientation.signs 8 0x8291928121808240429691a49271a941923164802180214091a86052)) = box17503_1_gram577_run24 := by decide +kernel

private def box17503_1_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram577_run24.bind (run row17503Orientation.signs 6 0x8291928121808240429691a4))).map Grid.toRows)
private def box17503_1_gram577_run32 : Option (Grid 11) := box17503_1_gram577_run32Rows.map Grid.ofRows
private theorem box17503_1_gram577_run32_eq : (box17503_1_gram577_run24.bind (run row17503Orientation.signs 6 0x8291928121808240429691a4)) = box17503_1_gram577_run32 := by decide +kernel

private theorem box17503_1_gram577_run : box17503_1_gram576_left.bind (run row17503Orientation.signs 38 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a495a3718387a184a154a140a1a371a941) = box17503_1_gram577_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a495a3718387a184a154a140a1a371a941 box17503_1_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a4 box17503_1_gram577_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3 box17503_1_gram577_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8291928121808240429691a49271a941923164802180214091a86052 box17503_1_gram577_run24_eq (box17503_1_gram577_run32_eq))))

def box17503_1_gram577 : Tree 11 := .close 38 0x8291928121808240429691a49271a941923164802180214091a860528491978186714280a98591a4619495a3425350434381a94153a891a8a98591a495a3718387a184a154a140a1a371a941
private theorem box17503_1_gram577_checked : box17503_1_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram576_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram577_run (by decide +kernel)

private def box17503_1_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram576_right.bind (run row17503Orientation.signs 8 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a371838673a25387a184a140a1a981a371))).map Grid.toRows)
private def box17503_1_gram578_run0 : Option (Grid 11) := box17503_1_gram578_run0Rows.map Grid.ofRows
private theorem box17503_1_gram578_run0_eq : (box17503_1_gram576_right.bind (run row17503Orientation.signs 8 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a371838673a25387a184a140a1a981a371)) = box17503_1_gram578_run0 := by decide +kernel

private def box17503_1_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram578_run0.bind (run row17503Orientation.signs 8 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a3))).map Grid.toRows)
private def box17503_1_gram578_run8 : Option (Grid 11) := box17503_1_gram578_run8Rows.map Grid.ofRows
private theorem box17503_1_gram578_run8_eq : (box17503_1_gram578_run0.bind (run row17503Orientation.signs 8 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a3)) = box17503_1_gram578_run8 := by decide +kernel

private def box17503_1_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram578_run8.bind (run row17503Orientation.signs 7 0x7291978172612130612032a991a8))).map Grid.toRows)
private def box17503_1_gram578_run16 : Option (Grid 11) := box17503_1_gram578_run16Rows.map Grid.ofRows
private theorem box17503_1_gram578_run16_eq : (box17503_1_gram578_run8.bind (run row17503Orientation.signs 7 0x7291978172612130612032a991a8)) = box17503_1_gram578_run16 := by decide +kernel

private theorem box17503_1_gram578_run : box17503_1_gram576_right.bind (run row17503Orientation.signs 23 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a371838673a25387a184a140a1a981a371) = box17503_1_gram578_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a371838673a25387a184a140a1a981a371 box17503_1_gram578_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a3 box17503_1_gram578_run8_eq (box17503_1_gram578_run16_eq))

def box17503_1_gram578 : Tree 11 := .close 23 0x7291978172612130612032a991a8619886a77296a98591a4608495a392a371838673a25387a184a140a1a981a371
private theorem box17503_1_gram578_checked : box17503_1_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram576_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram578_run (by decide +kernel)

def box17503_1_gram576 : Tree 11 := .split 22 0x938191a4a981425191a85198a98591a495a354a36052a9819381438150a891a4504384a1a981a08140818031 1 10 (182118449849976) box17503_1_gram577 box17503_1_gram578
private theorem box17503_1_gram576_checked : box17503_1_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram575_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram576_run box17503_1_gram576_left_eq box17503_1_gram576_right_eq box17503_1_gram577_checked box17503_1_gram578_checked

private def box17503_1_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram575_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381))).map Grid.toRows)
private def box17503_1_gram579_run0 : Option (Grid 11) := box17503_1_gram579_run0Rows.map Grid.ofRows
private theorem box17503_1_gram579_run0_eq : (box17503_1_gram575_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381)) = box17503_1_gram579_run0 := by decide +kernel

private theorem box17503_1_gram579_run : box17503_1_gram575_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381) = box17503_1_gram579_run0 :=
  box17503_1_gram579_run0_eq

def box17503_1_gram579 : Tree 11 := .close 6 0xa19491a8a98595a3a9819381
private theorem box17503_1_gram579_checked : box17503_1_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram575_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram579_run (by decide +kernel)

def box17503_1_gram575 : Tree 11 := .split 17 0x54a354a153a891a451a454a14381a371a94191a851a882a5a28551a4718387a184a1 1 8 (119903842321146) box17503_1_gram576 box17503_1_gram579
private theorem box17503_1_gram575_checked : box17503_1_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram574_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram575_run box17503_1_gram575_left_eq box17503_1_gram575_right_eq box17503_1_gram576_checked box17503_1_gram579_checked

private def box17503_1_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram574_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_1_gram580_run0 : Option (Grid 11) := box17503_1_gram580_run0Rows.map Grid.ofRows
private theorem box17503_1_gram580_run0_eq : (box17503_1_gram574_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_1_gram580_run0 := by decide +kernel

private theorem box17503_1_gram580_run : box17503_1_gram574_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_1_gram580_run0 :=
  box17503_1_gram580_run0_eq

private def box17503_1_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram580_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram580_left : Option (Grid 11) := box17503_1_gram580_leftRows.map Grid.ofRows
private theorem box17503_1_gram580_left_eq : splitChild? row17503Orientation.signs box17503_1_gram580_run0 0 0 1 8 (119903842321146) false = box17503_1_gram580_left := by decide +kernel

private def box17503_1_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram580_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram580_right : Option (Grid 11) := box17503_1_gram580_rightRows.map Grid.ofRows
private theorem box17503_1_gram580_right_eq : splitChild? row17503Orientation.signs box17503_1_gram580_run0 0 0 1 8 (119903842321146) true = box17503_1_gram580_right := by decide +kernel

private def box17503_1_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram580_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98191a4a9818031))).map Grid.toRows)
private def box17503_1_gram581_run0 : Option (Grid 11) := box17503_1_gram581_run0Rows.map Grid.ofRows
private theorem box17503_1_gram581_run0_eq : (box17503_1_gram580_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98191a4a9818031)) = box17503_1_gram581_run0 := by decide +kernel

private theorem box17503_1_gram581_run : box17503_1_gram580_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98191a4a9818031) = box17503_1_gram581_run0 :=
  box17503_1_gram581_run0_eq

private def box17503_1_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram581_run0 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram581_left : Option (Grid 11) := box17503_1_gram581_leftRows.map Grid.ofRows
private theorem box17503_1_gram581_left_eq : splitChild? row17503Orientation.signs box17503_1_gram581_run0 0 0 1 10 (182118449849976) false = box17503_1_gram581_left := by decide +kernel

private def box17503_1_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram581_run0 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram581_right : Option (Grid 11) := box17503_1_gram581_rightRows.map Grid.ofRows
private theorem box17503_1_gram581_right_eq : splitChild? row17503Orientation.signs box17503_1_gram581_run0 0 0 1 10 (182118449849976) true = box17503_1_gram581_right := by decide +kernel

private def box17503_1_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram581_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a9814381408153a851a891a451a484a1a981a381))).map Grid.toRows)
private def box17503_1_gram582_run0 : Option (Grid 11) := box17503_1_gram582_run0Rows.map Grid.ofRows
private theorem box17503_1_gram582_run0_eq : (box17503_1_gram581_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a9814381408153a851a891a451a484a1a981a381)) = box17503_1_gram582_run0 := by decide +kernel

private def box17503_1_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram582_run0.bind (run row17503Orientation.signs 5 0x91a4504354a1a9814381))).map Grid.toRows)
private def box17503_1_gram582_run8 : Option (Grid 11) := box17503_1_gram582_run8Rows.map Grid.ofRows
private theorem box17503_1_gram582_run8_eq : (box17503_1_gram582_run0.bind (run row17503Orientation.signs 5 0x91a4504354a1a9814381)) = box17503_1_gram582_run8 := by decide +kernel

private theorem box17503_1_gram582_run : box17503_1_gram581_left.bind (run row17503Orientation.signs 13 0x91a4504354a1a9814381408153a851a891a451a484a1a981a381) = box17503_1_gram582_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4504354a1a9814381408153a851a891a451a484a1a981a381 box17503_1_gram582_run0_eq (box17503_1_gram582_run8_eq)

private def box17503_1_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram582_run8 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram582_left : Option (Grid 11) := box17503_1_gram582_leftRows.map Grid.ofRows
private theorem box17503_1_gram582_left_eq : splitChild? row17503Orientation.signs box17503_1_gram582_run8 0 0 8 10 (-104364364575780) false = box17503_1_gram582_left := by decide +kernel

private def box17503_1_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram582_run8 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram582_right : Option (Grid 11) := box17503_1_gram582_rightRows.map Grid.ofRows
private theorem box17503_1_gram582_right_eq : splitChild? row17503Orientation.signs box17503_1_gram582_run8 0 0 8 10 (-104364364575780) true = box17503_1_gram582_right := by decide +kernel

private def box17503_1_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram582_left.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081))).map Grid.toRows)
private def box17503_1_gram583_run0 : Option (Grid 11) := box17503_1_gram583_run0Rows.map Grid.ofRows
private theorem box17503_1_gram583_run0_eq : (box17503_1_gram582_left.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081)) = box17503_1_gram583_run0 := by decide +kernel

private def box17503_1_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram583_run0.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a8))).map Grid.toRows)
private def box17503_1_gram583_run8 : Option (Grid 11) := box17503_1_gram583_run8Rows.map Grid.ofRows
private theorem box17503_1_gram583_run8_eq : (box17503_1_gram583_run0.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a8)) = box17503_1_gram583_run8 := by decide +kernel

private def box17503_1_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram583_run8.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543))).map Grid.toRows)
private def box17503_1_gram583_run16 : Option (Grid 11) := box17503_1_gram583_run16Rows.map Grid.ofRows
private theorem box17503_1_gram583_run16_eq : (box17503_1_gram583_run8.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543)) = box17503_1_gram583_run16 := by decide +kernel

private def box17503_1_gram583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram583_run16.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a985))).map Grid.toRows)
private def box17503_1_gram583_run24 : Option (Grid 11) := box17503_1_gram583_run24Rows.map Grid.ofRows
private theorem box17503_1_gram583_run24_eq : (box17503_1_gram583_run16.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a985)) = box17503_1_gram583_run24 := by decide +kernel

private def box17503_1_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram583_run24.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a9819381))).map Grid.toRows)
private def box17503_1_gram583_run32 : Option (Grid 11) := box17503_1_gram583_run32Rows.map Grid.ofRows
private theorem box17503_1_gram583_run32_eq : (box17503_1_gram583_run24.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a9819381)) = box17503_1_gram583_run32 := by decide +kernel

private def box17503_1_gram583_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram583_run32.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081))).map Grid.toRows)
private def box17503_1_gram583_run40 : Option (Grid 11) := box17503_1_gram583_run40Rows.map Grid.ofRows
private theorem box17503_1_gram583_run40_eq : (box17503_1_gram583_run32.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081)) = box17503_1_gram583_run40 := by decide +kernel

private def box17503_1_gram583_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram583_run40.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098))).map Grid.toRows)
private def box17503_1_gram583_run48 : Option (Grid 11) := box17503_1_gram583_run48Rows.map Grid.ofRows
private theorem box17503_1_gram583_run48_eq : (box17503_1_gram583_run40.bind (run row17503Orientation.signs 8 0x9052923190319180215095a893a850a85198a098)) = box17503_1_gram583_run48 := by decide +kernel

private def box17503_1_gram583_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram583_run48.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_1_gram583_run56 : Option (Grid 11) := box17503_1_gram583_run56Rows.map Grid.ofRows
private theorem box17503_1_gram583_run56_eq : (box17503_1_gram583_run48.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_1_gram583_run56 := by decide +kernel

private theorem box17503_1_gram583_run : box17503_1_gram582_left.bind (run row17503Orientation.signs 58 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081) = box17503_1_gram583_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081 box17503_1_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a8 box17503_1_gram583_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543 box17503_1_gram583_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a985 box17503_1_gram583_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a9819381 box17503_1_gram583_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081 box17503_1_gram583_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x9052923190319180215095a893a850a85198a098 box17503_1_gram583_run48_eq (box17503_1_gram583_run56_eq)))))))

def box17503_1_gram583 : Tree 11 := .close 58 0x9052923190319180215095a893a850a85198a098a98591a4905292a1a391a98193819081903195a891a8a98591a495a3a981938191a8a98591a495a3a981938191a8a98591a49543a981938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081
private theorem box17503_1_gram583_checked : box17503_1_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram582_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram583_run (by decide +kernel)

private def box17503_1_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram582_right.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a19381438153a891a851a850a851a454a384a1a381))).map Grid.toRows)
private def box17503_1_gram584_run0 : Option (Grid 11) := box17503_1_gram584_run0Rows.map Grid.ofRows
private theorem box17503_1_gram584_run0_eq : (box17503_1_gram582_right.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a19381438153a891a851a850a851a454a384a1a381)) = box17503_1_gram584_run0 := by decide +kernel

private def box17503_1_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram584_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a193814381))).map Grid.toRows)
private def box17503_1_gram584_run8 : Option (Grid 11) := box17503_1_gram584_run8Rows.map Grid.ofRows
private theorem box17503_1_gram584_run8_eq : (box17503_1_gram584_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a193814381)) = box17503_1_gram584_run8 := by decide +kernel

private def box17503_1_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram584_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985))).map Grid.toRows)
private def box17503_1_gram584_run16 : Option (Grid 11) := box17503_1_gram584_run16Rows.map Grid.ofRows
private theorem box17503_1_gram584_run16_eq : (box17503_1_gram584_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985)) = box17503_1_gram584_run16 := by decide +kernel

private def box17503_1_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram584_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543))).map Grid.toRows)
private def box17503_1_gram584_run24 : Option (Grid 11) := box17503_1_gram584_run24Rows.map Grid.ofRows
private theorem box17503_1_gram584_run24_eq : (box17503_1_gram584_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543)) = box17503_1_gram584_run24 := by decide +kernel

private def box17503_1_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram584_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a985))).map Grid.toRows)
private def box17503_1_gram584_run32 : Option (Grid 11) := box17503_1_gram584_run32Rows.map Grid.ofRows
private theorem box17503_1_gram584_run32_eq : (box17503_1_gram584_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a985)) = box17503_1_gram584_run32 := by decide +kernel

private def box17503_1_gram584_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram584_run32.bind (run row17503Orientation.signs 7 0x9130931091a49052938190819231))).map Grid.toRows)
private def box17503_1_gram584_run40 : Option (Grid 11) := box17503_1_gram584_run40Rows.map Grid.ofRows
private theorem box17503_1_gram584_run40_eq : (box17503_1_gram584_run32.bind (run row17503Orientation.signs 7 0x9130931091a49052938190819231)) = box17503_1_gram584_run40 := by decide +kernel

private theorem box17503_1_gram584_run : box17503_1_gram582_right.bind (run row17503Orientation.signs 47 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a19381438153a891a851a850a851a454a384a1a381) = box17503_1_gram584_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a19381438153a891a851a850a851a454a384a1a381 box17503_1_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a193814381 box17503_1_gram584_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985 box17503_1_gram584_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543 box17503_1_gram584_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a985 box17503_1_gram584_run32_eq (box17503_1_gram584_run40_eq)))))

def box17503_1_gram584 : Tree 11 := .close 47 0x9130931091a4905293819081923195a891a8a98591a4a981938195a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a8a985954354a1903151a851a454a19381438153a891a851a850a851a454a384a1a381
private theorem box17503_1_gram584_checked : box17503_1_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram582_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram584_run (by decide +kernel)

def box17503_1_gram582 : Tree 11 := .split 13 0x91a4504354a1a9814381408153a851a891a451a484a1a981a381 8 10 (-104364364575780) box17503_1_gram583 box17503_1_gram584
private theorem box17503_1_gram582_checked : box17503_1_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram581_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram582_run box17503_1_gram582_left_eq box17503_1_gram582_right_eq box17503_1_gram583_checked box17503_1_gram584_checked

private def box17503_1_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram581_right.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a081))).map Grid.toRows)
private def box17503_1_gram585_run0 : Option (Grid 11) := box17503_1_gram585_run0Rows.map Grid.ofRows
private theorem box17503_1_gram585_run0_eq : (box17503_1_gram581_right.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a081)) = box17503_1_gram585_run0 := by decide +kernel

private def box17503_1_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram585_run0.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a4))).map Grid.toRows)
private def box17503_1_gram585_run8 : Option (Grid 11) := box17503_1_gram585_run8Rows.map Grid.ofRows
private theorem box17503_1_gram585_run8_eq : (box17503_1_gram585_run0.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a4)) = box17503_1_gram585_run8 := by decide +kernel

private def box17503_1_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram585_run8.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a9435043))).map Grid.toRows)
private def box17503_1_gram585_run16 : Option (Grid 11) := box17503_1_gram585_run16Rows.map Grid.ofRows
private theorem box17503_1_gram585_run16_eq : (box17503_1_gram585_run8.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a9435043)) = box17503_1_gram585_run16 := by decide +kernel

private def box17503_1_gram585_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram585_run16.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a94360529381))).map Grid.toRows)
private def box17503_1_gram585_run24 : Option (Grid 11) := box17503_1_gram585_run24Rows.map Grid.ofRows
private theorem box17503_1_gram585_run24_eq : (box17503_1_gram585_run16.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a94360529381)) = box17503_1_gram585_run24 := by decide +kernel

private def box17503_1_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram585_run24.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a9819781))).map Grid.toRows)
private def box17503_1_gram585_run32 : Option (Grid 11) := box17503_1_gram585_run32Rows.map Grid.ofRows
private theorem box17503_1_gram585_run32_eq : (box17503_1_gram585_run24.bind (run row17503Orientation.signs 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a9819781)) = box17503_1_gram585_run32 := by decide +kernel

private def box17503_1_gram585_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram585_run32.bind (run row17503Orientation.signs 8 0x931091a49052a9819381908192719761))).map Grid.toRows)
private def box17503_1_gram585_run40 : Option (Grid 11) := box17503_1_gram585_run40Rows.map Grid.ofRows
private theorem box17503_1_gram585_run40_eq : (box17503_1_gram585_run32.bind (run row17503Orientation.signs 8 0x931091a49052a9819381908192719761)) = box17503_1_gram585_run40 := by decide +kernel

private theorem box17503_1_gram585_run : box17503_1_gram581_right.bind (run row17503Orientation.signs 48 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a081) = box17503_1_gram585_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a081 box17503_1_gram585_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a4 box17503_1_gram585_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a9435043 box17503_1_gram585_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a94360529381 box17503_1_gram585_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x931091a49052a981938190819271976195a891a86198a98591a495a3a9819781 box17503_1_gram585_run32_eq (box17503_1_gram585_run40_eq)))))

def box17503_1_gram585 : Tree 11 := .close 48 0x931091a49052a981938190819271976195a891a86198a98591a495a3a981978190316120a98591a495a3a9436052938153a891a850a8a98591a495a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381a081
private theorem box17503_1_gram585_checked : box17503_1_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram581_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram585_run (by decide +kernel)

def box17503_1_gram581 : Tree 11 := .split 7 0x91a4a98191a4a98191a4a9818031 1 10 (182118449849976) box17503_1_gram582 box17503_1_gram585
private theorem box17503_1_gram581_checked : box17503_1_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram580_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram581_run box17503_1_gram581_left_eq box17503_1_gram581_right_eq box17503_1_gram582_checked box17503_1_gram585_checked

private def box17503_1_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram580_right.bind (run row17503Orientation.signs 8 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a37153a891a891a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_1_gram586_run0 : Option (Grid 11) := box17503_1_gram586_run0Rows.map Grid.ofRows
private theorem box17503_1_gram586_run0_eq : (box17503_1_gram580_right.bind (run row17503Orientation.signs 8 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a37153a891a891a4718387a184a1a981a381)) = box17503_1_gram586_run0 := by decide +kernel

private def box17503_1_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram586_run0.bind (run row17503Orientation.signs 8 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a371))).map Grid.toRows)
private def box17503_1_gram586_run8 : Option (Grid 11) := box17503_1_gram586_run8Rows.map Grid.ofRows
private theorem box17503_1_gram586_run8_eq : (box17503_1_gram586_run0.bind (run row17503Orientation.signs 8 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a371)) = box17503_1_gram586_run8 := by decide +kernel

private def box17503_1_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram586_run8.bind (run row17503Orientation.signs 8 0x321032a521a5a2939381a941519891a4))).map Grid.toRows)
private def box17503_1_gram586_run16 : Option (Grid 11) := box17503_1_gram586_run16Rows.map Grid.ofRows
private theorem box17503_1_gram586_run16_eq : (box17503_1_gram586_run8.bind (run row17503Orientation.signs 8 0x321032a521a5a2939381a941519891a4)) = box17503_1_gram586_run16 := by decide +kernel

private theorem box17503_1_gram586_run : box17503_1_gram580_right.bind (run row17503Orientation.signs 24 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a37153a891a891a4718387a184a1a981a381) = box17503_1_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a37153a891a891a4718387a184a1a981a381 box17503_1_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a371 box17503_1_gram586_run8_eq (box17503_1_gram586_run16_eq))

def box17503_1_gram586 : Tree 11 := .close 24 0x321032a521a5a2939381a941519891a4a19491a8a98595a3a94393814381a37153a891a891a4718387a184a1a981a381
private theorem box17503_1_gram586_checked : box17503_1_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram580_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram586_run (by decide +kernel)

def box17503_1_gram580 : Tree 11 := .split 1 0x91a4 1 8 (119903842321146) box17503_1_gram581 box17503_1_gram586
private theorem box17503_1_gram580_checked : box17503_1_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram574_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram580_run box17503_1_gram580_left_eq box17503_1_gram580_right_eq box17503_1_gram581_checked box17503_1_gram586_checked

def box17503_1_gram574 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram575 box17503_1_gram580
theorem box17503_1_gram574_checked : box17503_1_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram542_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram574_run box17503_1_gram574_left_eq box17503_1_gram574_right_eq box17503_1_gram575_checked box17503_1_gram580_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
