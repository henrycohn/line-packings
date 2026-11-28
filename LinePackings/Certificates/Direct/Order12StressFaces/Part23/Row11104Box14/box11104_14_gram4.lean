module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_14_gram4_run : box11104_14_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram3_left

private def box11104_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram3_left 0 0 3 6 (49374472385236) false).map Grid.toRows)
private def box11104_14_gram4_left : Option (Grid 12) := box11104_14_gram4_leftRows.map Grid.ofRows
private theorem box11104_14_gram4_left_eq : splitChild? row11104Orientation.signs box11104_14_gram3_left 0 0 3 6 (49374472385236) false = box11104_14_gram4_left := by decide +kernel

private def box11104_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram3_left 0 0 3 6 (49374472385236) true).map Grid.toRows)
private def box11104_14_gram4_right : Option (Grid 12) := box11104_14_gram4_rightRows.map Grid.ofRows
private theorem box11104_14_gram4_right_eq : splitChild? row11104Orientation.signs box11104_14_gram3_left 0 0 3 6 (49374472385236) true = box11104_14_gram4_right := by decide +kernel

private theorem box11104_14_gram5_run : box11104_14_gram4_left.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram4_left :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram4_left

private def box11104_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram4_left 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11104_14_gram5_left : Option (Grid 12) := box11104_14_gram5_leftRows.map Grid.ofRows
private theorem box11104_14_gram5_left_eq : splitChild? row11104Orientation.signs box11104_14_gram4_left 0 0 3 4 (47975763900004) false = box11104_14_gram5_left := by decide +kernel

private def box11104_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram4_left 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11104_14_gram5_right : Option (Grid 12) := box11104_14_gram5_rightRows.map Grid.ofRows
private theorem box11104_14_gram5_right_eq : splitChild? row11104Orientation.signs box11104_14_gram4_left 0 0 3 4 (47975763900004) true = box11104_14_gram5_right := by decide +kernel

private def box11104_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram5_left.bind (run row11104Orientation.signs 2 0x91434031))).map Grid.toRows)
private def box11104_14_gram6_run0 : Option (Grid 12) := box11104_14_gram6_run0Rows.map Grid.ofRows
private theorem box11104_14_gram6_run0_eq : (box11104_14_gram5_left.bind (run row11104Orientation.signs 2 0x91434031)) = box11104_14_gram6_run0 := by decide +kernel

private theorem box11104_14_gram6_run : box11104_14_gram5_left.bind (run row11104Orientation.signs 2 0x91434031) = box11104_14_gram6_run0 :=
  box11104_14_gram6_run0_eq

private def box11104_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram6_run0 0 0 3 6 (39076417321973) false).map Grid.toRows)
private def box11104_14_gram6_left : Option (Grid 12) := box11104_14_gram6_leftRows.map Grid.ofRows
private theorem box11104_14_gram6_left_eq : splitChild? row11104Orientation.signs box11104_14_gram6_run0 0 0 3 6 (39076417321973) false = box11104_14_gram6_left := by decide +kernel

private def box11104_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram6_run0 0 0 3 6 (39076417321973) true).map Grid.toRows)
private def box11104_14_gram6_right : Option (Grid 12) := box11104_14_gram6_rightRows.map Grid.ofRows
private theorem box11104_14_gram6_right_eq : splitChild? row11104Orientation.signs box11104_14_gram6_run0 0 0 3 6 (39076417321973) true = box11104_14_gram6_right := by decide +kernel

private def box11104_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram6_left.bind (run row11104Orientation.signs 27 0x54bab584b483546342638043653284903240426380438493b07397637063406390439341903160313240b39793649164406361436031))).map Grid.toRows)
private def box11104_14_gram7_run0 : Option (Grid 12) := box11104_14_gram7_run0Rows.map Grid.ofRows
private theorem box11104_14_gram7_run0_eq : (box11104_14_gram6_left.bind (run row11104Orientation.signs 27 0x54bab584b483546342638043653284903240426380438493b07397637063406390439341903160313240b39793649164406361436031)) = box11104_14_gram7_run0 := by decide +kernel

private theorem box11104_14_gram7_run : box11104_14_gram6_left.bind (run row11104Orientation.signs 27 0x54bab584b483546342638043653284903240426380438493b07397637063406390439341903160313240b39793649164406361436031) = box11104_14_gram7_run0 :=
  box11104_14_gram7_run0_eq

private def box11104_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram7_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram7_left : Option (Grid 12) := box11104_14_gram7_leftRows.map Grid.ofRows
private theorem box11104_14_gram7_left_eq : splitChild? row11104Orientation.signs box11104_14_gram7_run0 0 0 3 4 (38377063079357) false = box11104_14_gram7_left := by decide +kernel

private def box11104_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram7_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram7_right : Option (Grid 12) := box11104_14_gram7_rightRows.map Grid.ofRows
private theorem box11104_14_gram7_right_eq : splitChild? row11104Orientation.signs box11104_14_gram7_run0 0 0 3 4 (38377063079357) true = box11104_14_gram7_right := by decide +kernel

private def box11104_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram7_left.bind (run row11104Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11104_14_gram8_run0 : Option (Grid 12) := box11104_14_gram8_run0Rows.map Grid.ofRows
private theorem box11104_14_gram8_run0_eq : (box11104_14_gram7_left.bind (run row11104Orientation.signs 1 0x6341)) = box11104_14_gram8_run0 := by decide +kernel

private theorem box11104_14_gram8_run : box11104_14_gram7_left.bind (run row11104Orientation.signs 1 0x6341) = box11104_14_gram8_run0 :=
  box11104_14_gram8_run0_eq

def box11104_14_gram8 : Tree 12 := .close 1 0x6341
private theorem box11104_14_gram8_checked : box11104_14_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram8_run (by decide +kernel)

private def box11104_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram7_right.bind (run row11104Orientation.signs 27 0xb0a4a054b483b07354635043a042504265328490324054baa0b9b397b5849364a254b4835463426390438043a0426532403184903240))).map Grid.toRows)
private def box11104_14_gram9_run0 : Option (Grid 12) := box11104_14_gram9_run0Rows.map Grid.ofRows
private theorem box11104_14_gram9_run0_eq : (box11104_14_gram7_right.bind (run row11104Orientation.signs 27 0xb0a4a054b483b07354635043a042504265328490324054baa0b9b397b5849364a254b4835463426390438043a0426532403184903240)) = box11104_14_gram9_run0 := by decide +kernel

private theorem box11104_14_gram9_run : box11104_14_gram7_right.bind (run row11104Orientation.signs 27 0xb0a4a054b483b07354635043a042504265328490324054baa0b9b397b5849364a254b4835463426390438043a0426532403184903240) = box11104_14_gram9_run0 :=
  box11104_14_gram9_run0_eq

def box11104_14_gram9 : Tree 12 := .close 27 0xb0a4a054b483b07354635043a042504265328490324054baa0b9b397b5849364a254b4835463426390438043a0426532403184903240
private theorem box11104_14_gram9_checked : box11104_14_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram9_run (by decide +kernel)

def box11104_14_gram7 : Tree 12 := .split 27 0x54bab584b483546342638043653284903240426380438493b07397637063406390439341903160313240b39793649164406361436031 3 4 (38377063079357) box11104_14_gram8 box11104_14_gram9
private theorem box11104_14_gram7_checked : box11104_14_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram7_run box11104_14_gram7_left_eq box11104_14_gram7_right_eq box11104_14_gram8_checked box11104_14_gram9_checked

private def box11104_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram6_right.bind (run row11104Orientation.signs 12 0xa09784937063406390316031326093649164614360436031))).map Grid.toRows)
private def box11104_14_gram10_run0 : Option (Grid 12) := box11104_14_gram10_run0Rows.map Grid.ofRows
private theorem box11104_14_gram10_run0_eq : (box11104_14_gram6_right.bind (run row11104Orientation.signs 12 0xa09784937063406390316031326093649164614360436031)) = box11104_14_gram10_run0 := by decide +kernel

private theorem box11104_14_gram10_run : box11104_14_gram6_right.bind (run row11104Orientation.signs 12 0xa09784937063406390316031326093649164614360436031) = box11104_14_gram10_run0 :=
  box11104_14_gram10_run0_eq

private def box11104_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram10_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram10_left : Option (Grid 12) := box11104_14_gram10_leftRows.map Grid.ofRows
private theorem box11104_14_gram10_left_eq : splitChild? row11104Orientation.signs box11104_14_gram10_run0 0 0 3 4 (38377063079357) false = box11104_14_gram10_left := by decide +kernel

private def box11104_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram10_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram10_right : Option (Grid 12) := box11104_14_gram10_rightRows.map Grid.ofRows
private theorem box11104_14_gram10_right_eq : splitChild? row11104Orientation.signs box11104_14_gram10_run0 0 0 3 4 (38377063079357) true = box11104_14_gram10_right := by decide +kernel

private def box11104_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram10_left.bind (run row11104Orientation.signs 17 0x75a47563546375436532543243613260a7b997647463426361436043634140317430))).map Grid.toRows)
private def box11104_14_gram11_run0 : Option (Grid 12) := box11104_14_gram11_run0Rows.map Grid.ofRows
private theorem box11104_14_gram11_run0_eq : (box11104_14_gram10_left.bind (run row11104Orientation.signs 17 0x75a47563546375436532543243613260a7b997647463426361436043634140317430)) = box11104_14_gram11_run0 := by decide +kernel

private theorem box11104_14_gram11_run : box11104_14_gram10_left.bind (run row11104Orientation.signs 17 0x75a47563546375436532543243613260a7b997647463426361436043634140317430) = box11104_14_gram11_run0 :=
  box11104_14_gram11_run0_eq

def box11104_14_gram11 : Tree 12 := .close 17 0x75a47563546375436532543243613260a7b997647463426361436043634140317430
private theorem box11104_14_gram11_checked : box11104_14_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram11_run (by decide +kernel)

private def box11104_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram10_right.bind (run row11104Orientation.signs 32 0xa764a6545463a653654353426532a341a340324054ba53b8a197b5a4b5849764a154b48374635463426351636532849032407430b397936442639043804390414031))).map Grid.toRows)
private def box11104_14_gram12_run0 : Option (Grid 12) := box11104_14_gram12_run0Rows.map Grid.ofRows
private theorem box11104_14_gram12_run0_eq : (box11104_14_gram10_right.bind (run row11104Orientation.signs 32 0xa764a6545463a653654353426532a341a340324054ba53b8a197b5a4b5849764a154b48374635463426351636532849032407430b397936442639043804390414031)) = box11104_14_gram12_run0 := by decide +kernel

private def box11104_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram12_run0.bind (run row11104Orientation.signs 1 0xa764))).map Grid.toRows)
private def box11104_14_gram12_run32 : Option (Grid 12) := box11104_14_gram12_run32Rows.map Grid.ofRows
private theorem box11104_14_gram12_run32_eq : (box11104_14_gram12_run0.bind (run row11104Orientation.signs 1 0xa764)) = box11104_14_gram12_run32 := by decide +kernel

private theorem box11104_14_gram12_run : box11104_14_gram10_right.bind (run row11104Orientation.signs 33 0xa764a6545463a653654353426532a341a340324054ba53b8a197b5a4b5849764a154b48374635463426351636532849032407430b397936442639043804390414031) = box11104_14_gram12_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xa764a6545463a653654353426532a341a340324054ba53b8a197b5a4b5849764a154b48374635463426351636532849032407430b397936442639043804390414031 box11104_14_gram12_run0_eq (box11104_14_gram12_run32_eq)

def box11104_14_gram12 : Tree 12 := .close 33 0xa764a6545463a653654353426532a341a340324054ba53b8a197b5a4b5849764a154b48374635463426351636532849032407430b397936442639043804390414031
private theorem box11104_14_gram12_checked : box11104_14_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram12_run (by decide +kernel)

def box11104_14_gram10 : Tree 12 := .split 12 0xa09784937063406390316031326093649164614360436031 3 4 (38377063079357) box11104_14_gram11 box11104_14_gram12
private theorem box11104_14_gram10_checked : box11104_14_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram10_run box11104_14_gram10_left_eq box11104_14_gram10_right_eq box11104_14_gram11_checked box11104_14_gram12_checked

def box11104_14_gram6 : Tree 12 := .split 2 0x91434031 3 6 (39076417321973) box11104_14_gram7 box11104_14_gram10
private theorem box11104_14_gram6_checked : box11104_14_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram6_run box11104_14_gram6_left_eq box11104_14_gram6_right_eq box11104_14_gram7_checked box11104_14_gram10_checked

private def box11104_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram5_right.bind (run row11104Orientation.signs 16 0x8043849080438490804384908043a097849390433240b3979364706390414031))).map Grid.toRows)
private def box11104_14_gram13_run0 : Option (Grid 12) := box11104_14_gram13_run0Rows.map Grid.ofRows
private theorem box11104_14_gram13_run0_eq : (box11104_14_gram5_right.bind (run row11104Orientation.signs 16 0x8043849080438490804384908043a097849390433240b3979364706390414031)) = box11104_14_gram13_run0 := by decide +kernel

private theorem box11104_14_gram13_run : box11104_14_gram5_right.bind (run row11104Orientation.signs 16 0x8043849080438490804384908043a097849390433240b3979364706390414031) = box11104_14_gram13_run0 :=
  box11104_14_gram13_run0_eq

private def box11104_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram13_run0 0 0 3 6 (39076417321973) false).map Grid.toRows)
private def box11104_14_gram13_left : Option (Grid 12) := box11104_14_gram13_leftRows.map Grid.ofRows
private theorem box11104_14_gram13_left_eq : splitChild? row11104Orientation.signs box11104_14_gram13_run0 0 0 3 6 (39076417321973) false = box11104_14_gram13_left := by decide +kernel

private def box11104_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram13_run0 0 0 3 6 (39076417321973) true).map Grid.toRows)
private def box11104_14_gram13_right : Option (Grid 12) := box11104_14_gram13_rightRows.map Grid.ofRows
private theorem box11104_14_gram13_right_eq : splitChild? row11104Orientation.signs box11104_14_gram13_run0 0 0 3 6 (39076417321973) true = box11104_14_gram13_right := by decide +kernel

private def box11104_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram13_left.bind (run row11104Orientation.signs 32 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054baa0b9b584a254b483b073546342638043653284903240743054baa7b9b397b097b5849763546342637063904365326031b480324093646173b073426370636043))).map Grid.toRows)
private def box11104_14_gram14_run0 : Option (Grid 12) := box11104_14_gram14_run0Rows.map Grid.ofRows
private theorem box11104_14_gram14_run0_eq : (box11104_14_gram13_left.bind (run row11104Orientation.signs 32 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054baa0b9b584a254b483b073546342638043653284903240743054baa7b9b397b097b5849763546342637063904365326031b480324093646173b073426370636043)) = box11104_14_gram14_run0 := by decide +kernel

private def box11104_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram14_run0.bind (run row11104Orientation.signs 32 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054ba))).map Grid.toRows)
private def box11104_14_gram14_run32 : Option (Grid 12) := box11104_14_gram14_run32Rows.map Grid.ofRows
private theorem box11104_14_gram14_run32_eq : (box11104_14_gram14_run0.bind (run row11104Orientation.signs 32 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054ba)) = box11104_14_gram14_run32 := by decide +kernel

private def box11104_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram14_run32.bind (run row11104Orientation.signs 32 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054ba))).map Grid.toRows)
private def box11104_14_gram14_run64 : Option (Grid 12) := box11104_14_gram14_run64Rows.map Grid.ofRows
private theorem box11104_14_gram14_run64_eq : (box11104_14_gram14_run32.bind (run row11104Orientation.signs 32 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054ba)) = box11104_14_gram14_run64 := by decide +kernel

private def box11104_14_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram14_run64.bind (run row11104Orientation.signs 8 0x40b550b4b5a454a3b073b5635463b342))).map Grid.toRows)
private def box11104_14_gram14_run96 : Option (Grid 12) := box11104_14_gram14_run96Rows.map Grid.ofRows
private theorem box11104_14_gram14_run96_eq : (box11104_14_gram14_run64.bind (run row11104Orientation.signs 8 0x40b550b4b5a454a3b073b5635463b342)) = box11104_14_gram14_run96 := by decide +kernel

private theorem box11104_14_gram14_run : box11104_14_gram13_left.bind (run row11104Orientation.signs 104 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054baa0b9b584a254b483b073546342638043653284903240743054baa7b9b397b097b5849763546342637063904365326031b480324093646173b073426370636043) = box11104_14_gram14_run96 :=
  run_from_eq row11104Orientation.signs 32 72 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054baa0b9b584a254b483b073546342638043653284903240743054baa7b9b397b097b5849763546342637063904365326031b480324093646173b073426370636043 box11104_14_gram14_run0_eq (run_from_eq row11104Orientation.signs 32 40 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054ba box11104_14_gram14_run32_eq (run_from_eq row11104Orientation.signs 32 8 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054ba box11104_14_gram14_run64_eq (box11104_14_gram14_run96_eq)))

def box11104_14_gram14 : Tree 12 := .close 104 0x40b550b4b5a454a3b073b5635463b34250426532b432b671b4a054a0b180a0b9b0a953b850b8a3b7b3a5b5a4b2a4b584a964a764a364a054a653a253a6435043b4a2a342a04250426532b480b28054bab0a953b8a3b7b4a5b5a4b2a4b584a764a653a2538243a342a0428490b480a34054bab584a254b683b1835463426381438043a0426532a3418490b480324054baa0b9b584a254b483b073546342638043653284903240743054baa7b9b397b097b5849763546342637063904365326031b480324093646173b073426370636043
private theorem box11104_14_gram14_checked : box11104_14_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram14_run (by decide +kernel)

private def box11104_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram13_right.bind (run row11104Orientation.signs 17 0x54bab5737532b480726384909043756132409364b073756342635163706360436532))).map Grid.toRows)
private def box11104_14_gram15_run0 : Option (Grid 12) := box11104_14_gram15_run0Rows.map Grid.ofRows
private theorem box11104_14_gram15_run0_eq : (box11104_14_gram13_right.bind (run row11104Orientation.signs 17 0x54bab5737532b480726384909043756132409364b073756342635163706360436532)) = box11104_14_gram15_run0 := by decide +kernel

private theorem box11104_14_gram15_run : box11104_14_gram13_right.bind (run row11104Orientation.signs 17 0x54bab5737532b480726384909043756132409364b073756342635163706360436532) = box11104_14_gram15_run0 :=
  box11104_14_gram15_run0_eq

private def box11104_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram15_run0 0 0 3 4 (57574464720651) false).map Grid.toRows)
private def box11104_14_gram15_left : Option (Grid 12) := box11104_14_gram15_leftRows.map Grid.ofRows
private theorem box11104_14_gram15_left_eq : splitChild? row11104Orientation.signs box11104_14_gram15_run0 0 0 3 4 (57574464720651) false = box11104_14_gram15_left := by decide +kernel

private def box11104_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram15_run0 0 0 3 4 (57574464720651) true).map Grid.toRows)
private def box11104_14_gram15_right : Option (Grid 12) := box11104_14_gram15_rightRows.map Grid.ofRows
private theorem box11104_14_gram15_right_eq : splitChild? row11104Orientation.signs box11104_14_gram15_run0 0 0 3 4 (57574464720651) true = box11104_14_gram15_right := by decide +kernel

private def box11104_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram15_left.bind (run row11104Orientation.signs 32 0x32a5a285a365a674a274a864a764a354546372634263a65386438243a34265328490a340324054baa7b9a0b9b59775a4a67497649564a25474635463426390436532a341403132407430))).map Grid.toRows)
private def box11104_14_gram16_run0 : Option (Grid 12) := box11104_14_gram16_run0Rows.map Grid.ofRows
private theorem box11104_14_gram16_run0_eq : (box11104_14_gram15_left.bind (run row11104Orientation.signs 32 0x32a5a285a365a674a274a864a764a354546372634263a65386438243a34265328490a340324054baa7b9a0b9b59775a4a67497649564a25474635463426390436532a341403132407430)) = box11104_14_gram16_run0 := by decide +kernel

private def box11104_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram16_run0.bind (run row11104Orientation.signs 5 0x32a5a285a365a674a274))).map Grid.toRows)
private def box11104_14_gram16_run32 : Option (Grid 12) := box11104_14_gram16_run32Rows.map Grid.ofRows
private theorem box11104_14_gram16_run32_eq : (box11104_14_gram16_run0.bind (run row11104Orientation.signs 5 0x32a5a285a365a674a274)) = box11104_14_gram16_run32 := by decide +kernel

private theorem box11104_14_gram16_run : box11104_14_gram15_left.bind (run row11104Orientation.signs 37 0x32a5a285a365a674a274a864a764a354546372634263a65386438243a34265328490a340324054baa7b9a0b9b59775a4a67497649564a25474635463426390436532a341403132407430) = box11104_14_gram16_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x32a5a285a365a674a274a864a764a354546372634263a65386438243a34265328490a340324054baa7b9a0b9b59775a4a67497649564a25474635463426390436532a341403132407430 box11104_14_gram16_run0_eq (box11104_14_gram16_run32_eq)

def box11104_14_gram16 : Tree 12 := .close 37 0x32a5a285a365a674a274a864a764a354546372634263a65386438243a34265328490a340324054baa7b9a0b9b59775a4a67497649564a25474635463426390436532a341403132407430
private theorem box11104_14_gram16_checked : box11104_14_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram16_run (by decide +kernel)

private def box11104_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram15_right.bind (run row11104Orientation.signs 32 0x542054ba50b8b59742a5b5a475a4a274b483b07354637263426395438043b0427532653254328490b480324054baa7b9b397b28597649364b483b573b2737463726342638243904380437532403132407430))).map Grid.toRows)
private def box11104_14_gram17_run0 : Option (Grid 12) := box11104_14_gram17_run0Rows.map Grid.ofRows
private theorem box11104_14_gram17_run0_eq : (box11104_14_gram15_right.bind (run row11104Orientation.signs 32 0x542054ba50b8b59742a5b5a475a4a274b483b07354637263426395438043b0427532653254328490b480324054baa7b9b397b28597649364b483b573b2737463726342638243904380437532403132407430)) = box11104_14_gram17_run0 := by decide +kernel

private def box11104_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram17_run0.bind (run row11104Orientation.signs 9 0x542054ba50b8b59742a5b5a475a4a274b483))).map Grid.toRows)
private def box11104_14_gram17_run32 : Option (Grid 12) := box11104_14_gram17_run32Rows.map Grid.ofRows
private theorem box11104_14_gram17_run32_eq : (box11104_14_gram17_run0.bind (run row11104Orientation.signs 9 0x542054ba50b8b59742a5b5a475a4a274b483)) = box11104_14_gram17_run32 := by decide +kernel

private theorem box11104_14_gram17_run : box11104_14_gram15_right.bind (run row11104Orientation.signs 41 0x542054ba50b8b59742a5b5a475a4a274b483b07354637263426395438043b0427532653254328490b480324054baa7b9b397b28597649364b483b573b2737463726342638243904380437532403132407430) = box11104_14_gram17_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0x542054ba50b8b59742a5b5a475a4a274b483b07354637263426395438043b0427532653254328490b480324054baa7b9b397b28597649364b483b573b2737463726342638243904380437532403132407430 box11104_14_gram17_run0_eq (box11104_14_gram17_run32_eq)

def box11104_14_gram17 : Tree 12 := .close 41 0x542054ba50b8b59742a5b5a475a4a274b483b07354637263426395438043b0427532653254328490b480324054baa7b9b397b28597649364b483b573b2737463726342638243904380437532403132407430
private theorem box11104_14_gram17_checked : box11104_14_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram17_run (by decide +kernel)

def box11104_14_gram15 : Tree 12 := .split 17 0x54bab5737532b480726384909043756132409364b073756342635163706360436532 3 4 (57574464720651) box11104_14_gram16 box11104_14_gram17
private theorem box11104_14_gram15_checked : box11104_14_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram15_run box11104_14_gram15_left_eq box11104_14_gram15_right_eq box11104_14_gram16_checked box11104_14_gram17_checked

def box11104_14_gram13 : Tree 12 := .split 16 0x8043849080438490804384908043a097849390433240b3979364706390414031 3 6 (39076417321973) box11104_14_gram14 box11104_14_gram15
private theorem box11104_14_gram13_checked : box11104_14_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram13_run box11104_14_gram13_left_eq box11104_14_gram13_right_eq box11104_14_gram14_checked box11104_14_gram15_checked

def box11104_14_gram5 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11104_14_gram6 box11104_14_gram13
private theorem box11104_14_gram5_checked : box11104_14_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram5_run box11104_14_gram5_left_eq box11104_14_gram5_right_eq box11104_14_gram6_checked box11104_14_gram13_checked

private theorem box11104_14_gram18_run : box11104_14_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram4_right

private def box11104_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram4_right 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11104_14_gram18_left : Option (Grid 12) := box11104_14_gram18_leftRows.map Grid.ofRows
private theorem box11104_14_gram18_left_eq : splitChild? row11104Orientation.signs box11104_14_gram4_right 0 0 3 4 (47975763900004) false = box11104_14_gram18_left := by decide +kernel

private def box11104_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram4_right 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11104_14_gram18_right : Option (Grid 12) := box11104_14_gram18_rightRows.map Grid.ofRows
private theorem box11104_14_gram18_right_eq : splitChild? row11104Orientation.signs box11104_14_gram4_right 0 0 3 4 (47975763900004) true = box11104_14_gram18_right := by decide +kernel

private def box11104_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram18_left.bind (run row11104Orientation.signs 2 0x65434031))).map Grid.toRows)
private def box11104_14_gram19_run0 : Option (Grid 12) := box11104_14_gram19_run0Rows.map Grid.ofRows
private theorem box11104_14_gram19_run0_eq : (box11104_14_gram18_left.bind (run row11104Orientation.signs 2 0x65434031)) = box11104_14_gram19_run0 := by decide +kernel

private theorem box11104_14_gram19_run : box11104_14_gram18_left.bind (run row11104Orientation.signs 2 0x65434031) = box11104_14_gram19_run0 :=
  box11104_14_gram19_run0_eq

private def box11104_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram19_run0 0 0 3 6 (59672527448499) false).map Grid.toRows)
private def box11104_14_gram19_left : Option (Grid 12) := box11104_14_gram19_leftRows.map Grid.ofRows
private theorem box11104_14_gram19_left_eq : splitChild? row11104Orientation.signs box11104_14_gram19_run0 0 0 3 6 (59672527448499) false = box11104_14_gram19_left := by decide +kernel

private def box11104_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram19_run0 0 0 3 6 (59672527448499) true).map Grid.toRows)
private def box11104_14_gram19_right : Option (Grid 12) := box11104_14_gram19_rightRows.map Grid.ofRows
private theorem box11104_14_gram19_right_eq : splitChild? row11104Orientation.signs box11104_14_gram19_run0 0 0 3 6 (59672527448499) true = box11104_14_gram19_right := by decide +kernel

private def box11104_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram19_left.bind (run row11104Orientation.signs 7 0x7562726332608493936460436031))).map Grid.toRows)
private def box11104_14_gram20_run0 : Option (Grid 12) := box11104_14_gram20_run0Rows.map Grid.ofRows
private theorem box11104_14_gram20_run0_eq : (box11104_14_gram19_left.bind (run row11104Orientation.signs 7 0x7562726332608493936460436031)) = box11104_14_gram20_run0 := by decide +kernel

private theorem box11104_14_gram20_run : box11104_14_gram19_left.bind (run row11104Orientation.signs 7 0x7562726332608493936460436031) = box11104_14_gram20_run0 :=
  box11104_14_gram20_run0_eq

private def box11104_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram20_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram20_left : Option (Grid 12) := box11104_14_gram20_leftRows.map Grid.ofRows
private theorem box11104_14_gram20_left_eq : splitChild? row11104Orientation.signs box11104_14_gram20_run0 0 0 3 4 (38377063079357) false = box11104_14_gram20_left := by decide +kernel

private def box11104_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram20_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram20_right : Option (Grid 12) := box11104_14_gram20_rightRows.map Grid.ofRows
private theorem box11104_14_gram20_right_eq : splitChild? row11104Orientation.signs box11104_14_gram20_run0 0 0 3 4 (38377063079357) true = box11104_14_gram20_right := by decide +kernel

private def box11104_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram20_left.bind (run row11104Orientation.signs 32 0x21b7b2857285b5a475a4b1a48254a154b183b57375638243514353427561214054baa197518675a4b584b483876354637263426351638643653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031))).map Grid.toRows)
private def box11104_14_gram21_run0 : Option (Grid 12) := box11104_14_gram21_run0Rows.map Grid.ofRows
private theorem box11104_14_gram21_run0_eq : (box11104_14_gram20_left.bind (run row11104Orientation.signs 32 0x21b7b2857285b5a475a4b1a48254a154b183b57375638243514353427561214054baa197518675a4b584b483876354637263426351638643653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031)) = box11104_14_gram21_run0 := by decide +kernel

private def box11104_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram21_run0.bind (run row11104Orientation.signs 18 0x21b7b2857285b5a475a4b1a48254a154b183b57375638243514353427561214054baa197))).map Grid.toRows)
private def box11104_14_gram21_run32 : Option (Grid 12) := box11104_14_gram21_run32Rows.map Grid.ofRows
private theorem box11104_14_gram21_run32_eq : (box11104_14_gram21_run0.bind (run row11104Orientation.signs 18 0x21b7b2857285b5a475a4b1a48254a154b183b57375638243514353427561214054baa197)) = box11104_14_gram21_run32 := by decide +kernel

private theorem box11104_14_gram21_run : box11104_14_gram20_left.bind (run row11104Orientation.signs 50 0x21b7b2857285b5a475a4b1a48254a154b183b57375638243514353427561214054baa197518675a4b584b483876354637263426351638643653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031) = box11104_14_gram21_run32 :=
  run_from_eq row11104Orientation.signs 32 18 0x21b7b2857285b5a475a4b1a48254a154b183b57375638243514353427561214054baa197518675a4b584b483876354637263426351638643653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031 box11104_14_gram21_run0_eq (box11104_14_gram21_run32_eq)

def box11104_14_gram21 : Tree 12 := .close 50 0x21b7b2857285b5a475a4b1a48254a154b183b57375638243514353427561214054baa197518675a4b584b483876354637263426351638643653232603240a7b9b39797648493819374634063934160317430936491647163706391438143614360434031
private theorem box11104_14_gram21_checked : box11104_14_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram21_run (by decide +kernel)

private def box11104_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram20_right.bind (run row11104Orientation.signs 32 0x42b7b4a5b285b5a4b483b573756354637263824375326532752184903240214054bab584b4837463546372634263904380436532849032407430b397936442635163706361439043804390414031))).map Grid.toRows)
private def box11104_14_gram22_run0 : Option (Grid 12) := box11104_14_gram22_run0Rows.map Grid.ofRows
private theorem box11104_14_gram22_run0_eq : (box11104_14_gram20_right.bind (run row11104Orientation.signs 32 0x42b7b4a5b285b5a4b483b573756354637263824375326532752184903240214054bab584b4837463546372634263904380436532849032407430b397936442635163706361439043804390414031)) = box11104_14_gram22_run0 := by decide +kernel

private def box11104_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram22_run0.bind (run row11104Orientation.signs 7 0x42b7b4a5b285b5a4b483b5737563))).map Grid.toRows)
private def box11104_14_gram22_run32 : Option (Grid 12) := box11104_14_gram22_run32Rows.map Grid.ofRows
private theorem box11104_14_gram22_run32_eq : (box11104_14_gram22_run0.bind (run row11104Orientation.signs 7 0x42b7b4a5b285b5a4b483b5737563)) = box11104_14_gram22_run32 := by decide +kernel

private theorem box11104_14_gram22_run : box11104_14_gram20_right.bind (run row11104Orientation.signs 39 0x42b7b4a5b285b5a4b483b573756354637263824375326532752184903240214054bab584b4837463546372634263904380436532849032407430b397936442635163706361439043804390414031) = box11104_14_gram22_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x42b7b4a5b285b5a4b483b573756354637263824375326532752184903240214054bab584b4837463546372634263904380436532849032407430b397936442635163706361439043804390414031 box11104_14_gram22_run0_eq (box11104_14_gram22_run32_eq)

def box11104_14_gram22 : Tree 12 := .close 39 0x42b7b4a5b285b5a4b483b573756354637263824375326532752184903240214054bab584b4837463546372634263904380436532849032407430b397936442635163706361439043804390414031
private theorem box11104_14_gram22_checked : box11104_14_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram22_run (by decide +kernel)

def box11104_14_gram20 : Tree 12 := .split 7 0x7562726332608493936460436031 3 4 (38377063079357) box11104_14_gram21 box11104_14_gram22
private theorem box11104_14_gram20_checked : box11104_14_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram20_run box11104_14_gram20_left_eq box11104_14_gram20_right_eq box11104_14_gram21_checked box11104_14_gram22_checked

private def box11104_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram19_right.bind (run row11104Orientation.signs 6 0x706360316194914393646043))).map Grid.toRows)
private def box11104_14_gram23_run0 : Option (Grid 12) := box11104_14_gram23_run0Rows.map Grid.ofRows
private theorem box11104_14_gram23_run0_eq : (box11104_14_gram19_right.bind (run row11104Orientation.signs 6 0x706360316194914393646043)) = box11104_14_gram23_run0 := by decide +kernel

private theorem box11104_14_gram23_run : box11104_14_gram19_right.bind (run row11104Orientation.signs 6 0x706360316194914393646043) = box11104_14_gram23_run0 :=
  box11104_14_gram23_run0_eq

private def box11104_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram23_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram23_left : Option (Grid 12) := box11104_14_gram23_leftRows.map Grid.ofRows
private theorem box11104_14_gram23_left_eq : splitChild? row11104Orientation.signs box11104_14_gram23_run0 0 0 3 4 (38377063079357) false = box11104_14_gram23_left := by decide +kernel

private def box11104_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram23_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram23_right : Option (Grid 12) := box11104_14_gram23_rightRows.map Grid.ofRows
private theorem box11104_14_gram23_right_eq : splitChild? row11104Orientation.signs box11104_14_gram23_run0 0 0 3 4 (38377063079357) true = box11104_14_gram23_right := by decide +kernel

private def box11104_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram23_left.bind (run row11104Orientation.signs 28 0x75a454bab483b57375635463653275213260214084937263426351637543653260313260a7b9b39797649364746371636143604340317430))).map Grid.toRows)
private def box11104_14_gram24_run0 : Option (Grid 12) := box11104_14_gram24_run0Rows.map Grid.ofRows
private theorem box11104_14_gram24_run0_eq : (box11104_14_gram23_left.bind (run row11104Orientation.signs 28 0x75a454bab483b57375635463653275213260214084937263426351637543653260313260a7b9b39797649364746371636143604340317430)) = box11104_14_gram24_run0 := by decide +kernel

private theorem box11104_14_gram24_run : box11104_14_gram23_left.bind (run row11104Orientation.signs 28 0x75a454bab483b57375635463653275213260214084937263426351637543653260313260a7b9b39797649364746371636143604340317430) = box11104_14_gram24_run0 :=
  box11104_14_gram24_run0_eq

private def box11104_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram24_run0 0 0 3 6 (64821554980131) false).map Grid.toRows)
private def box11104_14_gram24_left : Option (Grid 12) := box11104_14_gram24_leftRows.map Grid.ofRows
private theorem box11104_14_gram24_left_eq : splitChild? row11104Orientation.signs box11104_14_gram24_run0 0 0 3 6 (64821554980131) false = box11104_14_gram24_left := by decide +kernel

private def box11104_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram24_run0 0 0 3 6 (64821554980131) true).map Grid.toRows)
private def box11104_14_gram24_right : Option (Grid 12) := box11104_14_gram24_rightRows.map Grid.ofRows
private theorem box11104_14_gram24_right_eq : splitChild? row11104Orientation.signs box11104_14_gram24_run0 0 0 3 6 (64821554980131) true = box11104_14_gram24_right := by decide +kernel

private def box11104_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram24_left.bind (run row11104Orientation.signs 19 0x75a475635463534265323260324054baa7b9b4979764b5737563746342634063604365326031))).map Grid.toRows)
private def box11104_14_gram25_run0 : Option (Grid 12) := box11104_14_gram25_run0Rows.map Grid.ofRows
private theorem box11104_14_gram25_run0_eq : (box11104_14_gram24_left.bind (run row11104Orientation.signs 19 0x75a475635463534265323260324054baa7b9b4979764b5737563746342634063604365326031)) = box11104_14_gram25_run0 := by decide +kernel

private theorem box11104_14_gram25_run : box11104_14_gram24_left.bind (run row11104Orientation.signs 19 0x75a475635463534265323260324054baa7b9b4979764b5737563746342634063604365326031) = box11104_14_gram25_run0 :=
  box11104_14_gram25_run0_eq

def box11104_14_gram25 : Tree 12 := .close 19 0x75a475635463534265323260324054baa7b9b4979764b5737563746342634063604365326031
private theorem box11104_14_gram25_checked : box11104_14_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram25_run (by decide +kernel)

private def box11104_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram24_right.bind (run row11104Orientation.signs 32 0x7452754254327251213054ba53765176427575a43254b57375635463726342636543514365323260324054baa7b9b49775a49764b573756374635463716340636043653260313260))).map Grid.toRows)
private def box11104_14_gram26_run0 : Option (Grid 12) := box11104_14_gram26_run0Rows.map Grid.ofRows
private theorem box11104_14_gram26_run0_eq : (box11104_14_gram24_right.bind (run row11104Orientation.signs 32 0x7452754254327251213054ba53765176427575a43254b57375635463726342636543514365323260324054baa7b9b49775a49764b573756374635463716340636043653260313260)) = box11104_14_gram26_run0 := by decide +kernel

private def box11104_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram26_run0.bind (run row11104Orientation.signs 4 0x7452754254327251))).map Grid.toRows)
private def box11104_14_gram26_run32 : Option (Grid 12) := box11104_14_gram26_run32Rows.map Grid.ofRows
private theorem box11104_14_gram26_run32_eq : (box11104_14_gram26_run0.bind (run row11104Orientation.signs 4 0x7452754254327251)) = box11104_14_gram26_run32 := by decide +kernel

private theorem box11104_14_gram26_run : box11104_14_gram24_right.bind (run row11104Orientation.signs 36 0x7452754254327251213054ba53765176427575a43254b57375635463726342636543514365323260324054baa7b9b49775a49764b573756374635463716340636043653260313260) = box11104_14_gram26_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x7452754254327251213054ba53765176427575a43254b57375635463726342636543514365323260324054baa7b9b49775a49764b573756374635463716340636043653260313260 box11104_14_gram26_run0_eq (box11104_14_gram26_run32_eq)

def box11104_14_gram26 : Tree 12 := .close 36 0x7452754254327251213054ba53765176427575a43254b57375635463726342636543514365323260324054baa7b9b49775a49764b573756374635463716340636043653260313260
private theorem box11104_14_gram26_checked : box11104_14_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram26_run (by decide +kernel)

def box11104_14_gram24 : Tree 12 := .split 28 0x75a454bab483b57375635463653275213260214084937263426351637543653260313260a7b9b39797649364746371636143604340317430 3 6 (64821554980131) box11104_14_gram25 box11104_14_gram26
private theorem box11104_14_gram24_checked : box11104_14_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram24_run box11104_14_gram24_left_eq box11104_14_gram24_right_eq box11104_14_gram25_checked box11104_14_gram26_checked

private def box11104_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram23_right.bind (run row11104Orientation.signs 32 0x72a4a754a25475634253534254ba5476b4a575a4b483b57375635463653275213240214075a484935463726342635163754365323240a7b9b39797649364746340317430))).map Grid.toRows)
private def box11104_14_gram27_run0 : Option (Grid 12) := box11104_14_gram27_run0Rows.map Grid.ofRows
private theorem box11104_14_gram27_run0_eq : (box11104_14_gram23_right.bind (run row11104Orientation.signs 32 0x72a4a754a25475634253534254ba5476b4a575a4b483b57375635463653275213240214075a484935463726342635163754365323240a7b9b39797649364746340317430)) = box11104_14_gram27_run0 := by decide +kernel

private def box11104_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram27_run0.bind (run row11104Orientation.signs 2 0x72a4a754))).map Grid.toRows)
private def box11104_14_gram27_run32 : Option (Grid 12) := box11104_14_gram27_run32Rows.map Grid.ofRows
private theorem box11104_14_gram27_run32_eq : (box11104_14_gram27_run0.bind (run row11104Orientation.signs 2 0x72a4a754)) = box11104_14_gram27_run32 := by decide +kernel

private theorem box11104_14_gram27_run : box11104_14_gram23_right.bind (run row11104Orientation.signs 34 0x72a4a754a25475634253534254ba5476b4a575a4b483b57375635463653275213240214075a484935463726342635163754365323240a7b9b39797649364746340317430) = box11104_14_gram27_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x72a4a754a25475634253534254ba5476b4a575a4b483b57375635463653275213240214075a484935463726342635163754365323240a7b9b39797649364746340317430 box11104_14_gram27_run0_eq (box11104_14_gram27_run32_eq)

def box11104_14_gram27 : Tree 12 := .close 34 0x72a4a754a25475634253534254ba5476b4a575a4b483b57375635463653275213240214075a484935463726342635163754365323240a7b9b39797649364746340317430
private theorem box11104_14_gram27_checked : box11104_14_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram27_run (by decide +kernel)

def box11104_14_gram23 : Tree 12 := .split 6 0x706360316194914393646043 3 4 (38377063079357) box11104_14_gram24 box11104_14_gram27
private theorem box11104_14_gram23_checked : box11104_14_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram23_run box11104_14_gram23_left_eq box11104_14_gram23_right_eq box11104_14_gram24_checked box11104_14_gram27_checked

def box11104_14_gram19 : Tree 12 := .split 2 0x65434031 3 6 (59672527448499) box11104_14_gram20 box11104_14_gram23
private theorem box11104_14_gram19_checked : box11104_14_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram19_run box11104_14_gram19_left_eq box11104_14_gram19_right_eq box11104_14_gram20_checked box11104_14_gram23_checked

private def box11104_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram18_right.bind (run row11104Orientation.signs 9 0x726390433240743093647063604390414031))).map Grid.toRows)
private def box11104_14_gram28_run0 : Option (Grid 12) := box11104_14_gram28_run0Rows.map Grid.ofRows
private theorem box11104_14_gram28_run0_eq : (box11104_14_gram18_right.bind (run row11104Orientation.signs 9 0x726390433240743093647063604390414031)) = box11104_14_gram28_run0 := by decide +kernel

private theorem box11104_14_gram28_run : box11104_14_gram18_right.bind (run row11104Orientation.signs 9 0x726390433240743093647063604390414031) = box11104_14_gram28_run0 :=
  box11104_14_gram28_run0_eq

private def box11104_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram28_run0 0 0 3 6 (59672527448499) false).map Grid.toRows)
private def box11104_14_gram28_left : Option (Grid 12) := box11104_14_gram28_leftRows.map Grid.ofRows
private theorem box11104_14_gram28_left_eq : splitChild? row11104Orientation.signs box11104_14_gram28_run0 0 0 3 6 (59672527448499) false = box11104_14_gram28_left := by decide +kernel

private def box11104_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram28_run0 0 0 3 6 (59672527448499) true).map Grid.toRows)
private def box11104_14_gram28_right : Option (Grid 12) := box11104_14_gram28_rightRows.map Grid.ofRows
private theorem box11104_14_gram28_right_eq : splitChild? row11104Orientation.signs box11104_14_gram28_run0 0 0 3 6 (59672527448499) true = box11104_14_gram28_right := by decide +kernel

private def box11104_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram28_left.bind (run row11104Orientation.signs 32 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b2737563546372634263804365328490324075a4b07354634263904380437532653284903240a7b9b397a67497649364746372634263706380436043756265328490))).map Grid.toRows)
private def box11104_14_gram29_run0 : Option (Grid 12) := box11104_14_gram29_run0Rows.map Grid.ofRows
private theorem box11104_14_gram29_run0_eq : (box11104_14_gram28_left.bind (run row11104Orientation.signs 32 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b2737563546372634263804365328490324075a4b07354634263904380437532653284903240a7b9b397a67497649364746372634263706380436043756265328490)) = box11104_14_gram29_run0 := by decide +kernel

private def box11104_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram29_run0.bind (run row11104Orientation.signs 32 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b273))).map Grid.toRows)
private def box11104_14_gram29_run32 : Option (Grid 12) := box11104_14_gram29_run32Rows.map Grid.ofRows
private theorem box11104_14_gram29_run32_eq : (box11104_14_gram29_run0.bind (run row11104Orientation.signs 32 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b273)) = box11104_14_gram29_run32 := by decide +kernel

private def box11104_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram29_run32.bind (run row11104Orientation.signs 32 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573))).map Grid.toRows)
private def box11104_14_gram29_run64 : Option (Grid 12) := box11104_14_gram29_run64Rows.map Grid.ofRows
private theorem box11104_14_gram29_run64_eq : (box11104_14_gram29_run32.bind (run row11104Orientation.signs 32 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573)) = box11104_14_gram29_run64 := by decide +kernel

private def box11104_14_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram29_run64.bind (run row11104Orientation.signs 19 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b285))).map Grid.toRows)
private def box11104_14_gram29_run96 : Option (Grid 12) := box11104_14_gram29_run96Rows.map Grid.ofRows
private theorem box11104_14_gram29_run96_eq : (box11104_14_gram29_run64.bind (run row11104Orientation.signs 19 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b285)) = box11104_14_gram29_run96 := by decide +kernel

private theorem box11104_14_gram29_run : box11104_14_gram28_left.bind (run row11104Orientation.signs 115 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b2737563546372634263804365328490324075a4b07354634263904380437532653284903240a7b9b397a67497649364746372634263706380436043756265328490) = box11104_14_gram29_run96 :=
  run_from_eq row11104Orientation.signs 32 83 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b2737563546372634263804365328490324075a4b07354634263904380437532653284903240a7b9b397a67497649364746372634263706380436043756265328490 box11104_14_gram29_run0_eq (run_from_eq row11104Orientation.signs 32 51 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b273 box11104_14_gram29_run32_eq (run_from_eq row11104Orientation.signs 32 19 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573 box11104_14_gram29_run64_eq (box11104_14_gram29_run96_eq)))

def box11104_14_gram29 : Tree 12 := .close 115 0x74a5746575a4a764a65354baa7b9a375a964a764a364b573a653b342a342b480a3b7b4a5b28575a4a674a764a254b573b073a653b342a342b04254bab4a5b285a254b573b342b48054bab4a5b28575a4b573b0738243b342b042849054bab4a5b28575a4b573b48054ba75a482438043b0428490b480324054bab4a5b5738043b0428490b480b4a5b28575a4b57382438043a341849054bab49775a4a364a164b483b573b2737563546372634263804365328490324075a4b07354634263904380437532653284903240a7b9b397a67497649364746372634263706380436043756265328490
private theorem box11104_14_gram29_checked : box11104_14_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram29_run (by decide +kernel)

private def box11104_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram28_right.bind (run row11104Orientation.signs 9 0x7521a7b99764746372635163216375626532))).map Grid.toRows)
private def box11104_14_gram30_run0 : Option (Grid 12) := box11104_14_gram30_run0Rows.map Grid.ofRows
private theorem box11104_14_gram30_run0_eq : (box11104_14_gram28_right.bind (run row11104Orientation.signs 9 0x7521a7b99764746372635163216375626532)) = box11104_14_gram30_run0 := by decide +kernel

private theorem box11104_14_gram30_run : box11104_14_gram28_right.bind (run row11104Orientation.signs 9 0x7521a7b99764746372635163216375626532) = box11104_14_gram30_run0 :=
  box11104_14_gram30_run0_eq

private def box11104_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram30_run0 0 0 3 4 (57574464720651) false).map Grid.toRows)
private def box11104_14_gram30_left : Option (Grid 12) := box11104_14_gram30_leftRows.map Grid.ofRows
private theorem box11104_14_gram30_left_eq : splitChild? row11104Orientation.signs box11104_14_gram30_run0 0 0 3 4 (57574464720651) false = box11104_14_gram30_left := by decide +kernel

private def box11104_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram30_run0 0 0 3 4 (57574464720651) true).map Grid.toRows)
private def box11104_14_gram30_right : Option (Grid 12) := box11104_14_gram30_rightRows.map Grid.ofRows
private theorem box11104_14_gram30_right_eq : splitChild? row11104Orientation.signs box11104_14_gram30_run0 0 0 3 4 (57574464720651) true = box11104_14_gram30_right := by decide +kernel

private def box11104_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram30_left.bind (run row11104Orientation.signs 29 0x70437452543254bab4975376b4a542a575a4a274b483b5737563546372634263653284903240a7b9b39775a49764936474635463426390434031))).map Grid.toRows)
private def box11104_14_gram31_run0 : Option (Grid 12) := box11104_14_gram31_run0Rows.map Grid.ofRows
private theorem box11104_14_gram31_run0_eq : (box11104_14_gram30_left.bind (run row11104Orientation.signs 29 0x70437452543254bab4975376b4a542a575a4a274b483b5737563546372634263653284903240a7b9b39775a49764936474635463426390434031)) = box11104_14_gram31_run0 := by decide +kernel

private theorem box11104_14_gram31_run : box11104_14_gram30_left.bind (run row11104Orientation.signs 29 0x70437452543254bab4975376b4a542a575a4a274b483b5737563546372634263653284903240a7b9b39775a49764936474635463426390434031) = box11104_14_gram31_run0 :=
  box11104_14_gram31_run0_eq

def box11104_14_gram31 : Tree 12 := .close 29 0x70437452543254bab4975376b4a542a575a4a274b483b5737563546372634263653284903240a7b9b39775a49764936474635463426390434031
private theorem box11104_14_gram31_checked : box11104_14_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram31_run (by decide +kernel)

private def box11104_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram30_right.bind (run row11104Orientation.signs 30 0x42a54275746575a454a375635463a243a341a197a365a674a764a3647263a6536532a3413240a7b9a197a67497649164746342637163614340313240))).map Grid.toRows)
private def box11104_14_gram32_run0 : Option (Grid 12) := box11104_14_gram32_run0Rows.map Grid.ofRows
private theorem box11104_14_gram32_run0_eq : (box11104_14_gram30_right.bind (run row11104Orientation.signs 30 0x42a54275746575a454a375635463a243a341a197a365a674a764a3647263a6536532a3413240a7b9a197a67497649164746342637163614340313240)) = box11104_14_gram32_run0 := by decide +kernel

private theorem box11104_14_gram32_run : box11104_14_gram30_right.bind (run row11104Orientation.signs 30 0x42a54275746575a454a375635463a243a341a197a365a674a764a3647263a6536532a3413240a7b9a197a67497649164746342637163614340313240) = box11104_14_gram32_run0 :=
  box11104_14_gram32_run0_eq

def box11104_14_gram32 : Tree 12 := .close 30 0x42a54275746575a454a375635463a243a341a197a365a674a764a3647263a6536532a3413240a7b9a197a67497649164746342637163614340313240
private theorem box11104_14_gram32_checked : box11104_14_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram32_run (by decide +kernel)

def box11104_14_gram30 : Tree 12 := .split 9 0x7521a7b99764746372635163216375626532 3 4 (57574464720651) box11104_14_gram31 box11104_14_gram32
private theorem box11104_14_gram30_checked : box11104_14_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram30_run box11104_14_gram30_left_eq box11104_14_gram30_right_eq box11104_14_gram31_checked box11104_14_gram32_checked

def box11104_14_gram28 : Tree 12 := .split 9 0x726390433240743093647063604390414031 3 6 (59672527448499) box11104_14_gram29 box11104_14_gram30
private theorem box11104_14_gram28_checked : box11104_14_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram28_run box11104_14_gram28_left_eq box11104_14_gram28_right_eq box11104_14_gram29_checked box11104_14_gram30_checked

def box11104_14_gram18 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11104_14_gram19 box11104_14_gram28
private theorem box11104_14_gram18_checked : box11104_14_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram18_run box11104_14_gram18_left_eq box11104_14_gram18_right_eq box11104_14_gram19_checked box11104_14_gram28_checked

def box11104_14_gram4 : Tree 12 := .split 0 0x0 3 6 (49374472385236) box11104_14_gram5 box11104_14_gram18
theorem box11104_14_gram4_checked : box11104_14_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram4_run box11104_14_gram4_left_eq box11104_14_gram4_right_eq box11104_14_gram5_checked box11104_14_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
