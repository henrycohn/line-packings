module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram1_left.bind (run row8141Orientation.signs 6 0x96b776b996b7321040717031))).map Grid.toRows)
private def box8141_13_gram2_run0 : Option (Grid 12) := box8141_13_gram2_run0Rows.map Grid.ofRows
private theorem box8141_13_gram2_run0_eq : (box8141_13_gram1_left.bind (run row8141Orientation.signs 6 0x96b776b996b7321040717031)) = box8141_13_gram2_run0 := by decide +kernel

private theorem box8141_13_gram2_run : box8141_13_gram1_left.bind (run row8141Orientation.signs 6 0x96b776b996b7321040717031) = box8141_13_gram2_run0 :=
  box8141_13_gram2_run0_eq

private def box8141_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram2_run0 0 0 1 9 (83946102410897) false).map Grid.toRows)
private def box8141_13_gram2_left : Option (Grid 12) := box8141_13_gram2_leftRows.map Grid.ofRows
private theorem box8141_13_gram2_left_eq : splitChild? row8141Orientation.signs box8141_13_gram2_run0 0 0 1 9 (83946102410897) false = box8141_13_gram2_left := by decide +kernel

private def box8141_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram2_run0 0 0 1 9 (83946102410897) true).map Grid.toRows)
private def box8141_13_gram2_right : Option (Grid 12) := box8141_13_gram2_rightRows.map Grid.ofRows
private theorem box8141_13_gram2_right_eq : splitChild? row8141Orientation.signs box8141_13_gram2_run0 0 0 1 9 (83946102410897) true = box8141_13_gram2_right := by decide +kernel

private def box8141_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram2_left.bind (run row8141Orientation.signs 17 0x321021977295756272913291726192412190921076b9659896719641924190419031))).map Grid.toRows)
private def box8141_13_gram3_run0 : Option (Grid 12) := box8141_13_gram3_run0Rows.map Grid.ofRows
private theorem box8141_13_gram3_run0_eq : (box8141_13_gram2_left.bind (run row8141Orientation.signs 17 0x321021977295756272913291726192412190921076b9659896719641924190419031)) = box8141_13_gram3_run0 := by decide +kernel

private theorem box8141_13_gram3_run : box8141_13_gram2_left.bind (run row8141Orientation.signs 17 0x321021977295756272913291726192412190921076b9659896719641924190419031) = box8141_13_gram3_run0 :=
  box8141_13_gram3_run0_eq

def box8141_13_gram3 : Tree 12 := .close 17 0x321021977295756272913291726192412190921076b9659896719641924190419031
private theorem box8141_13_gram3_checked : box8141_13_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram3_run (by decide +kernel)

private def box8141_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
private def box8141_13_gram4_run0 : Option (Grid 12) := box8141_13_gram4_run0Rows.map Grid.ofRows
private theorem box8141_13_gram4_run0_eq : (box8141_13_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_13_gram4_run0 := by decide +kernel

private theorem box8141_13_gram4_run : box8141_13_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_13_gram4_run0 :=
  box8141_13_gram4_run0_eq

private def box8141_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram4_run0 0 0 1 7 (54910218254166) false).map Grid.toRows)
private def box8141_13_gram4_left : Option (Grid 12) := box8141_13_gram4_leftRows.map Grid.ofRows
private theorem box8141_13_gram4_left_eq : splitChild? row8141Orientation.signs box8141_13_gram4_run0 0 0 1 7 (54910218254166) false = box8141_13_gram4_left := by decide +kernel

private def box8141_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram4_run0 0 0 1 7 (54910218254166) true).map Grid.toRows)
private def box8141_13_gram4_right : Option (Grid 12) := box8141_13_gram4_rightRows.map Grid.ofRows
private theorem box8141_13_gram4_right_eq : splitChild? row8141Orientation.signs box8141_13_gram4_run0 0 0 1 7 (54910218254166) true = box8141_13_gram4_right := by decide +kernel

private def box8141_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram4_left.bind (run row8141Orientation.signs 13 0x97b67691967196b776b996b77691967176b996b776b996b1b197))).map Grid.toRows)
private def box8141_13_gram5_run0 : Option (Grid 12) := box8141_13_gram5_run0Rows.map Grid.ofRows
private theorem box8141_13_gram5_run0_eq : (box8141_13_gram4_left.bind (run row8141Orientation.signs 13 0x97b67691967196b776b996b77691967176b996b776b996b1b197)) = box8141_13_gram5_run0 := by decide +kernel

private theorem box8141_13_gram5_run : box8141_13_gram4_left.bind (run row8141Orientation.signs 13 0x97b67691967196b776b996b77691967176b996b776b996b1b197) = box8141_13_gram5_run0 :=
  box8141_13_gram5_run0_eq

def box8141_13_gram5 : Tree 12 := .close 13 0x97b67691967196b776b996b77691967176b996b776b996b1b197
private theorem box8141_13_gram5_checked : box8141_13_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram5_run (by decide +kernel)

private def box8141_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram4_right.bind (run row8141Orientation.signs 7 0xb27680417240b173907340717031))).map Grid.toRows)
private def box8141_13_gram6_run0 : Option (Grid 12) := box8141_13_gram6_run0Rows.map Grid.ofRows
private theorem box8141_13_gram6_run0_eq : (box8141_13_gram4_right.bind (run row8141Orientation.signs 7 0xb27680417240b173907340717031)) = box8141_13_gram6_run0 := by decide +kernel

private theorem box8141_13_gram6_run : box8141_13_gram4_right.bind (run row8141Orientation.signs 7 0xb27680417240b173907340717031) = box8141_13_gram6_run0 :=
  box8141_13_gram6_run0_eq

private def box8141_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram6_run0 0 0 1 9 (103744764544476) false).map Grid.toRows)
private def box8141_13_gram6_left : Option (Grid 12) := box8141_13_gram6_leftRows.map Grid.ofRows
private theorem box8141_13_gram6_left_eq : splitChild? row8141Orientation.signs box8141_13_gram6_run0 0 0 1 9 (103744764544476) false = box8141_13_gram6_left := by decide +kernel

private def box8141_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram6_run0 0 0 1 9 (103744764544476) true).map Grid.toRows)
private def box8141_13_gram6_right : Option (Grid 12) := box8141_13_gram6_rightRows.map Grid.ofRows
private theorem box8141_13_gram6_right_eq : splitChild? row8141Orientation.signs box8141_13_gram6_run0 0 0 1 9 (103744764544476) true = box8141_13_gram6_right := by decide +kernel

private def box8141_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram6_left.bind (run row8141Orientation.signs 12 0x9071703171b0b170b197b097b09470914091907190419031))).map Grid.toRows)
private def box8141_13_gram7_run0 : Option (Grid 12) := box8141_13_gram7_run0Rows.map Grid.ofRows
private theorem box8141_13_gram7_run0_eq : (box8141_13_gram6_left.bind (run row8141Orientation.signs 12 0x9071703171b0b170b197b097b09470914091907190419031)) = box8141_13_gram7_run0 := by decide +kernel

private theorem box8141_13_gram7_run : box8141_13_gram6_left.bind (run row8141Orientation.signs 12 0x9071703171b0b170b197b097b09470914091907190419031) = box8141_13_gram7_run0 :=
  box8141_13_gram7_run0_eq

def box8141_13_gram7 : Tree 12 := .close 12 0x9071703171b0b170b197b097b09470914091907190419031
private theorem box8141_13_gram7_checked : box8141_13_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram7_run (by decide +kernel)

private def box8141_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram6_right.bind (run row8141Orientation.signs 1 0x5194))).map Grid.toRows)
private def box8141_13_gram8_run0 : Option (Grid 12) := box8141_13_gram8_run0Rows.map Grid.ofRows
private theorem box8141_13_gram8_run0_eq : (box8141_13_gram6_right.bind (run row8141Orientation.signs 1 0x5194)) = box8141_13_gram8_run0 := by decide +kernel

private theorem box8141_13_gram8_run : box8141_13_gram6_right.bind (run row8141Orientation.signs 1 0x5194) = box8141_13_gram8_run0 :=
  box8141_13_gram8_run0_eq

private def box8141_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram8_run0 0 0 1 7 (68524181330085) false).map Grid.toRows)
private def box8141_13_gram8_left : Option (Grid 12) := box8141_13_gram8_leftRows.map Grid.ofRows
private theorem box8141_13_gram8_left_eq : splitChild? row8141Orientation.signs box8141_13_gram8_run0 0 0 1 7 (68524181330085) false = box8141_13_gram8_left := by decide +kernel

private def box8141_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram8_run0 0 0 1 7 (68524181330085) true).map Grid.toRows)
private def box8141_13_gram8_right : Option (Grid 12) := box8141_13_gram8_rightRows.map Grid.ofRows
private theorem box8141_13_gram8_right_eq : splitChild? row8141Orientation.signs box8141_13_gram8_run0 0 0 1 7 (68524181330085) true = box8141_13_gram8_right := by decide +kernel

private def box8141_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram8_left.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864816496714071724087b976b9a9b8519896b781946194986476b17491967151b896b7b17376b1b370b17396b1b071b061b32132402140b1974371607140717031))).map Grid.toRows)
private def box8141_13_gram9_run0 : Option (Grid 12) := box8141_13_gram9_run0Rows.map Grid.ofRows
private theorem box8141_13_gram9_run0_eq : (box8141_13_gram8_left.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864816496714071724087b976b9a9b8519896b781946194986476b17491967151b896b7b17376b1b370b17396b1b071b061b32132402140b1974371607140717031)) = box8141_13_gram9_run0 := by decide +kernel

private def box8141_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram9_run0.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864))).map Grid.toRows)
private def box8141_13_gram9_run32 : Option (Grid 12) := box8141_13_gram9_run32Rows.map Grid.ofRows
private theorem box8141_13_gram9_run32_eq : (box8141_13_gram9_run0.bind (run row8141Orientation.signs 32 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864)) = box8141_13_gram9_run32 := by decide +kernel

private def box8141_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram9_run32.bind (run row8141Orientation.signs 3 0x40a7a486a684))).map Grid.toRows)
private def box8141_13_gram9_run64 : Option (Grid 12) := box8141_13_gram9_run64Rows.map Grid.ofRows
private theorem box8141_13_gram9_run64_eq : (box8141_13_gram9_run32.bind (run row8141Orientation.signs 3 0x40a7a486a684)) = box8141_13_gram9_run64 := by decide +kernel

private theorem box8141_13_gram9_run : box8141_13_gram8_left.bind (run row8141Orientation.signs 67 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864816496714071724087b976b9a9b8519896b781946194986476b17491967151b896b7b17376b1b370b17396b1b071b061b32132402140b1974371607140717031) = box8141_13_gram9_run64 :=
  run_from_eq row8141Orientation.signs 32 35 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864816496714071724087b976b9a9b8519896b781946194986476b17491967151b896b7b17376b1b370b17396b1b071b061b32132402140b1974371607140717031 box8141_13_gram9_run0_eq (run_from_eq row8141Orientation.signs 32 3 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864 box8141_13_gram9_run32_eq (box8141_13_gram9_run64_eq))

def box8141_13_gram9 : Tree 12 := .close 67 0x40a7a486a684a062a671a271607140712170724076b974a896b7a18772b6a486b2a5a684a18461748164a2b1a671967187b976b9a1b874a8a49896b7b276a1b56194a1849864816496714071724087b976b9a9b8519896b781946194986476b17491967151b896b7b17376b1b370b17396b1b071b061b32132402140b1974371607140717031
private theorem box8141_13_gram9_checked : box8141_13_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram9_run (by decide +kernel)

private def box8141_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram8_right.bind (run row8141Orientation.signs 20 0xb07151b8b173b370b085b098b062b2a5a285806282b6b276809190417240b1989073437160717031))).map Grid.toRows)
private def box8141_13_gram10_run0 : Option (Grid 12) := box8141_13_gram10_run0Rows.map Grid.ofRows
private theorem box8141_13_gram10_run0_eq : (box8141_13_gram8_right.bind (run row8141Orientation.signs 20 0xb07151b8b173b370b085b098b062b2a5a285806282b6b276809190417240b1989073437160717031)) = box8141_13_gram10_run0 := by decide +kernel

private theorem box8141_13_gram10_run : box8141_13_gram8_right.bind (run row8141Orientation.signs 20 0xb07151b8b173b370b085b098b062b2a5a285806282b6b276809190417240b1989073437160717031) = box8141_13_gram10_run0 :=
  box8141_13_gram10_run0_eq

private def box8141_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram10_run0 0 0 1 9 (113644095611265) false).map Grid.toRows)
private def box8141_13_gram10_left : Option (Grid 12) := box8141_13_gram10_leftRows.map Grid.ofRows
private theorem box8141_13_gram10_left_eq : splitChild? row8141Orientation.signs box8141_13_gram10_run0 0 0 1 9 (113644095611265) false = box8141_13_gram10_left := by decide +kernel

private def box8141_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram10_run0 0 0 1 9 (113644095611265) true).map Grid.toRows)
private def box8141_13_gram10_right : Option (Grid 12) := box8141_13_gram10_rightRows.map Grid.ofRows
private theorem box8141_13_gram10_right_eq : splitChild? row8141Orientation.signs box8141_13_gram10_run0 0 0 1 9 (113644095611265) true = box8141_13_gram10_right := by decide +kernel

private def box8141_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram10_left.bind (run row8141Orientation.signs 32 0x6052659165215190219092505198509896b7809561949864506276b165916091967151905198509896b780956194986476b1809196719071509896b790b761949864b173806296b176b1b0716071b32132402140b197b194b473b17376b1749180915091409190419031b370))).map Grid.toRows)
private def box8141_13_gram11_run0 : Option (Grid 12) := box8141_13_gram11_run0Rows.map Grid.ofRows
private theorem box8141_13_gram11_run0_eq : (box8141_13_gram10_left.bind (run row8141Orientation.signs 32 0x6052659165215190219092505198509896b7809561949864506276b165916091967151905198509896b780956194986476b1809196719071509896b790b761949864b173806296b176b1b0716071b32132402140b197b194b473b17376b1749180915091409190419031b370)) = box8141_13_gram11_run0 := by decide +kernel

private def box8141_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram11_run0.bind (run row8141Orientation.signs 22 0x6052659165215190219092505198509896b7809561949864506276b165916091967151905198509896b78095))).map Grid.toRows)
private def box8141_13_gram11_run32 : Option (Grid 12) := box8141_13_gram11_run32Rows.map Grid.ofRows
private theorem box8141_13_gram11_run32_eq : (box8141_13_gram11_run0.bind (run row8141Orientation.signs 22 0x6052659165215190219092505198509896b7809561949864506276b165916091967151905198509896b78095)) = box8141_13_gram11_run32 := by decide +kernel

private theorem box8141_13_gram11_run : box8141_13_gram10_left.bind (run row8141Orientation.signs 54 0x6052659165215190219092505198509896b7809561949864506276b165916091967151905198509896b780956194986476b1809196719071509896b790b761949864b173806296b176b1b0716071b32132402140b197b194b473b17376b1749180915091409190419031b370) = box8141_13_gram11_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0x6052659165215190219092505198509896b7809561949864506276b165916091967151905198509896b780956194986476b1809196719071509896b790b761949864b173806296b176b1b0716071b32132402140b197b194b473b17376b1749180915091409190419031b370 box8141_13_gram11_run0_eq (box8141_13_gram11_run32_eq)

def box8141_13_gram11 : Tree 12 := .close 54 0x6052659165215190219092505198509896b7809561949864506276b165916091967151905198509896b780956194986476b1809196719071509896b790b761949864b173806296b176b1b0716071b32132402140b197b194b473b17376b1749180915091409190419031b370
private theorem box8141_13_gram11_checked : box8141_13_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram11_run (by decide +kernel)

private def box8141_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram10_right.bind (run row8141Orientation.signs 18 0xb194b473b370b071b194b473b173b370b071b194b473b370b071b194b473b1739031b370))).map Grid.toRows)
private def box8141_13_gram12_run0 : Option (Grid 12) := box8141_13_gram12_run0Rows.map Grid.ofRows
private theorem box8141_13_gram12_run0_eq : (box8141_13_gram10_right.bind (run row8141Orientation.signs 18 0xb194b473b370b071b194b473b173b370b071b194b473b370b071b194b473b1739031b370)) = box8141_13_gram12_run0 := by decide +kernel

private theorem box8141_13_gram12_run : box8141_13_gram10_right.bind (run row8141Orientation.signs 18 0xb194b473b370b071b194b473b173b370b071b194b473b370b071b194b473b1739031b370) = box8141_13_gram12_run0 :=
  box8141_13_gram12_run0_eq

private def box8141_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram12_run0 0 0 1 7 (75331162868045) false).map Grid.toRows)
private def box8141_13_gram12_left : Option (Grid 12) := box8141_13_gram12_leftRows.map Grid.ofRows
private theorem box8141_13_gram12_left_eq : splitChild? row8141Orientation.signs box8141_13_gram12_run0 0 0 1 7 (75331162868045) false = box8141_13_gram12_left := by decide +kernel

private def box8141_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram12_run0 0 0 1 7 (75331162868045) true).map Grid.toRows)
private def box8141_13_gram12_right : Option (Grid 12) := box8141_13_gram12_rightRows.map Grid.ofRows
private theorem box8141_13_gram12_right_eq : splitChild? row8141Orientation.signs box8141_13_gram12_run0 0 0 1 7 (75331162868045) true = box8141_13_gram12_right := by decide +kernel

private def box8141_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram12_left.bind (run row8141Orientation.signs 32 0xa176a684a184816476b1a470a486a052a2b1a6712170a1b8509872b6b276a1b5b2a5a2856194a184986481648062506276b16071519896b782b6b2766194986496b176b1724096b76194b17376b1809140719041b37081b951b850b896b7b197b19476b17491b47140717031))).map Grid.toRows)
private def box8141_13_gram13_run0 : Option (Grid 12) := box8141_13_gram13_run0Rows.map Grid.ofRows
private theorem box8141_13_gram13_run0_eq : (box8141_13_gram12_left.bind (run row8141Orientation.signs 32 0xa176a684a184816476b1a470a486a052a2b1a6712170a1b8509872b6b276a1b5b2a5a2856194a184986481648062506276b16071519896b782b6b2766194986496b176b1724096b76194b17376b1809140719041b37081b951b850b896b7b197b19476b17491b47140717031)) = box8141_13_gram13_run0 := by decide +kernel

private def box8141_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram13_run0.bind (run row8141Orientation.signs 22 0xa176a684a184816476b1a470a486a052a2b1a6712170a1b8509872b6b276a1b5b2a5a2856194a18498648164))).map Grid.toRows)
private def box8141_13_gram13_run32 : Option (Grid 12) := box8141_13_gram13_run32Rows.map Grid.ofRows
private theorem box8141_13_gram13_run32_eq : (box8141_13_gram13_run0.bind (run row8141Orientation.signs 22 0xa176a684a184816476b1a470a486a052a2b1a6712170a1b8509872b6b276a1b5b2a5a2856194a18498648164)) = box8141_13_gram13_run32 := by decide +kernel

private theorem box8141_13_gram13_run : box8141_13_gram12_left.bind (run row8141Orientation.signs 54 0xa176a684a184816476b1a470a486a052a2b1a6712170a1b8509872b6b276a1b5b2a5a2856194a184986481648062506276b16071519896b782b6b2766194986496b176b1724096b76194b17376b1809140719041b37081b951b850b896b7b197b19476b17491b47140717031) = box8141_13_gram13_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0xa176a684a184816476b1a470a486a052a2b1a6712170a1b8509872b6b276a1b5b2a5a2856194a184986481648062506276b16071519896b782b6b2766194986496b176b1724096b76194b17376b1809140719041b37081b951b850b896b7b197b19476b17491b47140717031 box8141_13_gram13_run0_eq (box8141_13_gram13_run32_eq)

def box8141_13_gram13 : Tree 12 := .close 54 0xa176a684a184816476b1a470a486a052a2b1a6712170a1b8509872b6b276a1b5b2a5a2856194a184986481648062506276b16071519896b782b6b2766194986496b176b1724096b76194b17376b1809140719041b37081b951b850b896b7b197b19476b17491b47140717031
private theorem box8141_13_gram13_checked : box8141_13_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram13_run (by decide +kernel)

private def box8141_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram12_right.bind (run row8141Orientation.signs 9 0xb471b37081b951b8b194b473b17343717031))).map Grid.toRows)
private def box8141_13_gram14_run0 : Option (Grid 12) := box8141_13_gram14_run0Rows.map Grid.ofRows
private theorem box8141_13_gram14_run0_eq : (box8141_13_gram12_right.bind (run row8141Orientation.signs 9 0xb471b37081b951b8b194b473b17343717031)) = box8141_13_gram14_run0 := by decide +kernel

private theorem box8141_13_gram14_run : box8141_13_gram12_right.bind (run row8141Orientation.signs 9 0xb471b37081b951b8b194b473b17343717031) = box8141_13_gram14_run0 :=
  box8141_13_gram14_run0_eq

private def box8141_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram14_run0 0 0 1 9 (118593761144660) false).map Grid.toRows)
private def box8141_13_gram14_left : Option (Grid 12) := box8141_13_gram14_leftRows.map Grid.ofRows
private theorem box8141_13_gram14_left_eq : splitChild? row8141Orientation.signs box8141_13_gram14_run0 0 0 1 9 (118593761144660) false = box8141_13_gram14_left := by decide +kernel

private def box8141_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram14_run0 0 0 1 9 (118593761144660) true).map Grid.toRows)
private def box8141_13_gram14_right : Option (Grid 12) := box8141_13_gram14_rightRows.map Grid.ofRows
private theorem box8141_13_gram14_right_eq : splitChild? row8141Orientation.signs box8141_13_gram14_run0 0 0 1 9 (118593761144660) true = box8141_13_gram14_right := by decide +kernel

private def box8141_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram14_left.bind (run row8141Orientation.signs 14 0x5198a1849864816472619641619496b776b1619496b7b19476b1b491))).map Grid.toRows)
private def box8141_13_gram15_run0 : Option (Grid 12) := box8141_13_gram15_run0Rows.map Grid.ofRows
private theorem box8141_13_gram15_run0_eq : (box8141_13_gram14_left.bind (run row8141Orientation.signs 14 0x5198a1849864816472619641619496b776b1619496b7b19476b1b491)) = box8141_13_gram15_run0 := by decide +kernel

private theorem box8141_13_gram15_run : box8141_13_gram14_left.bind (run row8141Orientation.signs 14 0x5198a1849864816472619641619496b776b1619496b7b19476b1b491) = box8141_13_gram15_run0 :=
  box8141_13_gram15_run0_eq

private def box8141_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram15_run0 0 0 1 7 (78734653637025) false).map Grid.toRows)
private def box8141_13_gram15_left : Option (Grid 12) := box8141_13_gram15_leftRows.map Grid.ofRows
private theorem box8141_13_gram15_left_eq : splitChild? row8141Orientation.signs box8141_13_gram15_run0 0 0 1 7 (78734653637025) false = box8141_13_gram15_left := by decide +kernel

private def box8141_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram15_run0 0 0 1 7 (78734653637025) true).map Grid.toRows)
private def box8141_13_gram15_right : Option (Grid 12) := box8141_13_gram15_rightRows.map Grid.ofRows
private theorem box8141_13_gram15_right_eq : splitChild? row8141Orientation.signs box8141_13_gram15_run0 0 0 1 7 (78734653637025) true = box8141_13_gram15_right := by decide +kernel

private def box8141_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram15_left.bind (run row8141Orientation.signs 18 0x742074a872b642b6b2a5876476b1a2b1b491ba714071a1b8b197a1b5b173749170312170))).map Grid.toRows)
private def box8141_13_gram16_run0 : Option (Grid 12) := box8141_13_gram16_run0Rows.map Grid.ofRows
private theorem box8141_13_gram16_run0_eq : (box8141_13_gram15_left.bind (run row8141Orientation.signs 18 0x742074a872b642b6b2a5876476b1a2b1b491ba714071a1b8b197a1b5b173749170312170)) = box8141_13_gram16_run0 := by decide +kernel

private theorem box8141_13_gram16_run : box8141_13_gram15_left.bind (run row8141Orientation.signs 18 0x742074a872b642b6b2a5876476b1a2b1b491ba714071a1b8b197a1b5b173749170312170) = box8141_13_gram16_run0 :=
  box8141_13_gram16_run0_eq

def box8141_13_gram16 : Tree 12 := .close 18 0x742074a872b642b6b2a5876476b1a2b1b491ba714071a1b8b197a1b5b173749170312170
private theorem box8141_13_gram16_checked : box8141_13_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram16_run (by decide +kernel)

private def box8141_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram15_right.bind (run row8141Orientation.signs 5 0x96b776b19041b1737031))).map Grid.toRows)
private def box8141_13_gram17_run0 : Option (Grid 12) := box8141_13_gram17_run0Rows.map Grid.ofRows
private theorem box8141_13_gram17_run0_eq : (box8141_13_gram15_right.bind (run row8141Orientation.signs 5 0x96b776b19041b1737031)) = box8141_13_gram17_run0 := by decide +kernel

private theorem box8141_13_gram17_run : box8141_13_gram15_right.bind (run row8141Orientation.signs 5 0x96b776b19041b1737031) = box8141_13_gram17_run0 :=
  box8141_13_gram17_run0_eq

private def box8141_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram17_run0 0 0 1 9 (116118928377962) false).map Grid.toRows)
private def box8141_13_gram17_left : Option (Grid 12) := box8141_13_gram17_leftRows.map Grid.ofRows
private theorem box8141_13_gram17_left_eq : splitChild? row8141Orientation.signs box8141_13_gram17_run0 0 0 1 9 (116118928377962) false = box8141_13_gram17_left := by decide +kernel

private def box8141_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram17_run0 0 0 1 9 (116118928377962) true).map Grid.toRows)
private def box8141_13_gram17_right : Option (Grid 12) := box8141_13_gram17_rightRows.map Grid.ofRows
private theorem box8141_13_gram17_right_eq : splitChild? row8141Orientation.signs box8141_13_gram17_run0 0 0 1 9 (116118928377962) true = box8141_13_gram17_right := by decide +kernel

private def box8141_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram17_left.bind (run row8141Orientation.signs 16 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b57491))).map Grid.toRows)
private def box8141_13_gram18_run0 : Option (Grid 12) := box8141_13_gram18_run0Rows.map Grid.ofRows
private theorem box8141_13_gram18_run0_eq : (box8141_13_gram17_left.bind (run row8141Orientation.signs 16 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b57491)) = box8141_13_gram18_run0 := by decide +kernel

private theorem box8141_13_gram18_run : box8141_13_gram17_left.bind (run row8141Orientation.signs 16 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b57491) = box8141_13_gram18_run0 :=
  box8141_13_gram18_run0_eq

def box8141_13_gram18 : Tree 12 := .close 16 0x742074a872b642b6b2a5876476b1a2b1b491ba7140712170a1b8b197a1b57491
private theorem box8141_13_gram18_checked : box8141_13_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram18_run (by decide +kernel)

private def box8141_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram17_right.bind (run row8141Orientation.signs 28 0x219551b2b2619241217072b6b2a5a2712170a1b8a1b581645190519861949864724096b7816476b1509140715190b197b194619490719641))).map Grid.toRows)
private def box8141_13_gram19_run0 : Option (Grid 12) := box8141_13_gram19_run0Rows.map Grid.ofRows
private theorem box8141_13_gram19_run0_eq : (box8141_13_gram17_right.bind (run row8141Orientation.signs 28 0x219551b2b2619241217072b6b2a5a2712170a1b8a1b581645190519861949864724096b7816476b1509140715190b197b194619490719641)) = box8141_13_gram19_run0 := by decide +kernel

private theorem box8141_13_gram19_run : box8141_13_gram17_right.bind (run row8141Orientation.signs 28 0x219551b2b2619241217072b6b2a5a2712170a1b8a1b581645190519861949864724096b7816476b1509140715190b197b194619490719641) = box8141_13_gram19_run0 :=
  box8141_13_gram19_run0_eq

def box8141_13_gram19 : Tree 12 := .close 28 0x219551b2b2619241217072b6b2a5a2712170a1b8a1b581645190519861949864724096b7816476b1509140715190b197b194619490719641
private theorem box8141_13_gram19_checked : box8141_13_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram19_run (by decide +kernel)

def box8141_13_gram17 : Tree 12 := .split 5 0x96b776b19041b1737031 1 9 (116118928377962) box8141_13_gram18 box8141_13_gram19
private theorem box8141_13_gram17_checked : box8141_13_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram17_run box8141_13_gram17_left_eq box8141_13_gram17_right_eq box8141_13_gram18_checked box8141_13_gram19_checked

def box8141_13_gram15 : Tree 12 := .split 14 0x5198a1849864816472619641619496b776b1619496b7b19476b1b491 1 7 (78734653637025) box8141_13_gram16 box8141_13_gram17
private theorem box8141_13_gram15_checked : box8141_13_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram15_run box8141_13_gram15_left_eq box8141_13_gram15_right_eq box8141_13_gram16_checked box8141_13_gram17_checked

private def box8141_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram14_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_13_gram20_run0 : Option (Grid 12) := box8141_13_gram20_run0Rows.map Grid.ofRows
private theorem box8141_13_gram20_run0_eq : (box8141_13_gram14_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_13_gram20_run0 := by decide +kernel

private theorem box8141_13_gram20_run : box8141_13_gram14_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_13_gram20_run0 :=
  box8141_13_gram20_run0_eq

private def box8141_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram20_run0 0 0 1 7 (78734653637025) false).map Grid.toRows)
private def box8141_13_gram20_left : Option (Grid 12) := box8141_13_gram20_leftRows.map Grid.ofRows
private theorem box8141_13_gram20_left_eq : splitChild? row8141Orientation.signs box8141_13_gram20_run0 0 0 1 7 (78734653637025) false = box8141_13_gram20_left := by decide +kernel

private def box8141_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram20_run0 0 0 1 7 (78734653637025) true).map Grid.toRows)
private def box8141_13_gram20_right : Option (Grid 12) := box8141_13_gram20_rightRows.map Grid.ofRows
private theorem box8141_13_gram20_right_eq : splitChild? row8141Orientation.signs box8141_13_gram20_run0 0 0 1 7 (78734653637025) true = box8141_13_gram20_right := by decide +kernel

private def box8141_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram20_left.bind (run row8141Orientation.signs 24 0xa1848164519872b6b2a5a285619498648164964196b782b6b27676b1619496b776b19041724050b8b197907140717031))).map Grid.toRows)
private def box8141_13_gram21_run0 : Option (Grid 12) := box8141_13_gram21_run0Rows.map Grid.ofRows
private theorem box8141_13_gram21_run0_eq : (box8141_13_gram20_left.bind (run row8141Orientation.signs 24 0xa1848164519872b6b2a5a285619498648164964196b782b6b27676b1619496b776b19041724050b8b197907140717031)) = box8141_13_gram21_run0 := by decide +kernel

private theorem box8141_13_gram21_run : box8141_13_gram20_left.bind (run row8141Orientation.signs 24 0xa1848164519872b6b2a5a285619498648164964196b782b6b27676b1619496b776b19041724050b8b197907140717031) = box8141_13_gram21_run0 :=
  box8141_13_gram21_run0_eq

private def box8141_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram21_run0 0 0 1 9 (121068593911357) false).map Grid.toRows)
private def box8141_13_gram21_left : Option (Grid 12) := box8141_13_gram21_leftRows.map Grid.ofRows
private theorem box8141_13_gram21_left_eq : splitChild? row8141Orientation.signs box8141_13_gram21_run0 0 0 1 9 (121068593911357) false = box8141_13_gram21_left := by decide +kernel

private def box8141_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram21_run0 0 0 1 9 (121068593911357) true).map Grid.toRows)
private def box8141_13_gram21_right : Option (Grid 12) := box8141_13_gram21_rightRows.map Grid.ofRows
private theorem box8141_13_gram21_right_eq : splitChild? row8141Orientation.signs box8141_13_gram21_run0 0 0 1 9 (121068593911357) true = box8141_13_gram21_right := by decide +kernel

private def box8141_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram21_left.bind (run row8141Orientation.signs 32 0xa74272a1a27142717241a480a470a1702170724074a880a7a187a08772b642b6b2a58764a05276b1a2b1b4915091ba7140712170724051baa1b8b197a1b561947491809190415190))).map Grid.toRows)
private def box8141_13_gram22_run0 : Option (Grid 12) := box8141_13_gram22_run0Rows.map Grid.ofRows
private theorem box8141_13_gram22_run0_eq : (box8141_13_gram21_left.bind (run row8141Orientation.signs 32 0xa74272a1a27142717241a480a470a1702170724074a880a7a187a08772b642b6b2a58764a05276b1a2b1b4915091ba7140712170724051baa1b8b197a1b561947491809190415190)) = box8141_13_gram22_run0 := by decide +kernel

private def box8141_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram22_run0.bind (run row8141Orientation.signs 4 0xa74272a1a2714271))).map Grid.toRows)
private def box8141_13_gram22_run32 : Option (Grid 12) := box8141_13_gram22_run32Rows.map Grid.ofRows
private theorem box8141_13_gram22_run32_eq : (box8141_13_gram22_run0.bind (run row8141Orientation.signs 4 0xa74272a1a2714271)) = box8141_13_gram22_run32 := by decide +kernel

private theorem box8141_13_gram22_run : box8141_13_gram21_left.bind (run row8141Orientation.signs 36 0xa74272a1a27142717241a480a470a1702170724074a880a7a187a08772b642b6b2a58764a05276b1a2b1b4915091ba7140712170724051baa1b8b197a1b561947491809190415190) = box8141_13_gram22_run32 :=
  run_from_eq row8141Orientation.signs 32 4 0xa74272a1a27142717241a480a470a1702170724074a880a7a187a08772b642b6b2a58764a05276b1a2b1b4915091ba7140712170724051baa1b8b197a1b561947491809190415190 box8141_13_gram22_run0_eq (box8141_13_gram22_run32_eq)

def box8141_13_gram22 : Tree 12 := .close 36 0xa74272a1a27142717241a480a470a1702170724074a880a7a187a08772b642b6b2a58764a05276b1a2b1b4915091ba7140712170724051baa1b8b197a1b561947491809190415190
private theorem box8141_13_gram22_checked : box8141_13_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram22_run (by decide +kernel)

private def box8141_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram21_right.bind (run row8141Orientation.signs 32 0x20959085986450b250929042b261924196212170724072b642b6b2a592a55091a971a271a1b8a1b5816451986194986496b1b491b071407151902170b197b194b49174918091))).map Grid.toRows)
private def box8141_13_gram23_run0 : Option (Grid 12) := box8141_13_gram23_run0Rows.map Grid.ofRows
private theorem box8141_13_gram23_run0_eq : (box8141_13_gram21_right.bind (run row8141Orientation.signs 32 0x20959085986450b250929042b261924196212170724072b642b6b2a592a55091a971a271a1b8a1b5816451986194986496b1b491b071407151902170b197b194b49174918091)) = box8141_13_gram23_run0 := by decide +kernel

private def box8141_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram23_run0.bind (run row8141Orientation.signs 3 0x209590859864))).map Grid.toRows)
private def box8141_13_gram23_run32 : Option (Grid 12) := box8141_13_gram23_run32Rows.map Grid.ofRows
private theorem box8141_13_gram23_run32_eq : (box8141_13_gram23_run0.bind (run row8141Orientation.signs 3 0x209590859864)) = box8141_13_gram23_run32 := by decide +kernel

private theorem box8141_13_gram23_run : box8141_13_gram21_right.bind (run row8141Orientation.signs 35 0x20959085986450b250929042b261924196212170724072b642b6b2a592a55091a971a271a1b8a1b5816451986194986496b1b491b071407151902170b197b194b49174918091) = box8141_13_gram23_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x20959085986450b250929042b261924196212170724072b642b6b2a592a55091a971a271a1b8a1b5816451986194986496b1b491b071407151902170b197b194b49174918091 box8141_13_gram23_run0_eq (box8141_13_gram23_run32_eq)

def box8141_13_gram23 : Tree 12 := .close 35 0x20959085986450b250929042b261924196212170724072b642b6b2a592a55091a971a271a1b8a1b5816451986194986496b1b491b071407151902170b197b194b49174918091
private theorem box8141_13_gram23_checked : box8141_13_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram23_run (by decide +kernel)

def box8141_13_gram21 : Tree 12 := .split 24 0xa1848164519872b6b2a5a285619498648164964196b782b6b27676b1619496b776b19041724050b8b197907140717031 1 9 (121068593911357) box8141_13_gram22 box8141_13_gram23
private theorem box8141_13_gram21_checked : box8141_13_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram21_run box8141_13_gram21_left_eq box8141_13_gram21_right_eq box8141_13_gram22_checked box8141_13_gram23_checked

private def box8141_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram20_right.bind (run row8141Orientation.signs 24 0x219551b2b26192412170724072b6b2a5a2712170a1b8a1b5816472615190619496b151b850b890b7b197b07190717031))).map Grid.toRows)
private def box8141_13_gram24_run0 : Option (Grid 12) := box8141_13_gram24_run0Rows.map Grid.ofRows
private theorem box8141_13_gram24_run0_eq : (box8141_13_gram20_right.bind (run row8141Orientation.signs 24 0x219551b2b26192412170724072b6b2a5a2712170a1b8a1b5816472615190619496b151b850b890b7b197b07190717031)) = box8141_13_gram24_run0 := by decide +kernel

private theorem box8141_13_gram24_run : box8141_13_gram20_right.bind (run row8141Orientation.signs 24 0x219551b2b26192412170724072b6b2a5a2712170a1b8a1b5816472615190619496b151b850b890b7b197b07190717031) = box8141_13_gram24_run0 :=
  box8141_13_gram24_run0_eq

def box8141_13_gram24 : Tree 12 := .close 24 0x219551b2b26192412170724072b6b2a5a2712170a1b8a1b5816472615190619496b151b850b890b7b197b07190717031
private theorem box8141_13_gram24_checked : box8141_13_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram24_run (by decide +kernel)

def box8141_13_gram20 : Tree 12 := .split 1 0xb194 1 7 (78734653637025) box8141_13_gram21 box8141_13_gram24
private theorem box8141_13_gram20_checked : box8141_13_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram20_run box8141_13_gram20_left_eq box8141_13_gram20_right_eq box8141_13_gram21_checked box8141_13_gram24_checked

def box8141_13_gram14 : Tree 12 := .split 9 0xb471b37081b951b8b194b473b17343717031 1 9 (118593761144660) box8141_13_gram15 box8141_13_gram20
private theorem box8141_13_gram14_checked : box8141_13_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram14_run box8141_13_gram14_left_eq box8141_13_gram14_right_eq box8141_13_gram15_checked box8141_13_gram20_checked

def box8141_13_gram12 : Tree 12 := .split 18 0xb194b473b370b071b194b473b173b370b071b194b473b370b071b194b473b1739031b370 1 7 (75331162868045) box8141_13_gram13 box8141_13_gram14
private theorem box8141_13_gram12_checked : box8141_13_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram12_run box8141_13_gram12_left_eq box8141_13_gram12_right_eq box8141_13_gram13_checked box8141_13_gram14_checked

def box8141_13_gram10 : Tree 12 := .split 20 0xb07151b8b173b370b085b098b062b2a5a285806282b6b276809190417240b1989073437160717031 1 9 (113644095611265) box8141_13_gram11 box8141_13_gram12
private theorem box8141_13_gram10_checked : box8141_13_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram10_run box8141_13_gram10_left_eq box8141_13_gram10_right_eq box8141_13_gram11_checked box8141_13_gram12_checked

def box8141_13_gram8 : Tree 12 := .split 1 0x5194 1 7 (68524181330085) box8141_13_gram9 box8141_13_gram10
private theorem box8141_13_gram8_checked : box8141_13_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram8_run box8141_13_gram8_left_eq box8141_13_gram8_right_eq box8141_13_gram9_checked box8141_13_gram10_checked

def box8141_13_gram6 : Tree 12 := .split 7 0xb27680417240b173907340717031 1 9 (103744764544476) box8141_13_gram7 box8141_13_gram8
private theorem box8141_13_gram6_checked : box8141_13_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram6_run box8141_13_gram6_left_eq box8141_13_gram6_right_eq box8141_13_gram7_checked box8141_13_gram8_checked

def box8141_13_gram4 : Tree 12 := .split 2 0xb198b194 1 7 (54910218254166) box8141_13_gram5 box8141_13_gram6
private theorem box8141_13_gram4_checked : box8141_13_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram4_run box8141_13_gram4_left_eq box8141_13_gram4_right_eq box8141_13_gram5_checked box8141_13_gram6_checked

def box8141_13_gram2 : Tree 12 := .split 6 0x96b776b996b7321040717031 1 9 (83946102410897) box8141_13_gram3 box8141_13_gram4
theorem box8141_13_gram2_checked : box8141_13_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram2_run box8141_13_gram2_left_eq box8141_13_gram2_right_eq box8141_13_gram3_checked box8141_13_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
