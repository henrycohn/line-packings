module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

/-! # Gram checks for row 11104 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_12_gram4_run : box11104_12_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_12_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_12_gram3_left

private def box11104_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram3_left 0 0 3 6 (47873295498096) false).map Grid.toRows)
private def box11104_12_gram4_left : Option (Grid 12) := box11104_12_gram4_leftRows.map Grid.ofRows
private theorem box11104_12_gram4_left_eq : splitChild? row11104Orientation.signs box11104_12_gram3_left 0 0 3 6 (47873295498096) false = box11104_12_gram4_left := by decide +kernel

private def box11104_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram3_left 0 0 3 6 (47873295498096) true).map Grid.toRows)
private def box11104_12_gram4_right : Option (Grid 12) := box11104_12_gram4_rightRows.map Grid.ofRows
private theorem box11104_12_gram4_right_eq : splitChild? row11104Orientation.signs box11104_12_gram3_left 0 0 3 6 (47873295498096) true = box11104_12_gram4_right := by decide +kernel

private def box11104_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram4_left.bind (run row11104Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11104_12_gram5_run0 : Option (Grid 12) := box11104_12_gram5_run0Rows.map Grid.ofRows
private theorem box11104_12_gram5_run0_eq : (box11104_12_gram4_left.bind (run row11104Orientation.signs 1 0x9364)) = box11104_12_gram5_run0 := by decide +kernel

private theorem box11104_12_gram5_run : box11104_12_gram4_left.bind (run row11104Orientation.signs 1 0x9364) = box11104_12_gram5_run0 :=
  box11104_12_gram5_run0_eq

private def box11104_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram5_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11104_12_gram5_left : Option (Grid 12) := box11104_12_gram5_leftRows.map Grid.ofRows
private theorem box11104_12_gram5_left_eq : splitChild? row11104Orientation.signs box11104_12_gram5_run0 0 0 3 4 (46096731560641) false = box11104_12_gram5_left := by decide +kernel

private def box11104_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram5_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11104_12_gram5_right : Option (Grid 12) := box11104_12_gram5_rightRows.map Grid.ofRows
private theorem box11104_12_gram5_right_eq : splitChild? row11104Orientation.signs box11104_12_gram5_run0 0 0 3 4 (46096731560641) true = box11104_12_gram5_right := by decide +kernel

private def box11104_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram5_left.bind (run row11104Orientation.signs 12 0xb1839043934190316031b397936491649143814361434031))).map Grid.toRows)
private def box11104_12_gram6_run0 : Option (Grid 12) := box11104_12_gram6_run0Rows.map Grid.ofRows
private theorem box11104_12_gram6_run0_eq : (box11104_12_gram5_left.bind (run row11104Orientation.signs 12 0xb1839043934190316031b397936491649143814361434031)) = box11104_12_gram6_run0 := by decide +kernel

private theorem box11104_12_gram6_run : box11104_12_gram5_left.bind (run row11104Orientation.signs 12 0xb1839043934190316031b397936491649143814361434031) = box11104_12_gram6_run0 :=
  box11104_12_gram6_run0_eq

private def box11104_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram6_run0 0 0 3 6 (37230728491277) false).map Grid.toRows)
private def box11104_12_gram6_left : Option (Grid 12) := box11104_12_gram6_leftRows.map Grid.ofRows
private theorem box11104_12_gram6_left_eq : splitChild? row11104Orientation.signs box11104_12_gram6_run0 0 0 3 6 (37230728491277) false = box11104_12_gram6_left := by decide +kernel

private def box11104_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram6_run0 0 0 3 6 (37230728491277) true).map Grid.toRows)
private def box11104_12_gram6_right : Option (Grid 12) := box11104_12_gram6_rightRows.map Grid.ofRows
private theorem box11104_12_gram6_right_eq : splitChild? row11104Orientation.signs box11104_12_gram6_run0 0 0 3 6 (37230728491277) true = box11104_12_gram6_right := by decide +kernel

private def box11104_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram6_left.bind (run row11104Orientation.signs 32 0xa054546340535043a04250426532324054baa0b953b8b097b387b5a4b584a254b483b07387635463426370638643653287318490324054bab39793648193b483b56342634063904380436532b671436193419031603184903240b397b19793649164b6834263716340636143863160313260))).map Grid.toRows)
private def box11104_12_gram7_run0 : Option (Grid 12) := box11104_12_gram7_run0Rows.map Grid.ofRows
private theorem box11104_12_gram7_run0_eq : (box11104_12_gram6_left.bind (run row11104Orientation.signs 32 0xa054546340535043a04250426532324054baa0b953b8b097b387b5a4b584a254b483b07387635463426370638643653287318490324054bab39793648193b483b56342634063904380436532b671436193419031603184903240b397b19793649164b6834263716340636143863160313260)) = box11104_12_gram7_run0 := by decide +kernel

private def box11104_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram7_run0.bind (run row11104Orientation.signs 25 0xa054546340535043a04250426532324054baa0b953b8b097b387b5a4b584a254b483b0738763546342637063864365328731))).map Grid.toRows)
private def box11104_12_gram7_run32 : Option (Grid 12) := box11104_12_gram7_run32Rows.map Grid.ofRows
private theorem box11104_12_gram7_run32_eq : (box11104_12_gram7_run0.bind (run row11104Orientation.signs 25 0xa054546340535043a04250426532324054baa0b953b8b097b387b5a4b584a254b483b0738763546342637063864365328731)) = box11104_12_gram7_run32 := by decide +kernel

private theorem box11104_12_gram7_run : box11104_12_gram6_left.bind (run row11104Orientation.signs 57 0xa054546340535043a04250426532324054baa0b953b8b097b387b5a4b584a254b483b07387635463426370638643653287318490324054bab39793648193b483b56342634063904380436532b671436193419031603184903240b397b19793649164b6834263716340636143863160313260) = box11104_12_gram7_run32 :=
  run_from_eq row11104Orientation.signs 32 25 0xa054546340535043a04250426532324054baa0b953b8b097b387b5a4b584a254b483b07387635463426370638643653287318490324054bab39793648193b483b56342634063904380436532b671436193419031603184903240b397b19793649164b6834263716340636143863160313260 box11104_12_gram7_run0_eq (box11104_12_gram7_run32_eq)

def box11104_12_gram7 : Tree 12 := .close 57 0xa054546340535043a04250426532324054baa0b953b8b097b387b5a4b584a254b483b07387635463426370638643653287318490324054bab39793648193b483b56342634063904380436532b671436193419031603184903240b397b19793649164b6834263716340636143863160313260
private theorem box11104_12_gram7_checked : box11104_12_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram7_run (by decide +kernel)

private def box11104_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram6_right.bind (run row11104Orientation.signs 14 0x80438490426380438490903132409364916442634063614360313260))).map Grid.toRows)
private def box11104_12_gram8_run0 : Option (Grid 12) := box11104_12_gram8_run0Rows.map Grid.ofRows
private theorem box11104_12_gram8_run0_eq : (box11104_12_gram6_right.bind (run row11104Orientation.signs 14 0x80438490426380438490903132409364916442634063614360313260)) = box11104_12_gram8_run0 := by decide +kernel

private theorem box11104_12_gram8_run : box11104_12_gram6_right.bind (run row11104Orientation.signs 14 0x80438490426380438490903132409364916442634063614360313260) = box11104_12_gram8_run0 :=
  box11104_12_gram8_run0_eq

private def box11104_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram8_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11104_12_gram8_left : Option (Grid 12) := box11104_12_gram8_leftRows.map Grid.ofRows
private theorem box11104_12_gram8_left_eq : splitChild? row11104Orientation.signs box11104_12_gram8_run0 0 0 3 4 (36342446522549) false = box11104_12_gram8_left := by decide +kernel

private def box11104_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram8_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11104_12_gram8_right : Option (Grid 12) := box11104_12_gram8_rightRows.map Grid.ofRows
private theorem box11104_12_gram8_right_eq : splitChild? row11104Orientation.signs box11104_12_gram8_run0 0 0 3 4 (36342446522549) true = box11104_12_gram8_right := by decide +kernel

private def box11104_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram8_left.bind (run row11104Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11104_12_gram9_run0 : Option (Grid 12) := box11104_12_gram9_run0Rows.map Grid.ofRows
private theorem box11104_12_gram9_run0_eq : (box11104_12_gram8_left.bind (run row11104Orientation.signs 1 0x6341)) = box11104_12_gram9_run0 := by decide +kernel

private theorem box11104_12_gram9_run : box11104_12_gram8_left.bind (run row11104Orientation.signs 1 0x6341) = box11104_12_gram9_run0 :=
  box11104_12_gram9_run0_eq

def box11104_12_gram9 : Tree 12 := .close 1 0x6341
private theorem box11104_12_gram9_checked : box11104_12_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram9_run (by decide +kernel)

private def box11104_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram8_right.bind (run row11104Orientation.signs 32 0x21b7b285b165b5a4b584b683b483b1835463726351632163864382438143214365328490324054bab397b5849364b48354634263716361439043804365329041403184903240))).map Grid.toRows)
private def box11104_12_gram10_run0 : Option (Grid 12) := box11104_12_gram10_run0Rows.map Grid.ofRows
private theorem box11104_12_gram10_run0_eq : (box11104_12_gram8_right.bind (run row11104Orientation.signs 32 0x21b7b285b165b5a4b584b683b483b1835463726351632163864382438143214365328490324054bab397b5849364b48354634263716361439043804365329041403184903240)) = box11104_12_gram10_run0 := by decide +kernel

private def box11104_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram10_run0.bind (run row11104Orientation.signs 3 0x21b7b285b165))).map Grid.toRows)
private def box11104_12_gram10_run32 : Option (Grid 12) := box11104_12_gram10_run32Rows.map Grid.ofRows
private theorem box11104_12_gram10_run32_eq : (box11104_12_gram10_run0.bind (run row11104Orientation.signs 3 0x21b7b285b165)) = box11104_12_gram10_run32 := by decide +kernel

private theorem box11104_12_gram10_run : box11104_12_gram8_right.bind (run row11104Orientation.signs 35 0x21b7b285b165b5a4b584b683b483b1835463726351632163864382438143214365328490324054bab397b5849364b48354634263716361439043804365329041403184903240) = box11104_12_gram10_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x21b7b285b165b5a4b584b683b483b1835463726351632163864382438143214365328490324054bab397b5849364b48354634263716361439043804365329041403184903240 box11104_12_gram10_run0_eq (box11104_12_gram10_run32_eq)

def box11104_12_gram10 : Tree 12 := .close 35 0x21b7b285b165b5a4b584b683b483b1835463726351632163864382438143214365328490324054bab397b5849364b48354634263716361439043804365329041403184903240
private theorem box11104_12_gram10_checked : box11104_12_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram10_run (by decide +kernel)

def box11104_12_gram8 : Tree 12 := .split 14 0x80438490426380438490903132409364916442634063614360313260 3 4 (36342446522549) box11104_12_gram9 box11104_12_gram10
private theorem box11104_12_gram8_checked : box11104_12_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram8_run box11104_12_gram8_left_eq box11104_12_gram8_right_eq box11104_12_gram9_checked box11104_12_gram10_checked

def box11104_12_gram6 : Tree 12 := .split 12 0xb1839043934190316031b397936491649143814361434031 3 6 (37230728491277) box11104_12_gram7 box11104_12_gram8
private theorem box11104_12_gram6_checked : box11104_12_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram6_run box11104_12_gram6_left_eq box11104_12_gram6_right_eq box11104_12_gram7_checked box11104_12_gram8_checked

private def box11104_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram5_right.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490a254a15454bab5845463426351636532b4803240426380438490804384903240b073426390438043849032407430a3b7b3979364706384539043604390414031))).map Grid.toRows)
private def box11104_12_gram11_run0 : Option (Grid 12) := box11104_12_gram11_run0Rows.map Grid.ofRows
private theorem box11104_12_gram11_run0_eq : (box11104_12_gram5_right.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490a254a15454bab5845463426351636532b4803240426380438490804384903240b073426390438043849032407430a3b7b3979364706384539043604390414031)) = box11104_12_gram11_run0 := by decide +kernel

private def box11104_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram11_run0.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490))).map Grid.toRows)
private def box11104_12_gram11_run32 : Option (Grid 12) := box11104_12_gram11_run32Rows.map Grid.ofRows
private theorem box11104_12_gram11_run32_eq : (box11104_12_gram11_run0.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490)) = box11104_12_gram11_run32 := by decide +kernel

private def box11104_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram11_run32.bind (run row11104Orientation.signs 8 0x60b7b6a4b0a460a4a073a653a643b4a2))).map Grid.toRows)
private def box11104_12_gram11_run64 : Option (Grid 12) := box11104_12_gram11_run64Rows.map Grid.ofRows
private theorem box11104_12_gram11_run64_eq : (box11104_12_gram11_run32.bind (run row11104Orientation.signs 8 0x60b7b6a4b0a460a4a073a653a643b4a2)) = box11104_12_gram11_run64 := by decide +kernel

private theorem box11104_12_gram11_run : box11104_12_gram5_right.bind (run row11104Orientation.signs 72 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490a254a15454bab5845463426351636532b4803240426380438490804384903240b073426390438043849032407430a3b7b3979364706384539043604390414031) = box11104_12_gram11_run64 :=
  run_from_eq row11104Orientation.signs 32 40 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490a254a15454bab5845463426351636532b4803240426380438490804384903240b073426390438043849032407430a3b7b3979364706384539043604390414031 box11104_12_gram11_run0_eq (run_from_eq row11104Orientation.signs 32 8 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490 box11104_12_gram11_run32_eq (box11104_12_gram11_run64_eq))

def box11104_12_gram11 : Tree 12 := .close 72 0x60b7b6a4b0a460a4a073a653a643b4a2a342a042b432a3b7a285b2a4a764a653a253a342b480b280a840a0b9b0a9a3b7a097b685b0a4a764a653a25386438243a342a0428490a2538043a342a3418490a254a15454bab5845463426351636532b4803240426380438490804384903240b073426390438043849032407430a3b7b3979364706384539043604390414031
private theorem box11104_12_gram11_checked : box11104_12_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram11_run (by decide +kernel)

def box11104_12_gram5 : Tree 12 := .split 1 0x9364 3 4 (46096731560641) box11104_12_gram6 box11104_12_gram11
private theorem box11104_12_gram5_checked : box11104_12_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram5_run box11104_12_gram5_left_eq box11104_12_gram5_right_eq box11104_12_gram6_checked box11104_12_gram11_checked

private theorem box11104_12_gram12_run : box11104_12_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_12_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_12_gram4_right

private def box11104_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram4_right 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11104_12_gram12_left : Option (Grid 12) := box11104_12_gram12_leftRows.map Grid.ofRows
private theorem box11104_12_gram12_left_eq : splitChild? row11104Orientation.signs box11104_12_gram4_right 0 0 3 4 (46096731560641) false = box11104_12_gram12_left := by decide +kernel

private def box11104_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram4_right 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11104_12_gram12_right : Option (Grid 12) := box11104_12_gram12_rightRows.map Grid.ofRows
private theorem box11104_12_gram12_right_eq : splitChild? row11104Orientation.signs box11104_12_gram4_right 0 0 3 4 (46096731560641) true = box11104_12_gram12_right := by decide +kernel

private def box11104_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram12_left.bind (run row11104Orientation.signs 3 0x603165434031))).map Grid.toRows)
private def box11104_12_gram13_run0 : Option (Grid 12) := box11104_12_gram13_run0Rows.map Grid.ofRows
private theorem box11104_12_gram13_run0_eq : (box11104_12_gram12_left.bind (run row11104Orientation.signs 3 0x603165434031)) = box11104_12_gram13_run0 := by decide +kernel

private theorem box11104_12_gram13_run : box11104_12_gram12_left.bind (run row11104Orientation.signs 3 0x603165434031) = box11104_12_gram13_run0 :=
  box11104_12_gram13_run0_eq

private def box11104_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram13_run0 0 0 3 6 (58515862504915) false).map Grid.toRows)
private def box11104_12_gram13_left : Option (Grid 12) := box11104_12_gram13_leftRows.map Grid.ofRows
private theorem box11104_12_gram13_left_eq : splitChild? row11104Orientation.signs box11104_12_gram13_run0 0 0 3 6 (58515862504915) false = box11104_12_gram13_left := by decide +kernel

private def box11104_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram13_run0 0 0 3 6 (58515862504915) true).map Grid.toRows)
private def box11104_12_gram13_right : Option (Grid 12) := box11104_12_gram13_rightRows.map Grid.ofRows
private theorem box11104_12_gram13_right_eq : splitChild? row11104Orientation.signs box11104_12_gram13_run0 0 0 3 6 (58515862504915) true = box11104_12_gram13_right := by decide +kernel

private def box11104_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram13_left.bind (run row11104Orientation.signs 12 0x84934263706340639143756260313260b397936461436043))).map Grid.toRows)
private def box11104_12_gram14_run0 : Option (Grid 12) := box11104_12_gram14_run0Rows.map Grid.ofRows
private theorem box11104_12_gram14_run0_eq : (box11104_12_gram13_left.bind (run row11104Orientation.signs 12 0x84934263706340639143756260313260b397936461436043)) = box11104_12_gram14_run0 := by decide +kernel

private theorem box11104_12_gram14_run : box11104_12_gram13_left.bind (run row11104Orientation.signs 12 0x84934263706340639143756260313260b397936461436043) = box11104_12_gram14_run0 :=
  box11104_12_gram14_run0_eq

private def box11104_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram14_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11104_12_gram14_left : Option (Grid 12) := box11104_12_gram14_leftRows.map Grid.ofRows
private theorem box11104_12_gram14_left_eq : splitChild? row11104Orientation.signs box11104_12_gram14_run0 0 0 3 4 (36342446522549) false = box11104_12_gram14_left := by decide +kernel

private def box11104_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram14_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11104_12_gram14_right : Option (Grid 12) := box11104_12_gram14_rightRows.map Grid.ofRows
private theorem box11104_12_gram14_right_eq : splitChild? row11104Orientation.signs box11104_12_gram14_run0 0 0 3 4 (36342446522549) true = box11104_12_gram14_right := by decide +kernel

private def box11104_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram14_left.bind (run row11104Orientation.signs 32 0xa274a754a25475635463726342636532752132603240214054ba75a4b483b563546372634263516340636532b67160313260b397b197936491648493b683b183746371638143614360439341634140317430))).map Grid.toRows)
private def box11104_12_gram15_run0 : Option (Grid 12) := box11104_12_gram15_run0Rows.map Grid.ofRows
private theorem box11104_12_gram15_run0_eq : (box11104_12_gram14_left.bind (run row11104Orientation.signs 32 0xa274a754a25475635463726342636532752132603240214054ba75a4b483b563546372634263516340636532b67160313260b397b197936491648493b683b183746371638143614360439341634140317430)) = box11104_12_gram15_run0 := by decide +kernel

private def box11104_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram15_run0.bind (run row11104Orientation.signs 9 0xa274a754a254756354637263426365327521))).map Grid.toRows)
private def box11104_12_gram15_run32 : Option (Grid 12) := box11104_12_gram15_run32Rows.map Grid.ofRows
private theorem box11104_12_gram15_run32_eq : (box11104_12_gram15_run0.bind (run row11104Orientation.signs 9 0xa274a754a254756354637263426365327521)) = box11104_12_gram15_run32 := by decide +kernel

private theorem box11104_12_gram15_run : box11104_12_gram14_left.bind (run row11104Orientation.signs 41 0xa274a754a25475635463726342636532752132603240214054ba75a4b483b563546372634263516340636532b67160313260b397b197936491648493b683b183746371638143614360439341634140317430) = box11104_12_gram15_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0xa274a754a25475635463726342636532752132603240214054ba75a4b483b563546372634263516340636532b67160313260b397b197936491648493b683b183746371638143614360439341634140317430 box11104_12_gram15_run0_eq (box11104_12_gram15_run32_eq)

def box11104_12_gram15 : Tree 12 := .close 41 0xa274a754a25475635463726342636532752132603240214054ba75a4b483b563546372634263516340636532b67160313260b397b197936491648493b683b183746371638143614360439341634140317430
private theorem box11104_12_gram15_checked : box11104_12_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram15_run (by decide +kernel)

private def box11104_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram14_right.bind (run row11104Orientation.signs 23 0x5342324054ba42a5b584a274b48374635463726342636532849032407430b3979364426390438043904140313240))).map Grid.toRows)
private def box11104_12_gram16_run0 : Option (Grid 12) := box11104_12_gram16_run0Rows.map Grid.ofRows
private theorem box11104_12_gram16_run0_eq : (box11104_12_gram14_right.bind (run row11104Orientation.signs 23 0x5342324054ba42a5b584a274b48374635463726342636532849032407430b3979364426390438043904140313240)) = box11104_12_gram16_run0 := by decide +kernel

private theorem box11104_12_gram16_run : box11104_12_gram14_right.bind (run row11104Orientation.signs 23 0x5342324054ba42a5b584a274b48374635463726342636532849032407430b3979364426390438043904140313240) = box11104_12_gram16_run0 :=
  box11104_12_gram16_run0_eq

def box11104_12_gram16 : Tree 12 := .close 23 0x5342324054ba42a5b584a274b48374635463726342636532849032407430b3979364426390438043904140313240
private theorem box11104_12_gram16_checked : box11104_12_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram16_run (by decide +kernel)

def box11104_12_gram14 : Tree 12 := .split 12 0x84934263706340639143756260313260b397936461436043 3 4 (36342446522549) box11104_12_gram15 box11104_12_gram16
private theorem box11104_12_gram14_checked : box11104_12_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram14_run box11104_12_gram14_left_eq box11104_12_gram14_right_eq box11104_12_gram15_checked box11104_12_gram16_checked

private def box11104_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram13_right.bind (run row11104Orientation.signs 12 0x603161949143756265323260936472637063604360313260))).map Grid.toRows)
private def box11104_12_gram17_run0 : Option (Grid 12) := box11104_12_gram17_run0Rows.map Grid.ofRows
private theorem box11104_12_gram17_run0_eq : (box11104_12_gram13_right.bind (run row11104Orientation.signs 12 0x603161949143756265323260936472637063604360313260)) = box11104_12_gram17_run0 := by decide +kernel

private theorem box11104_12_gram17_run : box11104_12_gram13_right.bind (run row11104Orientation.signs 12 0x603161949143756265323260936472637063604360313260) = box11104_12_gram17_run0 :=
  box11104_12_gram17_run0_eq

private def box11104_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram17_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11104_12_gram17_left : Option (Grid 12) := box11104_12_gram17_leftRows.map Grid.ofRows
private theorem box11104_12_gram17_left_eq : splitChild? row11104Orientation.signs box11104_12_gram17_run0 0 0 3 4 (36342446522549) false = box11104_12_gram17_left := by decide +kernel

private def box11104_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram17_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11104_12_gram17_right : Option (Grid 12) := box11104_12_gram17_rightRows.map Grid.ofRows
private theorem box11104_12_gram17_right_eq : splitChild? row11104Orientation.signs box11104_12_gram17_run0 0 0 3 4 (36342446522549) true = box11104_12_gram17_right := by decide +kernel

private def box11104_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram17_left.bind (run row11104Orientation.signs 32 0x2175716575a45143534254bab483b573756354637263653275213260214075a4849354637263426351634063653260313260a7b9b39797649364746371636143604340317430))).map Grid.toRows)
private def box11104_12_gram18_run0 : Option (Grid 12) := box11104_12_gram18_run0Rows.map Grid.ofRows
private theorem box11104_12_gram18_run0_eq : (box11104_12_gram17_left.bind (run row11104Orientation.signs 32 0x2175716575a45143534254bab483b573756354637263653275213260214075a4849354637263426351634063653260313260a7b9b39797649364746371636143604340317430)) = box11104_12_gram18_run0 := by decide +kernel

private def box11104_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram18_run0.bind (run row11104Orientation.signs 3 0x2175716575a4))).map Grid.toRows)
private def box11104_12_gram18_run32 : Option (Grid 12) := box11104_12_gram18_run32Rows.map Grid.ofRows
private theorem box11104_12_gram18_run32_eq : (box11104_12_gram18_run0.bind (run row11104Orientation.signs 3 0x2175716575a4)) = box11104_12_gram18_run32 := by decide +kernel

private theorem box11104_12_gram18_run : box11104_12_gram17_left.bind (run row11104Orientation.signs 35 0x2175716575a45143534254bab483b573756354637263653275213260214075a4849354637263426351634063653260313260a7b9b39797649364746371636143604340317430) = box11104_12_gram18_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x2175716575a45143534254bab483b573756354637263653275213260214075a4849354637263426351634063653260313260a7b9b39797649364746371636143604340317430 box11104_12_gram18_run0_eq (box11104_12_gram18_run32_eq)

def box11104_12_gram18 : Tree 12 := .close 35 0x2175716575a45143534254bab483b573756354637263653275213260214075a4849354637263426351634063653260313260a7b9b39797649364746371636143604340317430
private theorem box11104_12_gram18_checked : box11104_12_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram18_run (by decide +kernel)

private def box11104_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram17_right.bind (run row11104Orientation.signs 32 0xa274a764a754a25454a3756372634263a653725375326532a3413240a1975476a37642a575a4a674a2745463726342637543653254323240a7b9976474634263716340317430))).map Grid.toRows)
private def box11104_12_gram19_run0 : Option (Grid 12) := box11104_12_gram19_run0Rows.map Grid.ofRows
private theorem box11104_12_gram19_run0_eq : (box11104_12_gram17_right.bind (run row11104Orientation.signs 32 0xa274a764a754a25454a3756372634263a653725375326532a3413240a1975476a37642a575a4a674a2745463726342637543653254323240a7b9976474634263716340317430)) = box11104_12_gram19_run0 := by decide +kernel

private def box11104_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram19_run0.bind (run row11104Orientation.signs 3 0xa274a764a754))).map Grid.toRows)
private def box11104_12_gram19_run32 : Option (Grid 12) := box11104_12_gram19_run32Rows.map Grid.ofRows
private theorem box11104_12_gram19_run32_eq : (box11104_12_gram19_run0.bind (run row11104Orientation.signs 3 0xa274a764a754)) = box11104_12_gram19_run32 := by decide +kernel

private theorem box11104_12_gram19_run : box11104_12_gram17_right.bind (run row11104Orientation.signs 35 0xa274a764a754a25454a3756372634263a653725375326532a3413240a1975476a37642a575a4a674a2745463726342637543653254323240a7b9976474634263716340317430) = box11104_12_gram19_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0xa274a764a754a25454a3756372634263a653725375326532a3413240a1975476a37642a575a4a674a2745463726342637543653254323240a7b9976474634263716340317430 box11104_12_gram19_run0_eq (box11104_12_gram19_run32_eq)

def box11104_12_gram19 : Tree 12 := .close 35 0xa274a764a754a25454a3756372634263a653725375326532a3413240a1975476a37642a575a4a674a2745463726342637543653254323240a7b9976474634263716340317430
private theorem box11104_12_gram19_checked : box11104_12_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram19_run (by decide +kernel)

def box11104_12_gram17 : Tree 12 := .split 12 0x603161949143756265323260936472637063604360313260 3 4 (36342446522549) box11104_12_gram18 box11104_12_gram19
private theorem box11104_12_gram17_checked : box11104_12_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram17_run box11104_12_gram17_left_eq box11104_12_gram17_right_eq box11104_12_gram18_checked box11104_12_gram19_checked

def box11104_12_gram13 : Tree 12 := .split 3 0x603165434031 3 6 (58515862504915) box11104_12_gram14 box11104_12_gram17
private theorem box11104_12_gram13_checked : box11104_12_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram13_run box11104_12_gram13_left_eq box11104_12_gram13_right_eq box11104_12_gram14_checked box11104_12_gram17_checked

private def box11104_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram12_right.bind (run row11104Orientation.signs 19 0x8043753284903240804375628493726342639043653232407430b39793647063604390414031))).map Grid.toRows)
private def box11104_12_gram20_run0 : Option (Grid 12) := box11104_12_gram20_run0Rows.map Grid.ofRows
private theorem box11104_12_gram20_run0_eq : (box11104_12_gram12_right.bind (run row11104Orientation.signs 19 0x8043753284903240804375628493726342639043653232407430b39793647063604390414031)) = box11104_12_gram20_run0 := by decide +kernel

private theorem box11104_12_gram20_run : box11104_12_gram12_right.bind (run row11104Orientation.signs 19 0x8043753284903240804375628493726342639043653232407430b39793647063604390414031) = box11104_12_gram20_run0 :=
  box11104_12_gram20_run0_eq

private def box11104_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram20_run0 0 0 3 6 (58515862504915) false).map Grid.toRows)
private def box11104_12_gram20_left : Option (Grid 12) := box11104_12_gram20_leftRows.map Grid.ofRows
private theorem box11104_12_gram20_left_eq : splitChild? row11104Orientation.signs box11104_12_gram20_run0 0 0 3 6 (58515862504915) false = box11104_12_gram20_left := by decide +kernel

private def box11104_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram20_run0 0 0 3 6 (58515862504915) true).map Grid.toRows)
private def box11104_12_gram20_right : Option (Grid 12) := box11104_12_gram20_rightRows.map Grid.ofRows
private theorem box11104_12_gram20_right_eq : splitChild? row11104Orientation.signs box11104_12_gram20_run0 0 0 3 6 (58515862504915) true = box11104_12_gram20_right := by decide +kernel

private def box11104_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram20_left.bind (run row11104Orientation.signs 28 0x75a4a76475635463a6536532a34154bab4975376a17575a4b483b573756354635163653284903240a7b9a3b7b397b5849764936474634263))).map Grid.toRows)
private def box11104_12_gram21_run0 : Option (Grid 12) := box11104_12_gram21_run0Rows.map Grid.ofRows
private theorem box11104_12_gram21_run0_eq : (box11104_12_gram20_left.bind (run row11104Orientation.signs 28 0x75a4a76475635463a6536532a34154bab4975376a17575a4b483b573756354635163653284903240a7b9a3b7b397b5849764936474634263)) = box11104_12_gram21_run0 := by decide +kernel

private theorem box11104_12_gram21_run : box11104_12_gram20_left.bind (run row11104Orientation.signs 28 0x75a4a76475635463a6536532a34154bab4975376a17575a4b483b573756354635163653284903240a7b9a3b7b397b5849764936474634263) = box11104_12_gram21_run0 :=
  box11104_12_gram21_run0_eq

def box11104_12_gram21 : Tree 12 := .close 28 0x75a4a76475635463a6536532a34154bab4975376a17575a4b483b573756354635163653284903240a7b9a3b7b397b5849764936474634263
private theorem box11104_12_gram21_checked : box11104_12_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram21_run (by decide +kernel)

private def box11104_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram20_right.bind (run row11104Orientation.signs 32 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263b43254bab4a5b285b573b432b28575a4b573b0737563546392438243653284903240a7b9b39775a497649364b273746354637263426370638043604365328490))).map Grid.toRows)
private def box11104_12_gram22_run0 : Option (Grid 12) := box11104_12_gram22_run0Rows.map Grid.ofRows
private theorem box11104_12_gram22_run0_eq : (box11104_12_gram20_right.bind (run row11104Orientation.signs 32 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263b43254bab4a5b285b573b432b28575a4b573b0737563546392438243653284903240a7b9b39775a497649364b273746354637263426370638043604365328490)) = box11104_12_gram22_run0 := by decide +kernel

private def box11104_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram22_run0.bind (run row11104Orientation.signs 32 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263))).map Grid.toRows)
private def box11104_12_gram22_run32 : Option (Grid 12) := box11104_12_gram22_run32Rows.map Grid.ofRows
private theorem box11104_12_gram22_run32_eq : (box11104_12_gram22_run0.bind (run row11104Orientation.signs 32 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263)) = box11104_12_gram22_run32 := by decide +kernel

private def box11104_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram22_run32.bind (run row11104Orientation.signs 3 0x543254bab497))).map Grid.toRows)
private def box11104_12_gram22_run64 : Option (Grid 12) := box11104_12_gram22_run64Rows.map Grid.ofRows
private theorem box11104_12_gram22_run64_eq : (box11104_12_gram22_run32.bind (run row11104Orientation.signs 3 0x543254bab497)) = box11104_12_gram22_run64 := by decide +kernel

private theorem box11104_12_gram22_run : box11104_12_gram20_right.bind (run row11104Orientation.signs 67 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263b43254bab4a5b285b573b432b28575a4b573b0737563546392438243653284903240a7b9b39775a497649364b273746354637263426370638043604365328490) = box11104_12_gram22_run64 :=
  run_from_eq row11104Orientation.signs 32 35 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263b43254bab4a5b285b573b432b28575a4b573b0737563546392438243653284903240a7b9b39775a497649364b273746354637263426370638043604365328490 box11104_12_gram22_run0_eq (run_from_eq row11104Orientation.signs 32 3 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263 box11104_12_gram22_run32_eq (box11104_12_gram22_run64_eq))

def box11104_12_gram22 : Tree 12 := .close 67 0x543254bab4975376b4a53275746575a4b573b34254bab497b4a5b28575a4b573b342b48054bab4a5b285b573b342b042b43254bab4a5b28575a4b57354bab29775a472634263b43254bab4a5b285b573b432b28575a4b573b0737563546392438243653284903240a7b9b39775a497649364b273746354637263426370638043604365328490
private theorem box11104_12_gram22_checked : box11104_12_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram22_run (by decide +kernel)

def box11104_12_gram20 : Tree 12 := .split 19 0x8043753284903240804375628493726342639043653232407430b39793647063604390414031 3 6 (58515862504915) box11104_12_gram21 box11104_12_gram22
private theorem box11104_12_gram20_checked : box11104_12_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram20_run box11104_12_gram20_left_eq box11104_12_gram20_right_eq box11104_12_gram21_checked box11104_12_gram22_checked

def box11104_12_gram12 : Tree 12 := .split 0 0x0 3 4 (46096731560641) box11104_12_gram13 box11104_12_gram20
private theorem box11104_12_gram12_checked : box11104_12_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram12_run box11104_12_gram12_left_eq box11104_12_gram12_right_eq box11104_12_gram13_checked box11104_12_gram20_checked

def box11104_12_gram4 : Tree 12 := .split 0 0x0 3 6 (47873295498096) box11104_12_gram5 box11104_12_gram12
theorem box11104_12_gram4_checked : box11104_12_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram4_run box11104_12_gram4_left_eq box11104_12_gram4_right_eq box11104_12_gram5_checked box11104_12_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
