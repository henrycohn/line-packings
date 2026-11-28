module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_13_gram4_run : box11104_13_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram3_left

private def box11104_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram3_left 0 0 3 6 (48623870448554) false).map Grid.toRows)
private def box11104_13_gram4_left : Option (Grid 12) := box11104_13_gram4_leftRows.map Grid.ofRows
private theorem box11104_13_gram4_left_eq : splitChild? row11104Orientation.signs box11104_13_gram3_left 0 0 3 6 (48623870448554) false = box11104_13_gram4_left := by decide +kernel

private def box11104_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram3_left 0 0 3 6 (48623870448554) true).map Grid.toRows)
private def box11104_13_gram4_right : Option (Grid 12) := box11104_13_gram4_rightRows.map Grid.ofRows
private theorem box11104_13_gram4_right_eq : splitChild? row11104Orientation.signs box11104_13_gram3_left 0 0 3 6 (48623870448554) true = box11104_13_gram4_right := by decide +kernel

private theorem box11104_13_gram5_run : box11104_13_gram4_left.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram4_left :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram4_left

private def box11104_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram4_left 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11104_13_gram5_left : Option (Grid 12) := box11104_13_gram5_leftRows.map Grid.ofRows
private theorem box11104_13_gram5_left_eq : splitChild? row11104Orientation.signs box11104_13_gram4_left 0 0 3 4 (47036072955622) false = box11104_13_gram5_left := by decide +kernel

private def box11104_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram4_left 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11104_13_gram5_right : Option (Grid 12) := box11104_13_gram5_rightRows.map Grid.ofRows
private theorem box11104_13_gram5_right_eq : splitChild? row11104Orientation.signs box11104_13_gram4_left 0 0 3 4 (47036072955622) true = box11104_13_gram5_right := by decide +kernel

private def box11104_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram5_left.bind (run row11104Orientation.signs 10 0x9043934190316031b39793649164914361434031))).map Grid.toRows)
private def box11104_13_gram6_run0 : Option (Grid 12) := box11104_13_gram6_run0Rows.map Grid.ofRows
private theorem box11104_13_gram6_run0_eq : (box11104_13_gram5_left.bind (run row11104Orientation.signs 10 0x9043934190316031b39793649164914361434031)) = box11104_13_gram6_run0 := by decide +kernel

private theorem box11104_13_gram6_run : box11104_13_gram5_left.bind (run row11104Orientation.signs 10 0x9043934190316031b39793649164914361434031) = box11104_13_gram6_run0 :=
  box11104_13_gram6_run0_eq

private def box11104_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram6_run0 0 0 3 6 (38153081275441) false).map Grid.toRows)
private def box11104_13_gram6_left : Option (Grid 12) := box11104_13_gram6_leftRows.map Grid.ofRows
private theorem box11104_13_gram6_left_eq : splitChild? row11104Orientation.signs box11104_13_gram6_run0 0 0 3 6 (38153081275441) false = box11104_13_gram6_left := by decide +kernel

private def box11104_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram6_run0 0 0 3 6 (38153081275441) true).map Grid.toRows)
private def box11104_13_gram6_right : Option (Grid 12) := box11104_13_gram6_rightRows.map Grid.ofRows
private theorem box11104_13_gram6_right_eq : splitChild? row11104Orientation.signs box11104_13_gram6_run0 0 0 3 6 (38153081275441) true = box11104_13_gram6_right := by decide +kernel

private def box11104_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram6_left.bind (run row11104Orientation.signs 32 0x40baa0b8a8b5b5a4a054b07354635043b342a04250426532b43254ba53b8b4a5b5a4b2a4b584a254b4835463426365328490324054bab584b48354634263804365328490b2803240b0734263706340638243904380439031603184903240b3979364916442634063614360313260))).map Grid.toRows)
private def box11104_13_gram7_run0 : Option (Grid 12) := box11104_13_gram7_run0Rows.map Grid.ofRows
private theorem box11104_13_gram7_run0_eq : (box11104_13_gram6_left.bind (run row11104Orientation.signs 32 0x40baa0b8a8b5b5a4a054b07354635043b342a04250426532b43254ba53b8b4a5b5a4b2a4b584a254b4835463426365328490324054bab584b48354634263804365328490b2803240b0734263706340638243904380439031603184903240b3979364916442634063614360313260)) = box11104_13_gram7_run0 := by decide +kernel

private def box11104_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram7_run0.bind (run row11104Orientation.signs 23 0x40baa0b8a8b5b5a4a054b07354635043b342a04250426532b43254ba53b8b4a5b5a4b2a4b584a254b48354634263))).map Grid.toRows)
private def box11104_13_gram7_run32 : Option (Grid 12) := box11104_13_gram7_run32Rows.map Grid.ofRows
private theorem box11104_13_gram7_run32_eq : (box11104_13_gram7_run0.bind (run row11104Orientation.signs 23 0x40baa0b8a8b5b5a4a054b07354635043b342a04250426532b43254ba53b8b4a5b5a4b2a4b584a254b48354634263)) = box11104_13_gram7_run32 := by decide +kernel

private theorem box11104_13_gram7_run : box11104_13_gram6_left.bind (run row11104Orientation.signs 55 0x40baa0b8a8b5b5a4a054b07354635043b342a04250426532b43254ba53b8b4a5b5a4b2a4b584a254b4835463426365328490324054bab584b48354634263804365328490b2803240b0734263706340638243904380439031603184903240b3979364916442634063614360313260) = box11104_13_gram7_run32 :=
  run_from_eq row11104Orientation.signs 32 23 0x40baa0b8a8b5b5a4a054b07354635043b342a04250426532b43254ba53b8b4a5b5a4b2a4b584a254b4835463426365328490324054bab584b48354634263804365328490b2803240b0734263706340638243904380439031603184903240b3979364916442634063614360313260 box11104_13_gram7_run0_eq (box11104_13_gram7_run32_eq)

def box11104_13_gram7 : Tree 12 := .close 55 0x40baa0b8a8b5b5a4a054b07354635043b342a04250426532b43254ba53b8b4a5b5a4b2a4b584a254b4835463426365328490324054bab584b48354634263804365328490b2803240b0734263706340638243904380439031603184903240b3979364916442634063614360313260
private theorem box11104_13_gram7_checked : box11104_13_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram7_run (by decide +kernel)

private def box11104_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram6_right.bind (run row11104Orientation.signs 21 0x804384903240426380438490324042638043849032404263706340639031603132609364916461436043))).map Grid.toRows)
private def box11104_13_gram8_run0 : Option (Grid 12) := box11104_13_gram8_run0Rows.map Grid.ofRows
private theorem box11104_13_gram8_run0_eq : (box11104_13_gram6_right.bind (run row11104Orientation.signs 21 0x804384903240426380438490324042638043849032404263706340639031603132609364916461436043)) = box11104_13_gram8_run0 := by decide +kernel

private theorem box11104_13_gram8_run : box11104_13_gram6_right.bind (run row11104Orientation.signs 21 0x804384903240426380438490324042638043849032404263706340639031603132609364916461436043) = box11104_13_gram8_run0 :=
  box11104_13_gram8_run0_eq

private def box11104_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram8_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11104_13_gram8_left : Option (Grid 12) := box11104_13_gram8_leftRows.map Grid.ofRows
private theorem box11104_13_gram8_left_eq : splitChild? row11104Orientation.signs box11104_13_gram8_run0 0 0 3 4 (37359182528975) false = box11104_13_gram8_left := by decide +kernel

private def box11104_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram8_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11104_13_gram8_right : Option (Grid 12) := box11104_13_gram8_rightRows.map Grid.ofRows
private theorem box11104_13_gram8_right_eq : splitChild? row11104Orientation.signs box11104_13_gram8_run0 0 0 3 4 (37359182528975) true = box11104_13_gram8_right := by decide +kernel

private def box11104_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram8_left.bind (run row11104Orientation.signs 30 0x706370537543506265425342604254326031324054bab49742a575a4b584a2749764b483548374635463726342634063614365326341403184907430))).map Grid.toRows)
private def box11104_13_gram9_run0 : Option (Grid 12) := box11104_13_gram9_run0Rows.map Grid.ofRows
private theorem box11104_13_gram9_run0_eq : (box11104_13_gram8_left.bind (run row11104Orientation.signs 30 0x706370537543506265425342604254326031324054bab49742a575a4b584a2749764b483548374635463726342634063614365326341403184907430)) = box11104_13_gram9_run0 := by decide +kernel

private theorem box11104_13_gram9_run : box11104_13_gram8_left.bind (run row11104Orientation.signs 30 0x706370537543506265425342604254326031324054bab49742a575a4b584a2749764b483548374635463726342634063614365326341403184907430) = box11104_13_gram9_run0 :=
  box11104_13_gram9_run0_eq

def box11104_13_gram9 : Tree 12 := .close 30 0x706370537543506265425342604254326031324054bab49742a575a4b584a2749764b483548374635463726342634063614365326341403184907430
private theorem box11104_13_gram9_checked : box11104_13_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram9_run (by decide +kernel)

private def box11104_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram8_right.bind (run row11104Orientation.signs 17 0x54bab5a4b584b4835463653284903240b39793644263904380439041403184903240))).map Grid.toRows)
private def box11104_13_gram10_run0 : Option (Grid 12) := box11104_13_gram10_run0Rows.map Grid.ofRows
private theorem box11104_13_gram10_run0_eq : (box11104_13_gram8_right.bind (run row11104Orientation.signs 17 0x54bab5a4b584b4835463653284903240b39793644263904380439041403184903240)) = box11104_13_gram10_run0 := by decide +kernel

private theorem box11104_13_gram10_run : box11104_13_gram8_right.bind (run row11104Orientation.signs 17 0x54bab5a4b584b4835463653284903240b39793644263904380439041403184903240) = box11104_13_gram10_run0 :=
  box11104_13_gram10_run0_eq

def box11104_13_gram10 : Tree 12 := .close 17 0x54bab5a4b584b4835463653284903240b39793644263904380439041403184903240
private theorem box11104_13_gram10_checked : box11104_13_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram10_run (by decide +kernel)

def box11104_13_gram8 : Tree 12 := .split 21 0x804384903240426380438490324042638043849032404263706340639031603132609364916461436043 3 4 (37359182528975) box11104_13_gram9 box11104_13_gram10
private theorem box11104_13_gram8_checked : box11104_13_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram8_run box11104_13_gram8_left_eq box11104_13_gram8_right_eq box11104_13_gram9_checked box11104_13_gram10_checked

def box11104_13_gram6 : Tree 12 := .split 10 0x9043934190316031b39793649164914361434031 3 6 (38153081275441) box11104_13_gram7 box11104_13_gram8
private theorem box11104_13_gram6_checked : box11104_13_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram6_run box11104_13_gram6_left_eq box11104_13_gram6_right_eq box11104_13_gram7_checked box11104_13_gram8_checked

private def box11104_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram5_right.bind (run row11104Orientation.signs 32 0x54bab5848490b48080438490804384908043849080438490546380436532849032404263804384903240426380433240a097b0734263914390433240b3979364706384536043a04190414031))).map Grid.toRows)
private def box11104_13_gram11_run0 : Option (Grid 12) := box11104_13_gram11_run0Rows.map Grid.ofRows
private theorem box11104_13_gram11_run0_eq : (box11104_13_gram5_right.bind (run row11104Orientation.signs 32 0x54bab5848490b48080438490804384908043849080438490546380436532849032404263804384903240426380433240a097b0734263914390433240b3979364706384536043a04190414031)) = box11104_13_gram11_run0 := by decide +kernel

private def box11104_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram11_run0.bind (run row11104Orientation.signs 6 0x54bab5848490b48080438490))).map Grid.toRows)
private def box11104_13_gram11_run32 : Option (Grid 12) := box11104_13_gram11_run32Rows.map Grid.ofRows
private theorem box11104_13_gram11_run32_eq : (box11104_13_gram11_run0.bind (run row11104Orientation.signs 6 0x54bab5848490b48080438490)) = box11104_13_gram11_run32 := by decide +kernel

private theorem box11104_13_gram11_run : box11104_13_gram5_right.bind (run row11104Orientation.signs 38 0x54bab5848490b48080438490804384908043849080438490546380436532849032404263804384903240426380433240a097b0734263914390433240b3979364706384536043a04190414031) = box11104_13_gram11_run32 :=
  run_from_eq row11104Orientation.signs 32 6 0x54bab5848490b48080438490804384908043849080438490546380436532849032404263804384903240426380433240a097b0734263914390433240b3979364706384536043a04190414031 box11104_13_gram11_run0_eq (box11104_13_gram11_run32_eq)

private def box11104_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram11_run32 0 0 3 6 (38153081275441) false).map Grid.toRows)
private def box11104_13_gram11_left : Option (Grid 12) := box11104_13_gram11_leftRows.map Grid.ofRows
private theorem box11104_13_gram11_left_eq : splitChild? row11104Orientation.signs box11104_13_gram11_run32 0 0 3 6 (38153081275441) false = box11104_13_gram11_left := by decide +kernel

private def box11104_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram11_run32 0 0 3 6 (38153081275441) true).map Grid.toRows)
private def box11104_13_gram11_right : Option (Grid 12) := box11104_13_gram11_rightRows.map Grid.ofRows
private theorem box11104_13_gram11_right_eq : splitChild? row11104Orientation.signs box11104_13_gram11_run32 0 0 3 6 (38153081275441) true = box11104_13_gram11_right := by decide +kernel

private def box11104_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram11_left.bind (run row11104Orientation.signs 32 0xa253a24353a243a2a352a342a2403240a0b9b0a9a285a964a864a054b07354634263a653a643864382435043a342a042504265328490324054baa0b9a3b7b397b584a764976354634263a653a2539043a3426532a3419031b480a34032407430a0b9b09793649164a254617354634263706360436532))).map Grid.toRows)
private def box11104_13_gram12_run0 : Option (Grid 12) := box11104_13_gram12_run0Rows.map Grid.ofRows
private theorem box11104_13_gram12_run0_eq : (box11104_13_gram11_left.bind (run row11104Orientation.signs 32 0xa253a24353a243a2a352a342a2403240a0b9b0a9a285a964a864a054b07354634263a653a643864382435043a342a042504265328490324054baa0b9a3b7b397b584a764976354634263a653a2539043a3426532a3419031b480a34032407430a0b9b09793649164a254617354634263706360436532)) = box11104_13_gram12_run0 := by decide +kernel

private def box11104_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram12_run0.bind (run row11104Orientation.signs 27 0xa253a24353a243a2a352a342a2403240a0b9b0a9a285a964a864a054b07354634263a653a643864382435043a342a042504265328490))).map Grid.toRows)
private def box11104_13_gram12_run32 : Option (Grid 12) := box11104_13_gram12_run32Rows.map Grid.ofRows
private theorem box11104_13_gram12_run32_eq : (box11104_13_gram12_run0.bind (run row11104Orientation.signs 27 0xa253a24353a243a2a352a342a2403240a0b9b0a9a285a964a864a054b07354634263a653a643864382435043a342a042504265328490)) = box11104_13_gram12_run32 := by decide +kernel

private theorem box11104_13_gram12_run : box11104_13_gram11_left.bind (run row11104Orientation.signs 59 0xa253a24353a243a2a352a342a2403240a0b9b0a9a285a964a864a054b07354634263a653a643864382435043a342a042504265328490324054baa0b9a3b7b397b584a764976354634263a653a2539043a3426532a3419031b480a34032407430a0b9b09793649164a254617354634263706360436532) = box11104_13_gram12_run32 :=
  run_from_eq row11104Orientation.signs 32 27 0xa253a24353a243a2a352a342a2403240a0b9b0a9a285a964a864a054b07354634263a653a643864382435043a342a042504265328490324054baa0b9a3b7b397b584a764976354634263a653a2539043a3426532a3419031b480a34032407430a0b9b09793649164a254617354634263706360436532 box11104_13_gram12_run0_eq (box11104_13_gram12_run32_eq)

def box11104_13_gram12 : Tree 12 := .close 59 0xa253a24353a243a2a352a342a2403240a0b9b0a9a285a964a864a054b07354634263a653a643864382435043a342a042504265328490324054baa0b9a3b7b397b584a764976354634263a653a2539043a3426532a3419031b480a34032407430a0b9b09793649164a254617354634263706360436532
private theorem box11104_13_gram12_checked : box11104_13_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram12_run (by decide +kernel)

private def box11104_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram11_right.bind (run row11104Orientation.signs 32 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9a2538043a342a042a3418490a3403240a254a15454baa0b9b573b2735463726342639043753265327561b480324074309364b073756372634263516370636043))).map Grid.toRows)
private def box11104_13_gram13_run0 : Option (Grid 12) := box11104_13_gram13_run0Rows.map Grid.ofRows
private theorem box11104_13_gram13_run0_eq : (box11104_13_gram11_right.bind (run row11104Orientation.signs 32 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9a2538043a342a042a3418490a3403240a254a15454baa0b9b573b2735463726342639043753265327561b480324074309364b073756372634263516370636043)) = box11104_13_gram13_run0 := by decide +kernel

private def box11104_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram13_run0.bind (run row11104Orientation.signs 32 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9))).map Grid.toRows)
private def box11104_13_gram13_run32 : Option (Grid 12) := box11104_13_gram13_run32Rows.map Grid.ofRows
private theorem box11104_13_gram13_run32_eq : (box11104_13_gram13_run0.bind (run row11104Orientation.signs 32 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9)) = box11104_13_gram13_run32 := by decide +kernel

private def box11104_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram13_run32.bind (run row11104Orientation.signs 13 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285))).map Grid.toRows)
private def box11104_13_gram13_run64 : Option (Grid 12) := box11104_13_gram13_run64Rows.map Grid.ofRows
private theorem box11104_13_gram13_run64_eq : (box11104_13_gram13_run32.bind (run row11104Orientation.signs 13 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285)) = box11104_13_gram13_run64 := by decide +kernel

private theorem box11104_13_gram13_run : box11104_13_gram11_right.bind (run row11104Orientation.signs 77 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9a2538043a342a042a3418490a3403240a254a15454baa0b9b573b2735463726342639043753265327561b480324074309364b073756372634263516370636043) = box11104_13_gram13_run64 :=
  run_from_eq row11104Orientation.signs 32 45 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9a2538043a342a042a3418490a3403240a254a15454baa0b9b573b2735463726342639043753265327561b480324074309364b073756372634263516370636043 box11104_13_gram13_run0_eq (run_from_eq row11104Orientation.signs 32 13 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9 box11104_13_gram13_run32_eq (box11104_13_gram13_run64_eq))

def box11104_13_gram13 : Tree 12 := .close 77 0xa673a763a653a643a3b2a342a732a240a7b9a0b9a3b7b297a285b2a4a964a764a364b273b073a653a253a6438243b3a2a342a042b480a840b0a9a3b7b2a4a7649264a653a25392438043a342a04265328490b480a340a0b9b0a9a2538043a342a042a3418490a3403240a254a15454baa0b9b573b2735463726342639043753265327561b480324074309364b073756372634263516370636043
private theorem box11104_13_gram13_checked : box11104_13_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram13_run (by decide +kernel)

def box11104_13_gram11 : Tree 12 := .split 38 0x54bab5848490b48080438490804384908043849080438490546380436532849032404263804384903240426380433240a097b0734263914390433240b3979364706384536043a04190414031 3 6 (38153081275441) box11104_13_gram12 box11104_13_gram13
private theorem box11104_13_gram11_checked : box11104_13_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram11_run box11104_13_gram11_left_eq box11104_13_gram11_right_eq box11104_13_gram12_checked box11104_13_gram13_checked

def box11104_13_gram5 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11104_13_gram6 box11104_13_gram11
private theorem box11104_13_gram5_checked : box11104_13_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram5_run box11104_13_gram5_left_eq box11104_13_gram5_right_eq box11104_13_gram6_checked box11104_13_gram11_checked

private theorem box11104_13_gram14_run : box11104_13_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram4_right

private def box11104_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram4_right 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11104_13_gram14_left : Option (Grid 12) := box11104_13_gram14_leftRows.map Grid.ofRows
private theorem box11104_13_gram14_left_eq : splitChild? row11104Orientation.signs box11104_13_gram4_right 0 0 3 4 (47036072955622) false = box11104_13_gram14_left := by decide +kernel

private def box11104_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram4_right 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11104_13_gram14_right : Option (Grid 12) := box11104_13_gram14_rightRows.map Grid.ofRows
private theorem box11104_13_gram14_right_eq : splitChild? row11104Orientation.signs box11104_13_gram4_right 0 0 3 4 (47036072955622) true = box11104_13_gram14_right := by decide +kernel

private def box11104_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram14_left.bind (run row11104Orientation.signs 4 0xb397936465434031))).map Grid.toRows)
private def box11104_13_gram15_run0 : Option (Grid 12) := box11104_13_gram15_run0Rows.map Grid.ofRows
private theorem box11104_13_gram15_run0_eq : (box11104_13_gram14_left.bind (run row11104Orientation.signs 4 0xb397936465434031)) = box11104_13_gram15_run0 := by decide +kernel

private theorem box11104_13_gram15_run : box11104_13_gram14_left.bind (run row11104Orientation.signs 4 0xb397936465434031) = box11104_13_gram15_run0 :=
  box11104_13_gram15_run0_eq

private def box11104_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram15_run0 0 0 3 6 (59094659621667) false).map Grid.toRows)
private def box11104_13_gram15_left : Option (Grid 12) := box11104_13_gram15_leftRows.map Grid.ofRows
private theorem box11104_13_gram15_left_eq : splitChild? row11104Orientation.signs box11104_13_gram15_run0 0 0 3 6 (59094659621667) false = box11104_13_gram15_left := by decide +kernel

private def box11104_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram15_run0 0 0 3 6 (59094659621667) true).map Grid.toRows)
private def box11104_13_gram15_right : Option (Grid 12) := box11104_13_gram15_rightRows.map Grid.ofRows
private theorem box11104_13_gram15_right_eq : splitChild? row11104Orientation.signs box11104_13_gram15_run0 0 0 3 6 (59094659621667) true = box11104_13_gram15_right := by decide +kernel

private def box11104_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram15_left.bind (run row11104Orientation.signs 9 0x849375626532603132609364614360436031))).map Grid.toRows)
private def box11104_13_gram16_run0 : Option (Grid 12) := box11104_13_gram16_run0Rows.map Grid.ofRows
private theorem box11104_13_gram16_run0_eq : (box11104_13_gram15_left.bind (run row11104Orientation.signs 9 0x849375626532603132609364614360436031)) = box11104_13_gram16_run0 := by decide +kernel

private theorem box11104_13_gram16_run : box11104_13_gram15_left.bind (run row11104Orientation.signs 9 0x849375626532603132609364614360436031) = box11104_13_gram16_run0 :=
  box11104_13_gram16_run0_eq

private def box11104_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram16_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11104_13_gram16_left : Option (Grid 12) := box11104_13_gram16_leftRows.map Grid.ofRows
private theorem box11104_13_gram16_left_eq : splitChild? row11104Orientation.signs box11104_13_gram16_run0 0 0 3 4 (37359182528975) false = box11104_13_gram16_left := by decide +kernel

private def box11104_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram16_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11104_13_gram16_right : Option (Grid 12) := box11104_13_gram16_rightRows.map Grid.ofRows
private theorem box11104_13_gram16_right_eq : splitChild? row11104Orientation.signs box11104_13_gram16_run0 0 0 3 4 (37359182528975) true = box11104_13_gram16_right := by decide +kernel

private def box11104_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram16_left.bind (run row11104Orientation.signs 32 0x519895b751b795a7b597b5a475a4b1a4a164a154b483b18375635463514375426532756175213260214054baa7b9b584a674976484938193b4837463546372634263516365329341603132607430b3979364916484937163706340639543914381436143604393414031))).map Grid.toRows)
private def box11104_13_gram17_run0 : Option (Grid 12) := box11104_13_gram17_run0Rows.map Grid.ofRows
private theorem box11104_13_gram17_run0_eq : (box11104_13_gram16_left.bind (run row11104Orientation.signs 32 0x519895b751b795a7b597b5a475a4b1a4a164a154b483b18375635463514375426532756175213260214054baa7b9b584a674976484938193b4837463546372634263516365329341603132607430b3979364916484937163706340639543914381436143604393414031)) = box11104_13_gram17_run0 := by decide +kernel

private def box11104_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram17_run0.bind (run row11104Orientation.signs 21 0x519895b751b795a7b597b5a475a4b1a4a164a154b483b183756354635143754265327561752132602140))).map Grid.toRows)
private def box11104_13_gram17_run32 : Option (Grid 12) := box11104_13_gram17_run32Rows.map Grid.ofRows
private theorem box11104_13_gram17_run32_eq : (box11104_13_gram17_run0.bind (run row11104Orientation.signs 21 0x519895b751b795a7b597b5a475a4b1a4a164a154b483b183756354635143754265327561752132602140)) = box11104_13_gram17_run32 := by decide +kernel

private theorem box11104_13_gram17_run : box11104_13_gram16_left.bind (run row11104Orientation.signs 53 0x519895b751b795a7b597b5a475a4b1a4a164a154b483b18375635463514375426532756175213260214054baa7b9b584a674976484938193b4837463546372634263516365329341603132607430b3979364916484937163706340639543914381436143604393414031) = box11104_13_gram17_run32 :=
  run_from_eq row11104Orientation.signs 32 21 0x519895b751b795a7b597b5a475a4b1a4a164a154b483b18375635463514375426532756175213260214054baa7b9b584a674976484938193b4837463546372634263516365329341603132607430b3979364916484937163706340639543914381436143604393414031 box11104_13_gram17_run0_eq (box11104_13_gram17_run32_eq)

def box11104_13_gram17 : Tree 12 := .close 53 0x519895b751b795a7b597b5a475a4b1a4a164a154b483b18375635463514375426532756175213260214054baa7b9b584a674976484938193b4837463546372634263516365329341603132607430b3979364916484937163706340639543914381436143604393414031
private theorem box11104_13_gram17_checked : box11104_13_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram17_run (by decide +kernel)

private def box11104_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram16_right.bind (run row11104Orientation.signs 32 0x75a4a76475635463a653754265327561a341324054baa7b9a197b5849764a154b4837463546372634263516375626532849032407430a3b7b397426370639043804390414031))).map Grid.toRows)
private def box11104_13_gram18_run0 : Option (Grid 12) := box11104_13_gram18_run0Rows.map Grid.ofRows
private theorem box11104_13_gram18_run0_eq : (box11104_13_gram16_right.bind (run row11104Orientation.signs 32 0x75a4a76475635463a653754265327561a341324054baa7b9a197b5849764a154b4837463546372634263516375626532849032407430a3b7b397426370639043804390414031)) = box11104_13_gram18_run0 := by decide +kernel

private def box11104_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram18_run0.bind (run row11104Orientation.signs 3 0x75a4a7647563))).map Grid.toRows)
private def box11104_13_gram18_run32 : Option (Grid 12) := box11104_13_gram18_run32Rows.map Grid.ofRows
private theorem box11104_13_gram18_run32_eq : (box11104_13_gram18_run0.bind (run row11104Orientation.signs 3 0x75a4a7647563)) = box11104_13_gram18_run32 := by decide +kernel

private theorem box11104_13_gram18_run : box11104_13_gram16_right.bind (run row11104Orientation.signs 35 0x75a4a76475635463a653754265327561a341324054baa7b9a197b5849764a154b4837463546372634263516375626532849032407430a3b7b397426370639043804390414031) = box11104_13_gram18_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x75a4a76475635463a653754265327561a341324054baa7b9a197b5849764a154b4837463546372634263516375626532849032407430a3b7b397426370639043804390414031 box11104_13_gram18_run0_eq (box11104_13_gram18_run32_eq)

def box11104_13_gram18 : Tree 12 := .close 35 0x75a4a76475635463a653754265327561a341324054baa7b9a197b5849764a154b4837463546372634263516375626532849032407430a3b7b397426370639043804390414031
private theorem box11104_13_gram18_checked : box11104_13_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram18_run (by decide +kernel)

def box11104_13_gram16 : Tree 12 := .split 9 0x849375626532603132609364614360436031 3 4 (37359182528975) box11104_13_gram17 box11104_13_gram18
private theorem box11104_13_gram16_checked : box11104_13_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram16_run box11104_13_gram16_left_eq box11104_13_gram16_right_eq box11104_13_gram17_checked box11104_13_gram18_checked

private def box11104_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram15_right.bind (run row11104Orientation.signs 10 0x756272633260603161949143b673706360436031))).map Grid.toRows)
private def box11104_13_gram19_run0 : Option (Grid 12) := box11104_13_gram19_run0Rows.map Grid.ofRows
private theorem box11104_13_gram19_run0_eq : (box11104_13_gram15_right.bind (run row11104Orientation.signs 10 0x756272633260603161949143b673706360436031)) = box11104_13_gram19_run0 := by decide +kernel

private theorem box11104_13_gram19_run : box11104_13_gram15_right.bind (run row11104Orientation.signs 10 0x756272633260603161949143b673706360436031) = box11104_13_gram19_run0 :=
  box11104_13_gram19_run0_eq

private def box11104_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram19_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11104_13_gram19_left : Option (Grid 12) := box11104_13_gram19_leftRows.map Grid.ofRows
private theorem box11104_13_gram19_left_eq : splitChild? row11104Orientation.signs box11104_13_gram19_run0 0 0 3 4 (37359182528975) false = box11104_13_gram19_left := by decide +kernel

private def box11104_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram19_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11104_13_gram19_right : Option (Grid 12) := box11104_13_gram19_rightRows.map Grid.ofRows
private theorem box11104_13_gram19_right_eq : splitChild? row11104Orientation.signs box11104_13_gram19_run0 0 0 3 4 (37359182528975) true = box11104_13_gram19_right := by decide +kernel

private def box11104_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram19_left.bind (run row11104Orientation.signs 32 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4b483b573b563756354636532752132602140a37675a4a67484935463726342635163653260313260a7b9b397a394976493645483746371636143604340317430))).map Grid.toRows)
private def box11104_13_gram20_run0 : Option (Grid 12) := box11104_13_gram20_run0Rows.map Grid.ofRows
private theorem box11104_13_gram20_run0_eq : (box11104_13_gram19_left.bind (run row11104Orientation.signs 32 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4b483b573b563756354636532752132602140a37675a4a67484935463726342635163653260313260a7b9b397a394976493645483746371636143604340317430)) = box11104_13_gram20_run0 := by decide +kernel

private def box11104_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram20_run0.bind (run row11104Orientation.signs 32 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4))).map Grid.toRows)
private def box11104_13_gram20_run32 : Option (Grid 12) := box11104_13_gram20_run32Rows.map Grid.ofRows
private theorem box11104_13_gram20_run32_eq : (box11104_13_gram20_run0.bind (run row11104Orientation.signs 32 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4)) = box11104_13_gram20_run32 := by decide +kernel

private def box11104_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram20_run32.bind (run row11104Orientation.signs 2 0x32757265))).map Grid.toRows)
private def box11104_13_gram20_run64 : Option (Grid 12) := box11104_13_gram20_run64Rows.map Grid.ofRows
private theorem box11104_13_gram20_run64_eq : (box11104_13_gram20_run32.bind (run row11104Orientation.signs 2 0x32757265)) = box11104_13_gram20_run64 := by decide +kernel

private theorem box11104_13_gram20_run : box11104_13_gram19_left.bind (run row11104Orientation.signs 66 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4b483b573b563756354636532752132602140a37675a4a67484935463726342635163653260313260a7b9b397a394976493645483746371636143604340317430) = box11104_13_gram20_run64 :=
  run_from_eq row11104Orientation.signs 32 34 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4b483b573b563756354636532752132602140a37675a4a67484935463726342635163653260313260a7b9b397a394976493645483746371636143604340317430 box11104_13_gram20_run0_eq (run_from_eq row11104Orientation.signs 32 2 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4 box11104_13_gram20_run32_eq (box11104_13_gram20_run64_eq))

def box11104_13_gram20 : Tree 12 := .close 66 0x3275726575a4a76472543254756354637263a6536543a34253426532a32154ba75a4a2543254a154b483b57342635143b34254bab28575a482543254b573824354ba75a4b483b573b563756354636532752132602140a37675a4a67484935463726342635163653260313260a7b9b397a394976493645483746371636143604340317430
private theorem box11104_13_gram20_checked : box11104_13_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram20_run (by decide +kernel)

private def box11104_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram19_right.bind (run row11104Orientation.signs 20 0x537675a46532752132402140547675a4546372634263516365323240a7b997647463426340317430))).map Grid.toRows)
private def box11104_13_gram21_run0 : Option (Grid 12) := box11104_13_gram21_run0Rows.map Grid.ofRows
private theorem box11104_13_gram21_run0_eq : (box11104_13_gram19_right.bind (run row11104Orientation.signs 20 0x537675a46532752132402140547675a4546372634263516365323240a7b997647463426340317430)) = box11104_13_gram21_run0 := by decide +kernel

private theorem box11104_13_gram21_run : box11104_13_gram19_right.bind (run row11104Orientation.signs 20 0x537675a46532752132402140547675a4546372634263516365323240a7b997647463426340317430) = box11104_13_gram21_run0 :=
  box11104_13_gram21_run0_eq

def box11104_13_gram21 : Tree 12 := .close 20 0x537675a46532752132402140547675a4546372634263516365323240a7b997647463426340317430
private theorem box11104_13_gram21_checked : box11104_13_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram21_run (by decide +kernel)

def box11104_13_gram19 : Tree 12 := .split 10 0x756272633260603161949143b673706360436031 3 4 (37359182528975) box11104_13_gram20 box11104_13_gram21
private theorem box11104_13_gram19_checked : box11104_13_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram19_run box11104_13_gram19_left_eq box11104_13_gram19_right_eq box11104_13_gram20_checked box11104_13_gram21_checked

def box11104_13_gram15 : Tree 12 := .split 4 0xb397936465434031 3 6 (59094659621667) box11104_13_gram16 box11104_13_gram19
private theorem box11104_13_gram15_checked : box11104_13_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram15_run box11104_13_gram15_left_eq box11104_13_gram15_right_eq box11104_13_gram16_checked box11104_13_gram19_checked

private def box11104_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram14_right.bind (run row11104Orientation.signs 13 0x8043849080438490726390433240743093647063604390414031))).map Grid.toRows)
private def box11104_13_gram22_run0 : Option (Grid 12) := box11104_13_gram22_run0Rows.map Grid.ofRows
private theorem box11104_13_gram22_run0_eq : (box11104_13_gram14_right.bind (run row11104Orientation.signs 13 0x8043849080438490726390433240743093647063604390414031)) = box11104_13_gram22_run0 := by decide +kernel

private theorem box11104_13_gram22_run : box11104_13_gram14_right.bind (run row11104Orientation.signs 13 0x8043849080438490726390433240743093647063604390414031) = box11104_13_gram22_run0 :=
  box11104_13_gram22_run0_eq

private def box11104_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram22_run0 0 0 3 6 (59094659621667) false).map Grid.toRows)
private def box11104_13_gram22_left : Option (Grid 12) := box11104_13_gram22_leftRows.map Grid.ofRows
private theorem box11104_13_gram22_left_eq : splitChild? row11104Orientation.signs box11104_13_gram22_run0 0 0 3 6 (59094659621667) false = box11104_13_gram22_left := by decide +kernel

private def box11104_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram22_run0 0 0 3 6 (59094659621667) true).map Grid.toRows)
private def box11104_13_gram22_right : Option (Grid 12) := box11104_13_gram22_rightRows.map Grid.ofRows
private theorem box11104_13_gram22_right_eq : splitChild? row11104Orientation.signs box11104_13_gram22_run0 0 0 3 6 (59094659621667) true = box11104_13_gram22_right := by decide +kernel

private def box11104_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram22_left.bind (run row11104Orientation.signs 32 0x637575a4a76475635463a6536532a34154ba5376a175746575a4b57354636532324054bab49775a4b483b573756342637532653284903240a7b9a3b7b39775a497649364746354637263426351638043756265328490))).map Grid.toRows)
private def box11104_13_gram23_run0 : Option (Grid 12) := box11104_13_gram23_run0Rows.map Grid.ofRows
private theorem box11104_13_gram23_run0_eq : (box11104_13_gram22_left.bind (run row11104Orientation.signs 32 0x637575a4a76475635463a6536532a34154ba5376a175746575a4b57354636532324054bab49775a4b483b573756342637532653284903240a7b9a3b7b39775a497649364746354637263426351638043756265328490)) = box11104_13_gram23_run0 := by decide +kernel

private def box11104_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram23_run0.bind (run row11104Orientation.signs 11 0x637575a4a76475635463a6536532a34154ba5376a175))).map Grid.toRows)
private def box11104_13_gram23_run32 : Option (Grid 12) := box11104_13_gram23_run32Rows.map Grid.ofRows
private theorem box11104_13_gram23_run32_eq : (box11104_13_gram23_run0.bind (run row11104Orientation.signs 11 0x637575a4a76475635463a6536532a34154ba5376a175)) = box11104_13_gram23_run32 := by decide +kernel

private theorem box11104_13_gram23_run : box11104_13_gram22_left.bind (run row11104Orientation.signs 43 0x637575a4a76475635463a6536532a34154ba5376a175746575a4b57354636532324054bab49775a4b483b573756342637532653284903240a7b9a3b7b39775a497649364746354637263426351638043756265328490) = box11104_13_gram23_run32 :=
  run_from_eq row11104Orientation.signs 32 11 0x637575a4a76475635463a6536532a34154ba5376a175746575a4b57354636532324054bab49775a4b483b573756342637532653284903240a7b9a3b7b39775a497649364746354637263426351638043756265328490 box11104_13_gram23_run0_eq (box11104_13_gram23_run32_eq)

def box11104_13_gram23 : Tree 12 := .close 43 0x637575a4a76475635463a6536532a34154ba5376a175746575a4b57354636532324054bab49775a4b483b573756342637532653284903240a7b9a3b7b39775a497649364746354637263426351638043756265328490
private theorem box11104_13_gram23_checked : box11104_13_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram23_run (by decide +kernel)

private def box11104_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram22_right.bind (run row11104Orientation.signs 23 0xb285b57375a475635463824365323240a164a674a364a7b9b397a67497649364a254746354634263614375626532))).map Grid.toRows)
private def box11104_13_gram24_run0 : Option (Grid 12) := box11104_13_gram24_run0Rows.map Grid.ofRows
private theorem box11104_13_gram24_run0_eq : (box11104_13_gram22_right.bind (run row11104Orientation.signs 23 0xb285b57375a475635463824365323240a164a674a364a7b9b397a67497649364a254746354634263614375626532)) = box11104_13_gram24_run0 := by decide +kernel

private theorem box11104_13_gram24_run : box11104_13_gram22_right.bind (run row11104Orientation.signs 23 0xb285b57375a475635463824365323240a164a674a364a7b9b397a67497649364a254746354634263614375626532) = box11104_13_gram24_run0 :=
  box11104_13_gram24_run0_eq

private def box11104_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram24_run0 0 0 3 4 (56712963382269) false).map Grid.toRows)
private def box11104_13_gram24_left : Option (Grid 12) := box11104_13_gram24_leftRows.map Grid.ofRows
private theorem box11104_13_gram24_left_eq : splitChild? row11104Orientation.signs box11104_13_gram24_run0 0 0 3 4 (56712963382269) false = box11104_13_gram24_left := by decide +kernel

private def box11104_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram24_run0 0 0 3 4 (56712963382269) true).map Grid.toRows)
private def box11104_13_gram24_right : Option (Grid 12) := box11104_13_gram24_rightRows.map Grid.ofRows
private theorem box11104_13_gram24_right_eq : splitChild? row11104Orientation.signs box11104_13_gram24_run0 0 0 3 4 (56712963382269) true = box11104_13_gram24_right := by decide +kernel

private def box11104_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram24_left.bind (run row11104Orientation.signs 32 0xa3545463a35253426532a341a340324054bab497a097537675a4a2749764a164b483b573756374635463726342637063a2536143904360436532b432a341a04140313240))).map Grid.toRows)
private def box11104_13_gram25_run0 : Option (Grid 12) := box11104_13_gram25_run0Rows.map Grid.ofRows
private theorem box11104_13_gram25_run0_eq : (box11104_13_gram24_left.bind (run row11104Orientation.signs 32 0xa3545463a35253426532a341a340324054bab497a097537675a4a2749764a164b483b573756374635463726342637063a2536143904360436532b432a341a04140313240)) = box11104_13_gram25_run0 := by decide +kernel

private def box11104_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram25_run0.bind (run row11104Orientation.signs 2 0xa3545463))).map Grid.toRows)
private def box11104_13_gram25_run32 : Option (Grid 12) := box11104_13_gram25_run32Rows.map Grid.ofRows
private theorem box11104_13_gram25_run32_eq : (box11104_13_gram25_run0.bind (run row11104Orientation.signs 2 0xa3545463)) = box11104_13_gram25_run32 := by decide +kernel

private theorem box11104_13_gram25_run : box11104_13_gram24_left.bind (run row11104Orientation.signs 34 0xa3545463a35253426532a341a340324054bab497a097537675a4a2749764a164b483b573756374635463726342637063a2536143904360436532b432a341a04140313240) = box11104_13_gram25_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0xa3545463a35253426532a341a340324054bab497a097537675a4a2749764a164b483b573756374635463726342637063a2536143904360436532b432a341a04140313240 box11104_13_gram25_run0_eq (box11104_13_gram25_run32_eq)

def box11104_13_gram25 : Tree 12 := .close 34 0xa3545463a35253426532a341a340324054bab497a097537675a4a2749764a164b483b573756374635463726342637063a2536143904360436532b432a341a04140313240
private theorem box11104_13_gram25_checked : box11104_13_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram25_run (by decide +kernel)

private def box11104_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram24_right.bind (run row11104Orientation.signs 14 0x75a4a76475635463a6536532a341324054baa7b9b497976474634031))).map Grid.toRows)
private def box11104_13_gram26_run0 : Option (Grid 12) := box11104_13_gram26_run0Rows.map Grid.ofRows
private theorem box11104_13_gram26_run0_eq : (box11104_13_gram24_right.bind (run row11104Orientation.signs 14 0x75a4a76475635463a6536532a341324054baa7b9b497976474634031)) = box11104_13_gram26_run0 := by decide +kernel

private theorem box11104_13_gram26_run : box11104_13_gram24_right.bind (run row11104Orientation.signs 14 0x75a4a76475635463a6536532a341324054baa7b9b497976474634031) = box11104_13_gram26_run0 :=
  box11104_13_gram26_run0_eq

def box11104_13_gram26 : Tree 12 := .close 14 0x75a4a76475635463a6536532a341324054baa7b9b497976474634031
private theorem box11104_13_gram26_checked : box11104_13_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram26_run (by decide +kernel)

def box11104_13_gram24 : Tree 12 := .split 23 0xb285b57375a475635463824365323240a164a674a364a7b9b397a67497649364a254746354634263614375626532 3 4 (56712963382269) box11104_13_gram25 box11104_13_gram26
private theorem box11104_13_gram24_checked : box11104_13_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram24_run box11104_13_gram24_left_eq box11104_13_gram24_right_eq box11104_13_gram25_checked box11104_13_gram26_checked

def box11104_13_gram22 : Tree 12 := .split 13 0x8043849080438490726390433240743093647063604390414031 3 6 (59094659621667) box11104_13_gram23 box11104_13_gram24
private theorem box11104_13_gram22_checked : box11104_13_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram22_run box11104_13_gram22_left_eq box11104_13_gram22_right_eq box11104_13_gram23_checked box11104_13_gram24_checked

def box11104_13_gram14 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11104_13_gram15 box11104_13_gram22
private theorem box11104_13_gram14_checked : box11104_13_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram14_run box11104_13_gram14_left_eq box11104_13_gram14_right_eq box11104_13_gram15_checked box11104_13_gram22_checked

def box11104_13_gram4 : Tree 12 := .split 0 0x0 3 6 (48623870448554) box11104_13_gram5 box11104_13_gram14
theorem box11104_13_gram4_checked : box11104_13_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram4_run box11104_13_gram4_left_eq box11104_13_gram4_right_eq box11104_13_gram5_checked box11104_13_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
