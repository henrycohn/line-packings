module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_15_gram5_run : box11104_15_gram4_left.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram4_left :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram4_left

private def box11104_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram4_left 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11104_15_gram5_left : Option (Grid 12) := box11104_15_gram5_leftRows.map Grid.ofRows
private theorem box11104_15_gram5_left_eq : splitChild? row11104Orientation.signs box11104_15_gram4_left 0 0 3 4 (48915763228027) false = box11104_15_gram5_left := by decide +kernel

private def box11104_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram4_left 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11104_15_gram5_right : Option (Grid 12) := box11104_15_gram5_rightRows.map Grid.ofRows
private theorem box11104_15_gram5_right_eq : splitChild? row11104Orientation.signs box11104_15_gram4_left 0 0 3 4 (48915763228027) true = box11104_15_gram5_right := by decide +kernel

private def box11104_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram5_left.bind (run row11104Orientation.signs 3 0xb39791434031))).map Grid.toRows)
private def box11104_15_gram6_run0 : Option (Grid 12) := box11104_15_gram6_run0Rows.map Grid.ofRows
private theorem box11104_15_gram6_run0_eq : (box11104_15_gram5_left.bind (run row11104Orientation.signs 3 0xb39791434031)) = box11104_15_gram6_run0 := by decide +kernel

private theorem box11104_15_gram6_run : box11104_15_gram5_left.bind (run row11104Orientation.signs 3 0xb39791434031) = box11104_15_gram6_run0 :=
  box11104_15_gram6_run0_eq

private def box11104_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram6_run0 0 0 3 6 (40000726933122) false).map Grid.toRows)
private def box11104_15_gram6_left : Option (Grid 12) := box11104_15_gram6_leftRows.map Grid.ofRows
private theorem box11104_15_gram6_left_eq : splitChild? row11104Orientation.signs box11104_15_gram6_run0 0 0 3 6 (40000726933122) false = box11104_15_gram6_left := by decide +kernel

private def box11104_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram6_run0 0 0 3 6 (40000726933122) true).map Grid.toRows)
private def box11104_15_gram6_right : Option (Grid 12) := box11104_15_gram6_rightRows.map Grid.ofRows
private theorem box11104_15_gram6_right_eq : splitChild? row11104Orientation.signs box11104_15_gram6_run0 0 0 3 6 (40000726933122) true = box11104_15_gram6_right := by decide +kernel

private def box11104_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram6_left.bind (run row11104Orientation.signs 17 0x42638043903184903240426340639043934190316031326093649164614360436031))).map Grid.toRows)
private def box11104_15_gram7_run0 : Option (Grid 12) := box11104_15_gram7_run0Rows.map Grid.ofRows
private theorem box11104_15_gram7_run0_eq : (box11104_15_gram6_left.bind (run row11104Orientation.signs 17 0x42638043903184903240426340639043934190316031326093649164614360436031)) = box11104_15_gram7_run0 := by decide +kernel

private theorem box11104_15_gram7_run : box11104_15_gram6_left.bind (run row11104Orientation.signs 17 0x42638043903184903240426340639043934190316031326093649164614360436031) = box11104_15_gram7_run0 :=
  box11104_15_gram7_run0_eq

private def box11104_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram7_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram7_left : Option (Grid 12) := box11104_15_gram7_leftRows.map Grid.ofRows
private theorem box11104_15_gram7_left_eq : splitChild? row11104Orientation.signs box11104_15_gram7_run0 0 0 3 4 (39396067590814) false = box11104_15_gram7_left := by decide +kernel

private def box11104_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram7_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram7_right : Option (Grid 12) := box11104_15_gram7_rightRows.map Grid.ofRows
private theorem box11104_15_gram7_right_eq : splitChild? row11104Orientation.signs box11104_15_gram7_run0 0 0 3 4 (39396067590814) true = box11104_15_gram7_right := by decide +kernel

private def box11104_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram7_left.bind (run row11104Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11104_15_gram8_run0 : Option (Grid 12) := box11104_15_gram8_run0Rows.map Grid.ofRows
private theorem box11104_15_gram8_run0_eq : (box11104_15_gram7_left.bind (run row11104Orientation.signs 1 0x6341)) = box11104_15_gram8_run0 := by decide +kernel

private theorem box11104_15_gram8_run : box11104_15_gram7_left.bind (run row11104Orientation.signs 1 0x6341) = box11104_15_gram8_run0 :=
  box11104_15_gram8_run0_eq

def box11104_15_gram8 : Tree 12 := .close 1 0x6341
private theorem box11104_15_gram8_checked : box11104_15_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram8_run (by decide +kernel)

private def box11104_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram7_right.bind (run row11104Orientation.signs 16 0x54bab5a4b584b4835463653284903240b3979364426390438043403184903240))).map Grid.toRows)
private def box11104_15_gram9_run0 : Option (Grid 12) := box11104_15_gram9_run0Rows.map Grid.ofRows
private theorem box11104_15_gram9_run0_eq : (box11104_15_gram7_right.bind (run row11104Orientation.signs 16 0x54bab5a4b584b4835463653284903240b3979364426390438043403184903240)) = box11104_15_gram9_run0 := by decide +kernel

private theorem box11104_15_gram9_run : box11104_15_gram7_right.bind (run row11104Orientation.signs 16 0x54bab5a4b584b4835463653284903240b3979364426390438043403184903240) = box11104_15_gram9_run0 :=
  box11104_15_gram9_run0_eq

def box11104_15_gram9 : Tree 12 := .close 16 0x54bab5a4b584b4835463653284903240b3979364426390438043403184903240
private theorem box11104_15_gram9_checked : box11104_15_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram9_run (by decide +kernel)

def box11104_15_gram7 : Tree 12 := .split 17 0x42638043903184903240426340639043934190316031326093649164614360436031 3 4 (39396067590814) box11104_15_gram8 box11104_15_gram9
private theorem box11104_15_gram7_checked : box11104_15_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram7_run box11104_15_gram7_left_eq box11104_15_gram7_right_eq box11104_15_gram8_checked box11104_15_gram9_checked

private def box11104_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram6_right.bind (run row11104Orientation.signs 7 0x3260849381937063603193646143))).map Grid.toRows)
private def box11104_15_gram10_run0 : Option (Grid 12) := box11104_15_gram10_run0Rows.map Grid.ofRows
private theorem box11104_15_gram10_run0_eq : (box11104_15_gram6_right.bind (run row11104Orientation.signs 7 0x3260849381937063603193646143)) = box11104_15_gram10_run0 := by decide +kernel

private theorem box11104_15_gram10_run : box11104_15_gram6_right.bind (run row11104Orientation.signs 7 0x3260849381937063603193646143) = box11104_15_gram10_run0 :=
  box11104_15_gram10_run0_eq

private def box11104_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram10_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram10_left : Option (Grid 12) := box11104_15_gram10_leftRows.map Grid.ofRows
private theorem box11104_15_gram10_left_eq : splitChild? row11104Orientation.signs box11104_15_gram10_run0 0 0 3 4 (39396067590814) false = box11104_15_gram10_left := by decide +kernel

private def box11104_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram10_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram10_right : Option (Grid 12) := box11104_15_gram10_rightRows.map Grid.ofRows
private theorem box11104_15_gram10_right_eq : splitChild? row11104Orientation.signs box11104_15_gram10_run0 0 0 3 4 (39396067590814) true = box11104_15_gram10_right := by decide +kernel

private def box11104_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram10_left.bind (run row11104Orientation.signs 32 0x54323260324054ba53b8b5a4b4835483b56354634263406360436532b671436160313260b397b197936491648493b683b1837163814361436043934163414031))).map Grid.toRows)
private def box11104_15_gram11_run0 : Option (Grid 12) := box11104_15_gram11_run0Rows.map Grid.ofRows
private theorem box11104_15_gram11_run0_eq : (box11104_15_gram10_left.bind (run row11104Orientation.signs 32 0x54323260324054ba53b8b5a4b4835483b56354634263406360436532b671436160313260b397b197936491648493b683b1837163814361436043934163414031)) = box11104_15_gram11_run0 := by decide +kernel

private theorem box11104_15_gram11_run : box11104_15_gram10_left.bind (run row11104Orientation.signs 32 0x54323260324054ba53b8b5a4b4835483b56354634263406360436532b671436160313260b397b197936491648493b683b1837163814361436043934163414031) = box11104_15_gram11_run0 :=
  box11104_15_gram11_run0_eq

def box11104_15_gram11 : Tree 12 := .close 32 0x54323260324054ba53b8b5a4b4835483b56354634263406360436532b671436160313260b397b197936491648493b683b1837163814361436043934163414031
private theorem box11104_15_gram11_checked : box11104_15_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram11_run (by decide +kernel)

private def box11104_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram10_right.bind (run row11104Orientation.signs 32 0x42b7b4a5b5a4b2a4b584a254b48354637263426365328490324054bab584b483b27374635463726342639043804365329031849032407430b39793649164426361439043804390414031))).map Grid.toRows)
private def box11104_15_gram12_run0 : Option (Grid 12) := box11104_15_gram12_run0Rows.map Grid.ofRows
private theorem box11104_15_gram12_run0_eq : (box11104_15_gram10_right.bind (run row11104Orientation.signs 32 0x42b7b4a5b5a4b2a4b584a254b48354637263426365328490324054bab584b483b27374635463726342639043804365329031849032407430b39793649164426361439043804390414031)) = box11104_15_gram12_run0 := by decide +kernel

private def box11104_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram12_run0.bind (run row11104Orientation.signs 5 0x42b7b4a5b5a4b2a4b584))).map Grid.toRows)
private def box11104_15_gram12_run32 : Option (Grid 12) := box11104_15_gram12_run32Rows.map Grid.ofRows
private theorem box11104_15_gram12_run32_eq : (box11104_15_gram12_run0.bind (run row11104Orientation.signs 5 0x42b7b4a5b5a4b2a4b584)) = box11104_15_gram12_run32 := by decide +kernel

private theorem box11104_15_gram12_run : box11104_15_gram10_right.bind (run row11104Orientation.signs 37 0x42b7b4a5b5a4b2a4b584a254b48354637263426365328490324054bab584b483b27374635463726342639043804365329031849032407430b39793649164426361439043804390414031) = box11104_15_gram12_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x42b7b4a5b5a4b2a4b584a254b48354637263426365328490324054bab584b483b27374635463726342639043804365329031849032407430b39793649164426361439043804390414031 box11104_15_gram12_run0_eq (box11104_15_gram12_run32_eq)

def box11104_15_gram12 : Tree 12 := .close 37 0x42b7b4a5b5a4b2a4b584a254b48354637263426365328490324054bab584b483b27374635463726342639043804365329031849032407430b39793649164426361439043804390414031
private theorem box11104_15_gram12_checked : box11104_15_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram12_run (by decide +kernel)

def box11104_15_gram10 : Tree 12 := .split 7 0x3260849381937063603193646143 3 4 (39396067590814) box11104_15_gram11 box11104_15_gram12
private theorem box11104_15_gram10_checked : box11104_15_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram10_run box11104_15_gram10_left_eq box11104_15_gram10_right_eq box11104_15_gram11_checked box11104_15_gram12_checked

def box11104_15_gram6 : Tree 12 := .split 3 0xb39791434031 3 6 (40000726933122) box11104_15_gram7 box11104_15_gram10
private theorem box11104_15_gram6_checked : box11104_15_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram6_run box11104_15_gram6_left_eq box11104_15_gram6_right_eq box11104_15_gram7_checked box11104_15_gram10_checked

private def box11104_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram5_right.bind (run row11104Orientation.signs 15 0x804384908043849080438490804384908043849090433240936490414031))).map Grid.toRows)
private def box11104_15_gram13_run0 : Option (Grid 12) := box11104_15_gram13_run0Rows.map Grid.ofRows
private theorem box11104_15_gram13_run0_eq : (box11104_15_gram5_right.bind (run row11104Orientation.signs 15 0x804384908043849080438490804384908043849090433240936490414031)) = box11104_15_gram13_run0 := by decide +kernel

private theorem box11104_15_gram13_run : box11104_15_gram5_right.bind (run row11104Orientation.signs 15 0x804384908043849080438490804384908043849090433240936490414031) = box11104_15_gram13_run0 :=
  box11104_15_gram13_run0_eq

private def box11104_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram13_run0 0 0 3 6 (40000726933122) false).map Grid.toRows)
private def box11104_15_gram13_left : Option (Grid 12) := box11104_15_gram13_leftRows.map Grid.ofRows
private theorem box11104_15_gram13_left_eq : splitChild? row11104Orientation.signs box11104_15_gram13_run0 0 0 3 6 (40000726933122) false = box11104_15_gram13_left := by decide +kernel

private def box11104_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram13_run0 0 0 3 6 (40000726933122) true).map Grid.toRows)
private def box11104_15_gram13_right : Option (Grid 12) := box11104_15_gram13_rightRows.map Grid.ofRows
private theorem box11104_15_gram13_right_eq : splitChild? row11104Orientation.signs box11104_15_gram13_run0 0 0 3 6 (40000726933122) true = box11104_15_gram13_right := by decide +kernel

private def box11104_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram13_left.bind (run row11104Orientation.signs 32 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a254546380436532a3418490324054bab584546342638043a14265328490b480a3403240a0b9b0734263804384903240b397b097a09797634263904332409364426370636043))).map Grid.toRows)
private def box11104_15_gram14_run0 : Option (Grid 12) := box11104_15_gram14_run0Rows.map Grid.ofRows
private theorem box11104_15_gram14_run0_eq : (box11104_15_gram13_left.bind (run row11104Orientation.signs 32 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a254546380436532a3418490324054bab584546342638043a14265328490b480a3403240a0b9b0734263804384903240b397b097a09797634263904332409364426370636043)) = box11104_15_gram14_run0 := by decide +kernel

private def box11104_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram14_run0.bind (run row11104Orientation.signs 32 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a25454638043))).map Grid.toRows)
private def box11104_15_gram14_run32 : Option (Grid 12) := box11104_15_gram14_run32Rows.map Grid.ofRows
private theorem box11104_15_gram14_run32_eq : (box11104_15_gram14_run0.bind (run row11104Orientation.signs 32 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a25454638043)) = box11104_15_gram14_run32 := by decide +kernel

private def box11104_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram14_run32.bind (run row11104Orientation.signs 32 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2))).map Grid.toRows)
private def box11104_15_gram14_run64 : Option (Grid 12) := box11104_15_gram14_run64Rows.map Grid.ofRows
private theorem box11104_15_gram14_run64_eq : (box11104_15_gram14_run32.bind (run row11104Orientation.signs 32 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2)) = box11104_15_gram14_run64 := by decide +kernel

private theorem box11104_15_gram14_run : box11104_15_gram13_left.bind (run row11104Orientation.signs 96 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a254546380436532a3418490324054bab584546342638043a14265328490b480a3403240a0b9b0734263804384903240b397b097a09797634263904332409364426370636043) = box11104_15_gram14_run64 :=
  run_from_eq row11104Orientation.signs 32 64 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a254546380436532a3418490324054bab584546342638043a14265328490b480a3403240a0b9b0734263804384903240b397b097a09797634263904332409364426370636043 box11104_15_gram14_run0_eq (run_from_eq row11104Orientation.signs 32 32 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a25454638043 box11104_15_gram14_run32_eq (box11104_15_gram14_run64_eq))

def box11104_15_gram14 : Tree 12 := .close 96 0x104343b240b2b4a2b2a0a240a0b9b0a9a0b8a285b2a4a964b073a653a643b3a2a342a042b480a840b240b0a9a3b8a0b8a285b2a4a964a653a253a6438243b4a2a342a042a632b480b280a840a0b9b0a9a3b8a285b2a4a0428490b480a840a0b9b0a9a25382438043a342a0428490a340a2538043a342a0428490a254546380436532a3418490324054bab584546342638043a14265328490b480a3403240a0b9b0734263804384903240b397b097a09797634263904332409364426370636043
private theorem box11104_15_gram14_checked : box11104_15_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram14_run (by decide +kernel)

private def box11104_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram13_right.bind (run row11104Orientation.signs 12 0x849080438490904375619364756342635163706360436532))).map Grid.toRows)
private def box11104_15_gram15_run0 : Option (Grid 12) := box11104_15_gram15_run0Rows.map Grid.ofRows
private theorem box11104_15_gram15_run0_eq : (box11104_15_gram13_right.bind (run row11104Orientation.signs 12 0x849080438490904375619364756342635163706360436532)) = box11104_15_gram15_run0 := by decide +kernel

private theorem box11104_15_gram15_run : box11104_15_gram13_right.bind (run row11104Orientation.signs 12 0x849080438490904375619364756342635163706360436532) = box11104_15_gram15_run0 :=
  box11104_15_gram15_run0_eq

private def box11104_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram15_run0 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11104_15_gram15_left : Option (Grid 12) := box11104_15_gram15_leftRows.map Grid.ofRows
private theorem box11104_15_gram15_left_eq : splitChild? row11104Orientation.signs box11104_15_gram15_run0 0 0 3 4 (58435458865239) false = box11104_15_gram15_left := by decide +kernel

private def box11104_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram15_run0 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11104_15_gram15_right : Option (Grid 12) := box11104_15_gram15_rightRows.map Grid.ofRows
private theorem box11104_15_gram15_right_eq : splitChild? row11104Orientation.signs box11104_15_gram15_run0 0 0 3 4 (58435458865239) true = box11104_15_gram15_right := by decide +kernel

private def box11104_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram15_left.bind (run row11104Orientation.signs 32 0xa7547563546374535342753265325432324054ba53b8b5a475a4b584b483546372634263653284903240a7b9b397976493647463426390438043403132407430))).map Grid.toRows)
private def box11104_15_gram16_run0 : Option (Grid 12) := box11104_15_gram16_run0Rows.map Grid.ofRows
private theorem box11104_15_gram16_run0_eq : (box11104_15_gram15_left.bind (run row11104Orientation.signs 32 0xa7547563546374535342753265325432324054ba53b8b5a475a4b584b483546372634263653284903240a7b9b397976493647463426390438043403132407430)) = box11104_15_gram16_run0 := by decide +kernel

private theorem box11104_15_gram16_run : box11104_15_gram15_left.bind (run row11104Orientation.signs 32 0xa7547563546374535342753265325432324054ba53b8b5a475a4b584b483546372634263653284903240a7b9b397976493647463426390438043403132407430) = box11104_15_gram16_run0 :=
  box11104_15_gram16_run0_eq

def box11104_15_gram16 : Tree 12 := .close 32 0xa7547563546374535342753265325432324054ba53b8b5a475a4b584b483546372634263653284903240a7b9b397976493647463426390438043403132407430
private theorem box11104_15_gram16_checked : box11104_15_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram16_run (by decide +kernel)

private def box11104_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram15_right.bind (run row11104Orientation.signs 32 0xb175b1657165b5a475a4b483b183b673b57375635463814351435342753265328490324054ba53b8b5a475a46194b584b483546372634263914390438043653284903240a7b9b3979764936474639043804340317430))).map Grid.toRows)
private def box11104_15_gram17_run0 : Option (Grid 12) := box11104_15_gram17_run0Rows.map Grid.ofRows
private theorem box11104_15_gram17_run0_eq : (box11104_15_gram15_right.bind (run row11104Orientation.signs 32 0xb175b1657165b5a475a4b483b183b673b57375635463814351435342753265328490324054ba53b8b5a475a46194b584b483546372634263914390438043653284903240a7b9b3979764936474639043804340317430)) = box11104_15_gram17_run0 := by decide +kernel

private def box11104_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram17_run0.bind (run row11104Orientation.signs 11 0xb175b1657165b5a475a4b483b183b673b57375635463))).map Grid.toRows)
private def box11104_15_gram17_run32 : Option (Grid 12) := box11104_15_gram17_run32Rows.map Grid.ofRows
private theorem box11104_15_gram17_run32_eq : (box11104_15_gram17_run0.bind (run row11104Orientation.signs 11 0xb175b1657165b5a475a4b483b183b673b57375635463)) = box11104_15_gram17_run32 := by decide +kernel

private theorem box11104_15_gram17_run : box11104_15_gram15_right.bind (run row11104Orientation.signs 43 0xb175b1657165b5a475a4b483b183b673b57375635463814351435342753265328490324054ba53b8b5a475a46194b584b483546372634263914390438043653284903240a7b9b3979764936474639043804340317430) = box11104_15_gram17_run32 :=
  run_from_eq row11104Orientation.signs 32 11 0xb175b1657165b5a475a4b483b183b673b57375635463814351435342753265328490324054ba53b8b5a475a46194b584b483546372634263914390438043653284903240a7b9b3979764936474639043804340317430 box11104_15_gram17_run0_eq (box11104_15_gram17_run32_eq)

def box11104_15_gram17 : Tree 12 := .close 43 0xb175b1657165b5a475a4b483b183b673b57375635463814351435342753265328490324054ba53b8b5a475a46194b584b483546372634263914390438043653284903240a7b9b3979764936474639043804340317430
private theorem box11104_15_gram17_checked : box11104_15_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram17_run (by decide +kernel)

def box11104_15_gram15 : Tree 12 := .split 12 0x849080438490904375619364756342635163706360436532 3 4 (58435458865239) box11104_15_gram16 box11104_15_gram17
private theorem box11104_15_gram15_checked : box11104_15_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram15_run box11104_15_gram15_left_eq box11104_15_gram15_right_eq box11104_15_gram16_checked box11104_15_gram17_checked

def box11104_15_gram13 : Tree 12 := .split 15 0x804384908043849080438490804384908043849090433240936490414031 3 6 (40000726933122) box11104_15_gram14 box11104_15_gram15
private theorem box11104_15_gram13_checked : box11104_15_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram13_run box11104_15_gram13_left_eq box11104_15_gram13_right_eq box11104_15_gram14_checked box11104_15_gram15_checked

def box11104_15_gram5 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11104_15_gram6 box11104_15_gram13
theorem box11104_15_gram5_checked : box11104_15_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram5_run box11104_15_gram5_left_eq box11104_15_gram5_right_eq box11104_15_gram6_checked box11104_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
