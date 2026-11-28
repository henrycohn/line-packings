module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

/-! # Gram checks for row 13231 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram22_right.bind (run row13231Orientation.signs 1 0x42b3))).map Grid.toRows)
private def box13231_15_gram54_run0 : Option (Grid 12) := box13231_15_gram54_run0Rows.map Grid.ofRows
private theorem box13231_15_gram54_run0_eq : (box13231_15_gram22_right.bind (run row13231Orientation.signs 1 0x42b3)) = box13231_15_gram54_run0 := by decide +kernel

private theorem box13231_15_gram54_run : box13231_15_gram22_right.bind (run row13231Orientation.signs 1 0x42b3) = box13231_15_gram54_run0 :=
  box13231_15_gram54_run0_eq

private def box13231_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram54_run0 0 0 4 7 (-93262376314769) false).map Grid.toRows)
private def box13231_15_gram54_left : Option (Grid 12) := box13231_15_gram54_leftRows.map Grid.ofRows
private theorem box13231_15_gram54_left_eq : splitChild? row13231Orientation.signs box13231_15_gram54_run0 0 0 4 7 (-93262376314769) false = box13231_15_gram54_left := by decide +kernel

private def box13231_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram54_run0 0 0 4 7 (-93262376314769) true).map Grid.toRows)
private def box13231_15_gram54_right : Option (Grid 12) := box13231_15_gram54_rightRows.map Grid.ofRows
private theorem box13231_15_gram54_right_eq : splitChild? row13231Orientation.signs box13231_15_gram54_run0 0 0 4 7 (-93262376314769) true = box13231_15_gram54_right := by decide +kernel

private def box13231_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram54_left.bind (run row13231Orientation.signs 2 0x64975487))).map Grid.toRows)
private def box13231_15_gram55_run0 : Option (Grid 12) := box13231_15_gram55_run0Rows.map Grid.ofRows
private theorem box13231_15_gram55_run0_eq : (box13231_15_gram54_left.bind (run row13231Orientation.signs 2 0x64975487)) = box13231_15_gram55_run0 := by decide +kernel

private theorem box13231_15_gram55_run : box13231_15_gram54_left.bind (run row13231Orientation.signs 2 0x64975487) = box13231_15_gram55_run0 :=
  box13231_15_gram55_run0_eq

private def box13231_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram55_run0 0 0 3 4 (92944708016892) false).map Grid.toRows)
private def box13231_15_gram55_left : Option (Grid 12) := box13231_15_gram55_leftRows.map Grid.ofRows
private theorem box13231_15_gram55_left_eq : splitChild? row13231Orientation.signs box13231_15_gram55_run0 0 0 3 4 (92944708016892) false = box13231_15_gram55_left := by decide +kernel

private def box13231_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram55_run0 0 0 3 4 (92944708016892) true).map Grid.toRows)
private def box13231_15_gram55_right : Option (Grid 12) := box13231_15_gram55_rightRows.map Grid.ofRows
private theorem box13231_15_gram55_right_eq : splitChild? row13231Orientation.signs box13231_15_gram55_run0 0 0 3 4 (92944708016892) true = box13231_15_gram55_right := by decide +kernel

private def box13231_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram55_left.bind (run row13231Orientation.signs 7 0x7083804342108473a04190414031))).map Grid.toRows)
private def box13231_15_gram56_run0 : Option (Grid 12) := box13231_15_gram56_run0Rows.map Grid.ofRows
private theorem box13231_15_gram56_run0_eq : (box13231_15_gram55_left.bind (run row13231Orientation.signs 7 0x7083804342108473a04190414031)) = box13231_15_gram56_run0 := by decide +kernel

private theorem box13231_15_gram56_run : box13231_15_gram55_left.bind (run row13231Orientation.signs 7 0x7083804342108473a04190414031) = box13231_15_gram56_run0 :=
  box13231_15_gram56_run0_eq

private def box13231_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram56_run0 0 0 4 7 (-103826710374963) false).map Grid.toRows)
private def box13231_15_gram56_left : Option (Grid 12) := box13231_15_gram56_leftRows.map Grid.ofRows
private theorem box13231_15_gram56_left_eq : splitChild? row13231Orientation.signs box13231_15_gram56_run0 0 0 4 7 (-103826710374963) false = box13231_15_gram56_left := by decide +kernel

private def box13231_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram56_run0 0 0 4 7 (-103826710374963) true).map Grid.toRows)
private def box13231_15_gram56_right : Option (Grid 12) := box13231_15_gram56_rightRows.map Grid.ofRows
private theorem box13231_15_gram56_right_eq : splitChild? row13231Orientation.signs box13231_15_gram56_run0 0 0 4 7 (-103826710374963) true = box13231_15_gram56_right := by decide +kernel

private def box13231_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram56_left.bind (run row13231Orientation.signs 24 0x32404210213042b33240a8b7b38732a0b840a0b4b0747083b0438043a9b7b0a76497a084ba74b974a374937484737043))).map Grid.toRows)
private def box13231_15_gram57_run0 : Option (Grid 12) := box13231_15_gram57_run0Rows.map Grid.ofRows
private theorem box13231_15_gram57_run0_eq : (box13231_15_gram56_left.bind (run row13231Orientation.signs 24 0x32404210213042b33240a8b7b38732a0b840a0b4b0747083b0438043a9b7b0a76497a084ba74b974a374937484737043)) = box13231_15_gram57_run0 := by decide +kernel

private theorem box13231_15_gram57_run : box13231_15_gram56_left.bind (run row13231Orientation.signs 24 0x32404210213042b33240a8b7b38732a0b840a0b4b0747083b0438043a9b7b0a76497a084ba74b974a374937484737043) = box13231_15_gram57_run0 :=
  box13231_15_gram57_run0_eq

private def box13231_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram57_run0 0 0 3 4 (82433318673010) false).map Grid.toRows)
private def box13231_15_gram57_left : Option (Grid 12) := box13231_15_gram57_leftRows.map Grid.ofRows
private theorem box13231_15_gram57_left_eq : splitChild? row13231Orientation.signs box13231_15_gram57_run0 0 0 3 4 (82433318673010) false = box13231_15_gram57_left := by decide +kernel

private def box13231_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram57_run0 0 0 3 4 (82433318673010) true).map Grid.toRows)
private def box13231_15_gram57_right : Option (Grid 12) := box13231_15_gram57_rightRows.map Grid.ofRows
private theorem box13231_15_gram57_right_eq : splitChild? row13231Orientation.signs box13231_15_gram57_run0 0 0 3 4 (82433318673010) true = box13231_15_gram57_right := by decide +kernel

private def box13231_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram57_left.bind (run row13231Orientation.signs 20 0xb253324042505043a3b454b34210b387b285213082a0b8403240a0b4b0748473b043804370434031))).map Grid.toRows)
private def box13231_15_gram58_run0 : Option (Grid 12) := box13231_15_gram58_run0Rows.map Grid.ofRows
private theorem box13231_15_gram58_run0_eq : (box13231_15_gram57_left.bind (run row13231Orientation.signs 20 0xb253324042505043a3b454b34210b387b285213082a0b8403240a0b4b0748473b043804370434031)) = box13231_15_gram58_run0 := by decide +kernel

private theorem box13231_15_gram58_run : box13231_15_gram57_left.bind (run row13231Orientation.signs 20 0xb253324042505043a3b454b34210b387b285213082a0b8403240a0b4b0748473b043804370434031) = box13231_15_gram58_run0 :=
  box13231_15_gram58_run0_eq

private def box13231_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram58_run0 0 0 4 7 (-109108877405060) false).map Grid.toRows)
private def box13231_15_gram58_left : Option (Grid 12) := box13231_15_gram58_leftRows.map Grid.ofRows
private theorem box13231_15_gram58_left_eq : splitChild? row13231Orientation.signs box13231_15_gram58_run0 0 0 4 7 (-109108877405060) false = box13231_15_gram58_left := by decide +kernel

private def box13231_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram58_run0 0 0 4 7 (-109108877405060) true).map Grid.toRows)
private def box13231_15_gram58_right : Option (Grid 12) := box13231_15_gram58_rightRows.map Grid.ofRows
private theorem box13231_15_gram58_right_eq : splitChild? row13231Orientation.signs box13231_15_gram58_run0 0 0 4 7 (-109108877405060) true = box13231_15_gram58_right := by decide +kernel

private def box13231_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram58_left.bind (run row13231Orientation.signs 32 0xb352b290324053a890b692a642a6a296b9a4a974a5b3a2b3b253605292b042b053a8a9b7a8b7b387b285b9a4a5b365b3904363a082a032a0b840a230a9b7a8b7b3a763a76497a0b4b6a49384ba74b974a974b874a3749374b0748473))).map Grid.toRows)
private def box13231_15_gram59_run0 : Option (Grid 12) := box13231_15_gram59_run0Rows.map Grid.ofRows
private theorem box13231_15_gram59_run0_eq : (box13231_15_gram58_left.bind (run row13231Orientation.signs 32 0xb352b290324053a890b692a642a6a296b9a4a974a5b3a2b3b253605292b042b053a8a9b7a8b7b387b285b9a4a5b365b3904363a082a032a0b840a230a9b7a8b7b3a763a76497a0b4b6a49384ba74b974a974b874a3749374b0748473)) = box13231_15_gram59_run0 := by decide +kernel

private def box13231_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram59_run0.bind (run row13231Orientation.signs 14 0xb352b290324053a890b692a642a6a296b9a4a974a5b3a2b3b2536052))).map Grid.toRows)
private def box13231_15_gram59_run32 : Option (Grid 12) := box13231_15_gram59_run32Rows.map Grid.ofRows
private theorem box13231_15_gram59_run32_eq : (box13231_15_gram59_run0.bind (run row13231Orientation.signs 14 0xb352b290324053a890b692a642a6a296b9a4a974a5b3a2b3b2536052)) = box13231_15_gram59_run32 := by decide +kernel

private theorem box13231_15_gram59_run : box13231_15_gram58_left.bind (run row13231Orientation.signs 46 0xb352b290324053a890b692a642a6a296b9a4a974a5b3a2b3b253605292b042b053a8a9b7a8b7b387b285b9a4a5b365b3904363a082a032a0b840a230a9b7a8b7b3a763a76497a0b4b6a49384ba74b974a974b874a3749374b0748473) = box13231_15_gram59_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0xb352b290324053a890b692a642a6a296b9a4a974a5b3a2b3b253605292b042b053a8a9b7a8b7b387b285b9a4a5b365b3904363a082a032a0b840a230a9b7a8b7b3a763a76497a0b4b6a49384ba74b974a974b874a3749374b0748473 box13231_15_gram59_run0_eq (box13231_15_gram59_run32_eq)

def box13231_15_gram59 : Tree 12 := .close 46 0xb352b290324053a890b692a642a6a296b9a4a974a5b3a2b3b253605292b042b053a8a9b7a8b7b387b285b9a4a5b365b3904363a082a032a0b840a230a9b7a8b7b3a763a76497a0b4b6a49384ba74b974a974b874a3749374b0748473
private theorem box13231_15_gram59_checked : box13231_15_gram59.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram59_run (by decide +kernel)

private def box13231_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram58_right.bind (run row13231Orientation.signs 29 0xa296a29492b342b3b253324053a8a8b792a642a6a296b9a4a974a5b3a2b3b25392b042b032b0a9b7b3a79384ba74b974a374b074907484737043))).map Grid.toRows)
private def box13231_15_gram60_run0 : Option (Grid 12) := box13231_15_gram60_run0Rows.map Grid.ofRows
private theorem box13231_15_gram60_run0_eq : (box13231_15_gram58_right.bind (run row13231Orientation.signs 29 0xa296a29492b342b3b253324053a8a8b792a642a6a296b9a4a974a5b3a2b3b25392b042b032b0a9b7b3a79384ba74b974a374b074907484737043)) = box13231_15_gram60_run0 := by decide +kernel

private theorem box13231_15_gram60_run : box13231_15_gram58_right.bind (run row13231Orientation.signs 29 0xa296a29492b342b3b253324053a8a8b792a642a6a296b9a4a974a5b3a2b3b25392b042b032b0a9b7b3a79384ba74b974a374b074907484737043) = box13231_15_gram60_run0 :=
  box13231_15_gram60_run0_eq

def box13231_15_gram60 : Tree 12 := .close 29 0xa296a29492b342b3b253324053a8a8b792a642a6a296b9a4a974a5b3a2b3b25392b042b032b0a9b7b3a79384ba74b974a374b074907484737043
private theorem box13231_15_gram60_checked : box13231_15_gram60.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram60_run (by decide +kernel)

def box13231_15_gram58 : Tree 12 := .split 20 0xb253324042505043a3b454b34210b387b285213082a0b8403240a0b4b0748473b043804370434031 4 7 (-109108877405060) box13231_15_gram59 box13231_15_gram60
private theorem box13231_15_gram58_checked : box13231_15_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram58_run box13231_15_gram58_left_eq box13231_15_gram58_right_eq box13231_15_gram59_checked box13231_15_gram60_checked

private def box13231_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram57_right.bind (run row13231Orientation.signs 32 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253b04390b232b053a8a9b7a8b7b38792a6b285a5b3b940b8408240a2304210b387a0b4a584a384b874a374b074907442b370838473b04390438043704340312130))).map Grid.toRows)
private def box13231_15_gram61_run0 : Option (Grid 12) := box13231_15_gram61_run0Rows.map Grid.ofRows
private theorem box13231_15_gram61_run0_eq : (box13231_15_gram57_right.bind (run row13231Orientation.signs 32 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253b04390b232b053a8a9b7a8b7b38792a6b285a5b3b940b8408240a2304210b387a0b4a584a384b874a374b074907442b370838473b04390438043704340312130)) = box13231_15_gram61_run0 := by decide +kernel

private def box13231_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram61_run0.bind (run row13231Orientation.signs 32 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253))).map Grid.toRows)
private def box13231_15_gram61_run32 : Option (Grid 12) := box13231_15_gram61_run32Rows.map Grid.ofRows
private theorem box13231_15_gram61_run32_eq : (box13231_15_gram61_run0.bind (run row13231Orientation.signs 32 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253)) = box13231_15_gram61_run32 := by decide +kernel

private def box13231_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram61_run32.bind (run row13231Orientation.signs 3 0x42b0429092a6))).map Grid.toRows)
private def box13231_15_gram61_run64 : Option (Grid 12) := box13231_15_gram61_run64Rows.map Grid.ofRows
private theorem box13231_15_gram61_run64_eq : (box13231_15_gram61_run32.bind (run row13231Orientation.signs 3 0x42b0429092a6)) = box13231_15_gram61_run64 := by decide +kernel

private theorem box13231_15_gram61_run : box13231_15_gram57_right.bind (run row13231Orientation.signs 67 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253b04390b232b053a8a9b7a8b7b38792a6b285a5b3b940b8408240a2304210b387a0b4a584a384b874a374b074907442b370838473b04390438043704340312130) = box13231_15_gram61_run64 :=
  run_from_eq row13231Orientation.signs 32 35 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253b04390b232b053a8a9b7a8b7b38792a6b285a5b3b940b8408240a2304210b387a0b4a584a384b874a374b074907442b370838473b04390438043704340312130 box13231_15_gram61_run0_eq (run_from_eq row13231Orientation.signs 32 3 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253 box13231_15_gram61_run32_eq (box13231_15_gram61_run64_eq))

def box13231_15_gram61 : Tree 12 := .close 67 0x42b0429092a642a6a296b285a2b3b253b04390b292b0a980b9408240324053a8a8b7b38792a64296a5b3a2b3b25390b292b042b032b0b940b84053a892a6a0b4a384a5b3b253b04390b232b053a8a9b7a8b7b38792a6b285a5b3b940b8408240a2304210b387a0b4a584a384b874a374b074907442b370838473b04390438043704340312130
private theorem box13231_15_gram61_checked : box13231_15_gram61.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram61_run (by decide +kernel)

def box13231_15_gram57 : Tree 12 := .split 24 0x32404210213042b33240a8b7b38732a0b840a0b4b0747083b0438043a9b7b0a76497a084ba74b974a374937484737043 3 4 (82433318673010) box13231_15_gram58 box13231_15_gram61
private theorem box13231_15_gram57_checked : box13231_15_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram57_run box13231_15_gram57_left_eq box13231_15_gram57_right_eq box13231_15_gram58_checked box13231_15_gram61_checked

private def box13231_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram56_right.bind (run row13231Orientation.signs 9 0xb9a4a974a9b7a5b7b0a7ba74b974a0747043))).map Grid.toRows)
private def box13231_15_gram62_run0 : Option (Grid 12) := box13231_15_gram62_run0Rows.map Grid.ofRows
private theorem box13231_15_gram62_run0_eq : (box13231_15_gram56_right.bind (run row13231Orientation.signs 9 0xb9a4a974a9b7a5b7b0a7ba74b974a0747043)) = box13231_15_gram62_run0 := by decide +kernel

private theorem box13231_15_gram62_run : box13231_15_gram56_right.bind (run row13231Orientation.signs 9 0xb9a4a974a9b7a5b7b0a7ba74b974a0747043) = box13231_15_gram62_run0 :=
  box13231_15_gram62_run0_eq

private def box13231_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram62_run0 0 0 3 4 (82433318673010) false).map Grid.toRows)
private def box13231_15_gram62_left : Option (Grid 12) := box13231_15_gram62_leftRows.map Grid.ofRows
private theorem box13231_15_gram62_left_eq : splitChild? row13231Orientation.signs box13231_15_gram62_run0 0 0 3 4 (82433318673010) false = box13231_15_gram62_left := by decide +kernel

private def box13231_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram62_run0 0 0 3 4 (82433318673010) true).map Grid.toRows)
private def box13231_15_gram62_right : Option (Grid 12) := box13231_15_gram62_rightRows.map Grid.ofRows
private theorem box13231_15_gram62_right_eq : splitChild? row13231Orientation.signs box13231_15_gram62_run0 0 0 3 4 (82433318673010) true = box13231_15_gram62_right := by decide +kernel

private def box13231_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram62_left.bind (run row13231Orientation.signs 32 0x32ba32b992a6a29692a4a2b342b3b253324042a6a296a2b3b25392b03240b253b2434250324054b342b34253504332404210b3a7a37454b342b32130a3b49384b374b07490748473b043704340313240))).map Grid.toRows)
private def box13231_15_gram63_run0 : Option (Grid 12) := box13231_15_gram63_run0Rows.map Grid.ofRows
private theorem box13231_15_gram63_run0_eq : (box13231_15_gram62_left.bind (run row13231Orientation.signs 32 0x32ba32b992a6a29692a4a2b342b3b253324042a6a296a2b3b25392b03240b253b2434250324054b342b34253504332404210b3a7a37454b342b32130a3b49384b374b07490748473b043704340313240)) = box13231_15_gram63_run0 := by decide +kernel

private def box13231_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram63_run0.bind (run row13231Orientation.signs 8 0x32ba32b992a6a29692a4a2b342b3b253))).map Grid.toRows)
private def box13231_15_gram63_run32 : Option (Grid 12) := box13231_15_gram63_run32Rows.map Grid.ofRows
private theorem box13231_15_gram63_run32_eq : (box13231_15_gram63_run0.bind (run row13231Orientation.signs 8 0x32ba32b992a6a29692a4a2b342b3b253)) = box13231_15_gram63_run32 := by decide +kernel

private theorem box13231_15_gram63_run : box13231_15_gram62_left.bind (run row13231Orientation.signs 40 0x32ba32b992a6a29692a4a2b342b3b253324042a6a296a2b3b25392b03240b253b2434250324054b342b34253504332404210b3a7a37454b342b32130a3b49384b374b07490748473b043704340313240) = box13231_15_gram63_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x32ba32b992a6a29692a4a2b342b3b253324042a6a296a2b3b25392b03240b253b2434250324054b342b34253504332404210b3a7a37454b342b32130a3b49384b374b07490748473b043704340313240 box13231_15_gram63_run0_eq (box13231_15_gram63_run32_eq)

def box13231_15_gram63 : Tree 12 := .close 40 0x32ba32b992a6a29692a4a2b342b3b253324042a6a296a2b3b25392b03240b253b2434250324054b342b34253504332404210b3a7a37454b342b32130a3b49384b374b07490748473b043704340313240
private theorem box13231_15_gram63_checked : box13231_15_gram63.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram63_run (by decide +kernel)

private def box13231_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram62_right.bind (run row13231Orientation.signs 32 0x20b992a6b285a285b9a4b8748243a5328490a9808240324042a6a29690b2423192b0b2533240a8b7b285a3b4a5b342b3423182402130b38792a6b8403240a2304210a3b4a0b4a374b074907442b38473b043804370434031))).map Grid.toRows)
private def box13231_15_gram64_run0 : Option (Grid 12) := box13231_15_gram64_run0Rows.map Grid.ofRows
private theorem box13231_15_gram64_run0_eq : (box13231_15_gram62_right.bind (run row13231Orientation.signs 32 0x20b992a6b285a285b9a4b8748243a5328490a9808240324042a6a29690b2423192b0b2533240a8b7b285a3b4a5b342b3423182402130b38792a6b8403240a2304210a3b4a0b4a374b074907442b38473b043804370434031)) = box13231_15_gram64_run0 := by decide +kernel

private def box13231_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram64_run0.bind (run row13231Orientation.signs 12 0x20b992a6b285a285b9a4b8748243a5328490a98082403240))).map Grid.toRows)
private def box13231_15_gram64_run32 : Option (Grid 12) := box13231_15_gram64_run32Rows.map Grid.ofRows
private theorem box13231_15_gram64_run32_eq : (box13231_15_gram64_run0.bind (run row13231Orientation.signs 12 0x20b992a6b285a285b9a4b8748243a5328490a98082403240)) = box13231_15_gram64_run32 := by decide +kernel

private theorem box13231_15_gram64_run : box13231_15_gram62_right.bind (run row13231Orientation.signs 44 0x20b992a6b285a285b9a4b8748243a5328490a9808240324042a6a29690b2423192b0b2533240a8b7b285a3b4a5b342b3423182402130b38792a6b8403240a2304210a3b4a0b4a374b074907442b38473b043804370434031) = box13231_15_gram64_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0x20b992a6b285a285b9a4b8748243a5328490a9808240324042a6a29690b2423192b0b2533240a8b7b285a3b4a5b342b3423182402130b38792a6b8403240a2304210a3b4a0b4a374b074907442b38473b043804370434031 box13231_15_gram64_run0_eq (box13231_15_gram64_run32_eq)

def box13231_15_gram64 : Tree 12 := .close 44 0x20b992a6b285a285b9a4b8748243a5328490a9808240324042a6a29690b2423192b0b2533240a8b7b285a3b4a5b342b3423182402130b38792a6b8403240a2304210a3b4a0b4a374b074907442b38473b043804370434031
private theorem box13231_15_gram64_checked : box13231_15_gram64.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram64_run (by decide +kernel)

def box13231_15_gram62 : Tree 12 := .split 9 0xb9a4a974a9b7a5b7b0a7ba74b974a0747043 3 4 (82433318673010) box13231_15_gram63 box13231_15_gram64
private theorem box13231_15_gram62_checked : box13231_15_gram62.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram62_run box13231_15_gram62_left_eq box13231_15_gram62_right_eq box13231_15_gram63_checked box13231_15_gram64_checked

def box13231_15_gram56 : Tree 12 := .split 7 0x7083804342108473a04190414031 4 7 (-103826710374963) box13231_15_gram57 box13231_15_gram62
private theorem box13231_15_gram56_checked : box13231_15_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram56_run box13231_15_gram56_left_eq box13231_15_gram56_right_eq box13231_15_gram57_checked box13231_15_gram62_checked

private def box13231_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram55_right.bind (run row13231Orientation.signs 31 0xb387b8403240b0747043b0424231213032404231403121304310324070838473b243804342314031213043104031324043104210937442b3847390414031))).map Grid.toRows)
private def box13231_15_gram65_run0 : Option (Grid 12) := box13231_15_gram65_run0Rows.map Grid.ofRows
private theorem box13231_15_gram65_run0_eq : (box13231_15_gram55_right.bind (run row13231Orientation.signs 31 0xb387b8403240b0747043b0424231213032404231403121304310324070838473b243804342314031213043104031324043104210937442b3847390414031)) = box13231_15_gram65_run0 := by decide +kernel

private theorem box13231_15_gram65_run : box13231_15_gram55_right.bind (run row13231Orientation.signs 31 0xb387b8403240b0747043b0424231213032404231403121304310324070838473b243804342314031213043104031324043104210937442b3847390414031) = box13231_15_gram65_run0 :=
  box13231_15_gram65_run0_eq

private def box13231_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram65_run0 0 0 4 7 (-103826710374963) false).map Grid.toRows)
private def box13231_15_gram65_left : Option (Grid 12) := box13231_15_gram65_leftRows.map Grid.ofRows
private theorem box13231_15_gram65_left_eq : splitChild? row13231Orientation.signs box13231_15_gram65_run0 0 0 4 7 (-103826710374963) false = box13231_15_gram65_left := by decide +kernel

private def box13231_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram65_run0 0 0 4 7 (-103826710374963) true).map Grid.toRows)
private def box13231_15_gram65_right : Option (Grid 12) := box13231_15_gram65_rightRows.map Grid.ofRows
private theorem box13231_15_gram65_right_eq : splitChild? row13231Orientation.signs box13231_15_gram65_run0 0 0 4 7 (-103826710374963) true = box13231_15_gram65_right := by decide +kernel

private def box13231_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram65_left.bind (run row13231Orientation.signs 32 0x20b9b0a792a6a296b285b9a4b8a4a984a08490847084ba74a974a2b3a983748384738073b25390437043403192b032b0824053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a3748473904370438240))).map Grid.toRows)
private def box13231_15_gram66_run0 : Option (Grid 12) := box13231_15_gram66_run0Rows.map Grid.ofRows
private theorem box13231_15_gram66_run0_eq : (box13231_15_gram65_left.bind (run row13231Orientation.signs 32 0x20b9b0a792a6a296b285b9a4b8a4a984a08490847084ba74a974a2b3a983748384738073b25390437043403192b032b0824053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a3748473904370438240)) = box13231_15_gram66_run0 := by decide +kernel

private def box13231_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram66_run0.bind (run row13231Orientation.signs 14 0x20b9b0a792a6a296b285b9a4b8a4a984a08490847084ba74a974a2b3))).map Grid.toRows)
private def box13231_15_gram66_run32 : Option (Grid 12) := box13231_15_gram66_run32Rows.map Grid.ofRows
private theorem box13231_15_gram66_run32_eq : (box13231_15_gram66_run0.bind (run row13231Orientation.signs 14 0x20b9b0a792a6a296b285b9a4b8a4a984a08490847084ba74a974a2b3)) = box13231_15_gram66_run32 := by decide +kernel

private theorem box13231_15_gram66_run : box13231_15_gram65_left.bind (run row13231Orientation.signs 46 0x20b9b0a792a6a296b285b9a4b8a4a984a08490847084ba74a974a2b3a983748384738073b25390437043403192b032b0824053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a3748473904370438240) = box13231_15_gram66_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x20b9b0a792a6a296b285b9a4b8a4a984a08490847084ba74a974a2b3a983748384738073b25390437043403192b032b0824053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a3748473904370438240 box13231_15_gram66_run0_eq (box13231_15_gram66_run32_eq)

def box13231_15_gram66 : Tree 12 := .close 46 0x20b9b0a792a6a296b285b9a4b8a4a984a08490847084ba74a974a2b3a983748384738073b25390437043403192b032b0824053a8a8b7a5b7a3b7b0a7b3874387b285a0b4b8a4a58475847084ba74b874a874a3748473904370438240
private theorem box13231_15_gram66_checked : box13231_15_gram66.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram66_run (by decide +kernel)

private def box13231_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram65_right.bind (run row13231Orientation.signs 32 0x40929042924092a642a6a296a29442b390b2423192b02130b38792a6b9a4a974b253b8403240a230a9b7a0b4ba74b974a374b074907442b37083b043904380434231403121304310))).map Grid.toRows)
private def box13231_15_gram67_run0 : Option (Grid 12) := box13231_15_gram67_run0Rows.map Grid.ofRows
private theorem box13231_15_gram67_run0_eq : (box13231_15_gram65_right.bind (run row13231Orientation.signs 32 0x40929042924092a642a6a296a29442b390b2423192b02130b38792a6b9a4a974b253b8403240a230a9b7a0b4ba74b974a374b074907442b37083b043904380434231403121304310)) = box13231_15_gram67_run0 := by decide +kernel

private def box13231_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram67_run0.bind (run row13231Orientation.signs 4 0x40929042924092a6))).map Grid.toRows)
private def box13231_15_gram67_run32 : Option (Grid 12) := box13231_15_gram67_run32Rows.map Grid.ofRows
private theorem box13231_15_gram67_run32_eq : (box13231_15_gram67_run0.bind (run row13231Orientation.signs 4 0x40929042924092a6)) = box13231_15_gram67_run32 := by decide +kernel

private theorem box13231_15_gram67_run : box13231_15_gram65_right.bind (run row13231Orientation.signs 36 0x40929042924092a642a6a296a29442b390b2423192b02130b38792a6b9a4a974b253b8403240a230a9b7a0b4ba74b974a374b074907442b37083b043904380434231403121304310) = box13231_15_gram67_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x40929042924092a642a6a296a29442b390b2423192b02130b38792a6b9a4a974b253b8403240a230a9b7a0b4ba74b974a374b074907442b37083b043904380434231403121304310 box13231_15_gram67_run0_eq (box13231_15_gram67_run32_eq)

def box13231_15_gram67 : Tree 12 := .close 36 0x40929042924092a642a6a296a29442b390b2423192b02130b38792a6b9a4a974b253b8403240a230a9b7a0b4ba74b974a374b074907442b37083b043904380434231403121304310
private theorem box13231_15_gram67_checked : box13231_15_gram67.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram67_run (by decide +kernel)

def box13231_15_gram65 : Tree 12 := .split 31 0xb387b8403240b0747043b0424231213032404231403121304310324070838473b243804342314031213043104031324043104210937442b3847390414031 4 7 (-103826710374963) box13231_15_gram66 box13231_15_gram67
private theorem box13231_15_gram65_checked : box13231_15_gram65.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram65_run box13231_15_gram65_left_eq box13231_15_gram65_right_eq box13231_15_gram66_checked box13231_15_gram67_checked

def box13231_15_gram55 : Tree 12 := .split 2 0x64975487 3 4 (92944708016892) box13231_15_gram56 box13231_15_gram65
private theorem box13231_15_gram55_checked : box13231_15_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram55_run box13231_15_gram55_left_eq box13231_15_gram55_right_eq box13231_15_gram56_checked box13231_15_gram65_checked

private def box13231_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram54_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_15_gram68_run0 : Option (Grid 12) := box13231_15_gram68_run0Rows.map Grid.ofRows
private theorem box13231_15_gram68_run0_eq : (box13231_15_gram54_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_15_gram68_run0 := by decide +kernel

private theorem box13231_15_gram68_run : box13231_15_gram54_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_15_gram68_run0 :=
  box13231_15_gram68_run0_eq

private def box13231_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram68_run0 0 0 3 4 (92944708016892) false).map Grid.toRows)
private def box13231_15_gram68_left : Option (Grid 12) := box13231_15_gram68_leftRows.map Grid.ofRows
private theorem box13231_15_gram68_left_eq : splitChild? row13231Orientation.signs box13231_15_gram68_run0 0 0 3 4 (92944708016892) false = box13231_15_gram68_left := by decide +kernel

private def box13231_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram68_run0 0 0 3 4 (92944708016892) true).map Grid.toRows)
private def box13231_15_gram68_right : Option (Grid 12) := box13231_15_gram68_rightRows.map Grid.ofRows
private theorem box13231_15_gram68_right_eq : splitChild? row13231Orientation.signs box13231_15_gram68_run0 0 0 3 4 (92944708016892) true = box13231_15_gram68_right := by decide +kernel

private def box13231_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram68_left.bind (run row13231Orientation.signs 5 0xb0419041b1a771434031))).map Grid.toRows)
private def box13231_15_gram69_run0 : Option (Grid 12) := box13231_15_gram69_run0Rows.map Grid.ofRows
private theorem box13231_15_gram69_run0_eq : (box13231_15_gram68_left.bind (run row13231Orientation.signs 5 0xb0419041b1a771434031)) = box13231_15_gram69_run0 := by decide +kernel

private theorem box13231_15_gram69_run : box13231_15_gram68_left.bind (run row13231Orientation.signs 5 0xb0419041b1a771434031) = box13231_15_gram69_run0 :=
  box13231_15_gram69_run0_eq

private def box13231_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram69_run0 0 0 4 7 (-82698042254575) false).map Grid.toRows)
private def box13231_15_gram69_left : Option (Grid 12) := box13231_15_gram69_leftRows.map Grid.ofRows
private theorem box13231_15_gram69_left_eq : splitChild? row13231Orientation.signs box13231_15_gram69_run0 0 0 4 7 (-82698042254575) false = box13231_15_gram69_left := by decide +kernel

private def box13231_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram69_run0 0 0 4 7 (-82698042254575) true).map Grid.toRows)
private def box13231_15_gram69_right : Option (Grid 12) := box13231_15_gram69_rightRows.map Grid.ofRows
private theorem box13231_15_gram69_right_eq : splitChild? row13231Orientation.signs box13231_15_gram69_run0 0 0 4 7 (-82698042254575) true = box13231_15_gram69_right := by decide +kernel

private def box13231_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram69_left.bind (run row13231Orientation.signs 16 0x21303240421021303240421092a6b9a4b6a4a97442b3a9b7a3b4ba74b974b374))).map Grid.toRows)
private def box13231_15_gram70_run0 : Option (Grid 12) := box13231_15_gram70_run0Rows.map Grid.ofRows
private theorem box13231_15_gram70_run0_eq : (box13231_15_gram69_left.bind (run row13231Orientation.signs 16 0x21303240421021303240421092a6b9a4b6a4a97442b3a9b7a3b4ba74b974b374)) = box13231_15_gram70_run0 := by decide +kernel

private theorem box13231_15_gram70_run : box13231_15_gram69_left.bind (run row13231Orientation.signs 16 0x21303240421021303240421092a6b9a4b6a4a97442b3a9b7a3b4ba74b974b374) = box13231_15_gram70_run0 :=
  box13231_15_gram70_run0_eq

private def box13231_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram70_run0 0 0 3 4 (82433318673010) false).map Grid.toRows)
private def box13231_15_gram70_left : Option (Grid 12) := box13231_15_gram70_leftRows.map Grid.ofRows
private theorem box13231_15_gram70_left_eq : splitChild? row13231Orientation.signs box13231_15_gram70_run0 0 0 3 4 (82433318673010) false = box13231_15_gram70_left := by decide +kernel

private def box13231_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram70_run0 0 0 3 4 (82433318673010) true).map Grid.toRows)
private def box13231_15_gram70_right : Option (Grid 12) := box13231_15_gram70_rightRows.map Grid.ofRows
private theorem box13231_15_gram70_right_eq : splitChild? row13231Orientation.signs box13231_15_gram70_run0 0 0 3 4 (82433318673010) true = box13231_15_gram70_right := by decide +kernel

private def box13231_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram70_left.bind (run row13231Orientation.signs 28 0x32baa296b25392b032a0a29692b3b253b250324042504210908454b342b380435043a0b49384b374a374b074907454b38473b04370434031))).map Grid.toRows)
private def box13231_15_gram71_run0 : Option (Grid 12) := box13231_15_gram71_run0Rows.map Grid.ofRows
private theorem box13231_15_gram71_run0_eq : (box13231_15_gram70_left.bind (run row13231Orientation.signs 28 0x32baa296b25392b032a0a29692b3b253b250324042504210908454b342b380435043a0b49384b374a374b074907454b38473b04370434031)) = box13231_15_gram71_run0 := by decide +kernel

private theorem box13231_15_gram71_run : box13231_15_gram70_left.bind (run row13231Orientation.signs 28 0x32baa296b25392b032a0a29692b3b253b250324042504210908454b342b380435043a0b49384b374a374b074907454b38473b04370434031) = box13231_15_gram71_run0 :=
  box13231_15_gram71_run0_eq

def box13231_15_gram71 : Tree 12 := .close 28 0x32baa296b25392b032a0a29692b3b253b250324042504210908454b342b380435043a0b49384b374a374b074907454b38473b04370434031
private theorem box13231_15_gram71_checked : box13231_15_gram71.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram71_run (by decide +kernel)

private def box13231_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram70_right.bind (run row13231Orientation.signs 28 0xb92092a6a2b3b25390b232b0b29092a690a69084b253b243804342313240a230421060b9a0b4b374a374b074907442b38473b04370434031))).map Grid.toRows)
private def box13231_15_gram72_run0 : Option (Grid 12) := box13231_15_gram72_run0Rows.map Grid.ofRows
private theorem box13231_15_gram72_run0_eq : (box13231_15_gram70_right.bind (run row13231Orientation.signs 28 0xb92092a6a2b3b25390b232b0b29092a690a69084b253b243804342313240a230421060b9a0b4b374a374b074907442b38473b04370434031)) = box13231_15_gram72_run0 := by decide +kernel

private theorem box13231_15_gram72_run : box13231_15_gram70_right.bind (run row13231Orientation.signs 28 0xb92092a6a2b3b25390b232b0b29092a690a69084b253b243804342313240a230421060b9a0b4b374a374b074907442b38473b04370434031) = box13231_15_gram72_run0 :=
  box13231_15_gram72_run0_eq

def box13231_15_gram72 : Tree 12 := .close 28 0xb92092a6a2b3b25390b232b0b29092a690a69084b253b243804342313240a230421060b9a0b4b374a374b074907442b38473b04370434031
private theorem box13231_15_gram72_checked : box13231_15_gram72.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram72_run (by decide +kernel)

def box13231_15_gram70 : Tree 12 := .split 16 0x21303240421021303240421092a6b9a4b6a4a97442b3a9b7a3b4ba74b974b374 3 4 (82433318673010) box13231_15_gram71 box13231_15_gram72
private theorem box13231_15_gram70_checked : box13231_15_gram70.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram70_run box13231_15_gram70_left_eq box13231_15_gram70_right_eq box13231_15_gram71_checked box13231_15_gram72_checked

private def box13231_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram69_right.bind (run row13231Orientation.signs 14 0x21303240421092a6a296b9a4a97442b3a9b7a3b4b6a4ba74b974b374))).map Grid.toRows)
private def box13231_15_gram73_run0 : Option (Grid 12) := box13231_15_gram73_run0Rows.map Grid.ofRows
private theorem box13231_15_gram73_run0_eq : (box13231_15_gram69_right.bind (run row13231Orientation.signs 14 0x21303240421092a6a296b9a4a97442b3a9b7a3b4b6a4ba74b974b374)) = box13231_15_gram73_run0 := by decide +kernel

private theorem box13231_15_gram73_run : box13231_15_gram69_right.bind (run row13231Orientation.signs 14 0x21303240421092a6a296b9a4a97442b3a9b7a3b4b6a4ba74b974b374) = box13231_15_gram73_run0 :=
  box13231_15_gram73_run0_eq

private def box13231_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram73_run0 0 0 3 4 (82433318673010) false).map Grid.toRows)
private def box13231_15_gram73_left : Option (Grid 12) := box13231_15_gram73_leftRows.map Grid.ofRows
private theorem box13231_15_gram73_left_eq : splitChild? row13231Orientation.signs box13231_15_gram73_run0 0 0 3 4 (82433318673010) false = box13231_15_gram73_left := by decide +kernel

private def box13231_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram73_run0 0 0 3 4 (82433318673010) true).map Grid.toRows)
private def box13231_15_gram73_right : Option (Grid 12) := box13231_15_gram73_rightRows.map Grid.ofRows
private theorem box13231_15_gram73_right_eq : splitChild? row13231Orientation.signs box13231_15_gram73_run0 0 0 3 4 (82433318673010) true = box13231_15_gram73_right := by decide +kernel

private def box13231_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram73_left.bind (run row13231Orientation.signs 32 0x32baa296a97492b3b25332a09780b25090a6a2966094904380435043927172a07230213060b964a8b3a790a6a0b49384a3749174a074907454b384737143b0437043403132404210))).map Grid.toRows)
private def box13231_15_gram74_run0 : Option (Grid 12) := box13231_15_gram74_run0Rows.map Grid.ofRows
private theorem box13231_15_gram74_run0_eq : (box13231_15_gram73_left.bind (run row13231Orientation.signs 32 0x32baa296a97492b3b25332a09780b25090a6a2966094904380435043927172a07230213060b964a8b3a790a6a0b49384a3749174a074907454b384737143b0437043403132404210)) = box13231_15_gram74_run0 := by decide +kernel

private def box13231_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram74_run0.bind (run row13231Orientation.signs 4 0x32baa296a97492b3))).map Grid.toRows)
private def box13231_15_gram74_run32 : Option (Grid 12) := box13231_15_gram74_run32Rows.map Grid.ofRows
private theorem box13231_15_gram74_run32_eq : (box13231_15_gram74_run0.bind (run row13231Orientation.signs 4 0x32baa296a97492b3)) = box13231_15_gram74_run32 := by decide +kernel

private theorem box13231_15_gram74_run : box13231_15_gram73_left.bind (run row13231Orientation.signs 36 0x32baa296a97492b3b25332a09780b25090a6a2966094904380435043927172a07230213060b964a8b3a790a6a0b49384a3749174a074907454b384737143b0437043403132404210) = box13231_15_gram74_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x32baa296a97492b3b25332a09780b25090a6a2966094904380435043927172a07230213060b964a8b3a790a6a0b49384a3749174a074907454b384737143b0437043403132404210 box13231_15_gram74_run0_eq (box13231_15_gram74_run32_eq)

def box13231_15_gram74 : Tree 12 := .close 36 0x32baa296a97492b3b25332a09780b25090a6a2966094904380435043927172a07230213060b964a8b3a790a6a0b49384a3749174a074907454b384737143b0437043403132404210
private theorem box13231_15_gram74_checked : box13231_15_gram74.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram74_run (by decide +kernel)

private def box13231_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram73_right.bind (run row13231Orientation.signs 28 0xa296a2b392b3b253324092a642a6a29692b3b253b24342313240a23021304210a0b49384b374a374b07442b38473b0437043403132404210))).map Grid.toRows)
private def box13231_15_gram75_run0 : Option (Grid 12) := box13231_15_gram75_run0Rows.map Grid.ofRows
private theorem box13231_15_gram75_run0_eq : (box13231_15_gram73_right.bind (run row13231Orientation.signs 28 0xa296a2b392b3b253324092a642a6a29692b3b253b24342313240a23021304210a0b49384b374a374b07442b38473b0437043403132404210)) = box13231_15_gram75_run0 := by decide +kernel

private theorem box13231_15_gram75_run : box13231_15_gram73_right.bind (run row13231Orientation.signs 28 0xa296a2b392b3b253324092a642a6a29692b3b253b24342313240a23021304210a0b49384b374a374b07442b38473b0437043403132404210) = box13231_15_gram75_run0 :=
  box13231_15_gram75_run0_eq

def box13231_15_gram75 : Tree 12 := .close 28 0xa296a2b392b3b253324092a642a6a29692b3b253b24342313240a23021304210a0b49384b374a374b07442b38473b0437043403132404210
private theorem box13231_15_gram75_checked : box13231_15_gram75.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram75_run (by decide +kernel)

def box13231_15_gram73 : Tree 12 := .split 14 0x21303240421092a6a296b9a4a97442b3a9b7a3b4b6a4ba74b974b374 3 4 (82433318673010) box13231_15_gram74 box13231_15_gram75
private theorem box13231_15_gram73_checked : box13231_15_gram73.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram73_run box13231_15_gram73_left_eq box13231_15_gram73_right_eq box13231_15_gram74_checked box13231_15_gram75_checked

def box13231_15_gram69 : Tree 12 := .split 5 0xb0419041b1a771434031 4 7 (-82698042254575) box13231_15_gram70 box13231_15_gram73
private theorem box13231_15_gram69_checked : box13231_15_gram69.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram69_run box13231_15_gram69_left_eq box13231_15_gram69_right_eq box13231_15_gram70_checked box13231_15_gram73_checked

private def box13231_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram68_right.bind (run row13231Orientation.signs 22 0x324042314031213043109074708340313240b24380437043423121308473324043104210937442b390414031))).map Grid.toRows)
private def box13231_15_gram76_run0 : Option (Grid 12) := box13231_15_gram76_run0Rows.map Grid.ofRows
private theorem box13231_15_gram76_run0_eq : (box13231_15_gram68_right.bind (run row13231Orientation.signs 22 0x324042314031213043109074708340313240b24380437043423121308473324043104210937442b390414031)) = box13231_15_gram76_run0 := by decide +kernel

private theorem box13231_15_gram76_run : box13231_15_gram68_right.bind (run row13231Orientation.signs 22 0x324042314031213043109074708340313240b24380437043423121308473324043104210937442b390414031) = box13231_15_gram76_run0 :=
  box13231_15_gram76_run0_eq

private def box13231_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram76_run0 0 0 4 7 (-82698042254575) false).map Grid.toRows)
private def box13231_15_gram76_left : Option (Grid 12) := box13231_15_gram76_leftRows.map Grid.ofRows
private theorem box13231_15_gram76_left_eq : splitChild? row13231Orientation.signs box13231_15_gram76_run0 0 0 4 7 (-82698042254575) false = box13231_15_gram76_left := by decide +kernel

private def box13231_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram76_run0 0 0 4 7 (-82698042254575) true).map Grid.toRows)
private def box13231_15_gram76_right : Option (Grid 12) := box13231_15_gram76_rightRows.map Grid.ofRows
private theorem box13231_15_gram76_right_eq : splitChild? row13231Orientation.signs box13231_15_gram76_run0 0 0 4 7 (-82698042254575) true = box13231_15_gram76_right := by decide +kernel

private def box13231_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram76_left.bind (run row13231Orientation.signs 32 0x42b0b29042909240429892a6a294827390b2b0928490824072b992a6a29490b24231213092a6a296b9a4a974b2533240a230a9b7a0b4ba74b974a374b0749074708384737243b043904380437043b0424231403121304310))).map Grid.toRows)
private def box13231_15_gram77_run0 : Option (Grid 12) := box13231_15_gram77_run0Rows.map Grid.ofRows
private theorem box13231_15_gram77_run0_eq : (box13231_15_gram76_left.bind (run row13231Orientation.signs 32 0x42b0b29042909240429892a6a294827390b2b0928490824072b992a6a29490b24231213092a6a296b9a4a974b2533240a230a9b7a0b4ba74b974a374b0749074708384737243b043904380437043b0424231403121304310)) = box13231_15_gram77_run0 := by decide +kernel

private def box13231_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram77_run0.bind (run row13231Orientation.signs 12 0x42b0b29042909240429892a6a294827390b2b09284908240))).map Grid.toRows)
private def box13231_15_gram77_run32 : Option (Grid 12) := box13231_15_gram77_run32Rows.map Grid.ofRows
private theorem box13231_15_gram77_run32_eq : (box13231_15_gram77_run0.bind (run row13231Orientation.signs 12 0x42b0b29042909240429892a6a294827390b2b09284908240)) = box13231_15_gram77_run32 := by decide +kernel

private theorem box13231_15_gram77_run : box13231_15_gram76_left.bind (run row13231Orientation.signs 44 0x42b0b29042909240429892a6a294827390b2b0928490824072b992a6a29490b24231213092a6a296b9a4a974b2533240a230a9b7a0b4ba74b974a374b0749074708384737243b043904380437043b0424231403121304310) = box13231_15_gram77_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0x42b0b29042909240429892a6a294827390b2b0928490824072b992a6a29490b24231213092a6a296b9a4a974b2533240a230a9b7a0b4ba74b974a374b0749074708384737243b043904380437043b0424231403121304310 box13231_15_gram77_run0_eq (box13231_15_gram77_run32_eq)

def box13231_15_gram77 : Tree 12 := .close 44 0x42b0b29042909240429892a6a294827390b2b0928490824072b992a6a29490b24231213092a6a296b9a4a974b2533240a230a9b7a0b4ba74b974a374b0749074708384737243b043904380437043b0424231403121304310
private theorem box13231_15_gram77_checked : box13231_15_gram77.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram76_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram77_run (by decide +kernel)

private def box13231_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram76_right.bind (run row13231Orientation.signs 23 0xa29692a4a29492a6a296a97492717240a2307230a9b772b4a0b4ba74b974a3749174b074b0437043b04242312130))).map Grid.toRows)
private def box13231_15_gram78_run0 : Option (Grid 12) := box13231_15_gram78_run0Rows.map Grid.ofRows
private theorem box13231_15_gram78_run0_eq : (box13231_15_gram76_right.bind (run row13231Orientation.signs 23 0xa29692a4a29492a6a296a97492717240a2307230a9b772b4a0b4ba74b974a3749174b074b0437043b04242312130)) = box13231_15_gram78_run0 := by decide +kernel

private theorem box13231_15_gram78_run : box13231_15_gram76_right.bind (run row13231Orientation.signs 23 0xa29692a4a29492a6a296a97492717240a2307230a9b772b4a0b4ba74b974a3749174b074b0437043b04242312130) = box13231_15_gram78_run0 :=
  box13231_15_gram78_run0_eq

def box13231_15_gram78 : Tree 12 := .close 23 0xa29692a4a29492a6a296a97492717240a2307230a9b772b4a0b4ba74b974a3749174b074b0437043b04242312130
private theorem box13231_15_gram78_checked : box13231_15_gram78.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram78_run (by decide +kernel)

def box13231_15_gram76 : Tree 12 := .split 22 0x324042314031213043109074708340313240b24380437043423121308473324043104210937442b390414031 4 7 (-82698042254575) box13231_15_gram77 box13231_15_gram78
private theorem box13231_15_gram76_checked : box13231_15_gram76.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram76_run box13231_15_gram76_left_eq box13231_15_gram76_right_eq box13231_15_gram77_checked box13231_15_gram78_checked

def box13231_15_gram68 : Tree 12 := .split 1 0xba74 3 4 (92944708016892) box13231_15_gram69 box13231_15_gram76
private theorem box13231_15_gram68_checked : box13231_15_gram68.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram68_run box13231_15_gram68_left_eq box13231_15_gram68_right_eq box13231_15_gram69_checked box13231_15_gram76_checked

def box13231_15_gram54 : Tree 12 := .split 1 0x42b3 4 7 (-93262376314769) box13231_15_gram55 box13231_15_gram68
theorem box13231_15_gram54_checked : box13231_15_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram54_run box13231_15_gram54_left_eq box13231_15_gram54_right_eq box13231_15_gram55_checked box13231_15_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
