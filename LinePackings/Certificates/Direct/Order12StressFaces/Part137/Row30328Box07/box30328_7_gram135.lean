module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_7_gram135_run : box30328_7_gram134_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram134_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram134_left

private def box30328_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram134_left 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram135_left : Option (Grid 12) := box30328_7_gram135_leftRows.map Grid.ofRows
private theorem box30328_7_gram135_left_eq : splitChild? row30328Orientation.signs box30328_7_gram134_left 0 0 5 7 (-160155246073441) false = box30328_7_gram135_left := by decide +kernel

private def box30328_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram134_left 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram135_right : Option (Grid 12) := box30328_7_gram135_rightRows.map Grid.ofRows
private theorem box30328_7_gram135_right_eq : splitChild? row30328Orientation.signs box30328_7_gram134_left 0 0 5 7 (-160155246073441) true = box30328_7_gram135_right := by decide +kernel

private def box30328_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram135_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram136_run0 : Option (Grid 12) := box30328_7_gram136_run0Rows.map Grid.ofRows
private theorem box30328_7_gram136_run0_eq : (box30328_7_gram135_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_7_gram136_run0 := by decide +kernel

private theorem box30328_7_gram136_run : box30328_7_gram135_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_7_gram136_run0 :=
  box30328_7_gram136_run0_eq

private def box30328_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram136_run0 0 0 0 5 (181778218432959) false).map Grid.toRows)
private def box30328_7_gram136_left : Option (Grid 12) := box30328_7_gram136_leftRows.map Grid.ofRows
private theorem box30328_7_gram136_left_eq : splitChild? row30328Orientation.signs box30328_7_gram136_run0 0 0 0 5 (181778218432959) false = box30328_7_gram136_left := by decide +kernel

private def box30328_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram136_run0 0 0 0 5 (181778218432959) true).map Grid.toRows)
private def box30328_7_gram136_right : Option (Grid 12) := box30328_7_gram136_rightRows.map Grid.ofRows
private theorem box30328_7_gram136_right_eq : splitChild? row30328Orientation.signs box30328_7_gram136_run0 0 0 0 5 (181778218432959) true = box30328_7_gram136_right := by decide +kernel

private def box30328_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram136_left.bind (run row30328Orientation.signs 4 0x6120b0a5a0512150))).map Grid.toRows)
private def box30328_7_gram137_run0 : Option (Grid 12) := box30328_7_gram137_run0Rows.map Grid.ofRows
private theorem box30328_7_gram137_run0_eq : (box30328_7_gram136_left.bind (run row30328Orientation.signs 4 0x6120b0a5a0512150)) = box30328_7_gram137_run0 := by decide +kernel

private theorem box30328_7_gram137_run : box30328_7_gram136_left.bind (run row30328Orientation.signs 4 0x6120b0a5a0512150) = box30328_7_gram137_run0 :=
  box30328_7_gram137_run0_eq

private def box30328_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram137_run0 0 0 0 7 (40853768433245) false).map Grid.toRows)
private def box30328_7_gram137_left : Option (Grid 12) := box30328_7_gram137_leftRows.map Grid.ofRows
private theorem box30328_7_gram137_left_eq : splitChild? row30328Orientation.signs box30328_7_gram137_run0 0 0 0 7 (40853768433245) false = box30328_7_gram137_left := by decide +kernel

private def box30328_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram137_run0 0 0 0 7 (40853768433245) true).map Grid.toRows)
private def box30328_7_gram137_right : Option (Grid 12) := box30328_7_gram137_rightRows.map Grid.ofRows
private theorem box30328_7_gram137_right_eq : splitChild? row30328Orientation.signs box30328_7_gram137_run0 0 0 0 7 (40853768433245) true = box30328_7_gram137_right := by decide +kernel

private def box30328_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram137_left.bind (run row30328Orientation.signs 27 0xa072a2b172b1a0b1b27171b0ba70b170217072b571a5a172b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120))).map Grid.toRows)
private def box30328_7_gram138_run0 : Option (Grid 12) := box30328_7_gram138_run0Rows.map Grid.ofRows
private theorem box30328_7_gram138_run0_eq : (box30328_7_gram137_left.bind (run row30328Orientation.signs 27 0xa072a2b172b1a0b1b27171b0ba70b170217072b571a5a172b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120)) = box30328_7_gram138_run0 := by decide +kernel

private theorem box30328_7_gram138_run : box30328_7_gram137_left.bind (run row30328Orientation.signs 27 0xa072a2b172b1a0b1b27171b0ba70b170217072b571a5a172b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120) = box30328_7_gram138_run0 :=
  box30328_7_gram138_run0_eq

def box30328_7_gram138 : Tree 12 := .close 27 0xa072a2b172b1a0b1b27171b0ba70b170217072b571a5a172b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120
private theorem box30328_7_gram138_checked : box30328_7_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram138_run (by decide +kernel)

private theorem box30328_7_gram139_run : box30328_7_gram137_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram137_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram137_right

private def box30328_7_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram137_right 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram139_left : Option (Grid 12) := box30328_7_gram139_leftRows.map Grid.ofRows
private theorem box30328_7_gram139_left_eq : splitChild? row30328Orientation.signs box30328_7_gram137_right 0 0 5 7 (-182710436419843) false = box30328_7_gram139_left := by decide +kernel

private def box30328_7_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram137_right 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram139_right : Option (Grid 12) := box30328_7_gram139_rightRows.map Grid.ofRows
private theorem box30328_7_gram139_right_eq : splitChild? row30328Orientation.signs box30328_7_gram137_right 0 0 5 7 (-182710436419843) true = box30328_7_gram139_right := by decide +kernel

private def box30328_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram139_left.bind (run row30328Orientation.signs 32 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b061b072a032a0a370a270b17092a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67021ba71a5b0a5b0a2a0726072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram140_run0 : Option (Grid 12) := box30328_7_gram140_run0Rows.map Grid.ofRows
private theorem box30328_7_gram140_run0_eq : (box30328_7_gram139_left.bind (run row30328Orientation.signs 32 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b061b072a032a0a370a270b17092a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67021ba71a5b0a5b0a2a0726072b052a05172b5a1b5b2a5ba75)) = box30328_7_gram140_run0 := by decide +kernel

private def box30328_7_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram140_run0.bind (run row30328Orientation.signs 32 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b0))).map Grid.toRows)
private def box30328_7_gram140_run32 : Option (Grid 12) := box30328_7_gram140_run32Rows.map Grid.ofRows
private theorem box30328_7_gram140_run32_eq : (box30328_7_gram140_run0.bind (run row30328Orientation.signs 32 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b0)) = box30328_7_gram140_run32 := by decide +kernel

private def box30328_7_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram140_run32.bind (run row30328Orientation.signs 19 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a672))).map Grid.toRows)
private def box30328_7_gram140_run64 : Option (Grid 12) := box30328_7_gram140_run64Rows.map Grid.ofRows
private theorem box30328_7_gram140_run64_eq : (box30328_7_gram140_run32.bind (run row30328Orientation.signs 19 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a672)) = box30328_7_gram140_run64 := by decide +kernel

private theorem box30328_7_gram140_run : box30328_7_gram139_left.bind (run row30328Orientation.signs 83 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b061b072a032a0a370a270b17092a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67021ba71a5b0a5b0a2a0726072b052a05172b5a1b5b2a5ba75) = box30328_7_gram140_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b061b072a032a0a370a270b17092a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67021ba71a5b0a5b0a2a0726072b052a05172b5a1b5b2a5ba75 box30328_7_gram140_run0_eq (run_from_eq row30328Orientation.signs 32 19 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b0 box30328_7_gram140_run32_eq (box30328_7_gram140_run64_eq))

def box30328_7_gram140 : Tree 12 := .close 83 0xb470b460746074307610b4106410431064a961a940a943b831b790a790a69176907697a2a67291726172a0726072a451a0514051a6b076b0a1b071b097a072a0ba70b370a270b170b31031b792a6b3a290a2a0726072b052b271b071a051ba21a6b0a1b071b061b072a032a0a370a270b17092a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67021ba71a5b0a5b0a2a0726072b052a05172b5a1b5b2a5ba75
private theorem box30328_7_gram140_checked : box30328_7_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram140_run (by decide +kernel)

private def box30328_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram139_right.bind (run row30328Orientation.signs 32 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a6726072b052b271b071a051a1b071b0a670721092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_7_gram141_run0 : Option (Grid 12) := box30328_7_gram141_run0Rows.map Grid.ofRows
private theorem box30328_7_gram141_run0_eq : (box30328_7_gram139_right.bind (run row30328Orientation.signs 32 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a6726072b052b271b071a051a1b071b0a670721092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5b2a571a5ba75)) = box30328_7_gram141_run0 := by decide +kernel

private def box30328_7_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram141_run0.bind (run row30328Orientation.signs 10 0x7196917697a29172617276b071b061b072a0a270))).map Grid.toRows)
private def box30328_7_gram141_run32 : Option (Grid 12) := box30328_7_gram141_run32Rows.map Grid.ofRows
private theorem box30328_7_gram141_run32_eq : (box30328_7_gram141_run0.bind (run row30328Orientation.signs 10 0x7196917697a29172617276b071b061b072a0a270)) = box30328_7_gram141_run32 := by decide +kernel

private theorem box30328_7_gram141_run : box30328_7_gram139_right.bind (run row30328Orientation.signs 42 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a6726072b052b271b071a051a1b071b0a670721092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5b2a571a5ba75) = box30328_7_gram141_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a6726072b052b271b071a051a1b071b0a670721092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5b2a571a5ba75 box30328_7_gram141_run0_eq (box30328_7_gram141_run32_eq)

def box30328_7_gram141 : Tree 12 := .close 42 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a6726072b052b271b071a051a1b071b0a670721092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5b2a571a5ba75
private theorem box30328_7_gram141_checked : box30328_7_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram141_run (by decide +kernel)

def box30328_7_gram139 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram140 box30328_7_gram141
private theorem box30328_7_gram139_checked : box30328_7_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram137_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram139_run box30328_7_gram139_left_eq box30328_7_gram139_right_eq box30328_7_gram140_checked box30328_7_gram141_checked

def box30328_7_gram137 : Tree 12 := .split 4 0x6120b0a5a0512150 0 7 (40853768433245) box30328_7_gram138 box30328_7_gram139
private theorem box30328_7_gram137_checked : box30328_7_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram137_run box30328_7_gram137_left_eq box30328_7_gram137_right_eq box30328_7_gram138_checked box30328_7_gram139_checked

private def box30328_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram136_right.bind (run row30328Orientation.signs 6 0xba21a051612071a5a1b22150))).map Grid.toRows)
private def box30328_7_gram142_run0 : Option (Grid 12) := box30328_7_gram142_run0Rows.map Grid.ofRows
private theorem box30328_7_gram142_run0_eq : (box30328_7_gram136_right.bind (run row30328Orientation.signs 6 0xba21a051612071a5a1b22150)) = box30328_7_gram142_run0 := by decide +kernel

private theorem box30328_7_gram142_run : box30328_7_gram136_right.bind (run row30328Orientation.signs 6 0xba21a051612071a5a1b22150) = box30328_7_gram142_run0 :=
  box30328_7_gram142_run0_eq

private def box30328_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram142_run0 0 0 0 7 (40853768433245) false).map Grid.toRows)
private def box30328_7_gram142_left : Option (Grid 12) := box30328_7_gram142_leftRows.map Grid.ofRows
private theorem box30328_7_gram142_left_eq : splitChild? row30328Orientation.signs box30328_7_gram142_run0 0 0 0 7 (40853768433245) false = box30328_7_gram142_left := by decide +kernel

private def box30328_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram142_run0 0 0 0 7 (40853768433245) true).map Grid.toRows)
private def box30328_7_gram142_right : Option (Grid 12) := box30328_7_gram142_rightRows.map Grid.ofRows
private theorem box30328_7_gram142_right_eq : splitChild? row30328Orientation.signs box30328_7_gram142_run0 0 0 0 7 (40853768433245) true = box30328_7_gram142_right := by decide +kernel

private def box30328_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram142_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_7_gram143_run0 : Option (Grid 12) := box30328_7_gram143_run0Rows.map Grid.ofRows
private theorem box30328_7_gram143_run0_eq : (box30328_7_gram142_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_7_gram143_run0 := by decide +kernel

private theorem box30328_7_gram143_run : box30328_7_gram142_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_7_gram143_run0 :=
  box30328_7_gram143_run0_eq

private def box30328_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram143_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram143_left : Option (Grid 12) := box30328_7_gram143_leftRows.map Grid.ofRows
private theorem box30328_7_gram143_left_eq : splitChild? row30328Orientation.signs box30328_7_gram143_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram143_left := by decide +kernel

private def box30328_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram143_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram143_right : Option (Grid 12) := box30328_7_gram143_rightRows.map Grid.ofRows
private theorem box30328_7_gram143_right_eq : splitChild? row30328Orientation.signs box30328_7_gram143_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram143_right := by decide +kernel

private def box30328_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram143_left.bind (run row30328Orientation.signs 29 0x10b7b1a271a2b0a2a172a072a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172b052a2b1b2717120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_7_gram144_run0 : Option (Grid 12) := box30328_7_gram144_run0Rows.map Grid.ofRows
private theorem box30328_7_gram144_run0_eq : (box30328_7_gram143_left.bind (run row30328Orientation.signs 29 0x10b7b1a271a2b0a2a172a072a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172b052a2b1b2717120721021ba72b5a1b5b2a571a5ba75)) = box30328_7_gram144_run0 := by decide +kernel

private theorem box30328_7_gram144_run : box30328_7_gram143_left.bind (run row30328Orientation.signs 29 0x10b7b1a271a2b0a2a172a072a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172b052a2b1b2717120721021ba72b5a1b5b2a571a5ba75) = box30328_7_gram144_run0 :=
  box30328_7_gram144_run0_eq

def box30328_7_gram144 : Tree 12 := .close 29 0x10b7b1a271a2b0a2a172a072a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172b052a2b1b2717120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_7_gram144_checked : box30328_7_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram143_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram144_run (by decide +kernel)

private def box30328_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram143_right.bind (run row30328Orientation.signs 22 0x71a27152a2b172b1b271b17021707120721021ba72b571a5a172b052b2717120721021ba72b5b2a571a5ba75))).map Grid.toRows)
private def box30328_7_gram145_run0 : Option (Grid 12) := box30328_7_gram145_run0Rows.map Grid.ofRows
private theorem box30328_7_gram145_run0_eq : (box30328_7_gram143_right.bind (run row30328Orientation.signs 22 0x71a27152a2b172b1b271b17021707120721021ba72b571a5a172b052b2717120721021ba72b5b2a571a5ba75)) = box30328_7_gram145_run0 := by decide +kernel

private theorem box30328_7_gram145_run : box30328_7_gram143_right.bind (run row30328Orientation.signs 22 0x71a27152a2b172b1b271b17021707120721021ba72b571a5a172b052b2717120721021ba72b5b2a571a5ba75) = box30328_7_gram145_run0 :=
  box30328_7_gram145_run0_eq

def box30328_7_gram145 : Tree 12 := .close 22 0x71a27152a2b172b1b271b17021707120721021ba72b571a5a172b052b2717120721021ba72b5b2a571a5ba75
private theorem box30328_7_gram145_checked : box30328_7_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram143_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram145_run (by decide +kernel)

def box30328_7_gram143 : Tree 12 := .split 1 0x72a0 5 7 (-182710436419843) box30328_7_gram144 box30328_7_gram145
private theorem box30328_7_gram143_checked : box30328_7_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram143_run box30328_7_gram143_left_eq box30328_7_gram143_right_eq box30328_7_gram144_checked box30328_7_gram145_checked

private theorem box30328_7_gram146_run : box30328_7_gram142_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram142_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram142_right

private def box30328_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram142_right 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram146_left : Option (Grid 12) := box30328_7_gram146_leftRows.map Grid.ofRows
private theorem box30328_7_gram146_left_eq : splitChild? row30328Orientation.signs box30328_7_gram142_right 0 0 5 7 (-182710436419843) false = box30328_7_gram146_left := by decide +kernel

private def box30328_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram142_right 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram146_right : Option (Grid 12) := box30328_7_gram146_rightRows.map Grid.ofRows
private theorem box30328_7_gram146_right_eq : splitChild? row30328Orientation.signs box30328_7_gram142_right 0 0 5 7 (-182710436419843) true = box30328_7_gram146_right := by decide +kernel

private def box30328_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram146_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9a2b5a0b5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a2b0a2a6726072a2b1a0b17251a1b071b0b2a092a6a0b5b1a2b0a2a2b1a0b1b271b0717251ba21a1b0a67021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150))).map Grid.toRows)
private def box30328_7_gram147_run0 : Option (Grid 12) := box30328_7_gram147_run0Rows.map Grid.ofRows
private theorem box30328_7_gram147_run0_eq : (box30328_7_gram146_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9a2b5a0b5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a2b0a2a6726072a2b1a0b17251a1b071b0b2a092a6a0b5b1a2b0a2a2b1a0b1b271b0717251ba21a1b0a67021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150)) = box30328_7_gram147_run0 := by decide +kernel

private def box30328_7_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram147_run0.bind (run row30328Orientation.signs 25 0x726176b072a061a9a2b5a0b5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a2b0a2))).map Grid.toRows)
private def box30328_7_gram147_run32 : Option (Grid 12) := box30328_7_gram147_run32Rows.map Grid.ofRows
private theorem box30328_7_gram147_run32_eq : (box30328_7_gram147_run0.bind (run row30328Orientation.signs 25 0x726176b072a061a9a2b5a0b5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a2b0a2)) = box30328_7_gram147_run32 := by decide +kernel

private theorem box30328_7_gram147_run : box30328_7_gram146_left.bind (run row30328Orientation.signs 57 0x726176b072a061a9a2b5a0b5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a2b0a2a6726072a2b1a0b17251a1b071b0b2a092a6a0b5b1a2b0a2a2b1a0b1b271b0717251ba21a1b0a67021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150) = box30328_7_gram147_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x726176b072a061a9a2b5a0b5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a2b0a2a6726072a2b1a0b17251a1b071b0b2a092a6a0b5b1a2b0a2a2b1a0b1b271b0717251ba21a1b0a67021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150 box30328_7_gram147_run0_eq (box30328_7_gram147_run32_eq)

def box30328_7_gram147 : Tree 12 := .close 57 0x726176b072a061a9a2b5a0b5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a2b0a2a6726072a2b1a0b17251a1b071b0b2a092a6a0b5b1a2b0a2a2b1a0b1b271b0717251ba21a1b0a67021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150
private theorem box30328_7_gram147_checked : box30328_7_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram146_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram147_run (by decide +kernel)

private def box30328_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram146_right.bind (run row30328Orientation.signs 32 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5b0a2a672a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_7_gram148_run0 : Option (Grid 12) := box30328_7_gram148_run0Rows.map Grid.ofRows
private theorem box30328_7_gram148_run0_eq : (box30328_7_gram146_right.bind (run row30328Orientation.signs 32 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5b0a2a672a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_7_gram148_run0 := by decide +kernel

private def box30328_7_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram148_run0.bind (run row30328Orientation.signs 32 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b5))).map Grid.toRows)
private def box30328_7_gram148_run32 : Option (Grid 12) := box30328_7_gram148_run32Rows.map Grid.ofRows
private theorem box30328_7_gram148_run32_eq : (box30328_7_gram148_run0.bind (run row30328Orientation.signs 32 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b5)) = box30328_7_gram148_run32 := by decide +kernel

private def box30328_7_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram148_run32.bind (run row30328Orientation.signs 14 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0))).map Grid.toRows)
private def box30328_7_gram148_run64 : Option (Grid 12) := box30328_7_gram148_run64Rows.map Grid.ofRows
private theorem box30328_7_gram148_run64_eq : (box30328_7_gram148_run32.bind (run row30328Orientation.signs 14 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0)) = box30328_7_gram148_run64 := by decide +kernel

private theorem box30328_7_gram148_run : box30328_7_gram146_right.bind (run row30328Orientation.signs 78 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5b0a2a672a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_7_gram148_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5b0a2a672a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75 box30328_7_gram148_run0_eq (run_from_eq row30328Orientation.signs 32 14 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b5 box30328_7_gram148_run32_eq (box30328_7_gram148_run64_eq))

def box30328_7_gram148 : Tree 12 := .close 78 0xa2717261a1b072a0716061a991726172a0726072b052b271a051a6b0a1b072a0b1a597a2b0a2a672a0726072a2b1b071a051ba21a1b071b0b2a072a0b1a2b0a2a172a072a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5b0a2a672a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_7_gram148_checked : box30328_7_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram146_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram148_run (by decide +kernel)

def box30328_7_gram146 : Tree 12 := .split 0 0x0 5 7 (-182710436419843) box30328_7_gram147 box30328_7_gram148
private theorem box30328_7_gram146_checked : box30328_7_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram146_run box30328_7_gram146_left_eq box30328_7_gram146_right_eq box30328_7_gram147_checked box30328_7_gram148_checked

def box30328_7_gram142 : Tree 12 := .split 6 0xba21a051612071a5a1b22150 0 7 (40853768433245) box30328_7_gram143 box30328_7_gram146
private theorem box30328_7_gram142_checked : box30328_7_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram142_run box30328_7_gram142_left_eq box30328_7_gram142_right_eq box30328_7_gram143_checked box30328_7_gram146_checked

def box30328_7_gram136 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (181778218432959) box30328_7_gram137 box30328_7_gram142
private theorem box30328_7_gram136_checked : box30328_7_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram135_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram136_run box30328_7_gram136_left_eq box30328_7_gram136_right_eq box30328_7_gram137_checked box30328_7_gram142_checked

private def box30328_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram135_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_7_gram149_run0 : Option (Grid 12) := box30328_7_gram149_run0Rows.map Grid.ofRows
private theorem box30328_7_gram149_run0_eq : (box30328_7_gram135_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_7_gram149_run0 := by decide +kernel

private theorem box30328_7_gram149_run : box30328_7_gram135_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_7_gram149_run0 :=
  box30328_7_gram149_run0_eq

private def box30328_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram149_run0 0 0 0 5 (181778218432959) false).map Grid.toRows)
private def box30328_7_gram149_left : Option (Grid 12) := box30328_7_gram149_leftRows.map Grid.ofRows
private theorem box30328_7_gram149_left_eq : splitChild? row30328Orientation.signs box30328_7_gram149_run0 0 0 0 5 (181778218432959) false = box30328_7_gram149_left := by decide +kernel

private def box30328_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram149_run0 0 0 0 5 (181778218432959) true).map Grid.toRows)
private def box30328_7_gram149_right : Option (Grid 12) := box30328_7_gram149_rightRows.map Grid.ofRows
private theorem box30328_7_gram149_right_eq : splitChild? row30328Orientation.signs box30328_7_gram149_run0 0 0 0 5 (181778218432959) true = box30328_7_gram149_right := by decide +kernel

private def box30328_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram149_left.bind (run row30328Orientation.signs 32 0x2170725071502150751050b770b5b052b271b07171b0b17071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_7_gram150_run0 : Option (Grid 12) := box30328_7_gram150_run0Rows.map Grid.ofRows
private theorem box30328_7_gram150_run0_eq : (box30328_7_gram149_left.bind (run row30328Orientation.signs 32 0x2170725071502150751050b770b5b052b271b07171b0b17071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150)) = box30328_7_gram150_run0 := by decide +kernel

private def box30328_7_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram150_run0.bind (run row30328Orientation.signs 22 0x2170725071502150751050b770b5b052b271b07171b0b17071207210b0a772b571a5a172b052b271a0517120))).map Grid.toRows)
private def box30328_7_gram150_run32 : Option (Grid 12) := box30328_7_gram150_run32Rows.map Grid.ofRows
private theorem box30328_7_gram150_run32_eq : (box30328_7_gram150_run0.bind (run row30328Orientation.signs 22 0x2170725071502150751050b770b5b052b271b07171b0b17071207210b0a772b571a5a172b052b271a0517120)) = box30328_7_gram150_run32 := by decide +kernel

private theorem box30328_7_gram150_run : box30328_7_gram149_left.bind (run row30328Orientation.signs 54 0x2170725071502150751050b770b5b052b271b07171b0b17071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150) = box30328_7_gram150_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x2170725071502150751050b770b5b052b271b07171b0b17071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150 box30328_7_gram150_run0_eq (box30328_7_gram150_run32_eq)

def box30328_7_gram150 : Tree 12 := .close 54 0x2170725071502150751050b770b5b052b271b07171b0b17071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150
private theorem box30328_7_gram150_checked : box30328_7_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram149_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram150_run (by decide +kernel)

private def box30328_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram149_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_7_gram151_run0 : Option (Grid 12) := box30328_7_gram151_run0Rows.map Grid.ofRows
private theorem box30328_7_gram151_run0_eq : (box30328_7_gram149_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150)) = box30328_7_gram151_run0 := by decide +kernel

private theorem box30328_7_gram151_run : box30328_7_gram149_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150) = box30328_7_gram151_run0 :=
  box30328_7_gram151_run0_eq

private def box30328_7_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram151_run0 0 0 0 7 (40853768433245) false).map Grid.toRows)
private def box30328_7_gram151_left : Option (Grid 12) := box30328_7_gram151_leftRows.map Grid.ofRows
private theorem box30328_7_gram151_left_eq : splitChild? row30328Orientation.signs box30328_7_gram151_run0 0 0 0 7 (40853768433245) false = box30328_7_gram151_left := by decide +kernel

private def box30328_7_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram151_run0 0 0 0 7 (40853768433245) true).map Grid.toRows)
private def box30328_7_gram151_right : Option (Grid 12) := box30328_7_gram151_rightRows.map Grid.ofRows
private theorem box30328_7_gram151_right_eq : splitChild? row30328Orientation.signs box30328_7_gram151_run0 0 0 0 7 (40853768433245) true = box30328_7_gram151_right := by decide +kernel

private def box30328_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram151_left.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172607272b1b27171b072a0a670b170217092a672b571a5a672a1726072b052b271b071a05172a02170712072b571a5b0a5a172a072b271a05172a02170712072b571a5a072a152b25121707120))).map Grid.toRows)
private def box30328_7_gram152_run0 : Option (Grid 12) := box30328_7_gram152_run0Rows.map Grid.ofRows
private theorem box30328_7_gram152_run0_eq : (box30328_7_gram151_left.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172607272b1b27171b072a0a670b170217092a672b571a5a672a1726072b052b271b071a05172a02170712072b571a5b0a5a172a072b271a05172a02170712072b571a5a072a152b25121707120)) = box30328_7_gram152_run0 := by decide +kernel

private def box30328_7_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram152_run0.bind (run row30328Orientation.signs 12 0x761061a971a2a672a1729172607272b1b27171b072a0a670))).map Grid.toRows)
private def box30328_7_gram152_run32 : Option (Grid 12) := box30328_7_gram152_run32Rows.map Grid.ofRows
private theorem box30328_7_gram152_run32_eq : (box30328_7_gram152_run0.bind (run row30328Orientation.signs 12 0x761061a971a2a672a1729172607272b1b27171b072a0a670)) = box30328_7_gram152_run32 := by decide +kernel

private theorem box30328_7_gram152_run : box30328_7_gram151_left.bind (run row30328Orientation.signs 44 0x761061a971a2a672a1729172607272b1b27171b072a0a670b170217092a672b571a5a672a1726072b052b271b071a05172a02170712072b571a5b0a5a172a072b271a05172a02170712072b571a5a072a152b25121707120) = box30328_7_gram152_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x761061a971a2a672a1729172607272b1b27171b072a0a670b170217092a672b571a5a672a1726072b052b271b071a05172a02170712072b571a5b0a5a172a072b271a05172a02170712072b571a5a072a152b25121707120 box30328_7_gram152_run0_eq (box30328_7_gram152_run32_eq)

def box30328_7_gram152 : Tree 12 := .close 44 0x761061a971a2a672a1729172607272b1b27171b072a0a670b170217092a672b571a5a672a1726072b052b271b071a05172a02170712072b571a5b0a5a172a072b271a05172a02170712072b571a5a072a152b25121707120
private theorem box30328_7_gram152_checked : box30328_7_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram152_run (by decide +kernel)

private theorem box30328_7_gram153_run : box30328_7_gram151_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram151_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram151_right

private def box30328_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram151_right 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram153_left : Option (Grid 12) := box30328_7_gram153_leftRows.map Grid.ofRows
private theorem box30328_7_gram153_left_eq : splitChild? row30328Orientation.signs box30328_7_gram151_right 0 0 5 7 (-137600055727039) false = box30328_7_gram153_left := by decide +kernel

private def box30328_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram151_right 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram153_right : Option (Grid 12) := box30328_7_gram153_rightRows.map Grid.ofRows
private theorem box30328_7_gram153_right_eq : splitChild? row30328Orientation.signs box30328_7_gram151_right 0 0 5 7 (-137600055727039) true = box30328_7_gram153_right := by decide +kernel

private def box30328_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram153_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a0712072b571a5a072a051a1b0b2a072a0a072b062b071a05172a0712072b571a5a1b26072b2a1a05172a0217072b5a0b571a5b0a5a1b2b052b2a1a051a1b2b2a1ba75))).map Grid.toRows)
private def box30328_7_gram154_run0 : Option (Grid 12) := box30328_7_gram154_run0Rows.map Grid.ofRows
private theorem box30328_7_gram154_run0_eq : (box30328_7_gram153_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a0712072b571a5a072a051a1b0b2a072a0a072b062b071a05172a0712072b571a5a1b26072b2a1a05172a0217072b5a0b571a5b0a5a1b2b052b2a1a051a1b2b2a1ba75)) = box30328_7_gram154_run0 := by decide +kernel

private def box30328_7_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram154_run0.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a07120))).map Grid.toRows)
private def box30328_7_gram154_run32 : Option (Grid 12) := box30328_7_gram154_run32Rows.map Grid.ofRows
private theorem box30328_7_gram154_run32_eq : (box30328_7_gram154_run0.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a07120)) = box30328_7_gram154_run32 := by decide +kernel

private def box30328_7_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram154_run32.bind (run row30328Orientation.signs 25 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5))).map Grid.toRows)
private def box30328_7_gram154_run64 : Option (Grid 12) := box30328_7_gram154_run64Rows.map Grid.ofRows
private theorem box30328_7_gram154_run64_eq : (box30328_7_gram154_run32.bind (run row30328Orientation.signs 25 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5)) = box30328_7_gram154_run64 := by decide +kernel

private theorem box30328_7_gram154_run : box30328_7_gram153_left.bind (run row30328Orientation.signs 89 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a0712072b571a5a072a051a1b0b2a072a0a072b062b071a05172a0712072b571a5a1b26072b2a1a05172a0217072b5a0b571a5b0a5a1b2b052b2a1a051a1b2b2a1ba75) = box30328_7_gram154_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a0712072b571a5a072a051a1b0b2a072a0a072b062b071a05172a0712072b571a5a1b26072b2a1a05172a0217072b5a0b571a5b0a5a1b2b052b2a1a051a1b2b2a1ba75 box30328_7_gram154_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a07120 box30328_7_gram154_run32_eq (box30328_7_gram154_run64_eq))

def box30328_7_gram154 : Tree 12 := .close 89 0x61a9a672a1729172617271b072a0a6702170a2b572b597a2a0726072b052b271b071a051ba21a1b071b072a0217072b571a5a0727152b052b071a051a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a672a072b052b071a051a1b0b2a072a0712072b571a5a072a051a1b0b2a072a0a072b062b071a05172a0712072b571a5a1b26072b2a1a05172a0217072b5a0b571a5b0a5a1b2b052b2a1a051a1b2b2a1ba75
private theorem box30328_7_gram154_checked : box30328_7_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram153_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram154_run (by decide +kernel)

private def box30328_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram153_right.bind (run row30328Orientation.signs 4 0x712072b571a5ba75))).map Grid.toRows)
private def box30328_7_gram155_run0 : Option (Grid 12) := box30328_7_gram155_run0Rows.map Grid.ofRows
private theorem box30328_7_gram155_run0_eq : (box30328_7_gram153_right.bind (run row30328Orientation.signs 4 0x712072b571a5ba75)) = box30328_7_gram155_run0 := by decide +kernel

private theorem box30328_7_gram155_run : box30328_7_gram153_right.bind (run row30328Orientation.signs 4 0x712072b571a5ba75) = box30328_7_gram155_run0 :=
  box30328_7_gram155_run0_eq

private def box30328_7_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram155_run0 0 0 0 5 (193521922599602) false).map Grid.toRows)
private def box30328_7_gram155_left : Option (Grid 12) := box30328_7_gram155_leftRows.map Grid.ofRows
private theorem box30328_7_gram155_left_eq : splitChild? row30328Orientation.signs box30328_7_gram155_run0 0 0 0 5 (193521922599602) false = box30328_7_gram155_left := by decide +kernel

private def box30328_7_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram155_run0 0 0 0 5 (193521922599602) true).map Grid.toRows)
private def box30328_7_gram155_right : Option (Grid 12) := box30328_7_gram155_rightRows.map Grid.ofRows
private theorem box30328_7_gram155_right_eq : splitChild? row30328Orientation.signs box30328_7_gram155_run0 0 0 0 5 (193521922599602) true = box30328_7_gram155_right := by decide +kernel

private def box30328_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram155_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_7_gram156_run0 : Option (Grid 12) := box30328_7_gram156_run0Rows.map Grid.ofRows
private theorem box30328_7_gram156_run0_eq : (box30328_7_gram155_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_7_gram156_run0 := by decide +kernel

private theorem box30328_7_gram156_run : box30328_7_gram155_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_7_gram156_run0 :=
  box30328_7_gram156_run0_eq

def box30328_7_gram156 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_7_gram156_checked : box30328_7_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram155_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram156_run (by decide +kernel)

private def box30328_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram155_right.bind (run row30328Orientation.signs 26 0x762172a061a9a672a1729172a05121707120721097a692a6a2b572b571a5a175a672b27172512170712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_7_gram157_run0 : Option (Grid 12) := box30328_7_gram157_run0Rows.map Grid.ofRows
private theorem box30328_7_gram157_run0_eq : (box30328_7_gram155_right.bind (run row30328Orientation.signs 26 0x762172a061a9a672a1729172a05121707120721097a692a6a2b572b571a5a175a672b27172512170712072b571a5a152b2512150)) = box30328_7_gram157_run0 := by decide +kernel

private theorem box30328_7_gram157_run : box30328_7_gram155_right.bind (run row30328Orientation.signs 26 0x762172a061a9a672a1729172a05121707120721097a692a6a2b572b571a5a175a672b27172512170712072b571a5a152b2512150) = box30328_7_gram157_run0 :=
  box30328_7_gram157_run0_eq

def box30328_7_gram157 : Tree 12 := .close 26 0x762172a061a9a672a1729172a05121707120721097a692a6a2b572b571a5a175a672b27172512170712072b571a5a152b2512150
private theorem box30328_7_gram157_checked : box30328_7_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram155_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram157_run (by decide +kernel)

def box30328_7_gram155 : Tree 12 := .split 4 0x712072b571a5ba75 0 5 (193521922599602) box30328_7_gram156 box30328_7_gram157
private theorem box30328_7_gram155_checked : box30328_7_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram155_run box30328_7_gram155_left_eq box30328_7_gram155_right_eq box30328_7_gram156_checked box30328_7_gram157_checked

def box30328_7_gram153 : Tree 12 := .split 0 0x0 5 7 (-137600055727039) box30328_7_gram154 box30328_7_gram155
private theorem box30328_7_gram153_checked : box30328_7_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram153_run box30328_7_gram153_left_eq box30328_7_gram153_right_eq box30328_7_gram154_checked box30328_7_gram155_checked

def box30328_7_gram151 : Tree 12 := .split 8 0x72a0a051612072b571a5a152b2512150 0 7 (40853768433245) box30328_7_gram152 box30328_7_gram153
private theorem box30328_7_gram151_checked : box30328_7_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram151_run box30328_7_gram151_left_eq box30328_7_gram151_right_eq box30328_7_gram152_checked box30328_7_gram153_checked

def box30328_7_gram149 : Tree 12 := .split 1 0xba75 0 5 (181778218432959) box30328_7_gram150 box30328_7_gram151
private theorem box30328_7_gram149_checked : box30328_7_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram149_run box30328_7_gram149_left_eq box30328_7_gram149_right_eq box30328_7_gram150_checked box30328_7_gram151_checked

def box30328_7_gram135 : Tree 12 := .split 0 0x0 5 7 (-160155246073441) box30328_7_gram136 box30328_7_gram149
theorem box30328_7_gram135_checked : box30328_7_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram135_run box30328_7_gram135_left_eq box30328_7_gram135_right_eq box30328_7_gram136_checked box30328_7_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
