module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_9_gram86_run : box30328_9_gram85_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram85_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram85_left

private def box30328_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram85_left 0 0 5 7 (-160922520053314) false).map Grid.toRows)
private def box30328_9_gram86_left : Option (Grid 12) := box30328_9_gram86_leftRows.map Grid.ofRows
private theorem box30328_9_gram86_left_eq : splitChild? row30328Orientation.signs box30328_9_gram85_left 0 0 5 7 (-160922520053314) false = box30328_9_gram86_left := by decide +kernel

private def box30328_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram85_left 0 0 5 7 (-160922520053314) true).map Grid.toRows)
private def box30328_9_gram86_right : Option (Grid 12) := box30328_9_gram86_rightRows.map Grid.ofRows
private theorem box30328_9_gram86_right_eq : splitChild? row30328Orientation.signs box30328_9_gram85_left 0 0 5 7 (-160922520053314) true = box30328_9_gram86_right := by decide +kernel

private def box30328_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram86_left.bind (run row30328Orientation.signs 32 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5a072b052a05172a0ba7072b5a1b5b2a5a051ba70a1206120a0726072b052a05172a072b5a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_9_gram87_run0 : Option (Grid 12) := box30328_9_gram87_run0Rows.map Grid.ofRows
private theorem box30328_9_gram87_run0_eq : (box30328_9_gram86_left.bind (run row30328Orientation.signs 32 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5a072b052a05172a0ba7072b5a1b5b2a5a051ba70a1206120a0726072b052a05172a072b5a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_9_gram87_run0 := by decide +kernel

private def box30328_9_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram87_run0.bind (run row30328Orientation.signs 32 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5))).map Grid.toRows)
private def box30328_9_gram87_run32 : Option (Grid 12) := box30328_9_gram87_run32Rows.map Grid.ofRows
private theorem box30328_9_gram87_run32_eq : (box30328_9_gram87_run0.bind (run row30328Orientation.signs 32 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5)) = box30328_9_gram87_run32 := by decide +kernel

private def box30328_9_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram87_run32.bind (run row30328Orientation.signs 32 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a27021707120))).map Grid.toRows)
private def box30328_9_gram87_run64 : Option (Grid 12) := box30328_9_gram87_run64Rows.map Grid.ofRows
private theorem box30328_9_gram87_run64_eq : (box30328_9_gram87_run32.bind (run row30328Orientation.signs 32 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a27021707120)) = box30328_9_gram87_run64 := by decide +kernel

private def box30328_9_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram87_run64.bind (run row30328Orientation.signs 23 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1))).map Grid.toRows)
private def box30328_9_gram87_run96 : Option (Grid 12) := box30328_9_gram87_run96Rows.map Grid.ofRows
private theorem box30328_9_gram87_run96_eq : (box30328_9_gram87_run64.bind (run row30328Orientation.signs 23 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1)) = box30328_9_gram87_run96 := by decide +kernel

private theorem box30328_9_gram87_run : box30328_9_gram86_left.bind (run row30328Orientation.signs 119 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5a072b052a05172a0ba7072b5a1b5b2a5a051ba70a1206120a0726072b052a05172a072b5a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_9_gram87_run96 :=
  run_from_eq row30328Orientation.signs 32 87 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5a072b052a05172a0ba7072b5a1b5b2a5a051ba70a1206120a0726072b052a05172a072b5a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 box30328_9_gram87_run0_eq (run_from_eq row30328Orientation.signs 32 55 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5 box30328_9_gram87_run32_eq (run_from_eq row30328Orientation.signs 32 23 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a27021707120 box30328_9_gram87_run64_eq (box30328_9_gram87_run96_eq)))

def box30328_9_gram87 : Tree 12 := .close 119 0x64b0b470b46074607430b410641064a961a940a943b890a7a697907697a2b3a2b0a290a270a2917261726072a0b1b4a1b071a4514051a6b076b0a1b071b0b2a072a032a0ba70a370a270b17050b7927697a2b0a270a2a0726072b271b071a051a1b071b072a0ba70a2702170712021ba92a672b571a5b0a5a672a072b052b271a051a1b072a0ba70a6702170712072b571a5b0a5a0726072b052b271a05172a0ba702170a120712072b5b2a571a5a072b052a05172a0ba7072b5a1b5b2a5a051ba70a1206120a0726072b052a05172a072b5a1b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_9_gram87_checked : box30328_9_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram87_run (by decide +kernel)

private def box30328_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram86_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_9_gram88_run0 : Option (Grid 12) := box30328_9_gram88_run0Rows.map Grid.ofRows
private theorem box30328_9_gram88_run0_eq : (box30328_9_gram86_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_9_gram88_run0 := by decide +kernel

private theorem box30328_9_gram88_run : box30328_9_gram86_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_9_gram88_run0 :=
  box30328_9_gram88_run0_eq

private def box30328_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram88_run0 0 0 0 5 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram88_left : Option (Grid 12) := box30328_9_gram88_leftRows.map Grid.ofRows
private theorem box30328_9_gram88_left_eq : splitChild? row30328Orientation.signs box30328_9_gram88_run0 0 0 0 5 (135438415910916) false = box30328_9_gram88_left := by decide +kernel

private def box30328_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram88_run0 0 0 0 5 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram88_right : Option (Grid 12) := box30328_9_gram88_rightRows.map Grid.ofRows
private theorem box30328_9_gram88_right_eq : splitChild? row30328Orientation.signs box30328_9_gram88_run0 0 0 0 5 (135438415910916) true = box30328_9_gram88_right := by decide +kernel

private def box30328_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram88_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_9_gram89_run0 : Option (Grid 12) := box30328_9_gram89_run0Rows.map Grid.ofRows
private theorem box30328_9_gram89_run0_eq : (box30328_9_gram88_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150)) = box30328_9_gram89_run0 := by decide +kernel

private theorem box30328_9_gram89_run : box30328_9_gram88_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150) = box30328_9_gram89_run0 :=
  box30328_9_gram89_run0_eq

def box30328_9_gram89 : Tree 12 := .close 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150
private theorem box30328_9_gram89_checked : box30328_9_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram89_run (by decide +kernel)

private def box30328_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram88_right.bind (run row30328Orientation.signs 10 0x72a0a051712072b5a0b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_9_gram90_run0 : Option (Grid 12) := box30328_9_gram90_run0Rows.map Grid.ofRows
private theorem box30328_9_gram90_run0_eq : (box30328_9_gram88_right.bind (run row30328Orientation.signs 10 0x72a0a051712072b5a0b571a5a152b052b2512150)) = box30328_9_gram90_run0 := by decide +kernel

private theorem box30328_9_gram90_run : box30328_9_gram88_right.bind (run row30328Orientation.signs 10 0x72a0a051712072b5a0b571a5a152b052b2512150) = box30328_9_gram90_run0 :=
  box30328_9_gram90_run0_eq

private def box30328_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram90_run0 0 0 0 7 (41842886894570) false).map Grid.toRows)
private def box30328_9_gram90_left : Option (Grid 12) := box30328_9_gram90_leftRows.map Grid.ofRows
private theorem box30328_9_gram90_left_eq : splitChild? row30328Orientation.signs box30328_9_gram90_run0 0 0 0 7 (41842886894570) false = box30328_9_gram90_left := by decide +kernel

private def box30328_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram90_run0 0 0 0 7 (41842886894570) true).map Grid.toRows)
private def box30328_9_gram90_right : Option (Grid 12) := box30328_9_gram90_rightRows.map Grid.ofRows
private theorem box30328_9_gram90_right_eq : splitChild? row30328Orientation.signs box30328_9_gram90_run0 0 0 0 7 (41842886894570) true = box30328_9_gram90_right := by decide +kernel

private def box30328_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram90_left.bind (run row30328Orientation.signs 9 0x10b7b0a771a5b075a172b052b27171207210))).map Grid.toRows)
private def box30328_9_gram91_run0 : Option (Grid 12) := box30328_9_gram91_run0Rows.map Grid.ofRows
private theorem box30328_9_gram91_run0_eq : (box30328_9_gram90_left.bind (run row30328Orientation.signs 9 0x10b7b0a771a5b075a172b052b27171207210)) = box30328_9_gram91_run0 := by decide +kernel

private theorem box30328_9_gram91_run : box30328_9_gram90_left.bind (run row30328Orientation.signs 9 0x10b7b0a771a5b075a172b052b27171207210) = box30328_9_gram91_run0 :=
  box30328_9_gram91_run0_eq

def box30328_9_gram91 : Tree 12 := .close 9 0x10b7b0a771a5b075a172b052b27171207210
private theorem box30328_9_gram91_checked : box30328_9_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram91_run (by decide +kernel)

private theorem box30328_9_gram92_run : box30328_9_gram90_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram90_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram90_right

private def box30328_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram90_right 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram92_left : Option (Grid 12) := box30328_9_gram92_leftRows.map Grid.ofRows
private theorem box30328_9_gram92_left_eq : splitChild? row30328Orientation.signs box30328_9_gram90_right 0 0 5 7 (-138566248743382) false = box30328_9_gram92_left := by decide +kernel

private def box30328_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram90_right 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram92_right : Option (Grid 12) := box30328_9_gram92_rightRows.map Grid.ofRows
private theorem box30328_9_gram92_right_eq : splitChild? row30328Orientation.signs box30328_9_gram90_right 0 0 5 7 (-138566248743382) true = box30328_9_gram92_right := by decide +kernel

private def box30328_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram92_left.bind (run row30328Orientation.signs 11 0x71a2a1722170725071507120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram93_run0 : Option (Grid 12) := box30328_9_gram93_run0Rows.map Grid.ofRows
private theorem box30328_9_gram93_run0_eq : (box30328_9_gram92_left.bind (run row30328Orientation.signs 11 0x71a2a1722170725071507120721072b5b2a571a5ba75)) = box30328_9_gram93_run0 := by decide +kernel

private theorem box30328_9_gram93_run : box30328_9_gram92_left.bind (run row30328Orientation.signs 11 0x71a2a1722170725071507120721072b5b2a571a5ba75) = box30328_9_gram93_run0 :=
  box30328_9_gram93_run0_eq

def box30328_9_gram93 : Tree 12 := .close 11 0x71a2a1722170725071507120721072b5b2a571a5ba75
private theorem box30328_9_gram93_checked : box30328_9_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram93_run (by decide +kernel)

private def box30328_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram92_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram94_run0 : Option (Grid 12) := box30328_9_gram94_run0Rows.map Grid.ofRows
private theorem box30328_9_gram94_run0_eq : (box30328_9_gram92_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_9_gram94_run0 := by decide +kernel

private theorem box30328_9_gram94_run : box30328_9_gram92_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_9_gram94_run0 :=
  box30328_9_gram94_run0_eq

def box30328_9_gram94 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_9_gram94_checked : box30328_9_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram94_run (by decide +kernel)

def box30328_9_gram92 : Tree 12 := .split 0 0x0 5 7 (-138566248743382) box30328_9_gram93 box30328_9_gram94
private theorem box30328_9_gram92_checked : box30328_9_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram92_run box30328_9_gram92_left_eq box30328_9_gram92_right_eq box30328_9_gram93_checked box30328_9_gram94_checked

def box30328_9_gram90 : Tree 12 := .split 10 0x72a0a051712072b5a0b571a5a152b052b2512150 0 7 (41842886894570) box30328_9_gram91 box30328_9_gram92
private theorem box30328_9_gram90_checked : box30328_9_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram90_run box30328_9_gram90_left_eq box30328_9_gram90_right_eq box30328_9_gram91_checked box30328_9_gram92_checked

def box30328_9_gram88 : Tree 12 := .split 1 0xba75 0 5 (135438415910916) box30328_9_gram89 box30328_9_gram90
private theorem box30328_9_gram88_checked : box30328_9_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram88_run box30328_9_gram88_left_eq box30328_9_gram88_right_eq box30328_9_gram89_checked box30328_9_gram90_checked

def box30328_9_gram86 : Tree 12 := .split 0 0x0 5 7 (-160922520053314) box30328_9_gram87 box30328_9_gram88
theorem box30328_9_gram86_checked : box30328_9_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram86_run box30328_9_gram86_left_eq box30328_9_gram86_right_eq box30328_9_gram87_checked box30328_9_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
