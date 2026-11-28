module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1206_right.bind (run row27686Orientation.signs 15 0x321082732130321021303210213032102130a27392738471a37132718731))).map Grid.toRows)
private def box27686_12_gram1240_run0 : Option (Grid 12) := box27686_12_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1240_run0_eq : (box27686_12_gram1206_right.bind (run row27686Orientation.signs 15 0x321082732130321021303210213032102130a27392738471a37132718731)) = box27686_12_gram1240_run0 := by decide +kernel

private theorem box27686_12_gram1240_run : box27686_12_gram1206_right.bind (run row27686Orientation.signs 15 0x321082732130321021303210213032102130a27392738471a37132718731) = box27686_12_gram1240_run0 :=
  box27686_12_gram1240_run0_eq

private def box27686_12_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1240_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram1240_left : Option (Grid 12) := box27686_12_gram1240_leftRows.map Grid.ofRows
private theorem box27686_12_gram1240_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1240_run0 0 0 1 10 (89861023753827) false = box27686_12_gram1240_left := by decide +kernel

private def box27686_12_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1240_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram1240_right : Option (Grid 12) := box27686_12_gram1240_rightRows.map Grid.ofRows
private theorem box27686_12_gram1240_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1240_run0 0 0 1 10 (89861023753827) true = box27686_12_gram1240_right := by decide +kernel

private def box27686_12_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1240_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b18021303210b09882a732a781a721a7b197a387a187a087b7837183b083807391439043a07287a1b781738170814371a27198319731873180317031984091749783718384738173807387a1))).map Grid.toRows)
private def box27686_12_gram1241_run0 : Option (Grid 12) := box27686_12_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1241_run0_eq : (box27686_12_gram1240_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b18021303210b09882a732a781a721a7b197a387a187a087b7837183b083807391439043a07287a1b781738170814371a27198319731873180317031984091749783718384738173807387a1)) = box27686_12_gram1241_run0 := by decide +kernel

private def box27686_12_gram1241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1241_run0.bind (run row27686Orientation.signs 13 0x97b2b781b2818271973192a0a980b18021303210b09882a732a7))).map Grid.toRows)
private def box27686_12_gram1241_run32 : Option (Grid 12) := box27686_12_gram1241_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1241_run32_eq : (box27686_12_gram1241_run0.bind (run row27686Orientation.signs 13 0x97b2b781b2818271973192a0a980b18021303210b09882a732a7)) = box27686_12_gram1241_run32 := by decide +kernel

private theorem box27686_12_gram1241_run : box27686_12_gram1240_left.bind (run row27686Orientation.signs 45 0x97b2b781b2818271973192a0a980b18021303210b09882a732a781a721a7b197a387a187a087b7837183b083807391439043a07287a1b781738170814371a27198319731873180317031984091749783718384738173807387a1) = box27686_12_gram1241_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x97b2b781b2818271973192a0a980b18021303210b09882a732a781a721a7b197a387a187a087b7837183b083807391439043a07287a1b781738170814371a27198319731873180317031984091749783718384738173807387a1 box27686_12_gram1241_run0_eq (box27686_12_gram1241_run32_eq)

def box27686_12_gram1241 : Tree 12 := .close 45 0x97b2b781b2818271973192a0a980b18021303210b09882a732a781a721a7b197a387a187a087b7837183b083807391439043a07287a1b781738170814371a27198319731873180317031984091749783718384738173807387a1
private theorem box27686_12_gram1241_checked : box27686_12_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1240_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1241_run (by decide +kernel)

private def box27686_12_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1240_right.bind (run row27686Orientation.signs 4 0x87a275a182a1a271))).map Grid.toRows)
private def box27686_12_gram1242_run0 : Option (Grid 12) := box27686_12_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1242_run0_eq : (box27686_12_gram1240_right.bind (run row27686Orientation.signs 4 0x87a275a182a1a271)) = box27686_12_gram1242_run0 := by decide +kernel

private theorem box27686_12_gram1242_run : box27686_12_gram1240_right.bind (run row27686Orientation.signs 4 0x87a275a182a1a271) = box27686_12_gram1242_run0 :=
  box27686_12_gram1242_run0_eq

private def box27686_12_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1242_run0 0 0 1 7 (-36714209002398) false).map Grid.toRows)
private def box27686_12_gram1242_left : Option (Grid 12) := box27686_12_gram1242_leftRows.map Grid.ofRows
private theorem box27686_12_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1242_run0 0 0 1 7 (-36714209002398) false = box27686_12_gram1242_left := by decide +kernel

private def box27686_12_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1242_run0 0 0 1 7 (-36714209002398) true).map Grid.toRows)
private def box27686_12_gram1242_right : Option (Grid 12) := box27686_12_gram1242_rightRows.map Grid.ofRows
private theorem box27686_12_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1242_run0 0 0 1 7 (-36714209002398) true = box27686_12_gram1242_right := by decide +kernel

private def box27686_12_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1242_left.bind (run row27686Orientation.signs 27 0x71a5a185859395837183985387a19541854153419831543185a784a743a781a7a387a175917387a175a19871a4715471973187317531))).map Grid.toRows)
private def box27686_12_gram1243_run0 : Option (Grid 12) := box27686_12_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1243_run0_eq : (box27686_12_gram1242_left.bind (run row27686Orientation.signs 27 0x71a5a185859395837183985387a19541854153419831543185a784a743a781a7a387a175917387a175a19871a4715471973187317531)) = box27686_12_gram1243_run0 := by decide +kernel

private theorem box27686_12_gram1243_run : box27686_12_gram1242_left.bind (run row27686Orientation.signs 27 0x71a5a185859395837183985387a19541854153419831543185a784a743a781a7a387a175917387a175a19871a4715471973187317531) = box27686_12_gram1243_run0 :=
  box27686_12_gram1243_run0_eq

def box27686_12_gram1243 : Tree 12 := .close 27 0x71a5a185859395837183985387a19541854153419831543185a784a743a781a7a387a175917387a175a19871a4715471973187317531
private theorem box27686_12_gram1243_checked : box27686_12_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1242_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1243_run (by decide +kernel)

private def box27686_12_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1242_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a983867387a2a972a372635282a152a19571a271974197319231523187217621a32173216321823021306320321032a721a761a59143a271a621a321439021306120321043a732a721a7a3729871a2719731a3212130321021a76072a2717051213032a721a79043504375a1a4715471a3714371a271))).map Grid.toRows)
private def box27686_12_gram1244_run0 : Option (Grid 12) := box27686_12_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1244_run0_eq : (box27686_12_gram1242_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a983867387a2a972a372635282a152a19571a271974197319231523187217621a32173216321823021306320321032a721a761a59143a271a621a321439021306120321043a732a721a7a3729871a2719731a3212130321021a76072a2717051213032a721a79043504375a1a4715471a3714371a271)) = box27686_12_gram1244_run0 := by decide +kernel

private def box27686_12_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1244_run0.bind (run row27686Orientation.signs 30 0x98b6967598a3a983867387a2a972a372635282a152a19571a271974197319231523187217621a32173216321823021306320321032a721a761a59143))).map Grid.toRows)
private def box27686_12_gram1244_run32 : Option (Grid 12) := box27686_12_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1244_run32_eq : (box27686_12_gram1244_run0.bind (run row27686Orientation.signs 30 0x98b6967598a3a983867387a2a972a372635282a152a19571a271974197319231523187217621a32173216321823021306320321032a721a761a59143)) = box27686_12_gram1244_run32 := by decide +kernel

private theorem box27686_12_gram1244_run : box27686_12_gram1242_right.bind (run row27686Orientation.signs 62 0x98b6967598a3a983867387a2a972a372635282a152a19571a271974197319231523187217621a32173216321823021306320321032a721a761a59143a271a621a321439021306120321043a732a721a7a3729871a2719731a3212130321021a76072a2717051213032a721a79043504375a1a4715471a3714371a271) = box27686_12_gram1244_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b6967598a3a983867387a2a972a372635282a152a19571a271974197319231523187217621a32173216321823021306320321032a721a761a59143a271a621a321439021306120321043a732a721a7a3729871a2719731a3212130321021a76072a2717051213032a721a79043504375a1a4715471a3714371a271 box27686_12_gram1244_run0_eq (box27686_12_gram1244_run32_eq)

def box27686_12_gram1244 : Tree 12 := .close 62 0x98b6967598a3a983867387a2a972a372635282a152a19571a271974197319231523187217621a32173216321823021306320321032a721a761a59143a271a621a321439021306120321043a732a721a7a3729871a2719731a3212130321021a76072a2717051213032a721a79043504375a1a4715471a3714371a271
private theorem box27686_12_gram1244_checked : box27686_12_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1242_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1244_run (by decide +kernel)

def box27686_12_gram1242 : Tree 12 := .split 4 0x87a275a182a1a271 1 7 (-36714209002398) box27686_12_gram1243 box27686_12_gram1244
private theorem box27686_12_gram1242_checked : box27686_12_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1240_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1242_run box27686_12_gram1242_left_eq box27686_12_gram1242_right_eq box27686_12_gram1243_checked box27686_12_gram1244_checked

def box27686_12_gram1240 : Tree 12 := .split 15 0x321082732130321021303210213032102130a27392738471a37132718731 1 10 (89861023753827) box27686_12_gram1241 box27686_12_gram1242
theorem box27686_12_gram1240_checked : box27686_12_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1206_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1240_run box27686_12_gram1240_left_eq box27686_12_gram1240_right_eq box27686_12_gram1241_checked box27686_12_gram1242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
