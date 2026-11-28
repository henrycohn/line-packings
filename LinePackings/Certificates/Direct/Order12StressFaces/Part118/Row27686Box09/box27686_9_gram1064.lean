module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1036_right.bind (run row27686Orientation.signs 11 0x8271213032102130a273321021309273827332718731))).map Grid.toRows)
private def box27686_9_gram1064_run0 : Option (Grid 12) := box27686_9_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1064_run0_eq : (box27686_9_gram1036_right.bind (run row27686Orientation.signs 11 0x8271213032102130a273321021309273827332718731)) = box27686_9_gram1064_run0 := by decide +kernel

private theorem box27686_9_gram1064_run : box27686_9_gram1036_right.bind (run row27686Orientation.signs 11 0x8271213032102130a273321021309273827332718731) = box27686_9_gram1064_run0 :=
  box27686_9_gram1064_run0_eq

private def box27686_9_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1064_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram1064_left : Option (Grid 12) := box27686_9_gram1064_leftRows.map Grid.ofRows
private theorem box27686_9_gram1064_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1064_run0 0 0 1 10 (88640651402743) false = box27686_9_gram1064_left := by decide +kernel

private def box27686_9_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1064_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram1064_right : Option (Grid 12) := box27686_9_gram1064_rightRows.map Grid.ofRows
private theorem box27686_9_gram1064_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1064_run0 0 0 1 10 (88640651402743) true = box27686_9_gram1064_right := by decide +kernel

private def box27686_9_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1064_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173a073807387a1))).map Grid.toRows)
private def box27686_9_gram1065_run0 : Option (Grid 12) := box27686_9_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1065_run0_eq : (box27686_9_gram1064_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173a073807387a1)) = box27686_9_gram1065_run0 := by decide +kernel

private def box27686_9_gram1065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1065_run0.bind (run row27686Orientation.signs 16 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183))).map Grid.toRows)
private def box27686_9_gram1065_run32 : Option (Grid 12) := box27686_9_gram1065_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1065_run32_eq : (box27686_9_gram1065_run0.bind (run row27686Orientation.signs 16 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183)) = box27686_9_gram1065_run32 := by decide +kernel

private theorem box27686_9_gram1065_run : box27686_9_gram1064_left.bind (run row27686Orientation.signs 48 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173a073807387a1) = box27686_9_gram1065_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173a073807387a1 box27686_9_gram1065_run0_eq (box27686_9_gram1065_run32_eq)

def box27686_9_gram1065 : Tree 12 := .close 48 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173a073807387a1
private theorem box27686_9_gram1065_checked : box27686_9_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1064_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1065_run (by decide +kernel)

private def box27686_9_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1064_right.bind (run row27686Orientation.signs 20 0xa05184904390a980983070838073504387a1a051403143a787a2a37275a154a182a1a471a371a271))).map Grid.toRows)
private def box27686_9_gram1066_run0 : Option (Grid 12) := box27686_9_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1066_run0_eq : (box27686_9_gram1064_right.bind (run row27686Orientation.signs 20 0xa05184904390a980983070838073504387a1a051403143a787a2a37275a154a182a1a471a371a271)) = box27686_9_gram1066_run0 := by decide +kernel

private theorem box27686_9_gram1066_run : box27686_9_gram1064_right.bind (run row27686Orientation.signs 20 0xa05184904390a980983070838073504387a1a051403143a787a2a37275a154a182a1a471a371a271) = box27686_9_gram1066_run0 :=
  box27686_9_gram1066_run0_eq

private def box27686_9_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1066_run0 0 0 1 7 (-35791059235531) false).map Grid.toRows)
private def box27686_9_gram1066_left : Option (Grid 12) := box27686_9_gram1066_leftRows.map Grid.ofRows
private theorem box27686_9_gram1066_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1066_run0 0 0 1 7 (-35791059235531) false = box27686_9_gram1066_left := by decide +kernel

private def box27686_9_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1066_run0 0 0 1 7 (-35791059235531) true).map Grid.toRows)
private def box27686_9_gram1066_right : Option (Grid 12) := box27686_9_gram1066_rightRows.map Grid.ofRows
private theorem box27686_9_gram1066_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1066_run0 0 0 1 7 (-35791059235531) true = box27686_9_gram1066_right := by decide +kernel

private def box27686_9_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1066_left.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a885a784a743a782a781a7b197a387a087b175b7839183718370838273817380739143904387a175a1b78198718571a47154714371a27132719731873175317031))).map Grid.toRows)
private def box27686_9_gram1067_run0 : Option (Grid 12) := box27686_9_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1067_run0_eq : (box27686_9_gram1066_left.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a885a784a743a782a781a7b197a387a087b175b7839183718370838273817380739143904387a175a1b78198718571a47154714371a27132719731873175317031)) = box27686_9_gram1067_run0 := by decide +kernel

private def box27686_9_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1067_run0.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a8))).map Grid.toRows)
private def box27686_9_gram1067_run32 : Option (Grid 12) := box27686_9_gram1067_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1067_run32_eq : (box27686_9_gram1067_run0.bind (run row27686Orientation.signs 32 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a8)) = box27686_9_gram1067_run32 := by decide +kernel

private def box27686_9_gram1067_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1067_run32.bind (run row27686Orientation.signs 1 0x8620))).map Grid.toRows)
private def box27686_9_gram1067_run64 : Option (Grid 12) := box27686_9_gram1067_run64Rows.map Grid.ofRows
private theorem box27686_9_gram1067_run64_eq : (box27686_9_gram1067_run32.bind (run row27686Orientation.signs 1 0x8620)) = box27686_9_gram1067_run64 := by decide +kernel

private theorem box27686_9_gram1067_run : box27686_9_gram1066_left.bind (run row27686Orientation.signs 65 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a885a784a743a782a781a7b197a387a087b175b7839183718370838273817380739143904387a175a1b78198718571a47154714371a27132719731873175317031) = box27686_9_gram1067_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a885a784a743a782a781a7b197a387a087b175b7839183718370838273817380739143904387a175a1b78198718571a47154714371a27132719731873175317031 box27686_9_gram1067_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a8 box27686_9_gram1067_run32_eq (box27686_9_gram1067_run64_eq))

def box27686_9_gram1067 : Tree 12 := .close 65 0x862086b960a996b782a7b785a6858043b7927692a08296726072b56287a1b281a27182715271765143518541973187315431923192a0a98097802180a940984075a885a784a743a782a781a7b197a387a087b175b7839183718370838273817380739143904387a175a1b78198718571a47154714371a27132719731873175317031
private theorem box27686_9_gram1067_checked : box27686_9_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1066_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1067_run (by decide +kernel)

private def box27686_9_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1066_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_9_gram1068_run0 : Option (Grid 12) := box27686_9_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1068_run0_eq : (box27686_9_gram1066_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_9_gram1068_run0 := by decide +kernel

private theorem box27686_9_gram1068_run : box27686_9_gram1066_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_9_gram1068_run0 :=
  box27686_9_gram1068_run0_eq

def box27686_9_gram1068 : Tree 12 := .close 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_9_gram1068_checked : box27686_9_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1066_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1068_run (by decide +kernel)

def box27686_9_gram1066 : Tree 12 := .split 20 0xa05184904390a980983070838073504387a1a051403143a787a2a37275a154a182a1a471a371a271 1 7 (-35791059235531) box27686_9_gram1067 box27686_9_gram1068
private theorem box27686_9_gram1066_checked : box27686_9_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1064_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1066_run box27686_9_gram1066_left_eq box27686_9_gram1066_right_eq box27686_9_gram1067_checked box27686_9_gram1068_checked

def box27686_9_gram1064 : Tree 12 := .split 11 0x8271213032102130a273321021309273827332718731 1 10 (88640651402743) box27686_9_gram1065 box27686_9_gram1066
theorem box27686_9_gram1064_checked : box27686_9_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1036_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1064_run box27686_9_gram1064_left_eq box27686_9_gram1064_right_eq box27686_9_gram1065_checked box27686_9_gram1066_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
