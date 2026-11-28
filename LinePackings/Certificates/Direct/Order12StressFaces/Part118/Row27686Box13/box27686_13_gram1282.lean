module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1248_right.bind (run row27686Orientation.signs 10 0x82733210213032102130a2738471a37132718731))).map Grid.toRows)
private def box27686_13_gram1282_run0 : Option (Grid 12) := box27686_13_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1282_run0_eq : (box27686_13_gram1248_right.bind (run row27686Orientation.signs 10 0x82733210213032102130a2738471a37132718731)) = box27686_13_gram1282_run0 := by decide +kernel

private theorem box27686_13_gram1282_run : box27686_13_gram1248_right.bind (run row27686Orientation.signs 10 0x82733210213032102130a2738471a37132718731) = box27686_13_gram1282_run0 :=
  box27686_13_gram1282_run0_eq

private def box27686_13_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1282_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram1282_left : Option (Grid 12) := box27686_13_gram1282_leftRows.map Grid.ofRows
private theorem box27686_13_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1282_run0 0 0 1 10 (90268420643304) false = box27686_13_gram1282_left := by decide +kernel

private def box27686_13_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1282_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram1282_right : Option (Grid 12) := box27686_13_gram1282_rightRows.map Grid.ofRows
private theorem box27686_13_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1282_run0 0 0 1 10 (90268420643304) true = box27686_13_gram1282_right := by decide +kernel

private def box27686_13_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1282_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087b7837183b083807391439043a07287a1b781738170814371a271827198319731873180317031984091749783718384738173807387a1))).map Grid.toRows)
private def box27686_13_gram1283_run0 : Option (Grid 12) := box27686_13_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1283_run0_eq : (box27686_13_gram1282_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087b7837183b083807391439043a07287a1b781738170814371a271827198319731873180317031984091749783718384738173807387a1)) = box27686_13_gram1283_run0 := by decide +kernel

private def box27686_13_gram1283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1283_run0.bind (run row27686Orientation.signs 10 0x97b2b781b2818271973192a0a9809280b1802180))).map Grid.toRows)
private def box27686_13_gram1283_run32 : Option (Grid 12) := box27686_13_gram1283_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1283_run32_eq : (box27686_13_gram1283_run0.bind (run row27686Orientation.signs 10 0x97b2b781b2818271973192a0a9809280b1802180)) = box27686_13_gram1283_run32 := by decide +kernel

private theorem box27686_13_gram1283_run : box27686_13_gram1282_left.bind (run row27686Orientation.signs 42 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087b7837183b083807391439043a07287a1b781738170814371a271827198319731873180317031984091749783718384738173807387a1) = box27686_13_gram1283_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087b7837183b083807391439043a07287a1b781738170814371a271827198319731873180317031984091749783718384738173807387a1 box27686_13_gram1283_run0_eq (box27686_13_gram1283_run32_eq)

def box27686_13_gram1283 : Tree 12 := .close 42 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087b7837183b083807391439043a07287a1b781738170814371a271827198319731873180317031984091749783718384738173807387a1
private theorem box27686_13_gram1283_checked : box27686_13_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1282_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1283_run (by decide +kernel)

private def box27686_13_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1282_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271))).map Grid.toRows)
private def box27686_13_gram1284_run0 : Option (Grid 12) := box27686_13_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1284_run0_eq : (box27686_13_gram1282_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271)) = box27686_13_gram1284_run0 := by decide +kernel

private theorem box27686_13_gram1284_run : box27686_13_gram1282_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271) = box27686_13_gram1284_run0 :=
  box27686_13_gram1284_run0_eq

private def box27686_13_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1284_run0 0 0 1 7 (-37020257933287) false).map Grid.toRows)
private def box27686_13_gram1284_left : Option (Grid 12) := box27686_13_gram1284_leftRows.map Grid.ofRows
private theorem box27686_13_gram1284_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1284_run0 0 0 1 7 (-37020257933287) false = box27686_13_gram1284_left := by decide +kernel

private def box27686_13_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1284_run0 0 0 1 7 (-37020257933287) true).map Grid.toRows)
private def box27686_13_gram1284_right : Option (Grid 12) := box27686_13_gram1284_rightRows.map Grid.ofRows
private theorem box27686_13_gram1284_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1284_run0 0 0 1 7 (-37020257933287) true = box27686_13_gram1284_right := by decide +kernel

private def box27686_13_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1284_left.bind (run row27686Orientation.signs 9 0xa581857185a781a7a17587a175a187317531))).map Grid.toRows)
private def box27686_13_gram1285_run0 : Option (Grid 12) := box27686_13_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1285_run0_eq : (box27686_13_gram1284_left.bind (run row27686Orientation.signs 9 0xa581857185a781a7a17587a175a187317531)) = box27686_13_gram1285_run0 := by decide +kernel

private theorem box27686_13_gram1285_run : box27686_13_gram1284_left.bind (run row27686Orientation.signs 9 0xa581857185a781a7a17587a175a187317531) = box27686_13_gram1285_run0 :=
  box27686_13_gram1285_run0_eq

def box27686_13_gram1285 : Tree 12 := .close 9 0xa581857185a781a7a17587a175a187317531
private theorem box27686_13_gram1285_checked : box27686_13_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1284_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1285_run (by decide +kernel)

private def box27686_13_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1284_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967598a3a3726372a97186217621a32182302130321032a721a761a5a98398719571a271827197419731a621a32121306120321032a721a79143a271a3212130321021a76072a2717051213032a7504375a1a3714371))).map Grid.toRows)
private def box27686_13_gram1286_run0 : Option (Grid 12) := box27686_13_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1286_run0_eq : (box27686_13_gram1284_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967598a3a3726372a97186217621a32182302130321032a721a761a5a98398719571a271827197419731a621a32121306120321032a721a79143a271a3212130321021a76072a2717051213032a7504375a1a3714371)) = box27686_13_gram1286_run0 := by decide +kernel

private def box27686_13_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1286_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967598a3a3726372a97186217621a321823021303210))).map Grid.toRows)
private def box27686_13_gram1286_run32 : Option (Grid 12) := box27686_13_gram1286_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1286_run32_eq : (box27686_13_gram1286_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967598a3a3726372a97186217621a321823021303210)) = box27686_13_gram1286_run32 := by decide +kernel

private theorem box27686_13_gram1286_run : box27686_13_gram1284_right.bind (run row27686Orientation.signs 47 0x63b996b8b39898b6967598a3a3726372a97186217621a32182302130321032a721a761a5a98398719571a271827197419731a621a32121306120321032a721a79143a271a3212130321021a76072a2717051213032a7504375a1a3714371) = box27686_13_gram1286_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6967598a3a3726372a97186217621a32182302130321032a721a761a5a98398719571a271827197419731a621a32121306120321032a721a79143a271a3212130321021a76072a2717051213032a7504375a1a3714371 box27686_13_gram1286_run0_eq (box27686_13_gram1286_run32_eq)

def box27686_13_gram1286 : Tree 12 := .close 47 0x63b996b8b39898b6967598a3a3726372a97186217621a32182302130321032a721a761a5a98398719571a271827197419731a621a32121306120321032a721a79143a271a3212130321021a76072a2717051213032a7504375a1a3714371
private theorem box27686_13_gram1286_checked : box27686_13_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1284_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1286_run (by decide +kernel)

def box27686_13_gram1284 : Tree 12 := .split 4 0x87a187a282a1a271 1 7 (-37020257933287) box27686_13_gram1285 box27686_13_gram1286
private theorem box27686_13_gram1284_checked : box27686_13_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1282_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1284_run box27686_13_gram1284_left_eq box27686_13_gram1284_right_eq box27686_13_gram1285_checked box27686_13_gram1286_checked

def box27686_13_gram1282 : Tree 12 := .split 10 0x82733210213032102130a2738471a37132718731 1 10 (90268420643304) box27686_13_gram1283 box27686_13_gram1284
theorem box27686_13_gram1282_checked : box27686_13_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1248_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1282_run box27686_13_gram1282_left_eq box27686_13_gram1282_right_eq box27686_13_gram1283_checked box27686_13_gram1284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
