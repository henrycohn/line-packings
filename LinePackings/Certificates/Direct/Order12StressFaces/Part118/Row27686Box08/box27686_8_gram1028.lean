module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1000_right.bind (run row27686Orientation.signs 12 0x827121303210a27321303210927382732130327187317031))).map Grid.toRows)
private def box27686_8_gram1028_run0 : Option (Grid 12) := box27686_8_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1028_run0_eq : (box27686_8_gram1000_right.bind (run row27686Orientation.signs 12 0x827121303210a27321303210927382732130327187317031)) = box27686_8_gram1028_run0 := by decide +kernel

private theorem box27686_8_gram1028_run : box27686_8_gram1000_right.bind (run row27686Orientation.signs 12 0x827121303210a27321303210927382732130327187317031) = box27686_8_gram1028_run0 :=
  box27686_8_gram1028_run0_eq

private def box27686_8_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1028_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram1028_left : Option (Grid 12) := box27686_8_gram1028_leftRows.map Grid.ofRows
private theorem box27686_8_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1028_run0 0 0 1 10 (88234466724835) false = box27686_8_gram1028_left := by decide +kernel

private def box27686_8_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1028_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram1028_right : Option (Grid 12) := box27686_8_gram1028_rightRows.map Grid.ofRows
private theorem box27686_8_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1028_run0 0 0 1 10 (88234466724835) true = box27686_8_gram1028_right := by decide +kernel

private def box27686_8_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1028_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043b072a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173807387a1))).map Grid.toRows)
private def box27686_8_gram1029_run0 : Option (Grid 12) := box27686_8_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1029_run0_eq : (box27686_8_gram1028_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043b072a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173807387a1)) = box27686_8_gram1029_run0 := by decide +kernel

private def box27686_8_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1029_run0.bind (run row27686Orientation.signs 16 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183))).map Grid.toRows)
private def box27686_8_gram1029_run32 : Option (Grid 12) := box27686_8_gram1029_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1029_run32_eq : (box27686_8_gram1029_run0.bind (run row27686Orientation.signs 16 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183)) = box27686_8_gram1029_run32 := by decide +kernel

private theorem box27686_8_gram1029_run : box27686_8_gram1028_left.bind (run row27686Orientation.signs 48 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043b072a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173807387a1) = box27686_8_gram1029_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043b072a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173807387a1 box27686_8_gram1029_run0_eq (box27686_8_gram1029_run32_eq)

def box27686_8_gram1029 : Tree 12 := .close 48 0x97b2b781b2818271973192a0a980b1802180b09882a7b197a087b78391837183b08381739043b072a07287a1b78173817081a9714371a2718271974198319731873180317031a9809840b3a8a387a087917497837183708384738173807387a1
private theorem box27686_8_gram1029_checked : box27686_8_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1028_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1029_run (by decide +kernel)

private def box27686_8_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1028_right.bind (run row27686Orientation.signs 12 0xa0517083504387a143a787a2a37275a154a182a1a471a271))).map Grid.toRows)
private def box27686_8_gram1030_run0 : Option (Grid 12) := box27686_8_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1030_run0_eq : (box27686_8_gram1028_right.bind (run row27686Orientation.signs 12 0xa0517083504387a143a787a2a37275a154a182a1a471a271)) = box27686_8_gram1030_run0 := by decide +kernel

private theorem box27686_8_gram1030_run : box27686_8_gram1028_right.bind (run row27686Orientation.signs 12 0xa0517083504387a143a787a2a37275a154a182a1a471a271) = box27686_8_gram1030_run0 :=
  box27686_8_gram1030_run0_eq

private def box27686_8_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1030_run0 0 0 1 7 (-35481739716750) false).map Grid.toRows)
private def box27686_8_gram1030_left : Option (Grid 12) := box27686_8_gram1030_leftRows.map Grid.ofRows
private theorem box27686_8_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1030_run0 0 0 1 7 (-35481739716750) false = box27686_8_gram1030_left := by decide +kernel

private def box27686_8_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1030_run0 0 0 1 7 (-35481739716750) true).map Grid.toRows)
private def box27686_8_gram1030_right : Option (Grid 12) := box27686_8_gram1030_rightRows.map Grid.ofRows
private theorem box27686_8_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1030_run0 0 0 1 7 (-35481739716750) true = box27686_8_gram1030_right := by decide +kernel

private def box27686_8_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1030_left.bind (run row27686Orientation.signs 32 0x321021b881a7b197b785a175978391837183b792b562b162615287a1b281827152719731923192a0a98021808270984075a885a784a782a781a7b197a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031))).map Grid.toRows)
private def box27686_8_gram1031_run0 : Option (Grid 12) := box27686_8_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1031_run0_eq : (box27686_8_gram1030_left.bind (run row27686Orientation.signs 32 0x321021b881a7b197b785a175978391837183b792b562b162615287a1b281827152719731923192a0a98021808270984075a885a784a782a781a7b197a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031)) = box27686_8_gram1031_run0 := by decide +kernel

private def box27686_8_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1031_run0.bind (run row27686Orientation.signs 19 0x321021b881a7b197b785a175978391837183b792b562b162615287a1b2818271527197319231))).map Grid.toRows)
private def box27686_8_gram1031_run32 : Option (Grid 12) := box27686_8_gram1031_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1031_run32_eq : (box27686_8_gram1031_run0.bind (run row27686Orientation.signs 19 0x321021b881a7b197b785a175978391837183b792b562b162615287a1b2818271527197319231)) = box27686_8_gram1031_run32 := by decide +kernel

private theorem box27686_8_gram1031_run : box27686_8_gram1030_left.bind (run row27686Orientation.signs 51 0x321021b881a7b197b785a175978391837183b792b562b162615287a1b281827152719731923192a0a98021808270984075a885a784a782a781a7b197a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031) = box27686_8_gram1031_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x321021b881a7b197b785a175978391837183b792b562b162615287a1b281827152719731923192a0a98021808270984075a885a784a782a781a7b197a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031 box27686_8_gram1031_run0_eq (box27686_8_gram1031_run32_eq)

def box27686_8_gram1031 : Tree 12 := .close 51 0x321021b881a7b197b785a175978391837183b792b562b162615287a1b281827152719731923192a0a98021808270984075a885a784a782a781a7b197a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031
private theorem box27686_8_gram1031_checked : box27686_8_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1030_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1031_run (by decide +kernel)

private def box27686_8_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1030_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_8_gram1032_run0 : Option (Grid 12) := box27686_8_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1032_run0_eq : (box27686_8_gram1030_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_8_gram1032_run0 := by decide +kernel

private theorem box27686_8_gram1032_run : box27686_8_gram1030_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_8_gram1032_run0 :=
  box27686_8_gram1032_run0_eq

def box27686_8_gram1032 : Tree 12 := .close 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_8_gram1032_checked : box27686_8_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1030_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1032_run (by decide +kernel)

def box27686_8_gram1030 : Tree 12 := .split 12 0xa0517083504387a143a787a2a37275a154a182a1a471a271 1 7 (-35481739716750) box27686_8_gram1031 box27686_8_gram1032
private theorem box27686_8_gram1030_checked : box27686_8_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1028_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1030_run box27686_8_gram1030_left_eq box27686_8_gram1030_right_eq box27686_8_gram1031_checked box27686_8_gram1032_checked

def box27686_8_gram1028 : Tree 12 := .split 12 0x827121303210a27321303210927382732130327187317031 1 10 (88234466724835) box27686_8_gram1029 box27686_8_gram1030
theorem box27686_8_gram1028_checked : box27686_8_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1000_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1028_run box27686_8_gram1028_left_eq box27686_8_gram1028_right_eq box27686_8_gram1029_checked box27686_8_gram1030_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
