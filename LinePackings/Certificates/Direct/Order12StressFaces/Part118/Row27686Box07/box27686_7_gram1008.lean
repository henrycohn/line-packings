module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram980_right.bind (run row27686Orientation.signs 16 0x82712130321021303210a2739230213032108273213032107093217332718731))).map Grid.toRows)
private def box27686_7_gram1008_run0 : Option (Grid 12) := box27686_7_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1008_run0_eq : (box27686_7_gram980_right.bind (run row27686Orientation.signs 16 0x82712130321021303210a2739230213032108273213032107093217332718731)) = box27686_7_gram1008_run0 := by decide +kernel

private theorem box27686_7_gram1008_run : box27686_7_gram980_right.bind (run row27686Orientation.signs 16 0x82712130321021303210a2739230213032108273213032107093217332718731) = box27686_7_gram1008_run0 :=
  box27686_7_gram1008_run0_eq

private def box27686_7_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1008_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram1008_left : Option (Grid 12) := box27686_7_gram1008_leftRows.map Grid.ofRows
private theorem box27686_7_gram1008_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1008_run0 0 0 1 10 (87828585099816) false = box27686_7_gram1008_left := by decide +kernel

private def box27686_7_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1008_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram1008_right : Option (Grid 12) := box27686_7_gram1008_rightRows.map Grid.ofRows
private theorem box27686_7_gram1008_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1008_run0 0 0 1 10 (87828585099816) true = box27686_7_gram1008_right := by decide +kernel

private def box27686_7_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1008_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b781738170814371a2718271974198319731873180317031984091749783718384738173807387a1))).map Grid.toRows)
private def box27686_7_gram1009_run0 : Option (Grid 12) := box27686_7_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1009_run0_eq : (box27686_7_gram1008_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b781738170814371a2718271974198319731873180317031984091749783718384738173807387a1)) = box27686_7_gram1009_run0 := by decide +kernel

private def box27686_7_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1009_run0.bind (run row27686Orientation.signs 9 0x907397b2b781b281827192a0a980b1802180))).map Grid.toRows)
private def box27686_7_gram1009_run32 : Option (Grid 12) := box27686_7_gram1009_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1009_run32_eq : (box27686_7_gram1009_run0.bind (run row27686Orientation.signs 9 0x907397b2b781b281827192a0a980b1802180)) = box27686_7_gram1009_run32 := by decide +kernel

private theorem box27686_7_gram1009_run : box27686_7_gram1008_left.bind (run row27686Orientation.signs 41 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b781738170814371a2718271974198319731873180317031984091749783718384738173807387a1) = box27686_7_gram1009_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b781738170814371a2718271974198319731873180317031984091749783718384738173807387a1 box27686_7_gram1009_run0_eq (box27686_7_gram1009_run32_eq)

def box27686_7_gram1009 : Tree 12 := .close 41 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b781738170814371a2718271974198319731873180317031984091749783718384738173807387a1
private theorem box27686_7_gram1009_checked : box27686_7_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1008_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1009_run (by decide +kernel)

private def box27686_7_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1008_right.bind (run row27686Orientation.signs 19 0x8490a05140314390983084738073504387a1403143a787a2a37275a154a182a1a471a371a271))).map Grid.toRows)
private def box27686_7_gram1010_run0 : Option (Grid 12) := box27686_7_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1010_run0_eq : (box27686_7_gram1008_right.bind (run row27686Orientation.signs 19 0x8490a05140314390983084738073504387a1403143a787a2a37275a154a182a1a471a371a271)) = box27686_7_gram1010_run0 := by decide +kernel

private theorem box27686_7_gram1010_run : box27686_7_gram1008_right.bind (run row27686Orientation.signs 19 0x8490a05140314390983084738073504387a1403143a787a2a37275a154a182a1a471a371a271) = box27686_7_gram1010_run0 :=
  box27686_7_gram1010_run0_eq

private def box27686_7_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1010_run0 0 0 1 7 (-35171649525197) false).map Grid.toRows)
private def box27686_7_gram1010_left : Option (Grid 12) := box27686_7_gram1010_leftRows.map Grid.ofRows
private theorem box27686_7_gram1010_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1010_run0 0 0 1 7 (-35171649525197) false = box27686_7_gram1010_left := by decide +kernel

private def box27686_7_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1010_run0 0 0 1 7 (-35171649525197) true).map Grid.toRows)
private def box27686_7_gram1010_right : Option (Grid 12) := box27686_7_gram1010_rightRows.map Grid.ofRows
private theorem box27686_7_gram1010_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1010_run0 0 0 1 7 (-35171649525197) true = box27686_7_gram1010_right := by decide +kernel

private def box27686_7_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1010_left.bind (run row27686Orientation.signs 32 0x21b882a781a7b197b785a175978391837183b792b562b162615287a175a17381b281827152718541973187315431923192a0a980978021808270984075a885a784a743a782a781a7b197a487a387a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031))).map Grid.toRows)
private def box27686_7_gram1011_run0 : Option (Grid 12) := box27686_7_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1011_run0_eq : (box27686_7_gram1010_left.bind (run row27686Orientation.signs 32 0x21b882a781a7b197b785a175978391837183b792b562b162615287a175a17381b281827152718541973187315431923192a0a980978021808270984075a885a784a743a782a781a7b197a487a387a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031)) = box27686_7_gram1011_run0 := by decide +kernel

private def box27686_7_gram1011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1011_run0.bind (run row27686Orientation.signs 28 0x21b882a781a7b197b785a175978391837183b792b562b162615287a175a17381b281827152718541973187315431923192a0a98097802180))).map Grid.toRows)
private def box27686_7_gram1011_run32 : Option (Grid 12) := box27686_7_gram1011_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1011_run32_eq : (box27686_7_gram1011_run0.bind (run row27686Orientation.signs 28 0x21b882a781a7b197b785a175978391837183b792b562b162615287a175a17381b281827152718541973187315431923192a0a98097802180)) = box27686_7_gram1011_run32 := by decide +kernel

private theorem box27686_7_gram1011_run : box27686_7_gram1010_left.bind (run row27686Orientation.signs 60 0x21b882a781a7b197b785a175978391837183b792b562b162615287a175a17381b281827152718541973187315431923192a0a980978021808270984075a885a784a743a782a781a7b197a487a387a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031) = box27686_7_gram1011_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x21b882a781a7b197b785a175978391837183b792b562b162615287a175a17381b281827152718541973187315431923192a0a980978021808270984075a885a784a743a782a781a7b197a487a387a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031 box27686_7_gram1011_run0_eq (box27686_7_gram1011_run32_eq)

def box27686_7_gram1011 : Tree 12 := .close 60 0x21b882a781a7b197b785a175978391837183b792b562b162615287a175a17381b281827152718541973187315431923192a0a980978021808270984075a885a784a743a782a781a7b197a487a387a087b175b78391837183708381738073914387a175a1b78198718571a471a27132719731873175317031
private theorem box27686_7_gram1011_checked : box27686_7_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1010_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1011_run (by decide +kernel)

private def box27686_7_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1010_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_7_gram1012_run0 : Option (Grid 12) := box27686_7_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1012_run0_eq : (box27686_7_gram1010_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_7_gram1012_run0 := by decide +kernel

private theorem box27686_7_gram1012_run : box27686_7_gram1010_right.bind (run row27686Orientation.signs 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_7_gram1012_run0 :=
  box27686_7_gram1012_run0_eq

def box27686_7_gram1012 : Tree 12 := .close 21 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_7_gram1012_checked : box27686_7_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1010_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1012_run (by decide +kernel)

def box27686_7_gram1010 : Tree 12 := .split 19 0x8490a05140314390983084738073504387a1403143a787a2a37275a154a182a1a471a371a271 1 7 (-35171649525197) box27686_7_gram1011 box27686_7_gram1012
private theorem box27686_7_gram1010_checked : box27686_7_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1008_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1010_run box27686_7_gram1010_left_eq box27686_7_gram1010_right_eq box27686_7_gram1011_checked box27686_7_gram1012_checked

def box27686_7_gram1008 : Tree 12 := .split 16 0x82712130321021303210a2739230213032108273213032107093217332718731 1 10 (87828585099816) box27686_7_gram1009 box27686_7_gram1010
theorem box27686_7_gram1008_checked : box27686_7_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram980_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1008_run box27686_7_gram1008_left_eq box27686_7_gram1008_right_eq box27686_7_gram1009_checked box27686_7_gram1010_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
