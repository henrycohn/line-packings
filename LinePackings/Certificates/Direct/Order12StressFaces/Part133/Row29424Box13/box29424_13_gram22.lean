module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13.Bounds

/-! # Gram checks for row 29424 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram21_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_13_gram22_run0 : Option (Grid 12) := box29424_13_gram22_run0Rows.map Grid.ofRows
private theorem box29424_13_gram22_run0_eq : (box29424_13_gram21_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_13_gram22_run0 := by decide +kernel

private theorem box29424_13_gram22_run : box29424_13_gram21_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_13_gram22_run0 :=
  box29424_13_gram22_run0_eq

private def box29424_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram22_run0 0 0 2 4 (-135416667640549) false).map Grid.toRows)
private def box29424_13_gram22_left : Option (Grid 12) := box29424_13_gram22_leftRows.map Grid.ofRows
private theorem box29424_13_gram22_left_eq : splitChild? row29424Orientation.signs box29424_13_gram22_run0 0 0 2 4 (-135416667640549) false = box29424_13_gram22_left := by decide +kernel

private def box29424_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram22_run0 0 0 2 4 (-135416667640549) true).map Grid.toRows)
private def box29424_13_gram22_right : Option (Grid 12) := box29424_13_gram22_rightRows.map Grid.ofRows
private theorem box29424_13_gram22_right_eq : splitChild? row29424Orientation.signs box29424_13_gram22_run0 0 0 2 4 (-135416667640549) true = box29424_13_gram22_right := by decide +kernel

private def box29424_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram22_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_13_gram23_run0 : Option (Grid 12) := box29424_13_gram23_run0Rows.map Grid.ofRows
private theorem box29424_13_gram23_run0_eq : (box29424_13_gram22_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_13_gram23_run0 := by decide +kernel

private theorem box29424_13_gram23_run : box29424_13_gram22_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_13_gram23_run0 :=
  box29424_13_gram23_run0_eq

def box29424_13_gram23 : Tree 12 := .close 1 0x4120
private theorem box29424_13_gram23_checked : box29424_13_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram23_run (by decide +kernel)

private def box29424_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram22_right.bind (run row29424Orientation.signs 4 0x8472876484727642))).map Grid.toRows)
private def box29424_13_gram24_run0 : Option (Grid 12) := box29424_13_gram24_run0Rows.map Grid.ofRows
private theorem box29424_13_gram24_run0_eq : (box29424_13_gram22_right.bind (run row29424Orientation.signs 4 0x8472876484727642)) = box29424_13_gram24_run0 := by decide +kernel

private theorem box29424_13_gram24_run : box29424_13_gram22_right.bind (run row29424Orientation.signs 4 0x8472876484727642) = box29424_13_gram24_run0 :=
  box29424_13_gram24_run0_eq

private def box29424_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram24_run0 0 0 0 8 (149959100974633) false).map Grid.toRows)
private def box29424_13_gram24_left : Option (Grid 12) := box29424_13_gram24_leftRows.map Grid.ofRows
private theorem box29424_13_gram24_left_eq : splitChild? row29424Orientation.signs box29424_13_gram24_run0 0 0 0 8 (149959100974633) false = box29424_13_gram24_left := by decide +kernel

private def box29424_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram24_run0 0 0 0 8 (149959100974633) true).map Grid.toRows)
private def box29424_13_gram24_right : Option (Grid 12) := box29424_13_gram24_rightRows.map Grid.ofRows
private theorem box29424_13_gram24_right_eq : splitChild? row29424Orientation.signs box29424_13_gram24_run0 0 0 0 8 (149959100974633) true = box29424_13_gram24_right := by decide +kernel

private def box29424_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram24_left.bind (run row29424Orientation.signs 10 0x3270217470828740734071407082874081308420))).map Grid.toRows)
private def box29424_13_gram25_run0 : Option (Grid 12) := box29424_13_gram25_run0Rows.map Grid.ofRows
private theorem box29424_13_gram25_run0_eq : (box29424_13_gram24_left.bind (run row29424Orientation.signs 10 0x3270217470828740734071407082874081308420)) = box29424_13_gram25_run0 := by decide +kernel

private theorem box29424_13_gram25_run : box29424_13_gram24_left.bind (run row29424Orientation.signs 10 0x3270217470828740734071407082874081308420) = box29424_13_gram25_run0 :=
  box29424_13_gram25_run0_eq

private def box29424_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram25_run0 0 0 2 4 (-119142115076111) false).map Grid.toRows)
private def box29424_13_gram25_left : Option (Grid 12) := box29424_13_gram25_leftRows.map Grid.ofRows
private theorem box29424_13_gram25_left_eq : splitChild? row29424Orientation.signs box29424_13_gram25_run0 0 0 2 4 (-119142115076111) false = box29424_13_gram25_left := by decide +kernel

private def box29424_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram25_run0 0 0 2 4 (-119142115076111) true).map Grid.toRows)
private def box29424_13_gram25_right : Option (Grid 12) := box29424_13_gram25_rightRows.map Grid.ofRows
private theorem box29424_13_gram25_right_eq : splitChild? row29424Orientation.signs box29424_13_gram25_run0 0 0 2 4 (-119142115076111) true = box29424_13_gram25_right := by decide +kernel

private def box29424_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram25_left.bind (run row29424Orientation.signs 8 0x87647682867276428621847081408420))).map Grid.toRows)
private def box29424_13_gram26_run0 : Option (Grid 12) := box29424_13_gram26_run0Rows.map Grid.ofRows
private theorem box29424_13_gram26_run0_eq : (box29424_13_gram25_left.bind (run row29424Orientation.signs 8 0x87647682867276428621847081408420)) = box29424_13_gram26_run0 := by decide +kernel

private theorem box29424_13_gram26_run : box29424_13_gram25_left.bind (run row29424Orientation.signs 8 0x87647682867276428621847081408420) = box29424_13_gram26_run0 :=
  box29424_13_gram26_run0_eq

def box29424_13_gram26 : Tree 12 := .close 8 0x87647682867276428621847081408420
private theorem box29424_13_gram26_checked : box29424_13_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram26_run (by decide +kernel)

private def box29424_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram25_right.bind (run row29424Orientation.signs 15 0xa374a470a098a087a072903292818140a287867284728742764232402140))).map Grid.toRows)
private def box29424_13_gram27_run0 : Option (Grid 12) := box29424_13_gram27_run0Rows.map Grid.ofRows
private theorem box29424_13_gram27_run0_eq : (box29424_13_gram25_right.bind (run row29424Orientation.signs 15 0xa374a470a098a087a072903292818140a287867284728742764232402140)) = box29424_13_gram27_run0 := by decide +kernel

private theorem box29424_13_gram27_run : box29424_13_gram25_right.bind (run row29424Orientation.signs 15 0xa374a470a098a087a072903292818140a287867284728742764232402140) = box29424_13_gram27_run0 :=
  box29424_13_gram27_run0_eq

private def box29424_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram27_run0 0 0 0 8 (140125620164476) false).map Grid.toRows)
private def box29424_13_gram27_left : Option (Grid 12) := box29424_13_gram27_leftRows.map Grid.ofRows
private theorem box29424_13_gram27_left_eq : splitChild? row29424Orientation.signs box29424_13_gram27_run0 0 0 0 8 (140125620164476) false = box29424_13_gram27_left := by decide +kernel

private def box29424_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram27_run0 0 0 0 8 (140125620164476) true).map Grid.toRows)
private def box29424_13_gram27_right : Option (Grid 12) := box29424_13_gram27_rightRows.map Grid.ofRows
private theorem box29424_13_gram27_right_eq : splitChild? row29424Orientation.signs box29424_13_gram27_run0 0 0 0 8 (140125620164476) true = box29424_13_gram27_right := by decide +kernel

private def box29424_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram27_left.bind (run row29424Orientation.signs 19 0xa470a0849681a470a098a0846174904391329281942194807140708287429132928181408420))).map Grid.toRows)
private def box29424_13_gram28_run0 : Option (Grid 12) := box29424_13_gram28_run0Rows.map Grid.ofRows
private theorem box29424_13_gram28_run0_eq : (box29424_13_gram27_left.bind (run row29424Orientation.signs 19 0xa470a0849681a470a098a0846174904391329281942194807140708287429132928181408420)) = box29424_13_gram28_run0 := by decide +kernel

private theorem box29424_13_gram28_run : box29424_13_gram27_left.bind (run row29424Orientation.signs 19 0xa470a0849681a470a098a0846174904391329281942194807140708287429132928181408420) = box29424_13_gram28_run0 :=
  box29424_13_gram28_run0_eq

private def box29424_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram28_run0 0 0 2 4 (-111004838793892) false).map Grid.toRows)
private def box29424_13_gram28_left : Option (Grid 12) := box29424_13_gram28_leftRows.map Grid.ofRows
private theorem box29424_13_gram28_left_eq : splitChild? row29424Orientation.signs box29424_13_gram28_run0 0 0 2 4 (-111004838793892) false = box29424_13_gram28_left := by decide +kernel

private def box29424_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram28_run0 0 0 2 4 (-111004838793892) true).map Grid.toRows)
private def box29424_13_gram28_right : Option (Grid 12) := box29424_13_gram28_rightRows.map Grid.ofRows
private theorem box29424_13_gram28_right_eq : splitChild? row29424Orientation.signs box29424_13_gram28_run0 0 0 2 4 (-111004838793892) true = box29424_13_gram28_right := by decide +kernel

private def box29424_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram28_left.bind (run row29424Orientation.signs 26 0x61b565a3a672a37073406340a287a087b19661748764768270826082867284728742764260429132968186213240814021408420))).map Grid.toRows)
private def box29424_13_gram29_run0 : Option (Grid 12) := box29424_13_gram29_run0Rows.map Grid.ofRows
private theorem box29424_13_gram29_run0_eq : (box29424_13_gram28_left.bind (run row29424Orientation.signs 26 0x61b565a3a672a37073406340a287a087b19661748764768270826082867284728742764260429132968186213240814021408420)) = box29424_13_gram29_run0 := by decide +kernel

private theorem box29424_13_gram29_run : box29424_13_gram28_left.bind (run row29424Orientation.signs 26 0x61b565a3a672a37073406340a287a087b19661748764768270826082867284728742764260429132968186213240814021408420) = box29424_13_gram29_run0 :=
  box29424_13_gram29_run0_eq

def box29424_13_gram29 : Tree 12 := .close 26 0x61b565a3a672a37073406340a287a087b19661748764768270826082867284728742764260429132968186213240814021408420
private theorem box29424_13_gram29_checked : box29424_13_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram29_run (by decide +kernel)

private def box29424_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram28_right.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a56174ba73b76391329681928196216321a370734081407140a098b396a186a684a084a67461749043708286728472b762874276429132962186219421632132402140))).map Grid.toRows)
private def box29424_13_gram30_run0 : Option (Grid 12) := box29424_13_gram30_run0Rows.map Grid.ofRows
private theorem box29424_13_gram30_run0_eq : (box29424_13_gram28_right.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a56174ba73b76391329681928196216321a370734081407140a098b396a186a684a084a67461749043708286728472b762874276429132962186219421632132402140)) = box29424_13_gram30_run0 := by decide +kernel

private def box29424_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram30_run0.bind (run row29424Orientation.signs 7 0xb291b261923191b6b196b1a56174))).map Grid.toRows)
private def box29424_13_gram30_run32 : Option (Grid 12) := box29424_13_gram30_run32Rows.map Grid.ofRows
private theorem box29424_13_gram30_run32_eq : (box29424_13_gram30_run0.bind (run row29424Orientation.signs 7 0xb291b261923191b6b196b1a56174)) = box29424_13_gram30_run32 := by decide +kernel

private theorem box29424_13_gram30_run : box29424_13_gram28_right.bind (run row29424Orientation.signs 39 0xb291b261923191b6b196b1a56174ba73b76391329681928196216321a370734081407140a098b396a186a684a084a67461749043708286728472b762874276429132962186219421632132402140) = box29424_13_gram30_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0xb291b261923191b6b196b1a56174ba73b76391329681928196216321a370734081407140a098b396a186a684a084a67461749043708286728472b762874276429132962186219421632132402140 box29424_13_gram30_run0_eq (box29424_13_gram30_run32_eq)

def box29424_13_gram30 : Tree 12 := .close 39 0xb291b261923191b6b196b1a56174ba73b76391329681928196216321a370734081407140a098b396a186a684a084a67461749043708286728472b762874276429132962186219421632132402140
private theorem box29424_13_gram30_checked : box29424_13_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box29424_13_gram30_run (by decide +kernel)

def box29424_13_gram28 : Tree 12 := .split 19 0xa470a0849681a470a098a0846174904391329281942194807140708287429132928181408420 2 4 (-111004838793892) box29424_13_gram29 box29424_13_gram30
private theorem box29424_13_gram28_checked : box29424_13_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram28_run box29424_13_gram28_left_eq box29424_13_gram28_right_eq box29424_13_gram29_checked box29424_13_gram30_checked

private def box29424_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram27_right.bind (run row29424Orientation.signs 20 0xa470a098a08490439132928161749132928194219780a47073407140a09870829132903292818140))).map Grid.toRows)
private def box29424_13_gram31_run0 : Option (Grid 12) := box29424_13_gram31_run0Rows.map Grid.ofRows
private theorem box29424_13_gram31_run0_eq : (box29424_13_gram27_right.bind (run row29424Orientation.signs 20 0xa470a098a08490439132928161749132928194219780a47073407140a09870829132903292818140)) = box29424_13_gram31_run0 := by decide +kernel

private theorem box29424_13_gram31_run : box29424_13_gram27_right.bind (run row29424Orientation.signs 20 0xa470a098a08490439132928161749132928194219780a47073407140a09870829132903292818140) = box29424_13_gram31_run0 :=
  box29424_13_gram31_run0_eq

private def box29424_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram31_run0 0 0 2 4 (-111004838793892) false).map Grid.toRows)
private def box29424_13_gram31_left : Option (Grid 12) := box29424_13_gram31_leftRows.map Grid.ofRows
private theorem box29424_13_gram31_left_eq : splitChild? row29424Orientation.signs box29424_13_gram31_run0 0 0 2 4 (-111004838793892) false = box29424_13_gram31_left := by decide +kernel

private def box29424_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram31_run0 0 0 2 4 (-111004838793892) true).map Grid.toRows)
private def box29424_13_gram31_right : Option (Grid 12) := box29424_13_gram31_rightRows.map Grid.ofRows
private theorem box29424_13_gram31_right_eq : splitChild? row29424Orientation.signs box29424_13_gram31_run0 0 0 2 4 (-111004838793892) true = box29424_13_gram31_right := by decide +kernel

private def box29424_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram31_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba63a670a3707340a098b396a186a684a084a67461747082967286728472874276426042973291329032968192818621632160213240814021408420))).map Grid.toRows)
private def box29424_13_gram32_run0 : Option (Grid 12) := box29424_13_gram32_run0Rows.map Grid.ofRows
private theorem box29424_13_gram32_run0_eq : (box29424_13_gram31_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba63a670a3707340a098b396a186a684a084a67461747082967286728472874276426042973291329032968192818621632160213240814021408420)) = box29424_13_gram32_run0 := by decide +kernel

private theorem box29424_13_gram32_run : box29424_13_gram31_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba63a670a3707340a098b396a186a684a084a67461747082967286728472874276426042973291329032968192818621632160213240814021408420) = box29424_13_gram32_run0 :=
  box29424_13_gram32_run0_eq

def box29424_13_gram32 : Tree 12 := .close 32 0x91b6b1a5ba63a670a3707340a098b396a186a684a084a67461747082967286728472874276426042973291329032968192818621632160213240814021408420
private theorem box29424_13_gram32_checked : box29424_13_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram32_run (by decide +kernel)

private def box29424_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram31_right.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321a970a470a37073408320a098b396b196a186a684a084a67461749043708286728742764260429732913290329681928160318621942163213240814021408420))).map Grid.toRows)
private def box29424_13_gram33_run0 : Option (Grid 12) := box29424_13_gram33_run0Rows.map Grid.ofRows
private theorem box29424_13_gram33_run0_eq : (box29424_13_gram31_right.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321a970a470a37073408320a098b396b196a186a684a084a67461749043708286728742764260429732913290329681928160318621942163213240814021408420)) = box29424_13_gram33_run0 := by decide +kernel

private def box29424_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram33_run0.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321))).map Grid.toRows)
private def box29424_13_gram33_run32 : Option (Grid 12) := box29424_13_gram33_run32Rows.map Grid.ofRows
private theorem box29424_13_gram33_run32_eq : (box29424_13_gram33_run0.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321)) = box29424_13_gram33_run32 := by decide +kernel

private def box29424_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram33_run32.bind (run row29424Orientation.signs 3 0x716575b365b3))).map Grid.toRows)
private def box29424_13_gram33_run64 : Option (Grid 12) := box29424_13_gram33_run64Rows.map Grid.ofRows
private theorem box29424_13_gram33_run64_eq : (box29424_13_gram33_run32.bind (run row29424Orientation.signs 3 0x716575b365b3)) = box29424_13_gram33_run64 := by decide +kernel

private theorem box29424_13_gram33_run : box29424_13_gram31_right.bind (run row29424Orientation.signs 67 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321a970a470a37073408320a098b396b196a186a684a084a67461749043708286728742764260429732913290329681928160318621942163213240814021408420) = box29424_13_gram33_run64 :=
  run_from_eq row29424Orientation.signs 32 35 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321a970a470a37073408320a098b396b196a186a684a084a67461749043708286728742764260429732913290329681928160318621942163213240814021408420 box29424_13_gram33_run0_eq (run_from_eq row29424Orientation.signs 32 3 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321 box29424_13_gram33_run32_eq (box29424_13_gram33_run64_eq))

def box29424_13_gram33 : Tree 12 := .close 67 0x716575b365b3b7a375a365a3ba53a653b392b76265b192b1b2919281a371b361b261ba51a670a398a09891b6b196a1b5b1a5a084ba73b7639043913296819281862194216321a970a470a37073408320a098b396b196a186a684a084a67461749043708286728742764260429732913290329681928160318621942163213240814021408420
private theorem box29424_13_gram33_checked : box29424_13_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box29424_13_gram33_run (by decide +kernel)

def box29424_13_gram31 : Tree 12 := .split 20 0xa470a098a08490439132928161749132928194219780a47073407140a09870829132903292818140 2 4 (-111004838793892) box29424_13_gram32 box29424_13_gram33
private theorem box29424_13_gram31_checked : box29424_13_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram31_run box29424_13_gram31_left_eq box29424_13_gram31_right_eq box29424_13_gram32_checked box29424_13_gram33_checked

def box29424_13_gram27 : Tree 12 := .split 15 0xa374a470a098a087a072903292818140a287867284728742764232402140 0 8 (140125620164476) box29424_13_gram28 box29424_13_gram31
private theorem box29424_13_gram27_checked : box29424_13_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram27_run box29424_13_gram27_left_eq box29424_13_gram27_right_eq box29424_13_gram28_checked box29424_13_gram31_checked

def box29424_13_gram25 : Tree 12 := .split 10 0x3270217470828740734071407082874081308420 2 4 (-119142115076111) box29424_13_gram26 box29424_13_gram27
private theorem box29424_13_gram25_checked : box29424_13_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram25_run box29424_13_gram25_left_eq box29424_13_gram25_right_eq box29424_13_gram26_checked box29424_13_gram27_checked

private def box29424_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram24_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130))).map Grid.toRows)
private def box29424_13_gram34_run0 : Option (Grid 12) := box29424_13_gram34_run0Rows.map Grid.ofRows
private theorem box29424_13_gram34_run0_eq : (box29424_13_gram24_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130)) = box29424_13_gram34_run0 := by decide +kernel

private theorem box29424_13_gram34_run : box29424_13_gram24_right.bind (run row29424Orientation.signs 6 0x217473407140708287408130) = box29424_13_gram34_run0 :=
  box29424_13_gram34_run0_eq

private def box29424_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram34_run0 0 0 2 4 (-119142115076111) false).map Grid.toRows)
private def box29424_13_gram34_left : Option (Grid 12) := box29424_13_gram34_leftRows.map Grid.ofRows
private theorem box29424_13_gram34_left_eq : splitChild? row29424Orientation.signs box29424_13_gram34_run0 0 0 2 4 (-119142115076111) false = box29424_13_gram34_left := by decide +kernel

private def box29424_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram34_run0 0 0 2 4 (-119142115076111) true).map Grid.toRows)
private def box29424_13_gram34_right : Option (Grid 12) := box29424_13_gram34_rightRows.map Grid.ofRows
private theorem box29424_13_gram34_right_eq : splitChild? row29424Orientation.signs box29424_13_gram34_run0 0 0 2 4 (-119142115076111) true = box29424_13_gram34_right := by decide +kernel

private def box29424_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram34_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421a970a098a087b16561749043a0726072716297329132903265819481928132708140a28761742174876497828672847287427642604291329281324081408420))).map Grid.toRows)
private def box29424_13_gram35_run0 : Option (Grid 12) := box29424_13_gram35_run0Rows.map Grid.ofRows
private theorem box29424_13_gram35_run0_eq : (box29424_13_gram34_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421a970a098a087b16561749043a0726072716297329132903265819481928132708140a28761742174876497828672847287427642604291329281324081408420)) = box29424_13_gram35_run0 := by decide +kernel

private def box29424_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram35_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421))).map Grid.toRows)
private def box29424_13_gram35_run32 : Option (Grid 12) := box29424_13_gram35_run32Rows.map Grid.ofRows
private theorem box29424_13_gram35_run32_eq : (box29424_13_gram35_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421)) = box29424_13_gram35_run32 := by decide +kernel

private def box29424_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram35_run32.bind (run row29424Orientation.signs 5 0x91b6b1a5ba84b891b861))).map Grid.toRows)
private def box29424_13_gram35_run64 : Option (Grid 12) := box29424_13_gram35_run64Rows.map Grid.ofRows
private theorem box29424_13_gram35_run64_eq : (box29424_13_gram35_run32.bind (run row29424Orientation.signs 5 0x91b6b1a5ba84b891b861)) = box29424_13_gram35_run64 := by decide +kernel

private theorem box29424_13_gram35_run : box29424_13_gram34_left.bind (run row29424Orientation.signs 69 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421a970a098a087b16561749043a0726072716297329132903265819481928132708140a28761742174876497828672847287427642604291329281324081408420) = box29424_13_gram35_run64 :=
  run_from_eq row29424Orientation.signs 32 37 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421a970a098a087b16561749043a0726072716297329132903265819481928132708140a28761742174876497828672847287427642604291329281324081408420 box29424_13_gram35_run0_eq (run_from_eq row29424Orientation.signs 32 5 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421 box29424_13_gram35_run32_eq (box29424_13_gram35_run64_eq))

def box29424_13_gram35 : Tree 12 := .close 69 0x91b6b1a5ba84b891b861a198b496a1b5b1a5ba84ba429132b89196819281b861b2619421a970a4703270734097a8a198a098b496b1969043706297329132903296819481928186219421a970a098a087b16561749043a0726072716297329132903265819481928132708140a28761742174876497828672847287427642604291329281324081408420
private theorem box29424_13_gram35_checked : box29424_13_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram35_run (by decide +kernel)

private def box29424_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram34_right.bind (run row29424Orientation.signs 11 0x97613240617497828472874276429681324181402140))).map Grid.toRows)
private def box29424_13_gram36_run0 : Option (Grid 12) := box29424_13_gram36_run0Rows.map Grid.ofRows
private theorem box29424_13_gram36_run0_eq : (box29424_13_gram34_right.bind (run row29424Orientation.signs 11 0x97613240617497828472874276429681324181402140)) = box29424_13_gram36_run0 := by decide +kernel

private theorem box29424_13_gram36_run : box29424_13_gram34_right.bind (run row29424Orientation.signs 11 0x97613240617497828472874276429681324181402140) = box29424_13_gram36_run0 :=
  box29424_13_gram36_run0_eq

private def box29424_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram36_run0 0 0 0 8 (159792581784789) false).map Grid.toRows)
private def box29424_13_gram36_left : Option (Grid 12) := box29424_13_gram36_leftRows.map Grid.ofRows
private theorem box29424_13_gram36_left_eq : splitChild? row29424Orientation.signs box29424_13_gram36_run0 0 0 0 8 (159792581784789) false = box29424_13_gram36_left := by decide +kernel

private def box29424_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram36_run0 0 0 0 8 (159792581784789) true).map Grid.toRows)
private def box29424_13_gram36_right : Option (Grid 12) := box29424_13_gram36_rightRows.map Grid.ofRows
private theorem box29424_13_gram36_right_eq : splitChild? row29424Orientation.signs box29424_13_gram36_run0 0 0 0 8 (159792581784789) true = box29424_13_gram36_right := by decide +kernel

private def box29424_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram36_left.bind (run row29424Orientation.signs 29 0xa470a084a470a084a970a47090439421a09890439732913292819421a07291329281a47173407140a28770828742913292818140813084208320))).map Grid.toRows)
private def box29424_13_gram37_run0 : Option (Grid 12) := box29424_13_gram37_run0Rows.map Grid.ofRows
private theorem box29424_13_gram37_run0_eq : (box29424_13_gram36_left.bind (run row29424Orientation.signs 29 0xa470a084a470a084a970a47090439421a09890439732913292819421a07291329281a47173407140a28770828742913292818140813084208320)) = box29424_13_gram37_run0 := by decide +kernel

private theorem box29424_13_gram37_run : box29424_13_gram36_left.bind (run row29424Orientation.signs 29 0xa470a084a470a084a970a47090439421a09890439732913292819421a07291329281a47173407140a28770828742913292818140813084208320) = box29424_13_gram37_run0 :=
  box29424_13_gram37_run0_eq

private def box29424_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram37_run0 0 0 2 4 (-111004838793892) false).map Grid.toRows)
private def box29424_13_gram37_left : Option (Grid 12) := box29424_13_gram37_leftRows.map Grid.ofRows
private theorem box29424_13_gram37_left_eq : splitChild? row29424Orientation.signs box29424_13_gram37_run0 0 0 2 4 (-111004838793892) false = box29424_13_gram37_left := by decide +kernel

private def box29424_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram37_run0 0 0 2 4 (-111004838793892) true).map Grid.toRows)
private def box29424_13_gram37_right : Option (Grid 12) := box29424_13_gram37_rightRows.map Grid.ofRows
private theorem box29424_13_gram37_right_eq : splitChild? row29424Orientation.signs box29424_13_gram37_run0 0 0 2 4 (-111004838793892) true = box29424_13_gram37_right := by decide +kernel

private def box29424_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram37_left.bind (run row29424Orientation.signs 32 0xa672a6b1a2b1b291a671ba61b261ba51a198b196a1b5b1a56174ba73b763b3929672b76271629732913296819281b2616321a970a3708140a398a098a287b396b196a186b165a684a674617487649043967286728472716276429732913296816581928186219421632183403240814021408420))).map Grid.toRows)
private def box29424_13_gram38_run0 : Option (Grid 12) := box29424_13_gram38_run0Rows.map Grid.ofRows
private theorem box29424_13_gram38_run0_eq : (box29424_13_gram37_left.bind (run row29424Orientation.signs 32 0xa672a6b1a2b1b291a671ba61b261ba51a198b196a1b5b1a56174ba73b763b3929672b76271629732913296819281b2616321a970a3708140a398a098a287b396b196a186b165a684a674617487649043967286728472716276429732913296816581928186219421632183403240814021408420)) = box29424_13_gram38_run0 := by decide +kernel

private def box29424_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram38_run0.bind (run row29424Orientation.signs 26 0xa672a6b1a2b1b291a671ba61b261ba51a198b196a1b5b1a56174ba73b763b3929672b76271629732913296819281b2616321a970))).map Grid.toRows)
private def box29424_13_gram38_run32 : Option (Grid 12) := box29424_13_gram38_run32Rows.map Grid.ofRows
private theorem box29424_13_gram38_run32_eq : (box29424_13_gram38_run0.bind (run row29424Orientation.signs 26 0xa672a6b1a2b1b291a671ba61b261ba51a198b196a1b5b1a56174ba73b763b3929672b76271629732913296819281b2616321a970)) = box29424_13_gram38_run32 := by decide +kernel

private theorem box29424_13_gram38_run : box29424_13_gram37_left.bind (run row29424Orientation.signs 58 0xa672a6b1a2b1b291a671ba61b261ba51a198b196a1b5b1a56174ba73b763b3929672b76271629732913296819281b2616321a970a3708140a398a098a287b396b196a186b165a684a674617487649043967286728472716276429732913296816581928186219421632183403240814021408420) = box29424_13_gram38_run32 :=
  run_from_eq row29424Orientation.signs 32 26 0xa672a6b1a2b1b291a671ba61b261ba51a198b196a1b5b1a56174ba73b763b3929672b76271629732913296819281b2616321a970a3708140a398a098a287b396b196a186b165a684a674617487649043967286728472716276429732913296816581928186219421632183403240814021408420 box29424_13_gram38_run0_eq (box29424_13_gram38_run32_eq)

def box29424_13_gram38 : Tree 12 := .close 58 0xa672a6b1a2b1b291a671ba61b261ba51a198b196a1b5b1a56174ba73b763b3929672b76271629732913296819281b2616321a970a3708140a398a098a287b396b196a186b165a684a674617487649043967286728472716276429732913296816581928186219421632183403240814021408420
private theorem box29424_13_gram38_checked : box29424_13_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram38_run (by decide +kernel)

private def box29424_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram37_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763913296819281962186216321a3707340a398b396a186a684a674617470627642604291329681962186216321602183403240814021408420))).map Grid.toRows)
private def box29424_13_gram39_run0 : Option (Grid 12) := box29424_13_gram39_run0Rows.map Grid.ofRows
private theorem box29424_13_gram39_run0_eq : (box29424_13_gram37_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763913296819281962186216321a3707340a398b396a186a684a674617470627642604291329681962186216321602183403240814021408420)) = box29424_13_gram39_run0 := by decide +kernel

private theorem box29424_13_gram39_run : box29424_13_gram37_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763913296819281962186216321a3707340a398b396a186a684a674617470627642604291329681962186216321602183403240814021408420) = box29424_13_gram39_run0 :=
  box29424_13_gram39_run0_eq

def box29424_13_gram39 : Tree 12 := .close 32 0x91b6b1a5ba73b763913296819281962186216321a3707340a398b396a186a684a674617470627642604291329681962186216321602183403240814021408420
private theorem box29424_13_gram39_checked : box29424_13_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box29424_13_gram39_run (by decide +kernel)

def box29424_13_gram37 : Tree 12 := .split 29 0xa470a084a470a084a970a47090439421a09890439732913292819421a07291329281a47173407140a28770828742913292818140813084208320 2 4 (-111004838793892) box29424_13_gram38 box29424_13_gram39
private theorem box29424_13_gram37_checked : box29424_13_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram37_run box29424_13_gram37_left_eq box29424_13_gram37_right_eq box29424_13_gram38_checked box29424_13_gram39_checked

private def box29424_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram36_right.bind (run row29424Orientation.signs 4 0x9132928191329281))).map Grid.toRows)
private def box29424_13_gram40_run0 : Option (Grid 12) := box29424_13_gram40_run0Rows.map Grid.ofRows
private theorem box29424_13_gram40_run0_eq : (box29424_13_gram36_right.bind (run row29424Orientation.signs 4 0x9132928191329281)) = box29424_13_gram40_run0 := by decide +kernel

private theorem box29424_13_gram40_run : box29424_13_gram36_right.bind (run row29424Orientation.signs 4 0x9132928191329281) = box29424_13_gram40_run0 :=
  box29424_13_gram40_run0_eq

private def box29424_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram40_run0 0 0 2 4 (-111004838793892) false).map Grid.toRows)
private def box29424_13_gram40_left : Option (Grid 12) := box29424_13_gram40_leftRows.map Grid.ofRows
private theorem box29424_13_gram40_left_eq : splitChild? row29424Orientation.signs box29424_13_gram40_run0 0 0 2 4 (-111004838793892) false = box29424_13_gram40_left := by decide +kernel

private def box29424_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_13_gram40_run0 0 0 2 4 (-111004838793892) true).map Grid.toRows)
private def box29424_13_gram40_right : Option (Grid 12) := box29424_13_gram40_rightRows.map Grid.ofRows
private theorem box29424_13_gram40_right_eq : splitChild? row29424Orientation.signs box29424_13_gram40_run0 0 0 2 4 (-111004838793892) true = box29424_13_gram40_right := by decide +kernel

private def box29424_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram40_left.bind (run row29424Orientation.signs 32 0x923191b6b1a56174ba73b7639621a370a398a198a098a087b3969043a0727162913296819281a9719421632173408320a28761747082967286727162874276429732913292813240814021408420))).map Grid.toRows)
private def box29424_13_gram41_run0 : Option (Grid 12) := box29424_13_gram41_run0Rows.map Grid.ofRows
private theorem box29424_13_gram41_run0_eq : (box29424_13_gram40_left.bind (run row29424Orientation.signs 32 0x923191b6b1a56174ba73b7639621a370a398a198a098a087b3969043a0727162913296819281a9719421632173408320a28761747082967286727162874276429732913292813240814021408420)) = box29424_13_gram41_run0 := by decide +kernel

private def box29424_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram41_run0.bind (run row29424Orientation.signs 7 0x923191b6b1a56174ba73b7639621))).map Grid.toRows)
private def box29424_13_gram41_run32 : Option (Grid 12) := box29424_13_gram41_run32Rows.map Grid.ofRows
private theorem box29424_13_gram41_run32_eq : (box29424_13_gram41_run0.bind (run row29424Orientation.signs 7 0x923191b6b1a56174ba73b7639621)) = box29424_13_gram41_run32 := by decide +kernel

private theorem box29424_13_gram41_run : box29424_13_gram40_left.bind (run row29424Orientation.signs 39 0x923191b6b1a56174ba73b7639621a370a398a198a098a087b3969043a0727162913296819281a9719421632173408320a28761747082967286727162874276429732913292813240814021408420) = box29424_13_gram41_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0x923191b6b1a56174ba73b7639621a370a398a198a098a087b3969043a0727162913296819281a9719421632173408320a28761747082967286727162874276429732913292813240814021408420 box29424_13_gram41_run0_eq (box29424_13_gram41_run32_eq)

def box29424_13_gram41 : Tree 12 := .close 39 0x923191b6b1a56174ba73b7639621a370a398a198a098a087b3969043a0727162913296819281a9719421632173408320a28761747082967286727162874276429732913292813240814021408420
private theorem box29424_13_gram41_checked : box29424_13_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box29424_13_gram41_run (by decide +kernel)

private def box29424_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram40_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b76396216321a370a398a098b397a186b7639043a67297329281a97186219421734071408320b396a28461747642704297329132968192819621862163213240814021408420))).map Grid.toRows)
private def box29424_13_gram42_run0 : Option (Grid 12) := box29424_13_gram42_run0Rows.map Grid.ofRows
private theorem box29424_13_gram42_run0_eq : (box29424_13_gram40_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b76396216321a370a398a098b397a186b7639043a67297329281a97186219421734071408320b396a28461747642704297329132968192819621862163213240814021408420)) = box29424_13_gram42_run0 := by decide +kernel

private def box29424_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_13_gram42_run0.bind (run row29424Orientation.signs 6 0x91b6b1a5ba73b76396216321))).map Grid.toRows)
private def box29424_13_gram42_run32 : Option (Grid 12) := box29424_13_gram42_run32Rows.map Grid.ofRows
private theorem box29424_13_gram42_run32_eq : (box29424_13_gram42_run0.bind (run row29424Orientation.signs 6 0x91b6b1a5ba73b76396216321)) = box29424_13_gram42_run32 := by decide +kernel

private theorem box29424_13_gram42_run : box29424_13_gram40_right.bind (run row29424Orientation.signs 38 0x91b6b1a5ba73b76396216321a370a398a098b397a186b7639043a67297329281a97186219421734071408320b396a28461747642704297329132968192819621862163213240814021408420) = box29424_13_gram42_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0x91b6b1a5ba73b76396216321a370a398a098b397a186b7639043a67297329281a97186219421734071408320b396a28461747642704297329132968192819621862163213240814021408420 box29424_13_gram42_run0_eq (box29424_13_gram42_run32_eq)

def box29424_13_gram42 : Tree 12 := .close 38 0x91b6b1a5ba73b76396216321a370a398a098b397a186b7639043a67297329281a97186219421734071408320b396a28461747642704297329132968192819621862163213240814021408420
private theorem box29424_13_gram42_checked : box29424_13_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box29424_13_gram42_run (by decide +kernel)

def box29424_13_gram40 : Tree 12 := .split 4 0x9132928191329281 2 4 (-111004838793892) box29424_13_gram41 box29424_13_gram42
private theorem box29424_13_gram40_checked : box29424_13_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram40_run box29424_13_gram40_left_eq box29424_13_gram40_right_eq box29424_13_gram41_checked box29424_13_gram42_checked

def box29424_13_gram36 : Tree 12 := .split 11 0x97613240617497828472874276429681324181402140 0 8 (159792581784789) box29424_13_gram37 box29424_13_gram40
private theorem box29424_13_gram36_checked : box29424_13_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram36_run box29424_13_gram36_left_eq box29424_13_gram36_right_eq box29424_13_gram37_checked box29424_13_gram40_checked

def box29424_13_gram34 : Tree 12 := .split 6 0x217473407140708287408130 2 4 (-119142115076111) box29424_13_gram35 box29424_13_gram36
private theorem box29424_13_gram34_checked : box29424_13_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram34_run box29424_13_gram34_left_eq box29424_13_gram34_right_eq box29424_13_gram35_checked box29424_13_gram36_checked

def box29424_13_gram24 : Tree 12 := .split 4 0x8472876484727642 0 8 (149959100974633) box29424_13_gram25 box29424_13_gram34
private theorem box29424_13_gram24_checked : box29424_13_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box29424_13_gram24_run box29424_13_gram24_left_eq box29424_13_gram24_right_eq box29424_13_gram25_checked box29424_13_gram34_checked

def box29424_13_gram22 : Tree 12 := .split 1 0x8420 2 4 (-135416667640549) box29424_13_gram23 box29424_13_gram24
theorem box29424_13_gram22_checked : box29424_13_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box29424_13_gram22_run box29424_13_gram22_left_eq box29424_13_gram22_right_eq box29424_13_gram23_checked box29424_13_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
