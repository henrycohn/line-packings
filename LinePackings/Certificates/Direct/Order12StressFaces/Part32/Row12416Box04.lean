module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12416 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12416_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12416Pattern row12416Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box12416_4_start : Option (Grid 12) := box12416_4_startRows.map Grid.ofRows
private theorem box12416_4_start_eq : (some (angleStart row12416Pattern row12416Cuts (208221114021707, 208959985835573))) = box12416_4_start := by decide +kernel

private def box12416_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_start.bind (run row12416Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64213092533270b49892a75187937598a461a4935442537053))).map Grid.toRows)
private def box12416_4_gram0_run0 : Option (Grid 12) := box12416_4_gram0_run0Rows.map Grid.ofRows
private theorem box12416_4_gram0_run0_eq : (box12416_4_start.bind (run row12416Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64213092533270b49892a75187937598a461a4935442537053)) = box12416_4_gram0_run0 := by decide +kernel

private def box12416_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram0_run0.bind (run row12416Orientation.signs 3 0xb4a9ba94ba64))).map Grid.toRows)
private def box12416_4_gram0_run32 : Option (Grid 12) := box12416_4_gram0_run32Rows.map Grid.ofRows
private theorem box12416_4_gram0_run32_eq : (box12416_4_gram0_run0.bind (run row12416Orientation.signs 3 0xb4a9ba94ba64)) = box12416_4_gram0_run32 := by decide +kernel

private theorem box12416_4_gram0_run : box12416_4_start.bind (run row12416Orientation.signs 35 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64213092533270b49892a75187937598a461a4935442537053) = box12416_4_gram0_run32 :=
  run_from_eq row12416Orientation.signs 32 3 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64213092533270b49892a75187937598a461a4935442537053 box12416_4_gram0_run0_eq (box12416_4_gram0_run32_eq)

private def box12416_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_4_gram0_run32 0 0 1 5 (97195369274588) false).map Grid.toRows)
private def box12416_4_gram0_left : Option (Grid 12) := box12416_4_gram0_leftRows.map Grid.ofRows
private theorem box12416_4_gram0_left_eq : splitChild? row12416Orientation.signs box12416_4_gram0_run32 0 0 1 5 (97195369274588) false = box12416_4_gram0_left := by decide +kernel

private def box12416_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_4_gram0_run32 0 0 1 5 (97195369274588) true).map Grid.toRows)
private def box12416_4_gram0_right : Option (Grid 12) := box12416_4_gram0_rightRows.map Grid.ofRows
private theorem box12416_4_gram0_right_eq : splitChild? row12416Orientation.signs box12416_4_gram0_run32 0 0 1 5 (97195369274588) true = box12416_4_gram0_right := by decide +kernel

private def box12416_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram0_left.bind (run row12416Orientation.signs 19 0x817551a4a571715351a4a571715351a4a571715351a4a571715351a4a571715351a4a5717153))).map Grid.toRows)
private def box12416_4_gram1_run0 : Option (Grid 12) := box12416_4_gram1_run0Rows.map Grid.ofRows
private theorem box12416_4_gram1_run0_eq : (box12416_4_gram0_left.bind (run row12416Orientation.signs 19 0x817551a4a571715351a4a571715351a4a571715351a4a571715351a4a571715351a4a5717153)) = box12416_4_gram1_run0 := by decide +kernel

private theorem box12416_4_gram1_run : box12416_4_gram0_left.bind (run row12416Orientation.signs 19 0x817551a4a571715351a4a571715351a4a571715351a4a571715351a4a571715351a4a5717153) = box12416_4_gram1_run0 :=
  box12416_4_gram1_run0_eq

private def box12416_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_4_gram1_run0 0 0 1 5 (70285391229372) false).map Grid.toRows)
private def box12416_4_gram1_left : Option (Grid 12) := box12416_4_gram1_leftRows.map Grid.ofRows
private theorem box12416_4_gram1_left_eq : splitChild? row12416Orientation.signs box12416_4_gram1_run0 0 0 1 5 (70285391229372) false = box12416_4_gram1_left := by decide +kernel

private def box12416_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_4_gram1_run0 0 0 1 5 (70285391229372) true).map Grid.toRows)
private def box12416_4_gram1_right : Option (Grid 12) := box12416_4_gram1_rightRows.map Grid.ofRows
private theorem box12416_4_gram1_right_eq : splitChild? row12416Orientation.signs box12416_4_gram1_run0 0 0 1 5 (70285391229372) true = box12416_4_gram1_right := by decide +kernel

private def box12416_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram1_left.bind (run row12416Orientation.signs 6 0xa17551a471838153a571a541))).map Grid.toRows)
private def box12416_4_gram2_run0 : Option (Grid 12) := box12416_4_gram2_run0Rows.map Grid.ofRows
private theorem box12416_4_gram2_run0_eq : (box12416_4_gram1_left.bind (run row12416Orientation.signs 6 0xa17551a471838153a571a541)) = box12416_4_gram2_run0 := by decide +kernel

private theorem box12416_4_gram2_run : box12416_4_gram1_left.bind (run row12416Orientation.signs 6 0xa17551a471838153a571a541) = box12416_4_gram2_run0 :=
  box12416_4_gram2_run0_eq

def box12416_4_gram2 : Tree 12 := .close 6 0xa17551a471838153a571a541
private theorem box12416_4_gram2_checked : box12416_4_gram2.checkToFrom row12416Orientation.signs (fun _ => false) box12416_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12416_4_gram2_run (by decide +kernel)

private def box12416_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram1_right.bind (run row12416Orientation.signs 32 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4b194ba84b1847183845374538143a8714351213043103210b4a974a591a4ba94ba64a154a571b271a0714031213043103210b184918471838153215340515031))).map Grid.toRows)
private def box12416_4_gram3_run0 : Option (Grid 12) := box12416_4_gram3_run0Rows.map Grid.ofRows
private theorem box12416_4_gram3_run0_eq : (box12416_4_gram1_right.bind (run row12416Orientation.signs 32 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4b194ba84b1847183845374538143a8714351213043103210b4a974a591a4ba94ba64a154a571b271a0714031213043103210b184918471838153215340515031)) = box12416_4_gram3_run0 := by decide +kernel

private def box12416_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram3_run0.bind (run row12416Orientation.signs 32 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4))).map Grid.toRows)
private def box12416_4_gram3_run32 : Option (Grid 12) := box12416_4_gram3_run32Rows.map Grid.ofRows
private theorem box12416_4_gram3_run32_eq : (box12416_4_gram3_run0.bind (run row12416Orientation.signs 32 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4)) = box12416_4_gram3_run32 := by decide +kernel

private def box12416_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram3_run32.bind (run row12416Orientation.signs 7 0x61a2617276a1a271213061203210))).map Grid.toRows)
private def box12416_4_gram3_run64 : Option (Grid 12) := box12416_4_gram3_run64Rows.map Grid.ofRows
private theorem box12416_4_gram3_run64_eq : (box12416_4_gram3_run32.bind (run row12416Orientation.signs 7 0x61a2617276a1a271213061203210)) = box12416_4_gram3_run64 := by decide +kernel

private theorem box12416_4_gram3_run : box12416_4_gram1_right.bind (run row12416Orientation.signs 71 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4b194ba84b1847183845374538143a8714351213043103210b4a974a591a4ba94ba64a154a571b271a0714031213043103210b184918471838153215340515031) = box12416_4_gram3_run64 :=
  run_from_eq row12416Orientation.signs 32 39 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4b194ba84b1847183845374538143a8714351213043103210b4a974a591a4ba94ba64a154a571b271a0714031213043103210b184918471838153215340515031 box12416_4_gram3_run0_eq (run_from_eq row12416Orientation.signs 32 7 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4 box12416_4_gram3_run32_eq (box12416_4_gram3_run64_eq))

def box12416_4_gram3 : Tree 12 := .close 71 0x61a2617276a1a27121306120321061a860a821a7a2b6728586b4ba84a0848253a871b27121303210b4a921a7a2b67285ba94a1548253ba71a571b2718271803121303210b4a921b7b197847597a4b194ba84b1847183845374538143a8714351213043103210b4a974a591a4ba94ba64a154a571b271a0714031213043103210b184918471838153215340515031
private theorem box12416_4_gram3_checked : box12416_4_gram3.checkToFrom row12416Orientation.signs (fun _ => false) box12416_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12416_4_gram3_run (by decide +kernel)

def box12416_4_gram1 : Tree 12 := .split 19 0x817551a4a571715351a4a571715351a4a571715351a4a571715351a4a571715351a4a5717153 1 5 (70285391229372) box12416_4_gram2 box12416_4_gram3
private theorem box12416_4_gram1_checked : box12416_4_gram1.checkToFrom row12416Orientation.signs (fun _ => false) box12416_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12416_4_gram1_run box12416_4_gram1_left_eq box12416_4_gram1_right_eq box12416_4_gram2_checked box12416_4_gram3_checked

private def box12416_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram0_right.bind (run row12416Orientation.signs 32 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a17081425143218170213061203210b4a9b29776857285ba94ba6482536072513270327081b2719271827142512130321065a9b4a9ba94b184ba6481532153a571))).map Grid.toRows)
private def box12416_4_gram4_run0 : Option (Grid 12) := box12416_4_gram4_run0Rows.map Grid.ofRows
private theorem box12416_4_gram4_run0_eq : (box12416_4_gram0_right.bind (run row12416Orientation.signs 32 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a17081425143218170213061203210b4a9b29776857285ba94ba6482536072513270327081b2719271827142512130321065a9b4a9ba94b184ba6481532153a571)) = box12416_4_gram4_run0 := by decide +kernel

private def box12416_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram4_run0.bind (run row12416Orientation.signs 32 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a1))).map Grid.toRows)
private def box12416_4_gram4_run32 : Option (Grid 12) := box12416_4_gram4_run32Rows.map Grid.ofRows
private theorem box12416_4_gram4_run32_eq : (box12416_4_gram4_run0.bind (run row12416Orientation.signs 32 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a1)) = box12416_4_gram4_run32 := by decide +kernel

private def box12416_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram4_run32.bind (run row12416Orientation.signs 32 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94))).map Grid.toRows)
private def box12416_4_gram4_run64 : Option (Grid 12) := box12416_4_gram4_run64Rows.map Grid.ofRows
private theorem box12416_4_gram4_run64_eq : (box12416_4_gram4_run32.bind (run row12416Orientation.signs 32 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94)) = box12416_4_gram4_run64 := by decide +kernel

private def box12416_4_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_4_gram4_run64.bind (run row12416Orientation.signs 9 0xb8a4ba94a873a372b462a36263426432a271))).map Grid.toRows)
private def box12416_4_gram4_run96 : Option (Grid 12) := box12416_4_gram4_run96Rows.map Grid.ofRows
private theorem box12416_4_gram4_run96_eq : (box12416_4_gram4_run64.bind (run row12416Orientation.signs 9 0xb8a4ba94a873a372b462a36263426432a271)) = box12416_4_gram4_run96 := by decide +kernel

private theorem box12416_4_gram4_run : box12416_4_gram0_right.bind (run row12416Orientation.signs 105 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a17081425143218170213061203210b4a9b29776857285ba94ba6482536072513270327081b2719271827142512130321065a9b4a9ba94b184ba6481532153a571) = box12416_4_gram4_run96 :=
  run_from_eq row12416Orientation.signs 32 73 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a17081425143218170213061203210b4a9b29776857285ba94ba6482536072513270327081b2719271827142512130321065a9b4a9ba94b184ba6481532153a571 box12416_4_gram4_run0_eq (run_from_eq row12416Orientation.signs 32 41 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a1 box12416_4_gram4_run32_eq (run_from_eq row12416Orientation.signs 32 9 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94 box12416_4_gram4_run64_eq (box12416_4_gram4_run96_eq)))

def box12416_4_gram4 : Tree 12 := .close 105 0xb8a4ba94a873a372b462a36263426432a271432121303210b4a942a992b7a2b6b2a67285847597a4ba947453825342536372713276a1ba71b271a27192714321213061203210b4a9b197728563b497a4ba94b184745382534253b17291727132ba71b271607176214321213061203210b4a972858475ba94b384b184ba648453745382536372b172607274327132703276a17081425143218170213061203210b4a9b29776857285ba94ba6482536072513270327081b2719271827142512130321065a9b4a9ba94b184ba6481532153a571
private theorem box12416_4_gram4_checked : box12416_4_gram4.checkToFrom row12416Orientation.signs (fun _ => false) box12416_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box12416_4_gram4_run (by decide +kernel)

def box12416_4_gram0 : Tree 12 := .split 35 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64213092533270b49892a75187937598a461a4935442537053 1 5 (97195369274588) box12416_4_gram1 box12416_4_gram4
private theorem box12416_4_gram0_checked : box12416_4_gram0.checkToFrom row12416Orientation.signs (fun _ => false) box12416_4_start = true :=
  Tree.checkToFrom_split_eq box12416_4_gram0_run box12416_4_gram0_left_eq box12416_4_gram0_right_eq box12416_4_gram1_checked box12416_4_gram4_checked

def box12416_4 : CoherenceTree 12 := .box box12416_4_gram0

theorem box12416_4_checked : box12416_4.withAngles row12416Pattern row12416Orientation.signs row12416Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12416Pattern) (s := row12416Orientation.signs) (cuts := row12416Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box12416_4_gram0)
    box12416_4_start_eq box12416_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
