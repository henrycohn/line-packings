module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21895 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21895_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21895Pattern row21895Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box21895_9_start : Option (Grid 12) := box21895_9_startRows.map Grid.ofRows
private theorem box21895_9_start_eq : (some (angleStart row21895Pattern row21895Cuts (209329421742506, 209698857649439))) = box21895_9_start := by decide +kernel

private def box21895_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_start.bind (run row21895Orientation.signs 10 0x2130321070642153a04243817351325185312140))).map Grid.toRows)
private def box21895_9_gram0_run0 : Option (Grid 12) := box21895_9_gram0_run0Rows.map Grid.ofRows
private theorem box21895_9_gram0_run0_eq : (box21895_9_start.bind (run row21895Orientation.signs 10 0x2130321070642153a04243817351325185312140)) = box21895_9_gram0_run0 := by decide +kernel

private theorem box21895_9_gram0_run : box21895_9_start.bind (run row21895Orientation.signs 10 0x2130321070642153a04243817351325185312140) = box21895_9_gram0_run0 :=
  box21895_9_gram0_run0_eq

private def box21895_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_9_gram0_run0 0 0 1 2 (88627071595493) false).map Grid.toRows)
private def box21895_9_gram0_left : Option (Grid 12) := box21895_9_gram0_leftRows.map Grid.ofRows
private theorem box21895_9_gram0_left_eq : splitChild? row21895Orientation.signs box21895_9_gram0_run0 0 0 1 2 (88627071595493) false = box21895_9_gram0_left := by decide +kernel

private def box21895_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_9_gram0_run0 0 0 1 2 (88627071595493) true).map Grid.toRows)
private def box21895_9_gram0_right : Option (Grid 12) := box21895_9_gram0_rightRows.map Grid.ofRows
private theorem box21895_9_gram0_right_eq : splitChild? row21895Orientation.signs box21895_9_gram0_run0 0 0 1 2 (88627071595493) true = box21895_9_gram0_right := by decide +kernel

private def box21895_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram0_left.bind (run row21895Orientation.signs 32 0xb6a9b386716463727342a940321021539043a051a960946090436072a142614270424351405194605432405154315321432150212153617260727142704254323251))).map Grid.toRows)
private def box21895_9_gram1_run0 : Option (Grid 12) := box21895_9_gram1_run0Rows.map Grid.ofRows
private theorem box21895_9_gram1_run0_eq : (box21895_9_gram0_left.bind (run row21895Orientation.signs 32 0xb6a9b386716463727342a940321021539043a051a960946090436072a142614270424351405194605432405154315321432150212153617260727142704254323251)) = box21895_9_gram1_run0 := by decide +kernel

private def box21895_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram1_run0.bind (run row21895Orientation.signs 1 0xb6a9))).map Grid.toRows)
private def box21895_9_gram1_run32 : Option (Grid 12) := box21895_9_gram1_run32Rows.map Grid.ofRows
private theorem box21895_9_gram1_run32_eq : (box21895_9_gram1_run0.bind (run row21895Orientation.signs 1 0xb6a9)) = box21895_9_gram1_run32 := by decide +kernel

private theorem box21895_9_gram1_run : box21895_9_gram0_left.bind (run row21895Orientation.signs 33 0xb6a9b386716463727342a940321021539043a051a960946090436072a142614270424351405194605432405154315321432150212153617260727142704254323251) = box21895_9_gram1_run32 :=
  run_from_eq row21895Orientation.signs 32 1 0xb6a9b386716463727342a940321021539043a051a960946090436072a142614270424351405194605432405154315321432150212153617260727142704254323251 box21895_9_gram1_run0_eq (box21895_9_gram1_run32_eq)

private def box21895_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_9_gram1_run32 0 0 1 2 (73690192447157) false).map Grid.toRows)
private def box21895_9_gram1_left : Option (Grid 12) := box21895_9_gram1_leftRows.map Grid.ofRows
private theorem box21895_9_gram1_left_eq : splitChild? row21895Orientation.signs box21895_9_gram1_run32 0 0 1 2 (73690192447157) false = box21895_9_gram1_left := by decide +kernel

private def box21895_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_9_gram1_run32 0 0 1 2 (73690192447157) true).map Grid.toRows)
private def box21895_9_gram1_right : Option (Grid 12) := box21895_9_gram1_rightRows.map Grid.ofRows
private theorem box21895_9_gram1_right_eq : splitChild? row21895Orientation.signs box21895_9_gram1_run32 0 0 1 2 (73690192447157) true = box21895_9_gram1_right := by decide +kernel

private def box21895_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram1_left.bind (run row21895Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21895_9_gram2_run0 : Option (Grid 12) := box21895_9_gram2_run0Rows.map Grid.ofRows
private theorem box21895_9_gram2_run0_eq : (box21895_9_gram1_left.bind (run row21895Orientation.signs 2 0x10323251)) = box21895_9_gram2_run0 := by decide +kernel

private theorem box21895_9_gram2_run : box21895_9_gram1_left.bind (run row21895Orientation.signs 2 0x10323251) = box21895_9_gram2_run0 :=
  box21895_9_gram2_run0_eq

def box21895_9_gram2 : Tree 12 := .close 2 0x10323251
private theorem box21895_9_gram2_checked : box21895_9_gram2.checkToFrom row21895Orientation.signs (fun _ => false) box21895_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box21895_9_gram2_run (by decide +kernel)

private def box21895_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram1_right.bind (run row21895Orientation.signs 32 0xb68585b4b5a484324351b4a0b690b49054baa0b9a9b6b0a6b586b086867185718271b690b4909460a940b0a6b0869043813286718271b6909460a640b065b583b08390438532813285718271a051b6909460b386b0657164a154b583b0839043607265426342a142614270428132803285718271542153214321502140213210))).map Grid.toRows)
private def box21895_9_gram3_run0 : Option (Grid 12) := box21895_9_gram3_run0Rows.map Grid.ofRows
private theorem box21895_9_gram3_run0_eq : (box21895_9_gram1_right.bind (run row21895Orientation.signs 32 0xb68585b4b5a484324351b4a0b690b49054baa0b9a9b6b0a6b586b086867185718271b690b4909460a940b0a6b0869043813286718271b6909460a640b065b583b08390438532813285718271a051b6909460b386b0657164a154b583b0839043607265426342a142614270428132803285718271542153214321502140213210)) = box21895_9_gram3_run0 := by decide +kernel

private def box21895_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram3_run0.bind (run row21895Orientation.signs 32 0xb68585b4b5a484324351b4a0b690b49054baa0b9a9b6b0a6b586b086867185718271b690b4909460a940b0a6b0869043813286718271b6909460a640b065b583))).map Grid.toRows)
private def box21895_9_gram3_run32 : Option (Grid 12) := box21895_9_gram3_run32Rows.map Grid.ofRows
private theorem box21895_9_gram3_run32_eq : (box21895_9_gram3_run0.bind (run row21895Orientation.signs 32 0xb68585b4b5a484324351b4a0b690b49054baa0b9a9b6b0a6b586b086867185718271b690b4909460a940b0a6b0869043813286718271b6909460a640b065b583)) = box21895_9_gram3_run32 := by decide +kernel

private theorem box21895_9_gram3_run : box21895_9_gram1_right.bind (run row21895Orientation.signs 64 0xb68585b4b5a484324351b4a0b690b49054baa0b9a9b6b0a6b586b086867185718271b690b4909460a940b0a6b0869043813286718271b6909460a640b065b583b08390438532813285718271a051b6909460b386b0657164a154b583b0839043607265426342a142614270428132803285718271542153214321502140213210) = box21895_9_gram3_run32 :=
  run_from_eq row21895Orientation.signs 32 32 0xb68585b4b5a484324351b4a0b690b49054baa0b9a9b6b0a6b586b086867185718271b690b4909460a940b0a6b0869043813286718271b6909460a640b065b583b08390438532813285718271a051b6909460b386b0657164a154b583b0839043607265426342a142614270428132803285718271542153214321502140213210 box21895_9_gram3_run0_eq (box21895_9_gram3_run32_eq)

def box21895_9_gram3 : Tree 12 := .close 64 0xb68585b4b5a484324351b4a0b690b49054baa0b9a9b6b0a6b586b086867185718271b690b4909460a940b0a6b0869043813286718271b6909460a640b065b583b08390438532813285718271a051b6909460b386b0657164a154b583b0839043607265426342a142614270428132803285718271542153214321502140213210
private theorem box21895_9_gram3_checked : box21895_9_gram3.checkToFrom row21895Orientation.signs (fun _ => false) box21895_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box21895_9_gram3_run (by decide +kernel)

def box21895_9_gram1 : Tree 12 := .split 33 0xb6a9b386716463727342a940321021539043a051a960946090436072a142614270424351405194605432405154315321432150212153617260727142704254323251 1 2 (73690192447157) box21895_9_gram2 box21895_9_gram3
private theorem box21895_9_gram1_checked : box21895_9_gram1.checkToFrom row21895Orientation.signs (fun _ => false) box21895_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21895_9_gram1_run box21895_9_gram1_left_eq box21895_9_gram1_right_eq box21895_9_gram2_checked box21895_9_gram3_checked

private def box21895_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram0_right.bind (run row21895Orientation.signs 32 0x9460b083807260727042813253718271b3866372813282718231403173214321213032108132823121303210b6a9213032106172a1427142543271328271432121303210))).map Grid.toRows)
private def box21895_9_gram4_run0 : Option (Grid 12) := box21895_9_gram4_run0Rows.map Grid.ofRows
private theorem box21895_9_gram4_run0_eq : (box21895_9_gram0_right.bind (run row21895Orientation.signs 32 0x9460b083807260727042813253718271b3866372813282718231403173214321213032108132823121303210b6a9213032106172a1427142543271328271432121303210)) = box21895_9_gram4_run0 := by decide +kernel

private def box21895_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram4_run0.bind (run row21895Orientation.signs 2 0x9460b083))).map Grid.toRows)
private def box21895_9_gram4_run32 : Option (Grid 12) := box21895_9_gram4_run32Rows.map Grid.ofRows
private theorem box21895_9_gram4_run32_eq : (box21895_9_gram4_run0.bind (run row21895Orientation.signs 2 0x9460b083)) = box21895_9_gram4_run32 := by decide +kernel

private theorem box21895_9_gram4_run : box21895_9_gram0_right.bind (run row21895Orientation.signs 34 0x9460b083807260727042813253718271b3866372813282718231403173214321213032108132823121303210b6a9213032106172a1427142543271328271432121303210) = box21895_9_gram4_run32 :=
  run_from_eq row21895Orientation.signs 32 2 0x9460b083807260727042813253718271b3866372813282718231403173214321213032108132823121303210b6a9213032106172a1427142543271328271432121303210 box21895_9_gram4_run0_eq (box21895_9_gram4_run32_eq)

private def box21895_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_9_gram4_run32 0 0 1 2 (98302039522378) false).map Grid.toRows)
private def box21895_9_gram4_left : Option (Grid 12) := box21895_9_gram4_leftRows.map Grid.ofRows
private theorem box21895_9_gram4_left_eq : splitChild? row21895Orientation.signs box21895_9_gram4_run32 0 0 1 2 (98302039522378) false = box21895_9_gram4_left := by decide +kernel

private def box21895_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_9_gram4_run32 0 0 1 2 (98302039522378) true).map Grid.toRows)
private def box21895_9_gram4_right : Option (Grid 12) := box21895_9_gram4_rightRows.map Grid.ofRows
private theorem box21895_9_gram4_right_eq : splitChild? row21895Orientation.signs box21895_9_gram4_run32 0 0 1 2 (98302039522378) true = box21895_9_gram4_right := by decide +kernel

private def box21895_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram4_left.bind (run row21895Orientation.signs 32 0x60b9b6a9b0a9a9b8b6a8a8b6b086a974987186719761a751a051b690a8609460a640b0a6a674a754a154a0549173807398639163a7539043867263726072714261427042753281328271a051a3418231403154217321532143215021b6903210))).map Grid.toRows)
private def box21895_9_gram5_run0 : Option (Grid 12) := box21895_9_gram5_run0Rows.map Grid.ofRows
private theorem box21895_9_gram5_run0_eq : (box21895_9_gram4_left.bind (run row21895Orientation.signs 32 0x60b9b6a9b0a9a9b8b6a8a8b6b086a974987186719761a751a051b690a8609460a640b0a6a674a754a154a0549173807398639163a7539043867263726072714261427042753281328271a051a3418231403154217321532143215021b6903210)) = box21895_9_gram5_run0 := by decide +kernel

private def box21895_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram5_run0.bind (run row21895Orientation.signs 16 0x60b9b6a9b0a9a9b8b6a8a8b6b086a974987186719761a751a051b690a8609460))).map Grid.toRows)
private def box21895_9_gram5_run32 : Option (Grid 12) := box21895_9_gram5_run32Rows.map Grid.ofRows
private theorem box21895_9_gram5_run32_eq : (box21895_9_gram5_run0.bind (run row21895Orientation.signs 16 0x60b9b6a9b0a9a9b8b6a8a8b6b086a974987186719761a751a051b690a8609460)) = box21895_9_gram5_run32 := by decide +kernel

private theorem box21895_9_gram5_run : box21895_9_gram4_left.bind (run row21895Orientation.signs 48 0x60b9b6a9b0a9a9b8b6a8a8b6b086a974987186719761a751a051b690a8609460a640b0a6a674a754a154a0549173807398639163a7539043867263726072714261427042753281328271a051a3418231403154217321532143215021b6903210) = box21895_9_gram5_run32 :=
  run_from_eq row21895Orientation.signs 32 16 0x60b9b6a9b0a9a9b8b6a8a8b6b086a974987186719761a751a051b690a8609460a640b0a6a674a754a154a0549173807398639163a7539043867263726072714261427042753281328271a051a3418231403154217321532143215021b6903210 box21895_9_gram5_run0_eq (box21895_9_gram5_run32_eq)

def box21895_9_gram5 : Tree 12 := .close 48 0x60b9b6a9b0a9a9b8b6a8a8b6b086a974987186719761a751a051b690a8609460a640b0a6a674a754a154a0549173807398639163a7539043867263726072714261427042753281328271a051a3418231403154217321532143215021b6903210
private theorem box21895_9_gram5_checked : box21895_9_gram5.checkToFrom row21895Orientation.signs (fun _ => false) box21895_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box21895_9_gram5_run (by decide +kernel)

private def box21895_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b08484939463847263724372987182719761a05182314031732143215021b4a0b490946021303210b0a6b0867385a674a754a154a054987391738173807391639043637260728642a142714261427042a732753284328271a251a051a34185318231403154217321532143215021b69021303210))).map Grid.toRows)
private def box21895_9_gram6_run0 : Option (Grid 12) := box21895_9_gram6_run0Rows.map Grid.ofRows
private theorem box21895_9_gram6_run0_eq : (box21895_9_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b08484939463847263724372987182719761a05182314031732143215021b4a0b490946021303210b0a6b0867385a674a754a154a054987391738173807391639043637260728642a142714261427042a732753284328271a251a051a34185318231403154217321532143215021b69021303210)) = box21895_9_gram6_run0 := by decide +kernel

private def box21895_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_9_gram6_run0.bind (run row21895Orientation.signs 27 0xb0a4b08484939463847263724372987182719761a05182314031732143215021b4a0b490946021303210b0a6b0867385a674a754a154))).map Grid.toRows)
private def box21895_9_gram6_run32 : Option (Grid 12) := box21895_9_gram6_run32Rows.map Grid.ofRows
private theorem box21895_9_gram6_run32_eq : (box21895_9_gram6_run0.bind (run row21895Orientation.signs 27 0xb0a4b08484939463847263724372987182719761a05182314031732143215021b4a0b490946021303210b0a6b0867385a674a754a154)) = box21895_9_gram6_run32 := by decide +kernel

private theorem box21895_9_gram6_run : box21895_9_gram4_right.bind (run row21895Orientation.signs 59 0xb0a4b08484939463847263724372987182719761a05182314031732143215021b4a0b490946021303210b0a6b0867385a674a754a154a054987391738173807391639043637260728642a142714261427042a732753284328271a251a051a34185318231403154217321532143215021b69021303210) = box21895_9_gram6_run32 :=
  run_from_eq row21895Orientation.signs 32 27 0xb0a4b08484939463847263724372987182719761a05182314031732143215021b4a0b490946021303210b0a6b0867385a674a754a154a054987391738173807391639043637260728642a142714261427042a732753284328271a251a051a34185318231403154217321532143215021b69021303210 box21895_9_gram6_run0_eq (box21895_9_gram6_run32_eq)

def box21895_9_gram6 : Tree 12 := .close 59 0xb0a4b08484939463847263724372987182719761a05182314031732143215021b4a0b490946021303210b0a6b0867385a674a754a154a054987391738173807391639043637260728642a142714261427042a732753284328271a251a051a34185318231403154217321532143215021b69021303210
private theorem box21895_9_gram6_checked : box21895_9_gram6.checkToFrom row21895Orientation.signs (fun _ => false) box21895_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box21895_9_gram6_run (by decide +kernel)

def box21895_9_gram4 : Tree 12 := .split 34 0x9460b083807260727042813253718271b3866372813282718231403173214321213032108132823121303210b6a9213032106172a1427142543271328271432121303210 1 2 (98302039522378) box21895_9_gram5 box21895_9_gram6
private theorem box21895_9_gram4_checked : box21895_9_gram4.checkToFrom row21895Orientation.signs (fun _ => false) box21895_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21895_9_gram4_run box21895_9_gram4_left_eq box21895_9_gram4_right_eq box21895_9_gram5_checked box21895_9_gram6_checked

def box21895_9_gram0 : Tree 12 := .split 10 0x2130321070642153a04243817351325185312140 1 2 (88627071595493) box21895_9_gram1 box21895_9_gram4
private theorem box21895_9_gram0_checked : box21895_9_gram0.checkToFrom row21895Orientation.signs (fun _ => false) box21895_9_start = true :=
  Tree.checkToFrom_split_eq box21895_9_gram0_run box21895_9_gram0_left_eq box21895_9_gram0_right_eq box21895_9_gram1_checked box21895_9_gram4_checked

def box21895_9 : CoherenceTree 12 := .box box21895_9_gram0

theorem box21895_9_checked : box21895_9.withAngles row21895Pattern row21895Orientation.signs row21895Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21895Pattern) (s := row21895Orientation.signs) (cuts := row21895Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21895_9_gram0)
    box21895_9_start_eq box21895_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
