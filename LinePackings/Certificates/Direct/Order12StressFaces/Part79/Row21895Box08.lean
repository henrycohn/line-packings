module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21895 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21895_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21895Pattern row21895Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box21895_8_start : Option (Grid 12) := box21895_8_startRows.map Grid.ofRows
private theorem box21895_8_start_eq : (some (angleStart row21895Pattern row21895Cuts (208959985835573, 209329421742506))) = box21895_8_start := by decide +kernel

private def box21895_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_start.bind (run row21895Orientation.signs 8 0x21303210215370644381325185312130))).map Grid.toRows)
private def box21895_8_gram0_run0 : Option (Grid 12) := box21895_8_gram0_run0Rows.map Grid.ofRows
private theorem box21895_8_gram0_run0_eq : (box21895_8_start.bind (run row21895Orientation.signs 8 0x21303210215370644381325185312130)) = box21895_8_gram0_run0 := by decide +kernel

private theorem box21895_8_gram0_run : box21895_8_start.bind (run row21895Orientation.signs 8 0x21303210215370644381325185312130) = box21895_8_gram0_run0 :=
  box21895_8_gram0_run0_eq

private def box21895_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_8_gram0_run0 0 0 1 2 (87770976276714) false).map Grid.toRows)
private def box21895_8_gram0_left : Option (Grid 12) := box21895_8_gram0_leftRows.map Grid.ofRows
private theorem box21895_8_gram0_left_eq : splitChild? row21895Orientation.signs box21895_8_gram0_run0 0 0 1 2 (87770976276714) false = box21895_8_gram0_left := by decide +kernel

private def box21895_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_8_gram0_run0 0 0 1 2 (87770976276714) true).map Grid.toRows)
private def box21895_8_gram0_right : Option (Grid 12) := box21895_8_gram0_rightRows.map Grid.ofRows
private theorem box21895_8_gram0_right_eq : splitChild? row21895Orientation.signs box21895_8_gram0_run0 0 0 1 2 (87770976276714) true = box21895_8_gram0_right := by decide +kernel

private def box21895_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram0_left.bind (run row21895Orientation.signs 32 0xb3867164b6a99043637260727342614270429460a94090434351a05140514321946021536072a142704254324351405154325431532143215021215361723251))).map Grid.toRows)
private def box21895_8_gram1_run0 : Option (Grid 12) := box21895_8_gram1_run0Rows.map Grid.ofRows
private theorem box21895_8_gram1_run0_eq : (box21895_8_gram0_left.bind (run row21895Orientation.signs 32 0xb3867164b6a99043637260727342614270429460a94090434351a05140514321946021536072a142704254324351405154325431532143215021215361723251)) = box21895_8_gram1_run0 := by decide +kernel

private theorem box21895_8_gram1_run : box21895_8_gram0_left.bind (run row21895Orientation.signs 32 0xb3867164b6a99043637260727342614270429460a94090434351a05140514321946021536072a142704254324351405154325431532143215021215361723251) = box21895_8_gram1_run0 :=
  box21895_8_gram1_run0_eq

private def box21895_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_8_gram1_run0 0 0 1 2 (72778510400112) false).map Grid.toRows)
private def box21895_8_gram1_left : Option (Grid 12) := box21895_8_gram1_leftRows.map Grid.ofRows
private theorem box21895_8_gram1_left_eq : splitChild? row21895Orientation.signs box21895_8_gram1_run0 0 0 1 2 (72778510400112) false = box21895_8_gram1_left := by decide +kernel

private def box21895_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_8_gram1_run0 0 0 1 2 (72778510400112) true).map Grid.toRows)
private def box21895_8_gram1_right : Option (Grid 12) := box21895_8_gram1_rightRows.map Grid.ofRows
private theorem box21895_8_gram1_right_eq : splitChild? row21895Orientation.signs box21895_8_gram1_run0 0 0 1 2 (72778510400112) true = box21895_8_gram1_right := by decide +kernel

private def box21895_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram1_left.bind (run row21895Orientation.signs 4 0x4210403232514321))).map Grid.toRows)
private def box21895_8_gram2_run0 : Option (Grid 12) := box21895_8_gram2_run0Rows.map Grid.ofRows
private theorem box21895_8_gram2_run0_eq : (box21895_8_gram1_left.bind (run row21895Orientation.signs 4 0x4210403232514321)) = box21895_8_gram2_run0 := by decide +kernel

private theorem box21895_8_gram2_run : box21895_8_gram1_left.bind (run row21895Orientation.signs 4 0x4210403232514321) = box21895_8_gram2_run0 :=
  box21895_8_gram2_run0_eq

def box21895_8_gram2 : Tree 12 := .close 4 0x4210403232514321
private theorem box21895_8_gram2_checked : box21895_8_gram2.checkToFrom row21895Orientation.signs (fun _ => false) box21895_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box21895_8_gram2_run (by decide +kernel)

private def box21895_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram1_right.bind (run row21895Orientation.signs 32 0x54bab586b690b490b0a6b086b065b5a4b58386718571b690b4909460a640b065b583b083904385327532813285718271a051b6909460b386b0867164a154b08390436072654273426342a142614270428132803282714051542153214321502194603210))).map Grid.toRows)
private def box21895_8_gram3_run0 : Option (Grid 12) := box21895_8_gram3_run0Rows.map Grid.ofRows
private theorem box21895_8_gram3_run0_eq : (box21895_8_gram1_right.bind (run row21895Orientation.signs 32 0x54bab586b690b490b0a6b086b065b5a4b58386718571b690b4909460a640b065b583b083904385327532813285718271a051b6909460b386b0867164a154b08390436072654273426342a142614270428132803282714051542153214321502194603210)) = box21895_8_gram3_run0 := by decide +kernel

private def box21895_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram3_run0.bind (run row21895Orientation.signs 18 0x54bab586b690b490b0a6b086b065b5a4b58386718571b690b4909460a640b065b583b083))).map Grid.toRows)
private def box21895_8_gram3_run32 : Option (Grid 12) := box21895_8_gram3_run32Rows.map Grid.ofRows
private theorem box21895_8_gram3_run32_eq : (box21895_8_gram3_run0.bind (run row21895Orientation.signs 18 0x54bab586b690b490b0a6b086b065b5a4b58386718571b690b4909460a640b065b583b083)) = box21895_8_gram3_run32 := by decide +kernel

private theorem box21895_8_gram3_run : box21895_8_gram1_right.bind (run row21895Orientation.signs 50 0x54bab586b690b490b0a6b086b065b5a4b58386718571b690b4909460a640b065b583b083904385327532813285718271a051b6909460b386b0867164a154b08390436072654273426342a142614270428132803282714051542153214321502194603210) = box21895_8_gram3_run32 :=
  run_from_eq row21895Orientation.signs 32 18 0x54bab586b690b490b0a6b086b065b5a4b58386718571b690b4909460a640b065b583b083904385327532813285718271a051b6909460b386b0867164a154b08390436072654273426342a142614270428132803282714051542153214321502194603210 box21895_8_gram3_run0_eq (box21895_8_gram3_run32_eq)

def box21895_8_gram3 : Tree 12 := .close 50 0x54bab586b690b490b0a6b086b065b5a4b58386718571b690b4909460a640b065b583b083904385327532813285718271a051b6909460b386b0867164a154b08390436072654273426342a142614270428132803282714051542153214321502194603210
private theorem box21895_8_gram3_checked : box21895_8_gram3.checkToFrom row21895Orientation.signs (fun _ => false) box21895_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box21895_8_gram3_run (by decide +kernel)

def box21895_8_gram1 : Tree 12 := .split 32 0xb3867164b6a99043637260727342614270429460a94090434351a05140514321946021536072a142704254324351405154325431532143215021215361723251 1 2 (72778510400112) box21895_8_gram2 box21895_8_gram3
private theorem box21895_8_gram1_checked : box21895_8_gram1.checkToFrom row21895Orientation.signs (fun _ => false) box21895_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21895_8_gram1_run box21895_8_gram1_left_eq box21895_8_gram1_right_eq box21895_8_gram2_checked box21895_8_gram3_checked

private def box21895_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram0_right.bind (run row21895Orientation.signs 32 0x21303210b08391739163807271426142704282714031432194602130b386637260727042813282314031732143213210b6a9213032106172a1427142543271328271432121303210))).map Grid.toRows)
private def box21895_8_gram4_run0 : Option (Grid 12) := box21895_8_gram4_run0Rows.map Grid.ofRows
private theorem box21895_8_gram4_run0_eq : (box21895_8_gram0_right.bind (run row21895Orientation.signs 32 0x21303210b08391739163807271426142704282714031432194602130b386637260727042813282314031732143213210b6a9213032106172a1427142543271328271432121303210)) = box21895_8_gram4_run0 := by decide +kernel

private def box21895_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram4_run0.bind (run row21895Orientation.signs 4 0x21303210b0839173))).map Grid.toRows)
private def box21895_8_gram4_run32 : Option (Grid 12) := box21895_8_gram4_run32Rows.map Grid.ofRows
private theorem box21895_8_gram4_run32_eq : (box21895_8_gram4_run0.bind (run row21895Orientation.signs 4 0x21303210b0839173)) = box21895_8_gram4_run32 := by decide +kernel

private theorem box21895_8_gram4_run : box21895_8_gram0_right.bind (run row21895Orientation.signs 36 0x21303210b08391739163807271426142704282714031432194602130b386637260727042813282314031732143213210b6a9213032106172a1427142543271328271432121303210) = box21895_8_gram4_run32 :=
  run_from_eq row21895Orientation.signs 32 4 0x21303210b08391739163807271426142704282714031432194602130b386637260727042813282314031732143213210b6a9213032106172a1427142543271328271432121303210 box21895_8_gram4_run0_eq (box21895_8_gram4_run32_eq)

private def box21895_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_8_gram4_run32 0 0 1 2 (97519917449560) false).map Grid.toRows)
private def box21895_8_gram4_left : Option (Grid 12) := box21895_8_gram4_leftRows.map Grid.ofRows
private theorem box21895_8_gram4_left_eq : splitChild? row21895Orientation.signs box21895_8_gram4_run32 0 0 1 2 (97519917449560) false = box21895_8_gram4_left := by decide +kernel

private def box21895_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_8_gram4_run32 0 0 1 2 (97519917449560) true).map Grid.toRows)
private def box21895_8_gram4_right : Option (Grid 12) := box21895_8_gram4_rightRows.map Grid.ofRows
private theorem box21895_8_gram4_right_eq : splitChild? row21895Orientation.signs box21895_8_gram4_run32 0 0 1 2 (97519917449560) true = box21895_8_gram4_right := by decide +kernel

private def box21895_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram4_left.bind (run row21895Orientation.signs 32 0xb096b086b685b5a4b0a4b583867185716571a051b4a0b690b4909460a154a054b0838073904371426142704275328132a05182315421732153214321502140213210))).map Grid.toRows)
private def box21895_8_gram5_run0 : Option (Grid 12) := box21895_8_gram5_run0Rows.map Grid.ofRows
private theorem box21895_8_gram5_run0_eq : (box21895_8_gram4_left.bind (run row21895Orientation.signs 32 0xb096b086b685b5a4b0a4b583867185716571a051b4a0b690b4909460a154a054b0838073904371426142704275328132a05182315421732153214321502140213210)) = box21895_8_gram5_run0 := by decide +kernel

private def box21895_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram5_run0.bind (run row21895Orientation.signs 1 0xb096))).map Grid.toRows)
private def box21895_8_gram5_run32 : Option (Grid 12) := box21895_8_gram5_run32Rows.map Grid.ofRows
private theorem box21895_8_gram5_run32_eq : (box21895_8_gram5_run0.bind (run row21895Orientation.signs 1 0xb096)) = box21895_8_gram5_run32 := by decide +kernel

private theorem box21895_8_gram5_run : box21895_8_gram4_left.bind (run row21895Orientation.signs 33 0xb096b086b685b5a4b0a4b583867185716571a051b4a0b690b4909460a154a054b0838073904371426142704275328132a05182315421732153214321502140213210) = box21895_8_gram5_run32 :=
  run_from_eq row21895Orientation.signs 32 1 0xb096b086b685b5a4b0a4b583867185716571a051b4a0b690b4909460a154a054b0838073904371426142704275328132a05182315421732153214321502140213210 box21895_8_gram5_run0_eq (box21895_8_gram5_run32_eq)

def box21895_8_gram5 : Tree 12 := .close 33 0xb096b086b685b5a4b0a4b583867185716571a051b4a0b690b4909460a154a054b0838073904371426142704275328132a05182315421732153214321502140213210
private theorem box21895_8_gram5_checked : box21895_8_gram5.checkToFrom row21895Orientation.signs (fun _ => false) box21895_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box21895_8_gram5_run (by decide +kernel)

private def box21895_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b08484938472987182719761a0518231403143215021b4a0b49094602130321098baa8b9b0a6b086a974a674a854a754a154a054917380739863946391639043847263726072a142714261427042a732853275328432813298718271a251a051a3418231403154217321532143215021b69021303210))).map Grid.toRows)
private def box21895_8_gram6_run0 : Option (Grid 12) := box21895_8_gram6_run0Rows.map Grid.ofRows
private theorem box21895_8_gram6_run0_eq : (box21895_8_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b08484938472987182719761a0518231403143215021b4a0b49094602130321098baa8b9b0a6b086a974a674a854a754a154a054917380739863946391639043847263726072a142714261427042a732853275328432813298718271a251a051a3418231403154217321532143215021b69021303210)) = box21895_8_gram6_run0 := by decide +kernel

private def box21895_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_8_gram6_run0.bind (run row21895Orientation.signs 28 0xb0a4b08484938472987182719761a0518231403143215021b4a0b49094602130321098baa8b9b0a6b086a974a674a854a754a154a0549173))).map Grid.toRows)
private def box21895_8_gram6_run32 : Option (Grid 12) := box21895_8_gram6_run32Rows.map Grid.ofRows
private theorem box21895_8_gram6_run32_eq : (box21895_8_gram6_run0.bind (run row21895Orientation.signs 28 0xb0a4b08484938472987182719761a0518231403143215021b4a0b49094602130321098baa8b9b0a6b086a974a674a854a754a154a0549173)) = box21895_8_gram6_run32 := by decide +kernel

private theorem box21895_8_gram6_run : box21895_8_gram4_right.bind (run row21895Orientation.signs 60 0xb0a4b08484938472987182719761a0518231403143215021b4a0b49094602130321098baa8b9b0a6b086a974a674a854a754a154a054917380739863946391639043847263726072a142714261427042a732853275328432813298718271a251a051a3418231403154217321532143215021b69021303210) = box21895_8_gram6_run32 :=
  run_from_eq row21895Orientation.signs 32 28 0xb0a4b08484938472987182719761a0518231403143215021b4a0b49094602130321098baa8b9b0a6b086a974a674a854a754a154a054917380739863946391639043847263726072a142714261427042a732853275328432813298718271a251a051a3418231403154217321532143215021b69021303210 box21895_8_gram6_run0_eq (box21895_8_gram6_run32_eq)

def box21895_8_gram6 : Tree 12 := .close 60 0xb0a4b08484938472987182719761a0518231403143215021b4a0b49094602130321098baa8b9b0a6b086a974a674a854a754a154a054917380739863946391639043847263726072a142714261427042a732853275328432813298718271a251a051a3418231403154217321532143215021b69021303210
private theorem box21895_8_gram6_checked : box21895_8_gram6.checkToFrom row21895Orientation.signs (fun _ => false) box21895_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box21895_8_gram6_run (by decide +kernel)

def box21895_8_gram4 : Tree 12 := .split 36 0x21303210b08391739163807271426142704282714031432194602130b386637260727042813282314031732143213210b6a9213032106172a1427142543271328271432121303210 1 2 (97519917449560) box21895_8_gram5 box21895_8_gram6
private theorem box21895_8_gram4_checked : box21895_8_gram4.checkToFrom row21895Orientation.signs (fun _ => false) box21895_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21895_8_gram4_run box21895_8_gram4_left_eq box21895_8_gram4_right_eq box21895_8_gram5_checked box21895_8_gram6_checked

def box21895_8_gram0 : Tree 12 := .split 8 0x21303210215370644381325185312130 1 2 (87770976276714) box21895_8_gram1 box21895_8_gram4
private theorem box21895_8_gram0_checked : box21895_8_gram0.checkToFrom row21895Orientation.signs (fun _ => false) box21895_8_start = true :=
  Tree.checkToFrom_split_eq box21895_8_gram0_run box21895_8_gram0_left_eq box21895_8_gram0_right_eq box21895_8_gram1_checked box21895_8_gram4_checked

def box21895_8 : CoherenceTree 12 := .box box21895_8_gram0

theorem box21895_8_checked : box21895_8.withAngles row21895Pattern row21895Orientation.signs row21895Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21895Pattern) (s := row21895Orientation.signs) (cuts := row21895Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21895_8_gram0)
    box21895_8_start_eq box21895_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
