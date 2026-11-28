module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box25292_2_start : Option (Grid 12) := box25292_2_startRows.map Grid.ofRows
private theorem box25292_2_start_eq : (some (angleStart row25292Pattern row25292Cuts (204526754952379, 204896190859312))) = box25292_2_start := by decide +kernel

private def box25292_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_start.bind (run row25292Orientation.signs 32 0x61749864748387618261762121806174748380738261872176212180964061747483807382618721762121806174607474838073826187217621218061747483807387618261762121806174748380738721762121808261218061748261762121806174924382617621428021808261213032103271213032109053904332712160))).map Grid.toRows)
private def box25292_2_gram0_run0 : Option (Grid 12) := box25292_2_gram0_run0Rows.map Grid.ofRows
private theorem box25292_2_gram0_run0_eq : (box25292_2_start.bind (run row25292Orientation.signs 32 0x61749864748387618261762121806174748380738261872176212180964061747483807382618721762121806174607474838073826187217621218061747483807387618261762121806174748380738721762121808261218061748261762121806174924382617621428021808261213032103271213032109053904332712160)) = box25292_2_gram0_run0 := by decide +kernel

private def box25292_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram0_run0.bind (run row25292Orientation.signs 32 0x617498647483876182617621218061747483807382618721762121809640617474838073826187217621218061746074748380738261872176212180617474838073))).map Grid.toRows)
private def box25292_2_gram0_run32 : Option (Grid 12) := box25292_2_gram0_run32Rows.map Grid.ofRows
private theorem box25292_2_gram0_run32_eq : (box25292_2_gram0_run0.bind (run row25292Orientation.signs 32 0x617498647483876182617621218061747483807382618721762121809640617474838073826187217621218061746074748380738261872176212180617474838073)) = box25292_2_gram0_run32 := by decide +kernel

private def box25292_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram0_run32.bind (run row25292Orientation.signs 1 0x6174))).map Grid.toRows)
private def box25292_2_gram0_run64 : Option (Grid 12) := box25292_2_gram0_run64Rows.map Grid.ofRows
private theorem box25292_2_gram0_run64_eq : (box25292_2_gram0_run32.bind (run row25292Orientation.signs 1 0x6174)) = box25292_2_gram0_run64 := by decide +kernel

private theorem box25292_2_gram0_run : box25292_2_start.bind (run row25292Orientation.signs 65 0x61749864748387618261762121806174748380738261872176212180964061747483807382618721762121806174607474838073826187217621218061747483807387618261762121806174748380738721762121808261218061748261762121806174924382617621428021808261213032103271213032109053904332712160) = box25292_2_gram0_run64 :=
  run_from_eq row25292Orientation.signs 32 33 0x61749864748387618261762121806174748380738261872176212180964061747483807382618721762121806174607474838073826187217621218061747483807387618261762121806174748380738721762121808261218061748261762121806174924382617621428021808261213032103271213032109053904332712160 box25292_2_gram0_run0_eq (run_from_eq row25292Orientation.signs 32 1 0x617498647483876182617621218061747483807382618721762121809640617474838073826187217621218061746074748380738261872176212180617474838073 box25292_2_gram0_run32_eq (box25292_2_gram0_run64_eq))

private def box25292_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_2_gram0_run64 0 0 0 9 (-61885354103853) false).map Grid.toRows)
private def box25292_2_gram0_left : Option (Grid 12) := box25292_2_gram0_leftRows.map Grid.ofRows
private theorem box25292_2_gram0_left_eq : splitChild? row25292Orientation.signs box25292_2_gram0_run64 0 0 0 9 (-61885354103853) false = box25292_2_gram0_left := by decide +kernel

private def box25292_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_2_gram0_run64 0 0 0 9 (-61885354103853) true).map Grid.toRows)
private def box25292_2_gram0_right : Option (Grid 12) := box25292_2_gram0_rightRows.map Grid.ofRows
private theorem box25292_2_gram0_right_eq : splitChild? row25292Orientation.signs box25292_2_gram0_run64 0 0 0 9 (-61885354103853) true = box25292_2_gram0_right := by decide +kernel

private def box25292_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram0_left.bind (run row25292Orientation.signs 32 0x962060747064748360929062964260424231872176218490329092802180984096409340982042766074748380739082703292813271986187618261762121809840964091403210))).map Grid.toRows)
private def box25292_2_gram1_run0 : Option (Grid 12) := box25292_2_gram1_run0Rows.map Grid.ofRows
private theorem box25292_2_gram1_run0_eq : (box25292_2_gram0_left.bind (run row25292Orientation.signs 32 0x962060747064748360929062964260424231872176218490329092802180984096409340982042766074748380739082703292813271986187618261762121809840964091403210)) = box25292_2_gram1_run0 := by decide +kernel

private def box25292_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram1_run0.bind (run row25292Orientation.signs 4 0x9620607470647483))).map Grid.toRows)
private def box25292_2_gram1_run32 : Option (Grid 12) := box25292_2_gram1_run32Rows.map Grid.ofRows
private theorem box25292_2_gram1_run32_eq : (box25292_2_gram1_run0.bind (run row25292Orientation.signs 4 0x9620607470647483)) = box25292_2_gram1_run32 := by decide +kernel

private theorem box25292_2_gram1_run : box25292_2_gram0_left.bind (run row25292Orientation.signs 36 0x962060747064748360929062964260424231872176218490329092802180984096409340982042766074748380739082703292813271986187618261762121809840964091403210) = box25292_2_gram1_run32 :=
  run_from_eq row25292Orientation.signs 32 4 0x962060747064748360929062964260424231872176218490329092802180984096409340982042766074748380739082703292813271986187618261762121809840964091403210 box25292_2_gram1_run0_eq (box25292_2_gram1_run32_eq)

def box25292_2_gram1 : Tree 12 := .close 36 0x962060747064748360929062964260424231872176218490329092802180984096409340982042766074748380739082703292813271986187618261762121809840964091403210
private theorem box25292_2_gram1_checked : box25292_2_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box25292_2_gram1_run (by decide +kernel)

private theorem box25292_2_gram2_run : box25292_2_gram0_right.bind (run row25292Orientation.signs 0 0x0) = box25292_2_gram0_right :=
  run_from_zero row25292Orientation.signs 0 box25292_2_gram0_right

private def box25292_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_2_gram0_right 0 0 0 9 (-19235566308813) false).map Grid.toRows)
private def box25292_2_gram2_left : Option (Grid 12) := box25292_2_gram2_leftRows.map Grid.ofRows
private theorem box25292_2_gram2_left_eq : splitChild? row25292Orientation.signs box25292_2_gram0_right 0 0 0 9 (-19235566308813) false = box25292_2_gram2_left := by decide +kernel

private def box25292_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_2_gram0_right 0 0 0 9 (-19235566308813) true).map Grid.toRows)
private def box25292_2_gram2_right : Option (Grid 12) := box25292_2_gram2_rightRows.map Grid.ofRows
private theorem box25292_2_gram2_right_eq : splitChild? row25292Orientation.signs box25292_2_gram0_right 0 0 0 9 (-19235566308813) true = box25292_2_gram2_right := by decide +kernel

private def box25292_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram2_left.bind (run row25292Orientation.signs 20 0x423196405210321042766082b07292802180b274b093509380738761826142312180984093403210))).map Grid.toRows)
private def box25292_2_gram3_run0 : Option (Grid 12) := box25292_2_gram3_run0Rows.map Grid.ofRows
private theorem box25292_2_gram3_run0_eq : (box25292_2_gram2_left.bind (run row25292Orientation.signs 20 0x423196405210321042766082b07292802180b274b093509380738761826142312180984093403210)) = box25292_2_gram3_run0 := by decide +kernel

private theorem box25292_2_gram3_run : box25292_2_gram2_left.bind (run row25292Orientation.signs 20 0x423196405210321042766082b07292802180b274b093509380738761826142312180984093403210) = box25292_2_gram3_run0 :=
  box25292_2_gram3_run0_eq

private def box25292_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_2_gram3_run0 0 0 2 4 (-101876884473116) false).map Grid.toRows)
private def box25292_2_gram3_left : Option (Grid 12) := box25292_2_gram3_leftRows.map Grid.ofRows
private theorem box25292_2_gram3_left_eq : splitChild? row25292Orientation.signs box25292_2_gram3_run0 0 0 2 4 (-101876884473116) false = box25292_2_gram3_left := by decide +kernel

private def box25292_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_2_gram3_run0 0 0 2 4 (-101876884473116) true).map Grid.toRows)
private def box25292_2_gram3_right : Option (Grid 12) := box25292_2_gram3_rightRows.map Grid.ofRows
private theorem box25292_2_gram3_right_eq : splitChild? row25292Orientation.signs box25292_2_gram3_run0 0 0 2 4 (-101876884473116) true = box25292_2_gram3_right := by decide +kernel

private def box25292_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram3_left.bind (run row25292Orientation.signs 32 0xa25152a8a2b7a176a681a281a761a2618261a1856174a68176218521a28021303210a1856174529380738132a0818761826176218521324092305230213032104276a185b2746174529374628261762132402140))).map Grid.toRows)
private def box25292_2_gram4_run0 : Option (Grid 12) := box25292_2_gram4_run0Rows.map Grid.ofRows
private theorem box25292_2_gram4_run0_eq : (box25292_2_gram3_left.bind (run row25292Orientation.signs 32 0xa25152a8a2b7a176a681a281a761a2618261a1856174a68176218521a28021303210a1856174529380738132a0818761826176218521324092305230213032104276a185b2746174529374628261762132402140)) = box25292_2_gram4_run0 := by decide +kernel

private def box25292_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram4_run0.bind (run row25292Orientation.signs 10 0xa25152a8a2b7a176a681a281a761a2618261a185))).map Grid.toRows)
private def box25292_2_gram4_run32 : Option (Grid 12) := box25292_2_gram4_run32Rows.map Grid.ofRows
private theorem box25292_2_gram4_run32_eq : (box25292_2_gram4_run0.bind (run row25292Orientation.signs 10 0xa25152a8a2b7a176a681a281a761a2618261a185)) = box25292_2_gram4_run32 := by decide +kernel

private theorem box25292_2_gram4_run : box25292_2_gram3_left.bind (run row25292Orientation.signs 42 0xa25152a8a2b7a176a681a281a761a2618261a1856174a68176218521a28021303210a1856174529380738132a0818761826176218521324092305230213032104276a185b2746174529374628261762132402140) = box25292_2_gram4_run32 :=
  run_from_eq row25292Orientation.signs 32 10 0xa25152a8a2b7a176a681a281a761a2618261a1856174a68176218521a28021303210a1856174529380738132a0818761826176218521324092305230213032104276a185b2746174529374628261762132402140 box25292_2_gram4_run0_eq (box25292_2_gram4_run32_eq)

def box25292_2_gram4 : Tree 12 := .close 42 0xa25152a8a2b7a176a681a281a761a2618261a1856174a68176218521a28021303210a1856174529380738132a0818761826176218521324092305230213032104276a185b2746174529374628261762132402140
private theorem box25292_2_gram4_checked : box25292_2_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box25292_2_gram4_run (by decide +kernel)

private def box25292_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram3_right.bind (run row25292Orientation.signs 17 0x74b9b476b69497647483b6827682846296428732b890428098409240824032408420))).map Grid.toRows)
private def box25292_2_gram5_run0 : Option (Grid 12) := box25292_2_gram5_run0Rows.map Grid.ofRows
private theorem box25292_2_gram5_run0_eq : (box25292_2_gram3_right.bind (run row25292Orientation.signs 17 0x74b9b476b69497647483b6827682846296428732b890428098409240824032408420)) = box25292_2_gram5_run0 := by decide +kernel

private theorem box25292_2_gram5_run : box25292_2_gram3_right.bind (run row25292Orientation.signs 17 0x74b9b476b69497647483b6827682846296428732b890428098409240824032408420) = box25292_2_gram5_run0 :=
  box25292_2_gram5_run0_eq

def box25292_2_gram5 : Tree 12 := .close 17 0x74b9b476b69497647483b6827682846296428732b890428098409240824032408420
private theorem box25292_2_gram5_checked : box25292_2_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_2_gram5_run (by decide +kernel)

def box25292_2_gram3 : Tree 12 := .split 20 0x423196405210321042766082b07292802180b274b093509380738761826142312180984093403210 2 4 (-101876884473116) box25292_2_gram4 box25292_2_gram5
private theorem box25292_2_gram3_checked : box25292_2_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box25292_2_gram3_run box25292_2_gram3_left_eq box25292_2_gram3_right_eq box25292_2_gram4_checked box25292_2_gram5_checked

private def box25292_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_2_gram2_right.bind (run row25292Orientation.signs 20 0xa281a271a7618261a2b7a195b274a761a980a681a081a051a1855093854354919840934091409130))).map Grid.toRows)
private def box25292_2_gram6_run0 : Option (Grid 12) := box25292_2_gram6_run0Rows.map Grid.ofRows
private theorem box25292_2_gram6_run0_eq : (box25292_2_gram2_right.bind (run row25292Orientation.signs 20 0xa281a271a7618261a2b7a195b274a761a980a681a081a051a1855093854354919840934091409130)) = box25292_2_gram6_run0 := by decide +kernel

private theorem box25292_2_gram6_run : box25292_2_gram2_right.bind (run row25292Orientation.signs 20 0xa281a271a7618261a2b7a195b274a761a980a681a081a051a1855093854354919840934091409130) = box25292_2_gram6_run0 :=
  box25292_2_gram6_run0_eq

def box25292_2_gram6 : Tree 12 := .close 20 0xa281a271a7618261a2b7a195b274a761a980a681a081a051a1855093854354919840934091409130
private theorem box25292_2_gram6_checked : box25292_2_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box25292_2_gram6_run (by decide +kernel)

def box25292_2_gram2 : Tree 12 := .split 0 0x0 0 9 (-19235566308813) box25292_2_gram3 box25292_2_gram6
private theorem box25292_2_gram2_checked : box25292_2_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_2_gram2_run box25292_2_gram2_left_eq box25292_2_gram2_right_eq box25292_2_gram3_checked box25292_2_gram6_checked

def box25292_2_gram0 : Tree 12 := .split 65 0x61749864748387618261762121806174748380738261872176212180964061747483807382618721762121806174607474838073826187217621218061747483807387618261762121806174748380738721762121808261218061748261762121806174924382617621428021808261213032103271213032109053904332712160 0 9 (-61885354103853) box25292_2_gram1 box25292_2_gram2
private theorem box25292_2_gram0_checked : box25292_2_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_2_start = true :=
  Tree.checkToFrom_split_eq box25292_2_gram0_run box25292_2_gram0_left_eq box25292_2_gram0_right_eq box25292_2_gram1_checked box25292_2_gram2_checked

def box25292_2 : CoherenceTree 12 := .box box25292_2_gram0

theorem box25292_2_checked : box25292_2.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box25292_2_gram0)
    box25292_2_start_eq box25292_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
