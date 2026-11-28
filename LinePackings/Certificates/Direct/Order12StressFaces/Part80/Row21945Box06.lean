module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box21945_6_start : Option (Grid 12) := box21945_6_startRows.map Grid.ofRows
private theorem box21945_6_start_eq : (some (angleStart row21945Pattern row21945Cuts (208221114021707, 208590549928640))) = box21945_6_start := by decide +kernel

private def box21945_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_start.bind (run row21945Orientation.signs 7 0x2130321070642153438153718531))).map Grid.toRows)
private def box21945_6_gram0_run0 : Option (Grid 12) := box21945_6_gram0_run0Rows.map Grid.ofRows
private theorem box21945_6_gram0_run0_eq : (box21945_6_start.bind (run row21945Orientation.signs 7 0x2130321070642153438153718531)) = box21945_6_gram0_run0 := by decide +kernel

private theorem box21945_6_gram0_run : box21945_6_start.bind (run row21945Orientation.signs 7 0x2130321070642153438153718531) = box21945_6_gram0_run0 :=
  box21945_6_gram0_run0_eq

private def box21945_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_6_gram0_run0 0 0 1 2 (86088437738243) false).map Grid.toRows)
private def box21945_6_gram0_left : Option (Grid 12) := box21945_6_gram0_leftRows.map Grid.ofRows
private theorem box21945_6_gram0_left_eq : splitChild? row21945Orientation.signs box21945_6_gram0_run0 0 0 1 2 (86088437738243) false = box21945_6_gram0_left := by decide +kernel

private def box21945_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_6_gram0_run0 0 0 1 2 (86088437738243) true).map Grid.toRows)
private def box21945_6_gram0_right : Option (Grid 12) := box21945_6_gram0_rightRows.map Grid.ofRows
private theorem box21945_6_gram0_right_eq : splitChild? row21945Orientation.signs box21945_6_gram0_run0 0 0 1 2 (86088437738243) true = box21945_6_gram0_right := by decide +kernel

private def box21945_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram0_left.bind (run row21945Orientation.signs 29 0xa5869043435140515431946071649043607265426142704254328571435140514321946021536072704254324051543143215021617254323251))).map Grid.toRows)
private def box21945_6_gram1_run0 : Option (Grid 12) := box21945_6_gram1_run0Rows.map Grid.ofRows
private theorem box21945_6_gram1_run0_eq : (box21945_6_gram0_left.bind (run row21945Orientation.signs 29 0xa5869043435140515431946071649043607265426142704254328571435140514321946021536072704254324051543143215021617254323251)) = box21945_6_gram1_run0 := by decide +kernel

private theorem box21945_6_gram1_run : box21945_6_gram0_left.bind (run row21945Orientation.signs 29 0xa5869043435140515431946071649043607265426142704254328571435140514321946021536072704254324051543143215021617254323251) = box21945_6_gram1_run0 :=
  box21945_6_gram1_run0_eq

private def box21945_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_6_gram1_run0 0 0 1 2 (70965168836693) false).map Grid.toRows)
private def box21945_6_gram1_left : Option (Grid 12) := box21945_6_gram1_leftRows.map Grid.ofRows
private theorem box21945_6_gram1_left_eq : splitChild? row21945Orientation.signs box21945_6_gram1_run0 0 0 1 2 (70965168836693) false = box21945_6_gram1_left := by decide +kernel

private def box21945_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_6_gram1_run0 0 0 1 2 (70965168836693) true).map Grid.toRows)
private def box21945_6_gram1_right : Option (Grid 12) := box21945_6_gram1_rightRows.map Grid.ofRows
private theorem box21945_6_gram1_right_eq : splitChild? row21945Orientation.signs box21945_6_gram1_run0 0 0 1 2 (70965168836693) true = box21945_6_gram1_right := by decide +kernel

private def box21945_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram1_left.bind (run row21945Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21945_6_gram2_run0 : Option (Grid 12) := box21945_6_gram2_run0Rows.map Grid.ofRows
private theorem box21945_6_gram2_run0_eq : (box21945_6_gram1_left.bind (run row21945Orientation.signs 2 0x31203251)) = box21945_6_gram2_run0 := by decide +kernel

private theorem box21945_6_gram2_run : box21945_6_gram1_left.bind (run row21945Orientation.signs 2 0x31203251) = box21945_6_gram2_run0 :=
  box21945_6_gram2_run0_eq

def box21945_6_gram2 : Tree 12 := .close 2 0x31203251
private theorem box21945_6_gram2_checked : box21945_6_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_6_gram2_run (by decide +kernel)

private def box21945_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram1_right.bind (run row21945Orientation.signs 32 0xa685867585a4659395baa5b9a9b5a94095baa5b9a586a086a9b5a054849395439043867185719460a9409510a5b9a586a086a974954390438532753284328132803298718671857182716541976094609160a9409510a086a06571649173a743904360727342634261427042803282714051542153214321502194603210))).map Grid.toRows)
private def box21945_6_gram3_run0 : Option (Grid 12) := box21945_6_gram3_run0Rows.map Grid.ofRows
private theorem box21945_6_gram3_run0_eq : (box21945_6_gram1_right.bind (run row21945Orientation.signs 32 0xa685867585a4659395baa5b9a9b5a94095baa5b9a586a086a9b5a054849395439043867185719460a9409510a5b9a586a086a974954390438532753284328132803298718671857182716541976094609160a9409510a086a06571649173a743904360727342634261427042803282714051542153214321502194603210)) = box21945_6_gram3_run0 := by decide +kernel

private def box21945_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram3_run0.bind (run row21945Orientation.signs 31 0xa685867585a4659395baa5b9a9b5a94095baa5b9a586a086a9b5a054849395439043867185719460a9409510a5b9a586a086a97495439043853275328432))).map Grid.toRows)
private def box21945_6_gram3_run32 : Option (Grid 12) := box21945_6_gram3_run32Rows.map Grid.ofRows
private theorem box21945_6_gram3_run32_eq : (box21945_6_gram3_run0.bind (run row21945Orientation.signs 31 0xa685867585a4659395baa5b9a9b5a94095baa5b9a586a086a9b5a054849395439043867185719460a9409510a5b9a586a086a97495439043853275328432)) = box21945_6_gram3_run32 := by decide +kernel

private theorem box21945_6_gram3_run : box21945_6_gram1_right.bind (run row21945Orientation.signs 63 0xa685867585a4659395baa5b9a9b5a94095baa5b9a586a086a9b5a054849395439043867185719460a9409510a5b9a586a086a974954390438532753284328132803298718671857182716541976094609160a9409510a086a06571649173a743904360727342634261427042803282714051542153214321502194603210) = box21945_6_gram3_run32 :=
  run_from_eq row21945Orientation.signs 32 31 0xa685867585a4659395baa5b9a9b5a94095baa5b9a586a086a9b5a054849395439043867185719460a9409510a5b9a586a086a974954390438532753284328132803298718671857182716541976094609160a9409510a086a06571649173a743904360727342634261427042803282714051542153214321502194603210 box21945_6_gram3_run0_eq (box21945_6_gram3_run32_eq)

def box21945_6_gram3 : Tree 12 := .close 63 0xa685867585a4659395baa5b9a9b5a94095baa5b9a586a086a9b5a054849395439043867185719460a9409510a5b9a586a086a974954390438532753284328132803298718671857182716541976094609160a9409510a086a06571649173a743904360727342634261427042803282714051542153214321502194603210
private theorem box21945_6_gram3_checked : box21945_6_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21945_6_gram3_run (by decide +kernel)

def box21945_6_gram1 : Tree 12 := .split 29 0xa5869043435140515431946071649043607265426142704254328571435140514321946021536072704254324051543143215021617254323251 1 2 (70965168836693) box21945_6_gram2 box21945_6_gram3
private theorem box21945_6_gram1_checked : box21945_6_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_6_gram1_run box21945_6_gram1_left_eq box21945_6_gram1_right_eq box21945_6_gram2_checked box21945_6_gram3_checked

private def box21945_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram0_right.bind (run row21945Orientation.signs 20 0x94607164607261427042813282714051542150212130321021303210617271425432432121303210))).map Grid.toRows)
private def box21945_6_gram4_run0 : Option (Grid 12) := box21945_6_gram4_run0Rows.map Grid.ofRows
private theorem box21945_6_gram4_run0_eq : (box21945_6_gram0_right.bind (run row21945Orientation.signs 20 0x94607164607261427042813282714051542150212130321021303210617271425432432121303210)) = box21945_6_gram4_run0 := by decide +kernel

private theorem box21945_6_gram4_run : box21945_6_gram0_right.bind (run row21945Orientation.signs 20 0x94607164607261427042813282714051542150212130321021303210617271425432432121303210) = box21945_6_gram4_run0 :=
  box21945_6_gram4_run0_eq

private def box21945_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_6_gram4_run0 0 0 1 2 (95969705495567) false).map Grid.toRows)
private def box21945_6_gram4_left : Option (Grid 12) := box21945_6_gram4_leftRows.map Grid.ofRows
private theorem box21945_6_gram4_left_eq : splitChild? row21945Orientation.signs box21945_6_gram4_run0 0 0 1 2 (95969705495567) false = box21945_6_gram4_left := by decide +kernel

private def box21945_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_6_gram4_run0 0 0 1 2 (95969705495567) true).map Grid.toRows)
private def box21945_6_gram4_right : Option (Grid 12) := box21945_6_gram4_rightRows.map Grid.ofRows
private theorem box21945_6_gram4_right_eq : splitChild? row21945Orientation.signs box21945_6_gram4_run0 0 0 1 2 (95969705495567) true = box21945_6_gram4_right := by decide +kernel

private def box21945_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram4_left.bind (run row21945Orientation.signs 32 0x95baa5b9a586a9b5a974954386719571857165719760a5609460a640a086a7847164917380739043607265427342614270427532843281328671827140518231542173215321432150213210))).map Grid.toRows)
private def box21945_6_gram5_run0 : Option (Grid 12) := box21945_6_gram5_run0Rows.map Grid.ofRows
private theorem box21945_6_gram5_run0_eq : (box21945_6_gram4_left.bind (run row21945Orientation.signs 32 0x95baa5b9a586a9b5a974954386719571857165719760a5609460a640a086a7847164917380739043607265427342614270427532843281328671827140518231542173215321432150213210)) = box21945_6_gram5_run0 := by decide +kernel

private def box21945_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram5_run0.bind (run row21945Orientation.signs 6 0x95baa5b9a586a9b5a9749543))).map Grid.toRows)
private def box21945_6_gram5_run32 : Option (Grid 12) := box21945_6_gram5_run32Rows.map Grid.ofRows
private theorem box21945_6_gram5_run32_eq : (box21945_6_gram5_run0.bind (run row21945Orientation.signs 6 0x95baa5b9a586a9b5a9749543)) = box21945_6_gram5_run32 := by decide +kernel

private theorem box21945_6_gram5_run : box21945_6_gram4_left.bind (run row21945Orientation.signs 38 0x95baa5b9a586a9b5a974954386719571857165719760a5609460a640a086a7847164917380739043607265427342614270427532843281328671827140518231542173215321432150213210) = box21945_6_gram5_run32 :=
  run_from_eq row21945Orientation.signs 32 6 0x95baa5b9a586a9b5a974954386719571857165719760a5609460a640a086a7847164917380739043607265427342614270427532843281328671827140518231542173215321432150213210 box21945_6_gram5_run0_eq (box21945_6_gram5_run32_eq)

def box21945_6_gram5 : Tree 12 := .close 38 0x95baa5b9a586a9b5a974954386719571857165719760a5609460a640a086a7847164917380739043607265427342614270427532843281328671827140518231542173215321432150213210
private theorem box21945_6_gram5_checked : box21945_6_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21945_6_gram5_run (by decide +kernel)

private def box21945_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram4_right.bind (run row21945Orientation.signs 32 0xa9b5a974a764a7549573976173215321a5609460a640321095baa5b9a586a086a9b573858675a974a574a57395738573917380739163a743904365726542a34273426342714261427532853140315421732153214321502121303210))).map Grid.toRows)
private def box21945_6_gram6_run0 : Option (Grid 12) := box21945_6_gram6_run0Rows.map Grid.ofRows
private theorem box21945_6_gram6_run0_eq : (box21945_6_gram4_right.bind (run row21945Orientation.signs 32 0xa9b5a974a764a7549573976173215321a5609460a640321095baa5b9a586a086a9b573858675a974a574a57395738573917380739163a743904365726542a34273426342714261427532853140315421732153214321502121303210)) = box21945_6_gram6_run0 := by decide +kernel

private def box21945_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_6_gram6_run0.bind (run row21945Orientation.signs 14 0xa9b5a974a764a7549573976173215321a5609460a640321095baa5b9))).map Grid.toRows)
private def box21945_6_gram6_run32 : Option (Grid 12) := box21945_6_gram6_run32Rows.map Grid.ofRows
private theorem box21945_6_gram6_run32_eq : (box21945_6_gram6_run0.bind (run row21945Orientation.signs 14 0xa9b5a974a764a7549573976173215321a5609460a640321095baa5b9)) = box21945_6_gram6_run32 := by decide +kernel

private theorem box21945_6_gram6_run : box21945_6_gram4_right.bind (run row21945Orientation.signs 46 0xa9b5a974a764a7549573976173215321a5609460a640321095baa5b9a586a086a9b573858675a974a574a57395738573917380739163a743904365726542a34273426342714261427532853140315421732153214321502121303210) = box21945_6_gram6_run32 :=
  run_from_eq row21945Orientation.signs 32 14 0xa9b5a974a764a7549573976173215321a5609460a640321095baa5b9a586a086a9b573858675a974a574a57395738573917380739163a743904365726542a34273426342714261427532853140315421732153214321502121303210 box21945_6_gram6_run0_eq (box21945_6_gram6_run32_eq)

def box21945_6_gram6 : Tree 12 := .close 46 0xa9b5a974a764a7549573976173215321a5609460a640321095baa5b9a586a086a9b573858675a974a574a57395738573917380739163a743904365726542a34273426342714261427532853140315421732153214321502121303210
private theorem box21945_6_gram6_checked : box21945_6_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box21945_6_gram6_run (by decide +kernel)

def box21945_6_gram4 : Tree 12 := .split 20 0x94607164607261427042813282714051542150212130321021303210617271425432432121303210 1 2 (95969705495567) box21945_6_gram5 box21945_6_gram6
private theorem box21945_6_gram4_checked : box21945_6_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_6_gram4_run box21945_6_gram4_left_eq box21945_6_gram4_right_eq box21945_6_gram5_checked box21945_6_gram6_checked

def box21945_6_gram0 : Tree 12 := .split 7 0x2130321070642153438153718531 1 2 (86088437738243) box21945_6_gram1 box21945_6_gram4
private theorem box21945_6_gram0_checked : box21945_6_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_6_start = true :=
  Tree.checkToFrom_split_eq box21945_6_gram0_run box21945_6_gram0_left_eq box21945_6_gram0_right_eq box21945_6_gram1_checked box21945_6_gram4_checked

def box21945_6 : CoherenceTree 12 := .box box21945_6_gram0

theorem box21945_6_checked : box21945_6.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21945_6_gram0)
    box21945_6_start_eq box21945_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
