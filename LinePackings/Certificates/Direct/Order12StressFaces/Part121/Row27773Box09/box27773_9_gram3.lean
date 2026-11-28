module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

/-! # Gram checks for row 27773 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram2_left.bind (run row27773Orientation.signs 30 0x9053a781a475b2647154a0836372a35275328032a2714231403173214350325021509540a2657154764275324351a051732153215021325021505210))).map Grid.toRows)
private def box27773_9_gram3_run0 : Option (Grid 12) := box27773_9_gram3_run0Rows.map Grid.ofRows
private theorem box27773_9_gram3_run0_eq : (box27773_9_gram2_left.bind (run row27773Orientation.signs 30 0x9053a781a475b2647154a0836372a35275328032a2714231403173214350325021509540a2657154764275324351a051732153215021325021505210)) = box27773_9_gram3_run0 := by decide +kernel

private theorem box27773_9_gram3_run : box27773_9_gram2_left.bind (run row27773Orientation.signs 30 0x9053a781a475b2647154a0836372a35275328032a2714231403173214350325021509540a2657154764275324351a051732153215021325021505210) = box27773_9_gram3_run0 :=
  box27773_9_gram3_run0_eq

private def box27773_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram3_run0 0 0 0 5 (53437653050224) false).map Grid.toRows)
private def box27773_9_gram3_left : Option (Grid 12) := box27773_9_gram3_leftRows.map Grid.ofRows
private theorem box27773_9_gram3_left_eq : splitChild? row27773Orientation.signs box27773_9_gram3_run0 0 0 0 5 (53437653050224) false = box27773_9_gram3_left := by decide +kernel

private def box27773_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram3_run0 0 0 0 5 (53437653050224) true).map Grid.toRows)
private def box27773_9_gram3_right : Option (Grid 12) := box27773_9_gram3_rightRows.map Grid.ofRows
private theorem box27773_9_gram3_right_eq : splitChild? row27773Orientation.signs box27773_9_gram3_run0 0 0 0 5 (53437653050224) true = box27773_9_gram3_right := by decide +kernel

private def box27773_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram3_left.bind (run row27773Orientation.signs 15 0xb0a5b065b593a08360536372b362a3526352532150213250215095405210))).map Grid.toRows)
private def box27773_9_gram4_run0 : Option (Grid 12) := box27773_9_gram4_run0Rows.map Grid.ofRows
private theorem box27773_9_gram4_run0_eq : (box27773_9_gram3_left.bind (run row27773Orientation.signs 15 0xb0a5b065b593a08360536372b362a3526352532150213250215095405210)) = box27773_9_gram4_run0 := by decide +kernel

private theorem box27773_9_gram4_run : box27773_9_gram3_left.bind (run row27773Orientation.signs 15 0xb0a5b065b593a08360536372b362a3526352532150213250215095405210) = box27773_9_gram4_run0 :=
  box27773_9_gram4_run0_eq

def box27773_9_gram4 : Tree 12 := .close 15 0xb0a5b065b593a08360536372b362a3526352532150213250215095405210
private theorem box27773_9_gram4_checked : box27773_9_gram4.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram4_run (by decide +kernel)

private def box27773_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram3_right.bind (run row27773Orientation.signs 32 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a08390536072b362a781a271a321a450a640954075207094b264975471547054a08390536372a352635260527532a2714051423173215321a4504350325021509540))).map Grid.toRows)
private def box27773_9_gram5_run0 : Option (Grid 12) := box27773_9_gram5_run0Rows.map Grid.ofRows
private theorem box27773_9_gram5_run0_eq : (box27773_9_gram3_right.bind (run row27773Orientation.signs 32 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a08390536072b362a781a271a321a450a640954075207094b264975471547054a08390536372a352635260527532a2714051423173215321a4504350325021509540)) = box27773_9_gram5_run0 := by decide +kernel

private def box27773_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram5_run0.bind (run row27773Orientation.signs 32 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a083))).map Grid.toRows)
private def box27773_9_gram5_run32 : Option (Grid 12) := box27773_9_gram5_run32Rows.map Grid.ofRows
private theorem box27773_9_gram5_run32_eq : (box27773_9_gram5_run0.bind (run row27773Orientation.signs 32 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a083)) = box27773_9_gram5_run32 := by decide +kernel

private def box27773_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram5_run32.bind (run row27773Orientation.signs 9 0xb054b5a0b4a0b490a450a0b9b0a5b064b593))).map Grid.toRows)
private def box27773_9_gram5_run64 : Option (Grid 12) := box27773_9_gram5_run64Rows.map Grid.ofRows
private theorem box27773_9_gram5_run64_eq : (box27773_9_gram5_run32.bind (run row27773Orientation.signs 9 0xb054b5a0b4a0b490a450a0b9b0a5b064b593)) = box27773_9_gram5_run64 := by decide +kernel

private theorem box27773_9_gram5_run : box27773_9_gram3_right.bind (run row27773Orientation.signs 73 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a08390536072b362a781a271a321a450a640954075207094b264975471547054a08390536372a352635260527532a2714051423173215321a4504350325021509540) = box27773_9_gram5_run64 :=
  run_from_eq row27773Orientation.signs 32 41 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a08390536072b362a781a271a321a450a640954075207094b264975471547054a08390536372a352635260527532a2714051423173215321a4504350325021509540 box27773_9_gram5_run0_eq (run_from_eq row27773Orientation.signs 32 9 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a083 box27773_9_gram5_run32_eq (box27773_9_gram5_run64_eq))

def box27773_9_gram5 : Tree 12 := .close 73 0xb054b5a0b4a0b490a450a0b9b0a5b064b593a08390536072b362a3526352b0526052a271b490a950a2b652b6b2a5b065a06571547054b5936072b362b052a64095407520a2b6b2a5709497547054b593a08390536072b362a781a271a321a450a640954075207094b264975471547054a08390536372a352635260527532a2714051423173215321a4504350325021509540
private theorem box27773_9_gram5_checked : box27773_9_gram5.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram5_run (by decide +kernel)

def box27773_9_gram3 : Tree 12 := .split 30 0x9053a781a475b2647154a0836372a35275328032a2714231403173214350325021509540a2657154764275324351a051732153215021325021505210 0 5 (53437653050224) box27773_9_gram4 box27773_9_gram5
theorem box27773_9_gram3_checked : box27773_9_gram3.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram3_run box27773_9_gram3_left_eq box27773_9_gram3_right_eq box27773_9_gram4_checked box27773_9_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
