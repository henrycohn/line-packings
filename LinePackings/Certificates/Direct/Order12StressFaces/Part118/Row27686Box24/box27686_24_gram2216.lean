module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2176_right.bind (run row27686Orientation.signs 22 0x5431523140314390213032108273602121303210213032109031213082a77093917343713271873175317031))).map Grid.toRows)
private def box27686_24_gram2216_run0 : Option (Grid 12) := box27686_24_gram2216_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2216_run0_eq : (box27686_24_gram2176_right.bind (run row27686Orientation.signs 22 0x5431523140314390213032108273602121303210213032109031213082a77093917343713271873175317031)) = box27686_24_gram2216_run0 := by decide +kernel

private theorem box27686_24_gram2216_run : box27686_24_gram2176_right.bind (run row27686Orientation.signs 22 0x5431523140314390213032108273602121303210213032109031213082a77093917343713271873175317031) = box27686_24_gram2216_run0 :=
  box27686_24_gram2216_run0_eq

private def box27686_24_gram2216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2216_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram2216_left : Option (Grid 12) := box27686_24_gram2216_leftRows.map Grid.ofRows
private theorem box27686_24_gram2216_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2216_run0 0 0 1 10 (94769787918475) false = box27686_24_gram2216_left := by decide +kernel

private def box27686_24_gram2216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2216_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram2216_right : Option (Grid 12) := box27686_24_gram2216_rightRows.map Grid.ofRows
private theorem box27686_24_gram2216_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2216_run0 0 0 1 10 (94769787918475) true = box27686_24_gram2216_right := by decide +kernel

private def box27686_24_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2216_left.bind (run row27686Orientation.signs 8 0x9143437143907183817387a140314390))).map Grid.toRows)
private def box27686_24_gram2217_run0 : Option (Grid 12) := box27686_24_gram2217_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2217_run0_eq : (box27686_24_gram2216_left.bind (run row27686Orientation.signs 8 0x9143437143907183817387a140314390)) = box27686_24_gram2217_run0 := by decide +kernel

private theorem box27686_24_gram2217_run : box27686_24_gram2216_left.bind (run row27686Orientation.signs 8 0x9143437143907183817387a140314390) = box27686_24_gram2217_run0 :=
  box27686_24_gram2217_run0_eq

def box27686_24_gram2217 : Tree 12 := .close 8 0x9143437143907183817387a140314390
private theorem box27686_24_gram2217_checked : box27686_24_gram2217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2216_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2217_run (by decide +kernel)

private def box27686_24_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2216_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a5967595719731a62186217621617591437621983061a580737653904387a1a621632043a787a2a372615275a182a152a1a271a451))).map Grid.toRows)
private def box27686_24_gram2218_run0 : Option (Grid 12) := box27686_24_gram2218_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2218_run0_eq : (box27686_24_gram2216_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a5967595719731a62186217621617591437621983061a580737653904387a1a621632043a787a2a372615275a182a152a1a271a451)) = box27686_24_gram2218_run0 := by decide +kernel

private def box27686_24_gram2218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2218_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_24_gram2218_run32 : Option (Grid 12) := box27686_24_gram2218_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2218_run32_eq : (box27686_24_gram2218_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_24_gram2218_run32 := by decide +kernel

private theorem box27686_24_gram2218_run : box27686_24_gram2216_right.bind (run row27686Orientation.signs 35 0x86b996b898b696718621762186b996b861a5967595719731a62186217621617591437621983061a580737653904387a1a621632043a787a2a372615275a182a152a1a271a451) = box27686_24_gram2218_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b696718621762186b996b861a5967595719731a62186217621617591437621983061a580737653904387a1a621632043a787a2a372615275a182a152a1a271a451 box27686_24_gram2218_run0_eq (box27686_24_gram2218_run32_eq)

def box27686_24_gram2218 : Tree 12 := .close 35 0x86b996b898b696718621762186b996b861a5967595719731a62186217621617591437621983061a580737653904387a1a621632043a787a2a372615275a182a152a1a271a451
private theorem box27686_24_gram2218_checked : box27686_24_gram2218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2216_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2218_run (by decide +kernel)

def box27686_24_gram2216 : Tree 12 := .split 22 0x5431523140314390213032108273602121303210213032109031213082a77093917343713271873175317031 1 10 (94769787918475) box27686_24_gram2217 box27686_24_gram2218
theorem box27686_24_gram2216_checked : box27686_24_gram2216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2176_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2216_run box27686_24_gram2216_left_eq box27686_24_gram2216_right_eq box27686_24_gram2217_checked box27686_24_gram2218_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
