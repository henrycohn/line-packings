module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21895 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21895_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21895Pattern row21895Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box21895_3_start : Option (Grid 12) := box21895_3_startRows.map Grid.ofRows
private theorem box21895_3_start_eq : (some (angleStart row21895Pattern row21895Cuts (206743370393976, 207482242207841))) = box21895_3_start := by decide +kernel

private def box21895_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_start.bind (run row21895Orientation.signs 10 0x21303210b5a670642153a142a042325185312130))).map Grid.toRows)
private def box21895_3_gram0_run0 : Option (Grid 12) := box21895_3_gram0_run0Rows.map Grid.ofRows
private theorem box21895_3_gram0_run0_eq : (box21895_3_start.bind (run row21895Orientation.signs 10 0x21303210b5a670642153a142a042325185312130)) = box21895_3_gram0_run0 := by decide +kernel

private theorem box21895_3_gram0_run : box21895_3_start.bind (run row21895Orientation.signs 10 0x21303210b5a670642153a142a042325185312130) = box21895_3_gram0_run0 :=
  box21895_3_gram0_run0_eq

private def box21895_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_3_gram0_run0 0 0 1 2 (83610916960356) false).map Grid.toRows)
private def box21895_3_gram0_left : Option (Grid 12) := box21895_3_gram0_leftRows.map Grid.ofRows
private theorem box21895_3_gram0_left_eq : splitChild? row21895Orientation.signs box21895_3_gram0_run0 0 0 1 2 (83610916960356) false = box21895_3_gram0_left := by decide +kernel

private def box21895_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_3_gram0_run0 0 0 1 2 (83610916960356) true).map Grid.toRows)
private def box21895_3_gram0_right : Option (Grid 12) := box21895_3_gram0_rightRows.map Grid.ofRows
private theorem box21895_3_gram0_right_eq : splitChild? row21895Orientation.signs box21895_3_gram0_run0 0 0 1 2 (83610916960356) true = box21895_3_gram0_right := by decide +kernel

private def box21895_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram0_left.bind (run row21895Orientation.signs 25 0x9460a06590434051654194609043607261427042543243514051543253214321946021536172607270423251a05153215021))).map Grid.toRows)
private def box21895_3_gram1_run0 : Option (Grid 12) := box21895_3_gram1_run0Rows.map Grid.ofRows
private theorem box21895_3_gram1_run0_eq : (box21895_3_gram0_left.bind (run row21895Orientation.signs 25 0x9460a06590434051654194609043607261427042543243514051543253214321946021536172607270423251a05153215021)) = box21895_3_gram1_run0 := by decide +kernel

private theorem box21895_3_gram1_run : box21895_3_gram0_left.bind (run row21895Orientation.signs 25 0x9460a06590434051654194609043607261427042543243514051543253214321946021536172607270423251a05153215021) = box21895_3_gram1_run0 :=
  box21895_3_gram1_run0_eq

private def box21895_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_3_gram1_run0 0 0 1 2 (66453294225084) false).map Grid.toRows)
private def box21895_3_gram1_left : Option (Grid 12) := box21895_3_gram1_leftRows.map Grid.ofRows
private theorem box21895_3_gram1_left_eq : splitChild? row21895Orientation.signs box21895_3_gram1_run0 0 0 1 2 (66453294225084) false = box21895_3_gram1_left := by decide +kernel

private def box21895_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_3_gram1_run0 0 0 1 2 (66453294225084) true).map Grid.toRows)
private def box21895_3_gram1_right : Option (Grid 12) := box21895_3_gram1_rightRows.map Grid.ofRows
private theorem box21895_3_gram1_right_eq : splitChild? row21895Orientation.signs box21895_3_gram1_run0 0 0 1 2 (66453294225084) true = box21895_3_gram1_right := by decide +kernel

private def box21895_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram1_left.bind (run row21895Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21895_3_gram2_run0 : Option (Grid 12) := box21895_3_gram2_run0Rows.map Grid.ofRows
private theorem box21895_3_gram2_run0_eq : (box21895_3_gram1_left.bind (run row21895Orientation.signs 2 0x31203251)) = box21895_3_gram2_run0 := by decide +kernel

private theorem box21895_3_gram2_run : box21895_3_gram1_left.bind (run row21895Orientation.signs 2 0x31203251) = box21895_3_gram2_run0 :=
  box21895_3_gram2_run0_eq

def box21895_3_gram2 : Tree 12 := .close 2 0x31203251
private theorem box21895_3_gram2_checked : box21895_3_gram2.checkToFrom row21895Orientation.signs (fun _ => false) box21895_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box21895_3_gram2_run (by decide +kernel)

private def box21895_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram1_right.bind (run row21895Orientation.signs 32 0x91879186867585a4849381939183978198baa8b9a9b8a86598719760a940a64098baa8b9a865a06591439043853275328432987186718571827165419460a940a6407164a05491439043607273426142704240515421432150213210))).map Grid.toRows)
private def box21895_3_gram3_run0 : Option (Grid 12) := box21895_3_gram3_run0Rows.map Grid.ofRows
private theorem box21895_3_gram3_run0_eq : (box21895_3_gram1_right.bind (run row21895Orientation.signs 32 0x91879186867585a4849381939183978198baa8b9a9b8a86598719760a940a64098baa8b9a865a06591439043853275328432987186718571827165419460a940a6407164a05491439043607273426142704240515421432150213210)) = box21895_3_gram3_run0 := by decide +kernel

private def box21895_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram3_run0.bind (run row21895Orientation.signs 14 0x91879186867585a4849381939183978198baa8b9a9b8a86598719760))).map Grid.toRows)
private def box21895_3_gram3_run32 : Option (Grid 12) := box21895_3_gram3_run32Rows.map Grid.ofRows
private theorem box21895_3_gram3_run32_eq : (box21895_3_gram3_run0.bind (run row21895Orientation.signs 14 0x91879186867585a4849381939183978198baa8b9a9b8a86598719760)) = box21895_3_gram3_run32 := by decide +kernel

private theorem box21895_3_gram3_run : box21895_3_gram1_right.bind (run row21895Orientation.signs 46 0x91879186867585a4849381939183978198baa8b9a9b8a86598719760a940a64098baa8b9a865a06591439043853275328432987186718571827165419460a940a6407164a05491439043607273426142704240515421432150213210) = box21895_3_gram3_run32 :=
  run_from_eq row21895Orientation.signs 32 14 0x91879186867585a4849381939183978198baa8b9a9b8a86598719760a940a64098baa8b9a865a06591439043853275328432987186718571827165419460a940a6407164a05491439043607273426142704240515421432150213210 box21895_3_gram3_run0_eq (box21895_3_gram3_run32_eq)

def box21895_3_gram3 : Tree 12 := .close 46 0x91879186867585a4849381939183978198baa8b9a9b8a86598719760a940a64098baa8b9a865a06591439043853275328432987186718571827165419460a940a6407164a05491439043607273426142704240515421432150213210
private theorem box21895_3_gram3_checked : box21895_3_gram3.checkToFrom row21895Orientation.signs (fun _ => false) box21895_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box21895_3_gram3_run (by decide +kernel)

def box21895_3_gram1 : Tree 12 := .split 25 0x9460a06590434051654194609043607261427042543243514051543253214321946021536172607270423251a05153215021 1 2 (66453294225084) box21895_3_gram2 box21895_3_gram3
private theorem box21895_3_gram1_checked : box21895_3_gram1.checkToFrom row21895Orientation.signs (fun _ => false) box21895_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box21895_3_gram1_run box21895_3_gram1_left_eq box21895_3_gram1_right_eq box21895_3_gram2_checked box21895_3_gram3_checked

private def box21895_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram0_right.bind (run row21895Orientation.signs 32 0xb6a998718671a940b38691636372a0517321946032107164a154904360726142704240515421432150219460213032102130321060727042405154215021213032106172a14271425431432121303210))).map Grid.toRows)
private def box21895_3_gram4_run0 : Option (Grid 12) := box21895_3_gram4_run0Rows.map Grid.ofRows
private theorem box21895_3_gram4_run0_eq : (box21895_3_gram0_right.bind (run row21895Orientation.signs 32 0xb6a998718671a940b38691636372a0517321946032107164a154904360726142704240515421432150219460213032102130321060727042405154215021213032106172a14271425431432121303210)) = box21895_3_gram4_run0 := by decide +kernel

private def box21895_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram4_run0.bind (run row21895Orientation.signs 8 0xb6a998718671a940b38691636372a051))).map Grid.toRows)
private def box21895_3_gram4_run32 : Option (Grid 12) := box21895_3_gram4_run32Rows.map Grid.ofRows
private theorem box21895_3_gram4_run32_eq : (box21895_3_gram4_run0.bind (run row21895Orientation.signs 8 0xb6a998718671a940b38691636372a051)) = box21895_3_gram4_run32 := by decide +kernel

private theorem box21895_3_gram4_run : box21895_3_gram0_right.bind (run row21895Orientation.signs 40 0xb6a998718671a940b38691636372a0517321946032107164a154904360726142704240515421432150219460213032102130321060727042405154215021213032106172a14271425431432121303210) = box21895_3_gram4_run32 :=
  run_from_eq row21895Orientation.signs 32 8 0xb6a998718671a940b38691636372a0517321946032107164a154904360726142704240515421432150219460213032102130321060727042405154215021213032106172a14271425431432121303210 box21895_3_gram4_run0_eq (box21895_3_gram4_run32_eq)

private def box21895_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_3_gram4_run32 0 0 1 2 (94401714045398) false).map Grid.toRows)
private def box21895_3_gram4_left : Option (Grid 12) := box21895_3_gram4_leftRows.map Grid.ofRows
private theorem box21895_3_gram4_left_eq : splitChild? row21895Orientation.signs box21895_3_gram4_run32 0 0 1 2 (94401714045398) false = box21895_3_gram4_left := by decide +kernel

private def box21895_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_3_gram4_run32 0 0 1 2 (94401714045398) true).map Grid.toRows)
private def box21895_3_gram4_right : Option (Grid 12) := box21895_3_gram4_rightRows.map Grid.ofRows
private theorem box21895_3_gram4_right_eq : splitChild? row21895Orientation.signs box21895_3_gram4_run32 0 0 1 2 (94401714045398) true = box21895_3_gram4_right := by decide +kernel

private def box21895_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram4_left.bind (run row21895Orientation.signs 32 0x60b9b6a9b0a9a9b8b6a8a8b6b0a6b08698718671b690a960a860a640b065a054b08391738073904360726542734271426142704281328271405154217321432150213210))).map Grid.toRows)
private def box21895_3_gram5_run0 : Option (Grid 12) := box21895_3_gram5_run0Rows.map Grid.ofRows
private theorem box21895_3_gram5_run0_eq : (box21895_3_gram4_left.bind (run row21895Orientation.signs 32 0x60b9b6a9b0a9a9b8b6a8a8b6b0a6b08698718671b690a960a860a640b065a054b08391738073904360726542734271426142704281328271405154217321432150213210)) = box21895_3_gram5_run0 := by decide +kernel

private def box21895_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram5_run0.bind (run row21895Orientation.signs 2 0x60b9b6a9))).map Grid.toRows)
private def box21895_3_gram5_run32 : Option (Grid 12) := box21895_3_gram5_run32Rows.map Grid.ofRows
private theorem box21895_3_gram5_run32_eq : (box21895_3_gram5_run0.bind (run row21895Orientation.signs 2 0x60b9b6a9)) = box21895_3_gram5_run32 := by decide +kernel

private theorem box21895_3_gram5_run : box21895_3_gram4_left.bind (run row21895Orientation.signs 34 0x60b9b6a9b0a9a9b8b6a8a8b6b0a6b08698718671b690a960a860a640b065a054b08391738073904360726542734271426142704281328271405154217321432150213210) = box21895_3_gram5_run32 :=
  run_from_eq row21895Orientation.signs 32 2 0x60b9b6a9b0a9a9b8b6a8a8b6b0a6b08698718671b690a960a860a640b065a054b08391738073904360726542734271426142704281328271405154217321432150213210 box21895_3_gram5_run0_eq (box21895_3_gram5_run32_eq)

def box21895_3_gram5 : Tree 12 := .close 34 0x60b9b6a9b0a9a9b8b6a8a8b6b0a6b08698718671b690a960a860a640b065a054b08391738073904360726542734271426142704281328271405154217321432150213210
private theorem box21895_3_gram5_checked : box21895_3_gram5.checkToFrom row21895Orientation.signs (fun _ => false) box21895_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box21895_3_gram5_run (by decide +kernel)

private def box21895_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b084849398719761a0514051542143215021b4a0b490946084602130321098baa8b9a865b065a974a674a754a154a054b583b08398739173807390436572a74265427342a14271426142853275328271a751a2514051853175215421732153214321502121303210))).map Grid.toRows)
private def box21895_3_gram6_run0 : Option (Grid 12) := box21895_3_gram6_run0Rows.map Grid.ofRows
private theorem box21895_3_gram6_run0_eq : (box21895_3_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b084849398719761a0514051542143215021b4a0b490946084602130321098baa8b9a865b065a974a674a754a154a054b583b08398739173807390436572a74265427342a14271426142853275328271a751a2514051853175215421732153214321502121303210)) = box21895_3_gram6_run0 := by decide +kernel

private def box21895_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_3_gram6_run0.bind (run row21895Orientation.signs 21 0xb0a4b084849398719761a0514051542143215021b4a0b490946084602130321098baa8b9a865b065a974))).map Grid.toRows)
private def box21895_3_gram6_run32 : Option (Grid 12) := box21895_3_gram6_run32Rows.map Grid.ofRows
private theorem box21895_3_gram6_run32_eq : (box21895_3_gram6_run0.bind (run row21895Orientation.signs 21 0xb0a4b084849398719761a0514051542143215021b4a0b490946084602130321098baa8b9a865b065a974)) = box21895_3_gram6_run32 := by decide +kernel

private theorem box21895_3_gram6_run : box21895_3_gram4_right.bind (run row21895Orientation.signs 53 0xb0a4b084849398719761a0514051542143215021b4a0b490946084602130321098baa8b9a865b065a974a674a754a154a054b583b08398739173807390436572a74265427342a14271426142853275328271a751a2514051853175215421732153214321502121303210) = box21895_3_gram6_run32 :=
  run_from_eq row21895Orientation.signs 32 21 0xb0a4b084849398719761a0514051542143215021b4a0b490946084602130321098baa8b9a865b065a974a674a754a154a054b583b08398739173807390436572a74265427342a14271426142853275328271a751a2514051853175215421732153214321502121303210 box21895_3_gram6_run0_eq (box21895_3_gram6_run32_eq)

def box21895_3_gram6 : Tree 12 := .close 53 0xb0a4b084849398719761a0514051542143215021b4a0b490946084602130321098baa8b9a865b065a974a674a754a154a054b583b08398739173807390436572a74265427342a14271426142853275328271a751a2514051853175215421732153214321502121303210
private theorem box21895_3_gram6_checked : box21895_3_gram6.checkToFrom row21895Orientation.signs (fun _ => false) box21895_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box21895_3_gram6_run (by decide +kernel)

def box21895_3_gram4 : Tree 12 := .split 40 0xb6a998718671a940b38691636372a0517321946032107164a154904360726142704240515421432150219460213032102130321060727042405154215021213032106172a14271425431432121303210 1 2 (94401714045398) box21895_3_gram5 box21895_3_gram6
private theorem box21895_3_gram4_checked : box21895_3_gram4.checkToFrom row21895Orientation.signs (fun _ => false) box21895_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21895_3_gram4_run box21895_3_gram4_left_eq box21895_3_gram4_right_eq box21895_3_gram5_checked box21895_3_gram6_checked

def box21895_3_gram0 : Tree 12 := .split 10 0x21303210b5a670642153a142a042325185312130 1 2 (83610916960356) box21895_3_gram1 box21895_3_gram4
private theorem box21895_3_gram0_checked : box21895_3_gram0.checkToFrom row21895Orientation.signs (fun _ => false) box21895_3_start = true :=
  Tree.checkToFrom_split_eq box21895_3_gram0_run box21895_3_gram0_left_eq box21895_3_gram0_right_eq box21895_3_gram1_checked box21895_3_gram4_checked

def box21895_3 : CoherenceTree 12 := .box box21895_3_gram0

theorem box21895_3_checked : box21895_3.withAngles row21895Pattern row21895Orientation.signs row21895Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21895Pattern) (s := row21895Orientation.signs) (cuts := row21895Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box21895_3_gram0)
    box21895_3_start_eq box21895_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
