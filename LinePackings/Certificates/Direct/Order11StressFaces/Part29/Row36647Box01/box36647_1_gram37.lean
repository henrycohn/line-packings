module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_1_gram37_run : box36647_1_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram3_right

private def box36647_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram3_right 0 0 4 6 (-143241407212878) false).map Grid.toRows)
private def box36647_1_gram37_left : Option (Grid 11) := box36647_1_gram37_leftRows.map Grid.ofRows
private theorem box36647_1_gram37_left_eq : splitChild? row36647Orientation.signs box36647_1_gram3_right 0 0 4 6 (-143241407212878) false = box36647_1_gram37_left := by decide +kernel

private def box36647_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram3_right 0 0 4 6 (-143241407212878) true).map Grid.toRows)
private def box36647_1_gram37_right : Option (Grid 11) := box36647_1_gram37_rightRows.map Grid.ofRows
private theorem box36647_1_gram37_right_eq : splitChild? row36647Orientation.signs box36647_1_gram3_right 0 0 4 6 (-143241407212878) true = box36647_1_gram37_right := by decide +kernel

private def box36647_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram37_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_1_gram38_run0 : Option (Grid 11) := box36647_1_gram38_run0Rows.map Grid.ofRows
private theorem box36647_1_gram38_run0_eq : (box36647_1_gram37_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_1_gram38_run0 := by decide +kernel

private theorem box36647_1_gram38_run : box36647_1_gram37_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_1_gram38_run0 :=
  box36647_1_gram38_run0_eq

private def box36647_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram38_run0 0 0 5 6 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram38_left : Option (Grid 11) := box36647_1_gram38_leftRows.map Grid.ofRows
private theorem box36647_1_gram38_left_eq : splitChild? row36647Orientation.signs box36647_1_gram38_run0 0 0 5 6 (39569293513950) false = box36647_1_gram38_left := by decide +kernel

private def box36647_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram38_run0 0 0 5 6 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram38_right : Option (Grid 11) := box36647_1_gram38_rightRows.map Grid.ofRows
private theorem box36647_1_gram38_right_eq : splitChild? row36647Orientation.signs box36647_1_gram38_run0 0 0 5 6 (39569293513950) true = box36647_1_gram38_right := by decide +kernel

private def box36647_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram38_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_1_gram39_run0 : Option (Grid 11) := box36647_1_gram39_run0Rows.map Grid.ofRows
private theorem box36647_1_gram39_run0_eq : (box36647_1_gram38_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a221a6a2656194915465a261a5a2659564)) = box36647_1_gram39_run0 := by decide +kernel

private def box36647_1_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram39_run0.bind (run row36647Orientation.signs 5 0x65a2a26565a2a26565a2))).map Grid.toRows)
private def box36647_1_gram39_run8 : Option (Grid 11) := box36647_1_gram39_run8Rows.map Grid.ofRows
private theorem box36647_1_gram39_run8_eq : (box36647_1_gram39_run0.bind (run row36647Orientation.signs 5 0x65a2a26565a2a26565a2)) = box36647_1_gram39_run8 := by decide +kernel

private theorem box36647_1_gram39_run : box36647_1_gram38_left.bind (run row36647Orientation.signs 13 0x65a2a26565a2a26565a221a6a2656194915465a261a5a2659564) = box36647_1_gram39_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x65a2a26565a2a26565a221a6a2656194915465a261a5a2659564 box36647_1_gram39_run0_eq (box36647_1_gram39_run8_eq)

private def box36647_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram39_run8 0 0 4 5 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram39_left : Option (Grid 11) := box36647_1_gram39_leftRows.map Grid.ofRows
private theorem box36647_1_gram39_left_eq : splitChild? row36647Orientation.signs box36647_1_gram39_run8 0 0 4 5 (65487321938682) false = box36647_1_gram39_left := by decide +kernel

private def box36647_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram39_run8 0 0 4 5 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram39_right : Option (Grid 11) := box36647_1_gram39_rightRows.map Grid.ofRows
private theorem box36647_1_gram39_right_eq : splitChild? row36647Orientation.signs box36647_1_gram39_run8 0 0 4 5 (65487321938682) true = box36647_1_gram39_right := by decide +kernel

private def box36647_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram39_left.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165a96495646154a4526451425121656154))).map Grid.toRows)
private def box36647_1_gram40_run0 : Option (Grid 11) := box36647_1_gram40_run0Rows.map Grid.ofRows
private theorem box36647_1_gram40_run0_eq : (box36647_1_gram39_left.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165a96495646154a4526451425121656154)) = box36647_1_gram40_run0 := by decide +kernel

private def box36647_1_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run0.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165))).map Grid.toRows)
private def box36647_1_gram40_run8 : Option (Grid 11) := box36647_1_gram40_run8Rows.map Grid.ofRows
private theorem box36647_1_gram40_run8_eq : (box36647_1_gram40_run0.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165)) = box36647_1_gram40_run8 := by decide +kernel

private def box36647_1_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run8.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a452605264514051))).map Grid.toRows)
private def box36647_1_gram40_run16 : Option (Grid 11) := box36647_1_gram40_run16Rows.map Grid.ofRows
private theorem box36647_1_gram40_run16_eq : (box36647_1_gram40_run8.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a452605264514051)) = box36647_1_gram40_run16 := by decide +kernel

private def box36647_1_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run16.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a6))).map Grid.toRows)
private def box36647_1_gram40_run24 : Option (Grid 11) := box36647_1_gram40_run24Rows.map Grid.ofRows
private theorem box36647_1_gram40_run24_eq : (box36647_1_gram40_run16.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a6)) = box36647_1_gram40_run24 := by decide +kernel

private def box36647_1_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run24.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210))).map Grid.toRows)
private def box36647_1_gram40_run32 : Option (Grid 11) := box36647_1_gram40_run32Rows.map Grid.ofRows
private theorem box36647_1_gram40_run32_eq : (box36647_1_gram40_run24.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210)) = box36647_1_gram40_run32 := by decide +kernel

private def box36647_1_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run32.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a13120))).map Grid.toRows)
private def box36647_1_gram40_run40 : Option (Grid 11) := box36647_1_gram40_run40Rows.map Grid.ofRows
private theorem box36647_1_gram40_run40_eq : (box36647_1_gram40_run32.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a13120)) = box36647_1_gram40_run40 := by decide +kernel

private def box36647_1_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run40.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a1312032109276))).map Grid.toRows)
private def box36647_1_gram40_run48 : Option (Grid 11) := box36647_1_gram40_run48Rows.map Grid.ofRows
private theorem box36647_1_gram40_run48_eq : (box36647_1_gram40_run40.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a1312032109276)) = box36647_1_gram40_run48 := by decide +kernel

private def box36647_1_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run48.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a132109276769476547254))).map Grid.toRows)
private def box36647_1_gram40_run56 : Option (Grid 11) := box36647_1_gram40_run56Rows.map Grid.ofRows
private theorem box36647_1_gram40_run56_eq : (box36647_1_gram40_run48.bind (run row36647Orientation.signs 8 0x927676947654725482737492a062874260a132109276769476547254)) = box36647_1_gram40_run56 := by decide +kernel

private def box36647_1_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_run56.bind (run row36647Orientation.signs 6 0x927676947654725482737492))).map Grid.toRows)
private def box36647_1_gram40_run64 : Option (Grid 11) := box36647_1_gram40_run64Rows.map Grid.ofRows
private theorem box36647_1_gram40_run64_eq : (box36647_1_gram40_run56.bind (run row36647Orientation.signs 6 0x927676947654725482737492)) = box36647_1_gram40_run64 := by decide +kernel

private theorem box36647_1_gram40_run : box36647_1_gram39_left.bind (run row36647Orientation.signs 70 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165a96495646154a4526451425121656154) = box36647_1_gram40_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165a96495646154a4526451425121656154 box36647_1_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165 box36647_1_gram40_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a452605264514051 box36647_1_gram40_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a6 box36647_1_gram40_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210 box36647_1_gram40_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a13120 box36647_1_gram40_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a1312032109276 box36647_1_gram40_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x927676947654725482737492a062874260a132109276769476547254 box36647_1_gram40_run56_eq (box36647_1_gram40_run64_eq))))))))

private def box36647_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram40_run64 0 0 4 6 (-174000979001966) false).map Grid.toRows)
private def box36647_1_gram40_left : Option (Grid 11) := box36647_1_gram40_leftRows.map Grid.ofRows
private theorem box36647_1_gram40_left_eq : splitChild? row36647Orientation.signs box36647_1_gram40_run64 0 0 4 6 (-174000979001966) false = box36647_1_gram40_left := by decide +kernel

private def box36647_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram40_run64 0 0 4 6 (-174000979001966) true).map Grid.toRows)
private def box36647_1_gram40_right : Option (Grid 11) := box36647_1_gram40_rightRows.map Grid.ofRows
private theorem box36647_1_gram40_right_eq : splitChild? row36647Orientation.signs box36647_1_gram40_run64 0 0 4 6 (-174000979001966) true = box36647_1_gram40_right := by decide +kernel

private def box36647_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_left.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a4869476949564765472547154615482737492a062874260a1))).map Grid.toRows)
private def box36647_1_gram41_run0 : Option (Grid 11) := box36647_1_gram41_run0Rows.map Grid.ofRows
private theorem box36647_1_gram41_run0_eq : (box36647_1_gram40_left.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a4869476949564765472547154615482737492a062874260a1)) = box36647_1_gram41_run0 := by decide +kernel

private def box36647_1_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram41_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a48694769495647654))).map Grid.toRows)
private def box36647_1_gram41_run8 : Option (Grid 11) := box36647_1_gram41_run8Rows.map Grid.ofRows
private theorem box36647_1_gram41_run8_eq : (box36647_1_gram41_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a48694769495647654)) = box36647_1_gram41_run8 := by decide +kernel

private def box36647_1_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram41_run8.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492874270a1a751804182a681a67496a765))).map Grid.toRows)
private def box36647_1_gram41_run16 : Option (Grid 11) := box36647_1_gram41_run16Rows.map Grid.ofRows
private theorem box36647_1_gram41_run16_eq : (box36647_1_gram41_run8.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492874270a1a751804182a681a67496a765)) = box36647_1_gram41_run16 := by decide +kernel

private def box36647_1_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram41_run16.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492))).map Grid.toRows)
private def box36647_1_gram41_run24 : Option (Grid 11) := box36647_1_gram41_run24Rows.map Grid.ofRows
private theorem box36647_1_gram41_run24_eq : (box36647_1_gram41_run16.bind (run row36647Orientation.signs 8 0x207172517021217071207254715470837492)) = box36647_1_gram41_run24 := by decide +kernel

private def box36647_1_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram41_run24.bind (run row36647Orientation.signs 1 0x2071))).map Grid.toRows)
private def box36647_1_gram41_run32 : Option (Grid 11) := box36647_1_gram41_run32Rows.map Grid.ofRows
private theorem box36647_1_gram41_run32_eq : (box36647_1_gram41_run24.bind (run row36647Orientation.signs 1 0x2071)) = box36647_1_gram41_run32 := by decide +kernel

private theorem box36647_1_gram41_run : box36647_1_gram40_left.bind (run row36647Orientation.signs 33 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a4869476949564765472547154615482737492a062874260a1) = box36647_1_gram41_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a4869476949564765472547154615482737492a062874260a1 box36647_1_gram41_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a48694769495647654 box36647_1_gram41_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x207172517021217071207254715470837492874270a1a751804182a681a67496a765 box36647_1_gram41_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x207172517021217071207254715470837492 box36647_1_gram41_run24_eq (box36647_1_gram41_run32_eq))))

def box36647_1_gram41 : Tree 11 := .close 33 0x207172517021217071207254715470837492874270a1a751804182a681a67496a7659265a165716586a4869476949564765472547154615482737492a062874260a1
private theorem box36647_1_gram41_checked : box36647_1_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram41_run (by decide +kernel)

private def box36647_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram40_right.bind (run row36647Orientation.signs 4 0xa652654161a56541))).map Grid.toRows)
private def box36647_1_gram42_run0 : Option (Grid 11) := box36647_1_gram42_run0Rows.map Grid.ofRows
private theorem box36647_1_gram42_run0_eq : (box36647_1_gram40_right.bind (run row36647Orientation.signs 4 0xa652654161a56541)) = box36647_1_gram42_run0 := by decide +kernel

private theorem box36647_1_gram42_run : box36647_1_gram40_right.bind (run row36647Orientation.signs 4 0xa652654161a56541) = box36647_1_gram42_run0 :=
  box36647_1_gram42_run0_eq

def box36647_1_gram42 : Tree 11 := .close 4 0xa652654161a56541
private theorem box36647_1_gram42_checked : box36647_1_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram42_run (by decide +kernel)

def box36647_1_gram40 : Tree 11 := .split 70 0x927676947654725482737492a062874260a13210927676947654725482737492a062874260a13120321092767654725482737492a062874260a1312032109276765472547492a06231203210927676547254749231203210927682a686a4869476547492a45260526451405150213120321092a674954265a1652165a96495646154a4526451425121656154 4 6 (-174000979001966) box36647_1_gram41 box36647_1_gram42
private theorem box36647_1_gram40_checked : box36647_1_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram40_run box36647_1_gram40_left_eq box36647_1_gram40_right_eq box36647_1_gram41_checked box36647_1_gram42_checked

private def box36647_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram39_right.bind (run row36647Orientation.signs 8 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451425140515021a965a165216591546154))).map Grid.toRows)
private def box36647_1_gram43_run0 : Option (Grid 11) := box36647_1_gram43_run0Rows.map Grid.ofRows
private theorem box36647_1_gram43_run0_eq : (box36647_1_gram39_right.bind (run row36647Orientation.signs 8 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451425140515021a965a165216591546154)) = box36647_1_gram43_run0 := by decide +kernel

private def box36647_1_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram43_run0.bind (run row36647Orientation.signs 8 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451))).map Grid.toRows)
private def box36647_1_gram43_run8 : Option (Grid 11) := box36647_1_gram43_run8Rows.map Grid.ofRows
private theorem box36647_1_gram43_run8_eq : (box36647_1_gram43_run0.bind (run row36647Orientation.signs 8 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451)) = box36647_1_gram43_run8 := by decide +kernel

private def box36647_1_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram43_run8.bind (run row36647Orientation.signs 8 0x702121707120721071547054708374928742546140518041502182a992a682a681a674954265))).map Grid.toRows)
private def box36647_1_gram43_run16 : Option (Grid 11) := box36647_1_gram43_run16Rows.map Grid.ofRows
private theorem box36647_1_gram43_run16_eq : (box36647_1_gram43_run8.bind (run row36647Orientation.signs 8 0x702121707120721071547054708374928742546140518041502182a992a682a681a674954265)) = box36647_1_gram43_run16 := by decide +kernel

private def box36647_1_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram43_run16.bind (run row36647Orientation.signs 8 0x70212170712072107154705470837492874254614051))).map Grid.toRows)
private def box36647_1_gram43_run24 : Option (Grid 11) := box36647_1_gram43_run24Rows.map Grid.ofRows
private theorem box36647_1_gram43_run24_eq : (box36647_1_gram43_run16.bind (run row36647Orientation.signs 8 0x70212170712072107154705470837492874254614051)) = box36647_1_gram43_run24 := by decide +kernel

private def box36647_1_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram43_run24.bind (run row36647Orientation.signs 3 0x702121707120))).map Grid.toRows)
private def box36647_1_gram43_run32 : Option (Grid 11) := box36647_1_gram43_run32Rows.map Grid.ofRows
private theorem box36647_1_gram43_run32_eq : (box36647_1_gram43_run24.bind (run row36647Orientation.signs 3 0x702121707120)) = box36647_1_gram43_run32 := by decide +kernel

private theorem box36647_1_gram43_run : box36647_1_gram39_right.bind (run row36647Orientation.signs 35 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451425140515021a965a165216591546154) = box36647_1_gram43_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451425140515021a965a165216591546154 box36647_1_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451 box36647_1_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x702121707120721071547054708374928742546140518041502182a992a682a681a674954265 box36647_1_gram43_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x70212170712072107154705470837492874254614051 box36647_1_gram43_run24_eq (box36647_1_gram43_run32_eq))))

def box36647_1_gram43 : Tree 11 := .close 35 0x702121707120721071547054708374928742546140518041502182a992a682a681a67495426521658694986495646154a96154616451425140515021a965a165216591546154
private theorem box36647_1_gram43_checked : box36647_1_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram43_run (by decide +kernel)

def box36647_1_gram39 : Tree 11 := .split 13 0x65a2a26565a2a26565a221a6a2656194915465a261a5a2659564 4 5 (65487321938682) box36647_1_gram40 box36647_1_gram43
private theorem box36647_1_gram39_checked : box36647_1_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram39_run box36647_1_gram39_left_eq box36647_1_gram39_right_eq box36647_1_gram40_checked box36647_1_gram43_checked

private def box36647_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram38_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_1_gram44_run0 : Option (Grid 11) := box36647_1_gram44_run0Rows.map Grid.ofRows
private theorem box36647_1_gram44_run0_eq : (box36647_1_gram38_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_1_gram44_run0 := by decide +kernel

private theorem box36647_1_gram44_run : box36647_1_gram38_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_1_gram44_run0 :=
  box36647_1_gram44_run0_eq

private def box36647_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram44_run0 0 0 4 5 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram44_left : Option (Grid 11) := box36647_1_gram44_leftRows.map Grid.ofRows
private theorem box36647_1_gram44_left_eq : splitChild? row36647Orientation.signs box36647_1_gram44_run0 0 0 4 5 (65487321938682) false = box36647_1_gram44_left := by decide +kernel

private def box36647_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram44_run0 0 0 4 5 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram44_right : Option (Grid 11) := box36647_1_gram44_rightRows.map Grid.ofRows
private theorem box36647_1_gram44_right_eq : splitChild? row36647Orientation.signs box36647_1_gram44_run0 0 0 4 5 (65487321938682) true = box36647_1_gram44_right := by decide +kernel

private def box36647_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram44_left.bind (run row36647Orientation.signs 8 0x425121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_1_gram45_run0 : Option (Grid 11) := box36647_1_gram45_run0Rows.map Grid.ofRows
private theorem box36647_1_gram45_run0_eq : (box36647_1_gram44_left.bind (run row36647Orientation.signs 8 0x425121a661949154615221a6619495649154)) = box36647_1_gram45_run0 := by decide +kernel

private def box36647_1_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram45_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_1_gram45_run8 : Option (Grid 11) := box36647_1_gram45_run8Rows.map Grid.ofRows
private theorem box36647_1_gram45_run8_eq : (box36647_1_gram45_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_1_gram45_run8 := by decide +kernel

private theorem box36647_1_gram45_run : box36647_1_gram44_left.bind (run row36647Orientation.signs 9 0x425121a661949154615221a6619495649154) = box36647_1_gram45_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a661949154615221a6619495649154 box36647_1_gram45_run0_eq (box36647_1_gram45_run8_eq)

private def box36647_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram45_run8 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram45_left : Option (Grid 11) := box36647_1_gram45_leftRows.map Grid.ofRows
private theorem box36647_1_gram45_left_eq : splitChild? row36647Orientation.signs box36647_1_gram45_run8 0 0 4 6 (-169159435637610) false = box36647_1_gram45_left := by decide +kernel

private def box36647_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram45_run8 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram45_right : Option (Grid 11) := box36647_1_gram45_rightRows.map Grid.ofRows
private theorem box36647_1_gram45_right_eq : splitChild? row36647Orientation.signs box36647_1_gram45_run8 0 0 4 6 (-169159435637610) true = box36647_1_gram45_right := by decide +kernel

private def box36647_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram45_left.bind (run row36647Orientation.signs 5 0xa45242a6a49686949564))).map Grid.toRows)
private def box36647_1_gram46_run0 : Option (Grid 11) := box36647_1_gram46_run0Rows.map Grid.ofRows
private theorem box36647_1_gram46_run0_eq : (box36647_1_gram45_left.bind (run row36647Orientation.signs 5 0xa45242a6a49686949564)) = box36647_1_gram46_run0 := by decide +kernel

private theorem box36647_1_gram46_run : box36647_1_gram45_left.bind (run row36647Orientation.signs 5 0xa45242a6a49686949564) = box36647_1_gram46_run0 :=
  box36647_1_gram46_run0_eq

private def box36647_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram46_run0 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram46_left : Option (Grid 11) := box36647_1_gram46_leftRows.map Grid.ofRows
private theorem box36647_1_gram46_left_eq : splitChild? row36647Orientation.signs box36647_1_gram46_run0 0 0 5 6 (65487321938682) false = box36647_1_gram46_left := by decide +kernel

private def box36647_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram46_run0 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram46_right : Option (Grid 11) := box36647_1_gram46_rightRows.map Grid.ofRows
private theorem box36647_1_gram46_right_eq : splitChild? row36647Orientation.signs box36647_1_gram46_run0 0 0 5 6 (65487321938682) true = box36647_1_gram46_right := by decide +kernel

private def box36647_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram46_left.bind (run row36647Orientation.signs 8 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a964405150217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_1_gram47_run0 : Option (Grid 11) := box36647_1_gram47_run0Rows.map Grid.ofRows
private theorem box36647_1_gram47_run0_eq : (box36647_1_gram46_left.bind (run row36647Orientation.signs 8 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a964405150217495a465a26542652165956461546152)) = box36647_1_gram47_run0 := by decide +kernel

private def box36647_1_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram47_run0.bind (run row36647Orientation.signs 8 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a96440515021))).map Grid.toRows)
private def box36647_1_gram47_run8 : Option (Grid 11) := box36647_1_gram47_run8Rows.map Grid.ofRows
private theorem box36647_1_gram47_run8_eq : (box36647_1_gram47_run0.bind (run row36647Orientation.signs 8 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a96440515021)) = box36647_1_gram47_run8 := by decide +kernel

private def box36647_1_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram47_run8.bind (run row36647Orientation.signs 8 0x82738742725482737492874272548273749287423210725474923120321072547492))).map Grid.toRows)
private def box36647_1_gram47_run16 : Option (Grid 11) := box36647_1_gram47_run16Rows.map Grid.ofRows
private theorem box36647_1_gram47_run16_eq : (box36647_1_gram47_run8.bind (run row36647Orientation.signs 8 0x82738742725482737492874272548273749287423210725474923120321072547492)) = box36647_1_gram47_run16 := by decide +kernel

private def box36647_1_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram47_run16.bind (run row36647Orientation.signs 8 0x827387427254827374928742725482737492))).map Grid.toRows)
private def box36647_1_gram47_run24 : Option (Grid 11) := box36647_1_gram47_run24Rows.map Grid.ofRows
private theorem box36647_1_gram47_run24_eq : (box36647_1_gram47_run16.bind (run row36647Orientation.signs 8 0x827387427254827374928742725482737492)) = box36647_1_gram47_run24 := by decide +kernel

private def box36647_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram47_run24.bind (run row36647Orientation.signs 1 0x8273))).map Grid.toRows)
private def box36647_1_gram47_run32 : Option (Grid 11) := box36647_1_gram47_run32Rows.map Grid.ofRows
private theorem box36647_1_gram47_run32_eq : (box36647_1_gram47_run24.bind (run row36647Orientation.signs 1 0x8273)) = box36647_1_gram47_run32 := by decide +kernel

private theorem box36647_1_gram47_run : box36647_1_gram46_left.bind (run row36647Orientation.signs 33 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a964405150217495a465a26542652165956461546152) = box36647_1_gram47_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a964405150217495a465a26542652165956461546152 box36647_1_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a96440515021 box36647_1_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x82738742725482737492874272548273749287423210725474923120321072547492 box36647_1_gram47_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x827387427254827374928742725482737492 box36647_1_gram47_run24_eq (box36647_1_gram47_run32_eq))))

private def box36647_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram47_run32 0 0 4 5 (52528307726316) false).map Grid.toRows)
private def box36647_1_gram47_left : Option (Grid 11) := box36647_1_gram47_leftRows.map Grid.ofRows
private theorem box36647_1_gram47_left_eq : splitChild? row36647Orientation.signs box36647_1_gram47_run32 0 0 4 5 (52528307726316) false = box36647_1_gram47_left := by decide +kernel

private def box36647_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram47_run32 0 0 4 5 (52528307726316) true).map Grid.toRows)
private def box36647_1_gram47_right : Option (Grid 11) := box36647_1_gram47_rightRows.map Grid.ofRows
private theorem box36647_1_gram47_right_eq : splitChild? row36647Orientation.signs box36647_1_gram47_run32 0 0 4 5 (52528307726316) true = box36647_1_gram47_right := by decide +kernel

private def box36647_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram47_left.bind (run row36647Orientation.signs 8 0x721071547083749287428041702182a681a64265216586a472547154615482737492a452874242514051))).map Grid.toRows)
private def box36647_1_gram48_run0 : Option (Grid 11) := box36647_1_gram48_run0Rows.map Grid.ofRows
private theorem box36647_1_gram48_run0_eq : (box36647_1_gram47_left.bind (run row36647Orientation.signs 8 0x721071547083749287428041702182a681a64265216586a472547154615482737492a452874242514051)) = box36647_1_gram48_run0 := by decide +kernel

private def box36647_1_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram48_run0.bind (run row36647Orientation.signs 8 0x721071547083749287428041702182a681a64265216586a47254))).map Grid.toRows)
private def box36647_1_gram48_run8 : Option (Grid 11) := box36647_1_gram48_run8Rows.map Grid.ofRows
private theorem box36647_1_gram48_run8_eq : (box36647_1_gram48_run0.bind (run row36647Orientation.signs 8 0x721071547083749287428041702182a681a64265216586a47254)) = box36647_1_gram48_run8 := by decide +kernel

private def box36647_1_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram48_run8.bind (run row36647Orientation.signs 5 0x72107154708374928742))).map Grid.toRows)
private def box36647_1_gram48_run16 : Option (Grid 11) := box36647_1_gram48_run16Rows.map Grid.ofRows
private theorem box36647_1_gram48_run16_eq : (box36647_1_gram48_run8.bind (run row36647Orientation.signs 5 0x72107154708374928742)) = box36647_1_gram48_run16 := by decide +kernel

private theorem box36647_1_gram48_run : box36647_1_gram47_left.bind (run row36647Orientation.signs 21 0x721071547083749287428041702182a681a64265216586a472547154615482737492a452874242514051) = box36647_1_gram48_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x721071547083749287428041702182a681a64265216586a472547154615482737492a452874242514051 box36647_1_gram48_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x721071547083749287428041702182a681a64265216586a47254 box36647_1_gram48_run8_eq (box36647_1_gram48_run16_eq))

def box36647_1_gram48 : Tree 11 := .close 21 0x721071547083749287428041702182a681a64265216586a472547154615482737492a452874242514051
private theorem box36647_1_gram48_checked : box36647_1_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram48_run (by decide +kernel)

private def box36647_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram47_right.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a472547154615482737492a46287424251))).map Grid.toRows)
private def box36647_1_gram49_run0 : Option (Grid 11) := box36647_1_gram49_run0Rows.map Grid.ofRows
private theorem box36647_1_gram49_run0_eq : (box36647_1_gram47_right.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a472547154615482737492a46287424251)) = box36647_1_gram49_run0 := by decide +kernel

private def box36647_1_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram49_run0.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a4))).map Grid.toRows)
private def box36647_1_gram49_run8 : Option (Grid 11) := box36647_1_gram49_run8Rows.map Grid.ofRows
private theorem box36647_1_gram49_run8_eq : (box36647_1_gram49_run0.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a4)) = box36647_1_gram49_run8 := by decide +kernel

private def box36647_1_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram49_run8.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a462a052874250424051))).map Grid.toRows)
private def box36647_1_gram49_run16 : Option (Grid 11) := box36647_1_gram49_run16Rows.map Grid.ofRows
private theorem box36647_1_gram49_run16_eq : (box36647_1_gram49_run8.bind (run row36647Orientation.signs 8 0x804140a881a686a48073a462a052874250424051)) = box36647_1_gram49_run16 := by decide +kernel

private def box36647_1_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram49_run16.bind (run row36647Orientation.signs 2 0x804140a8))).map Grid.toRows)
private def box36647_1_gram49_run24 : Option (Grid 11) := box36647_1_gram49_run24Rows.map Grid.ofRows
private theorem box36647_1_gram49_run24_eq : (box36647_1_gram49_run16.bind (run row36647Orientation.signs 2 0x804140a8)) = box36647_1_gram49_run24 := by decide +kernel

private theorem box36647_1_gram49_run : box36647_1_gram47_right.bind (run row36647Orientation.signs 26 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a472547154615482737492a46287424251) = box36647_1_gram49_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a472547154615482737492a46287424251 box36647_1_gram49_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a4 box36647_1_gram49_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x804140a881a686a48073a462a052874250424051 box36647_1_gram49_run16_eq (box36647_1_gram49_run24_eq)))

def box36647_1_gram49 : Tree 11 := .close 26 0x804140a881a686a48073a462a05287425042405180417021502182a681a64265216586a472547154615482737492a46287424251
private theorem box36647_1_gram49_checked : box36647_1_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram49_run (by decide +kernel)

def box36647_1_gram47 : Tree 11 := .split 33 0x827387427254827374928742725482737492874232107254749231203210725474923120321092a682a686a4a964405150217495a465a26542652165956461546152 4 5 (52528307726316) box36647_1_gram48 box36647_1_gram49
private theorem box36647_1_gram47_checked : box36647_1_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram47_run box36647_1_gram47_left_eq box36647_1_gram47_right_eq box36647_1_gram48_checked box36647_1_gram49_checked

private def box36647_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram46_right.bind (run row36647Orientation.signs 4 0x5021426521656154))).map Grid.toRows)
private def box36647_1_gram50_run0 : Option (Grid 11) := box36647_1_gram50_run0Rows.map Grid.ofRows
private theorem box36647_1_gram50_run0_eq : (box36647_1_gram46_right.bind (run row36647Orientation.signs 4 0x5021426521656154)) = box36647_1_gram50_run0 := by decide +kernel

private theorem box36647_1_gram50_run : box36647_1_gram46_right.bind (run row36647Orientation.signs 4 0x5021426521656154) = box36647_1_gram50_run0 :=
  box36647_1_gram50_run0_eq

private def box36647_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram50_run0 0 0 4 5 (52528307726316) false).map Grid.toRows)
private def box36647_1_gram50_left : Option (Grid 11) := box36647_1_gram50_leftRows.map Grid.ofRows
private theorem box36647_1_gram50_left_eq : splitChild? row36647Orientation.signs box36647_1_gram50_run0 0 0 4 5 (52528307726316) false = box36647_1_gram50_left := by decide +kernel

private def box36647_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram50_run0 0 0 4 5 (52528307726316) true).map Grid.toRows)
private def box36647_1_gram50_right : Option (Grid 11) := box36647_1_gram50_rightRows.map Grid.ofRows
private theorem box36647_1_gram50_right_eq : splitChild? row36647Orientation.signs box36647_1_gram50_run0 0 0 4 5 (52528307726316) true = box36647_1_gram50_right := by decide +kernel

private def box36647_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram50_left.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a1658694819498649564916491546154546264526152654242514051))).map Grid.toRows)
private def box36647_1_gram51_run0 : Option (Grid 11) := box36647_1_gram51_run0Rows.map Grid.ofRows
private theorem box36647_1_gram51_run0_eq : (box36647_1_gram50_left.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a1658694819498649564916491546154546264526152654242514051)) = box36647_1_gram51_run0 := by decide +kernel

private def box36647_1_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram51_run0.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a16586948194986495649164))).map Grid.toRows)
private def box36647_1_gram51_run8 : Option (Grid 11) := box36647_1_gram51_run8Rows.map Grid.ofRows
private theorem box36647_1_gram51_run8_eq : (box36647_1_gram51_run0.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a16586948194986495649164)) = box36647_1_gram51_run8 := by decide +kernel

private def box36647_1_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram51_run8.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081925142518041821082a681a621a67495))).map Grid.toRows)
private def box36647_1_gram51_run16 : Option (Grid 11) := box36647_1_gram51_run16Rows.map Grid.ofRows
private theorem box36647_1_gram51_run16_eq : (box36647_1_gram51_run8.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081925142518041821082a681a621a67495)) = box36647_1_gram51_run16 := by decide +kernel

private def box36647_1_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram51_run16.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081))).map Grid.toRows)
private def box36647_1_gram51_run24 : Option (Grid 11) := box36647_1_gram51_run24Rows.map Grid.ofRows
private theorem box36647_1_gram51_run24_eq : (box36647_1_gram51_run16.bind (run row36647Orientation.signs 8 0x705470838073749254628742704250424081)) = box36647_1_gram51_run24 := by decide +kernel

private def box36647_1_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram51_run24.bind (run row36647Orientation.signs 1 0x7054))).map Grid.toRows)
private def box36647_1_gram51_run32 : Option (Grid 11) := box36647_1_gram51_run32Rows.map Grid.ofRows
private theorem box36647_1_gram51_run32_eq : (box36647_1_gram51_run24.bind (run row36647Orientation.signs 1 0x7054)) = box36647_1_gram51_run32 := by decide +kernel

private theorem box36647_1_gram51_run : box36647_1_gram50_left.bind (run row36647Orientation.signs 33 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a1658694819498649564916491546154546264526152654242514051) = box36647_1_gram51_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a1658694819498649564916491546154546264526152654242514051 box36647_1_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a16586948194986495649164 box36647_1_gram51_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x705470838073749254628742704250424081925142518041821082a681a621a67495 box36647_1_gram51_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x705470838073749254628742704250424081 box36647_1_gram51_run24_eq (box36647_1_gram51_run32_eq))))

def box36647_1_gram51 : Tree 11 := .close 33 0x705470838073749254628742704250424081925142518041821082a681a621a67495a2654265a1658694819498649564916491546154546264526152654242514051
private theorem box36647_1_gram51_checked : box36647_1_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram51_run (by decide +kernel)

private def box36647_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram50_right.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_1_gram52_run0 : Option (Grid 11) := box36647_1_gram52_run0Rows.map Grid.ofRows
private theorem box36647_1_gram52_run0_eq : (box36647_1_gram50_right.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_1_gram52_run0 := by decide +kernel

private theorem box36647_1_gram52_run : box36647_1_gram50_right.bind (run row36647Orientation.signs 2 0x54624251) = box36647_1_gram52_run0 :=
  box36647_1_gram52_run0_eq

def box36647_1_gram52 : Tree 11 := .close 2 0x54624251
private theorem box36647_1_gram52_checked : box36647_1_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram52_run (by decide +kernel)

def box36647_1_gram50 : Tree 11 := .split 4 0x5021426521656154 4 5 (52528307726316) box36647_1_gram51 box36647_1_gram52
private theorem box36647_1_gram50_checked : box36647_1_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram50_run box36647_1_gram50_left_eq box36647_1_gram50_right_eq box36647_1_gram51_checked box36647_1_gram52_checked

def box36647_1_gram46 : Tree 11 := .split 5 0xa45242a6a49686949564 5 6 (65487321938682) box36647_1_gram47 box36647_1_gram50
private theorem box36647_1_gram46_checked : box36647_1_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram45_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram46_run box36647_1_gram46_left_eq box36647_1_gram46_right_eq box36647_1_gram47_checked box36647_1_gram50_checked

private def box36647_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram45_right.bind (run row36647Orientation.signs 2 0x546242a6))).map Grid.toRows)
private def box36647_1_gram53_run0 : Option (Grid 11) := box36647_1_gram53_run0Rows.map Grid.ofRows
private theorem box36647_1_gram53_run0_eq : (box36647_1_gram45_right.bind (run row36647Orientation.signs 2 0x546242a6)) = box36647_1_gram53_run0 := by decide +kernel

private theorem box36647_1_gram53_run : box36647_1_gram45_right.bind (run row36647Orientation.signs 2 0x546242a6) = box36647_1_gram53_run0 :=
  box36647_1_gram53_run0_eq

def box36647_1_gram53 : Tree 11 := .close 2 0x546242a6
private theorem box36647_1_gram53_checked : box36647_1_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram53_run (by decide +kernel)

def box36647_1_gram45 : Tree 11 := .split 9 0x425121a661949154615221a6619495649154 4 6 (-169159435637610) box36647_1_gram46 box36647_1_gram53
private theorem box36647_1_gram45_checked : box36647_1_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram45_run box36647_1_gram45_left_eq box36647_1_gram45_right_eq box36647_1_gram46_checked box36647_1_gram53_checked

private def box36647_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram44_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_1_gram54_run0 : Option (Grid 11) := box36647_1_gram54_run0Rows.map Grid.ofRows
private theorem box36647_1_gram54_run0_eq : (box36647_1_gram44_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_1_gram54_run0 := by decide +kernel

private theorem box36647_1_gram54_run : box36647_1_gram44_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_1_gram54_run0 :=
  box36647_1_gram54_run0_eq

private def box36647_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram54_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram54_left : Option (Grid 11) := box36647_1_gram54_leftRows.map Grid.ofRows
private theorem box36647_1_gram54_left_eq : splitChild? row36647Orientation.signs box36647_1_gram54_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram54_left := by decide +kernel

private def box36647_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram54_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram54_right : Option (Grid 11) := box36647_1_gram54_rightRows.map Grid.ofRows
private theorem box36647_1_gram54_right_eq : splitChild? row36647Orientation.signs box36647_1_gram54_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram54_right := by decide +kernel

private def box36647_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram54_left.bind (run row36647Orientation.signs 8 0x31202154425121a66194a964915442a6a49686949564))).map Grid.toRows)
private def box36647_1_gram55_run0 : Option (Grid 11) := box36647_1_gram55_run0Rows.map Grid.ofRows
private theorem box36647_1_gram55_run0_eq : (box36647_1_gram54_left.bind (run row36647Orientation.signs 8 0x31202154425121a66194a964915442a6a49686949564)) = box36647_1_gram55_run0 := by decide +kernel

private def box36647_1_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram55_run0.bind (run row36647Orientation.signs 3 0x312021544251))).map Grid.toRows)
private def box36647_1_gram55_run8 : Option (Grid 11) := box36647_1_gram55_run8Rows.map Grid.ofRows
private theorem box36647_1_gram55_run8_eq : (box36647_1_gram55_run0.bind (run row36647Orientation.signs 3 0x312021544251)) = box36647_1_gram55_run8 := by decide +kernel

private theorem box36647_1_gram55_run : box36647_1_gram54_left.bind (run row36647Orientation.signs 11 0x31202154425121a66194a964915442a6a49686949564) = box36647_1_gram55_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x31202154425121a66194a964915442a6a49686949564 box36647_1_gram55_run0_eq (box36647_1_gram55_run8_eq)

private def box36647_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram55_run8 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram55_left : Option (Grid 11) := box36647_1_gram55_leftRows.map Grid.ofRows
private theorem box36647_1_gram55_left_eq : splitChild? row36647Orientation.signs box36647_1_gram55_run8 0 0 5 6 (65487321938682) false = box36647_1_gram55_left := by decide +kernel

private def box36647_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram55_run8 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram55_right : Option (Grid 11) := box36647_1_gram55_rightRows.map Grid.ofRows
private theorem box36647_1_gram55_right_eq : splitChild? row36647Orientation.signs box36647_1_gram55_run8 0 0 5 6 (65487321938682) true = box36647_1_gram55_right := by decide +kernel

private def box36647_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram55_left.bind (run row36647Orientation.signs 8 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a681a67495a26542652165956461546152))).map Grid.toRows)
private def box36647_1_gram56_run0 : Option (Grid 11) := box36647_1_gram56_run0Rows.map Grid.ofRows
private theorem box36647_1_gram56_run0_eq : (box36647_1_gram55_left.bind (run row36647Orientation.signs 8 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a681a67495a26542652165956461546152)) = box36647_1_gram56_run0 := by decide +kernel

private def box36647_1_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram56_run0.bind (run row36647Orientation.signs 8 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a6))).map Grid.toRows)
private def box36647_1_gram56_run8 : Option (Grid 11) := box36647_1_gram56_run8Rows.map Grid.ofRows
private theorem box36647_1_gram56_run8_eq : (box36647_1_gram56_run0.bind (run row36647Orientation.signs 8 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a6)) = box36647_1_gram56_run8 := by decide +kernel

private def box36647_1_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram56_run8.bind (run row36647Orientation.signs 8 0x87323210318443728742321031848273437287423210))).map Grid.toRows)
private def box36647_1_gram56_run16 : Option (Grid 11) := box36647_1_gram56_run16Rows.map Grid.ofRows
private theorem box36647_1_gram56_run16_eq : (box36647_1_gram56_run8.bind (run row36647Orientation.signs 8 0x87323210318443728742321031848273437287423210)) = box36647_1_gram56_run16 := by decide +kernel

private def box36647_1_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram56_run16.bind (run row36647Orientation.signs 3 0x873232103184))).map Grid.toRows)
private def box36647_1_gram56_run24 : Option (Grid 11) := box36647_1_gram56_run24Rows.map Grid.ofRows
private theorem box36647_1_gram56_run24_eq : (box36647_1_gram56_run16.bind (run row36647Orientation.signs 3 0x873232103184)) = box36647_1_gram56_run24 := by decide +kernel

private theorem box36647_1_gram56_run : box36647_1_gram55_left.bind (run row36647Orientation.signs 27 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a681a67495a26542652165956461546152) = box36647_1_gram56_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a681a67495a26542652165956461546152 box36647_1_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a6 box36647_1_gram56_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x87323210318443728742321031848273437287423210 box36647_1_gram56_run16_eq (box36647_1_gram56_run24_eq)))

def box36647_1_gram56 : Tree 11 := .close 27 0x8732321031844372874232103184827343728742321074923120321092a6a9613120321082a681a67495a26542652165956461546152
private theorem box36647_1_gram56_checked : box36647_1_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram56_run (by decide +kernel)

private def box36647_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram55_right.bind (run row36647Orientation.signs 8 0x6542425142a65462a452654142a6a465a26561546152))).map Grid.toRows)
private def box36647_1_gram57_run0 : Option (Grid 11) := box36647_1_gram57_run0Rows.map Grid.ofRows
private theorem box36647_1_gram57_run0_eq : (box36647_1_gram55_right.bind (run row36647Orientation.signs 8 0x6542425142a65462a452654142a6a465a26561546152)) = box36647_1_gram57_run0 := by decide +kernel

private def box36647_1_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram57_run0.bind (run row36647Orientation.signs 3 0x6542425142a6))).map Grid.toRows)
private def box36647_1_gram57_run8 : Option (Grid 11) := box36647_1_gram57_run8Rows.map Grid.ofRows
private theorem box36647_1_gram57_run8_eq : (box36647_1_gram57_run0.bind (run row36647Orientation.signs 3 0x6542425142a6)) = box36647_1_gram57_run8 := by decide +kernel

private theorem box36647_1_gram57_run : box36647_1_gram55_right.bind (run row36647Orientation.signs 11 0x6542425142a65462a452654142a6a465a26561546152) = box36647_1_gram57_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x6542425142a65462a452654142a6a465a26561546152 box36647_1_gram57_run0_eq (box36647_1_gram57_run8_eq)

def box36647_1_gram57 : Tree 11 := .close 11 0x6542425142a65462a452654142a6a465a26561546152
private theorem box36647_1_gram57_checked : box36647_1_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram57_run (by decide +kernel)

def box36647_1_gram55 : Tree 11 := .split 11 0x31202154425121a66194a964915442a6a49686949564 5 6 (65487321938682) box36647_1_gram56 box36647_1_gram57
private theorem box36647_1_gram55_checked : box36647_1_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram54_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram55_run box36647_1_gram55_left_eq box36647_1_gram55_right_eq box36647_1_gram56_checked box36647_1_gram57_checked

private def box36647_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram54_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194))).map Grid.toRows)
private def box36647_1_gram58_run0 : Option (Grid 11) := box36647_1_gram58_run0Rows.map Grid.ofRows
private theorem box36647_1_gram58_run0_eq : (box36647_1_gram54_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194)) = box36647_1_gram58_run0 := by decide +kernel

private theorem box36647_1_gram58_run : box36647_1_gram54_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194) = box36647_1_gram58_run0 :=
  box36647_1_gram58_run0_eq

def box36647_1_gram58 : Tree 11 := .close 6 0x54626542425142a621a66194
private theorem box36647_1_gram58_checked : box36647_1_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram58_run (by decide +kernel)

def box36647_1_gram54 : Tree 11 := .split 2 0x91549564 4 6 (-169159435637610) box36647_1_gram55 box36647_1_gram58
private theorem box36647_1_gram54_checked : box36647_1_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram54_run box36647_1_gram54_left_eq box36647_1_gram54_right_eq box36647_1_gram55_checked box36647_1_gram58_checked

def box36647_1_gram44 : Tree 11 := .split 1 0x9564 4 5 (65487321938682) box36647_1_gram45 box36647_1_gram54
private theorem box36647_1_gram44_checked : box36647_1_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram44_run box36647_1_gram44_left_eq box36647_1_gram44_right_eq box36647_1_gram45_checked box36647_1_gram54_checked

def box36647_1_gram38 : Tree 11 := .split 2 0xa4968694 5 6 (39569293513950) box36647_1_gram39 box36647_1_gram44
private theorem box36647_1_gram38_checked : box36647_1_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram38_run box36647_1_gram38_left_eq box36647_1_gram38_right_eq box36647_1_gram39_checked box36647_1_gram44_checked

private def box36647_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram37_right.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a595646542425121a66194915442a69564))).map Grid.toRows)
private def box36647_1_gram59_run0 : Option (Grid 11) := box36647_1_gram59_run0Rows.map Grid.ofRows
private theorem box36647_1_gram59_run0_eq : (box36647_1_gram37_right.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a595646542425121a66194915442a69564)) = box36647_1_gram59_run0 := by decide +kernel

private def box36647_1_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram59_run0.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a5))).map Grid.toRows)
private def box36647_1_gram59_run8 : Option (Grid 11) := box36647_1_gram59_run8Rows.map Grid.ofRows
private theorem box36647_1_gram59_run8_eq : (box36647_1_gram59_run0.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a5)) = box36647_1_gram59_run8 := by decide +kernel

private def box36647_1_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram59_run8.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6))).map Grid.toRows)
private def box36647_1_gram59_run16 : Option (Grid 11) := box36647_1_gram59_run16Rows.map Grid.ofRows
private theorem box36647_1_gram59_run16_eq : (box36647_1_gram59_run8.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6)) = box36647_1_gram59_run16 := by decide +kernel

private def box36647_1_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram59_run16.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a46265424251))).map Grid.toRows)
private def box36647_1_gram59_run24 : Option (Grid 11) := box36647_1_gram59_run24Rows.map Grid.ofRows
private theorem box36647_1_gram59_run24_eq : (box36647_1_gram59_run16.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661a5619495649154a46265424251)) = box36647_1_gram59_run24 := by decide +kernel

private def box36647_1_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram59_run24.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a6))).map Grid.toRows)
private def box36647_1_gram59_run32 : Option (Grid 11) := box36647_1_gram59_run32Rows.map Grid.ofRows
private theorem box36647_1_gram59_run32_eq : (box36647_1_gram59_run24.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a6)) = box36647_1_gram59_run32 := by decide +kernel

private theorem box36647_1_gram59_run : box36647_1_gram37_right.bind (run row36647Orientation.signs 40 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a595646542425121a66194915442a69564) = box36647_1_gram59_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a595646542425121a66194915442a69564 box36647_1_gram59_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a5 box36647_1_gram59_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6 box36647_1_gram59_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa652654161a5619491546542425142a621a661a5619495649154a46265424251 box36647_1_gram59_run24_eq (box36647_1_gram59_run32_eq))))

def box36647_1_gram59 : Tree 11 := .close 40 0xa652654161a5619491546542425142a621a661a5619495649154a4626542425142a621a661a5a462a4526542425121a6a2656194956491546542425121a661a595646542425121a66194915442a69564
private theorem box36647_1_gram59_checked : box36647_1_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram59_run (by decide +kernel)

def box36647_1_gram37 : Tree 11 := .split 0 0x0 4 6 (-143241407212878) box36647_1_gram38 box36647_1_gram59
theorem box36647_1_gram37_checked : box36647_1_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram37_run box36647_1_gram37_left_eq box36647_1_gram37_right_eq box36647_1_gram38_checked box36647_1_gram59_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
