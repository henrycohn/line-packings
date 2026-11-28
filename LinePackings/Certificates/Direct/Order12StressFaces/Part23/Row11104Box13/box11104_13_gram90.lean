module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13.Bounds

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram50_right.bind (run row11104Orientation.signs 6 0x726392433240936465434031))).map Grid.toRows)
private def box11104_13_gram90_run0 : Option (Grid 12) := box11104_13_gram90_run0Rows.map Grid.ofRows
private theorem box11104_13_gram90_run0_eq : (box11104_13_gram50_right.bind (run row11104Orientation.signs 6 0x726392433240936465434031)) = box11104_13_gram90_run0 := by decide +kernel

private theorem box11104_13_gram90_run : box11104_13_gram50_right.bind (run row11104Orientation.signs 6 0x726392433240936465434031) = box11104_13_gram90_run0 :=
  box11104_13_gram90_run0_eq

private def box11104_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram90_run0 0 0 3 6 (90507027141006) false).map Grid.toRows)
private def box11104_13_gram90_left : Option (Grid 12) := box11104_13_gram90_leftRows.map Grid.ofRows
private theorem box11104_13_gram90_left_eq : splitChild? row11104Orientation.signs box11104_13_gram90_run0 0 0 3 6 (90507027141006) false = box11104_13_gram90_left := by decide +kernel

private def box11104_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram90_run0 0 0 3 6 (90507027141006) true).map Grid.toRows)
private def box11104_13_gram90_right : Option (Grid 12) := box11104_13_gram90_rightRows.map Grid.ofRows
private theorem box11104_13_gram90_right_eq : splitChild? row11104Orientation.signs box11104_13_gram90_run0 0 0 3 6 (90507027141006) true = box11104_13_gram90_right := by decide +kernel

private def box11104_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram90_left.bind (run row11104Orientation.signs 4 0xa254546375626532))).map Grid.toRows)
private def box11104_13_gram91_run0 : Option (Grid 12) := box11104_13_gram91_run0Rows.map Grid.ofRows
private theorem box11104_13_gram91_run0_eq : (box11104_13_gram90_left.bind (run row11104Orientation.signs 4 0xa254546375626532)) = box11104_13_gram91_run0 := by decide +kernel

private theorem box11104_13_gram91_run : box11104_13_gram90_left.bind (run row11104Orientation.signs 4 0xa254546375626532) = box11104_13_gram91_run0 :=
  box11104_13_gram91_run0_eq

private def box11104_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram91_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11104_13_gram91_left : Option (Grid 12) := box11104_13_gram91_leftRows.map Grid.ofRows
private theorem box11104_13_gram91_left_eq : splitChild? row11104Orientation.signs box11104_13_gram91_run0 0 0 3 4 (85743634662212) false = box11104_13_gram91_left := by decide +kernel

private def box11104_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram91_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11104_13_gram91_right : Option (Grid 12) := box11104_13_gram91_rightRows.map Grid.ofRows
private theorem box11104_13_gram91_right_eq : splitChild? row11104Orientation.signs box11104_13_gram91_run0 0 0 3 4 (85743634662212) true = box11104_13_gram91_right := by decide +kernel

private def box11104_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram91_left.bind (run row11104Orientation.signs 32 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563726342637063a2539143504393629062604265325432a341a3403240b098a197a097926442639143214390433240b39893644263614390627432603240313240))).map Grid.toRows)
private def box11104_13_gram92_run0 : Option (Grid 12) := box11104_13_gram92_run0Rows.map Grid.ofRows
private theorem box11104_13_gram92_run0_eq : (box11104_13_gram91_left.bind (run row11104Orientation.signs 32 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563726342637063a2539143504393629062604265325432a341a3403240b098a197a097926442639143214390433240b39893644263614390627432603240313240)) = box11104_13_gram92_run0 := by decide +kernel

private def box11104_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram92_run0.bind (run row11104Orientation.signs 32 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563))).map Grid.toRows)
private def box11104_13_gram92_run32 : Option (Grid 12) := box11104_13_gram92_run32Rows.map Grid.ofRows
private theorem box11104_13_gram92_run32_eq : (box11104_13_gram92_run0.bind (run row11104Orientation.signs 32 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563)) = box11104_13_gram92_run32 := by decide +kernel

private def box11104_13_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram92_run32.bind (run row11104Orientation.signs 11 0xb5408043a0428490b480a2538043a3418490a1979143))).map Grid.toRows)
private def box11104_13_gram92_run64 : Option (Grid 12) := box11104_13_gram92_run64Rows.map Grid.ofRows
private theorem box11104_13_gram92_run64_eq : (box11104_13_gram92_run32.bind (run row11104Orientation.signs 11 0xb5408043a0428490b480a2538043a3418490a1979143)) = box11104_13_gram92_run64 := by decide +kernel

private theorem box11104_13_gram92_run : box11104_13_gram91_left.bind (run row11104Orientation.signs 75 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563726342637063a2539143504393629062604265325432a341a3403240b098a197a097926442639143214390433240b39893644263614390627432603240313240) = box11104_13_gram92_run64 :=
  run_from_eq row11104Orientation.signs 32 43 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563726342637063a2539143504393629062604265325432a341a3403240b098a197a097926442639143214390433240b39893644263614390627432603240313240 box11104_13_gram92_run0_eq (run_from_eq row11104Orientation.signs 32 11 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563 box11104_13_gram92_run32_eq (box11104_13_gram92_run64_eq))

private def box11104_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram92_run64 0 0 3 6 (80036237967893) false).map Grid.toRows)
private def box11104_13_gram92_left : Option (Grid 12) := box11104_13_gram92_leftRows.map Grid.ofRows
private theorem box11104_13_gram92_left_eq : splitChild? row11104Orientation.signs box11104_13_gram92_run64 0 0 3 6 (80036237967893) false = box11104_13_gram92_left := by decide +kernel

private def box11104_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram92_run64 0 0 3 6 (80036237967893) true).map Grid.toRows)
private def box11104_13_gram92_right : Option (Grid 12) := box11104_13_gram92_rightRows.map Grid.ofRows
private theorem box11104_13_gram92_right_eq : splitChild? row11104Orientation.signs box11104_13_gram92_run64 0 0 3 6 (80036237967893) true = box11104_13_gram92_right := by decide +kernel

private def box11104_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram92_left.bind (run row11104Orientation.signs 32 0xa3b2b372a34232b7b376b685b285b573b273a2538643a2438243b3a2a372a342849075b8b297b285b574a274926454a37563a2538243a372906265325432a34160318490b480b54082403240a7b9b0a975b8b497a197b097a097a2749764b2738763746354637263426371637063914361436043936290626031))).map Grid.toRows)
private def box11104_13_gram93_run0 : Option (Grid 12) := box11104_13_gram93_run0Rows.map Grid.ofRows
private theorem box11104_13_gram93_run0_eq : (box11104_13_gram92_left.bind (run row11104Orientation.signs 32 0xa3b2b372a34232b7b376b685b285b573b273a2538643a2438243b3a2a372a342849075b8b297b285b574a274926454a37563a2538243a372906265325432a34160318490b480b54082403240a7b9b0a975b8b497a197b097a097a2749764b2738763746354637263426371637063914361436043936290626031)) = box11104_13_gram93_run0 := by decide +kernel

private def box11104_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram93_run0.bind (run row11104Orientation.signs 29 0xa3b2b372a34232b7b376b685b285b573b273a2538643a2438243b3a2a372a342849075b8b297b285b574a274926454a37563a2538243a3729062))).map Grid.toRows)
private def box11104_13_gram93_run32 : Option (Grid 12) := box11104_13_gram93_run32Rows.map Grid.ofRows
private theorem box11104_13_gram93_run32_eq : (box11104_13_gram93_run0.bind (run row11104Orientation.signs 29 0xa3b2b372a34232b7b376b685b285b573b273a2538643a2438243b3a2a372a342849075b8b297b285b574a274926454a37563a2538243a3729062)) = box11104_13_gram93_run32 := by decide +kernel

private theorem box11104_13_gram93_run : box11104_13_gram92_left.bind (run row11104Orientation.signs 61 0xa3b2b372a34232b7b376b685b285b573b273a2538643a2438243b3a2a372a342849075b8b297b285b574a274926454a37563a2538243a372906265325432a34160318490b480b54082403240a7b9b0a975b8b497a197b097a097a2749764b2738763746354637263426371637063914361436043936290626031) = box11104_13_gram93_run32 :=
  run_from_eq row11104Orientation.signs 32 29 0xa3b2b372a34232b7b376b685b285b573b273a2538643a2438243b3a2a372a342849075b8b297b285b574a274926454a37563a2538243a372906265325432a34160318490b480b54082403240a7b9b0a975b8b497a197b097a097a2749764b2738763746354637263426371637063914361436043936290626031 box11104_13_gram93_run0_eq (box11104_13_gram93_run32_eq)

def box11104_13_gram93 : Tree 12 := .close 61 0xa3b2b372a34232b7b376b685b285b573b273a2538643a2438243b3a2a372a342849075b8b297b285b574a274926454a37563a2538243a372906265325432a34160318490b480b54082403240a7b9b0a975b8b497a197b097a097a2749764b2738763746354637263426371637063914361436043936290626031
private theorem box11104_13_gram93_checked : box11104_13_gram93.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box11104_13_gram93_run (by decide +kernel)

private def box11104_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram92_right.bind (run row11104Orientation.signs 32 0x32b7b386b685b2853264b5737563726386438243b3a2b592a372956243626532a3418490324075b8b297a197b2a5b584a274976492643264b27387638463746372634263))).map Grid.toRows)
private def box11104_13_gram94_run0 : Option (Grid 12) := box11104_13_gram94_run0Rows.map Grid.ofRows
private theorem box11104_13_gram94_run0_eq : (box11104_13_gram92_right.bind (run row11104Orientation.signs 32 0x32b7b386b685b2853264b5737563726386438243b3a2b592a372956243626532a3418490324075b8b297a197b2a5b584a274976492643264b27387638463746372634263)) = box11104_13_gram94_run0 := by decide +kernel

private def box11104_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram94_run0.bind (run row11104Orientation.signs 2 0x32b7b386))).map Grid.toRows)
private def box11104_13_gram94_run32 : Option (Grid 12) := box11104_13_gram94_run32Rows.map Grid.ofRows
private theorem box11104_13_gram94_run32_eq : (box11104_13_gram94_run0.bind (run row11104Orientation.signs 2 0x32b7b386)) = box11104_13_gram94_run32 := by decide +kernel

private theorem box11104_13_gram94_run : box11104_13_gram92_right.bind (run row11104Orientation.signs 34 0x32b7b386b685b2853264b5737563726386438243b3a2b592a372956243626532a3418490324075b8b297a197b2a5b584a274976492643264b27387638463746372634263) = box11104_13_gram94_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x32b7b386b685b2853264b5737563726386438243b3a2b592a372956243626532a3418490324075b8b297a197b2a5b584a274976492643264b27387638463746372634263 box11104_13_gram94_run0_eq (box11104_13_gram94_run32_eq)

def box11104_13_gram94 : Tree 12 := .close 34 0x32b7b386b685b2853264b5737563726386438243b3a2b592a372956243626532a3418490324075b8b297a197b2a5b584a274976492643264b27387638463746372634263
private theorem box11104_13_gram94_checked : box11104_13_gram94.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram94_run (by decide +kernel)

def box11104_13_gram92 : Tree 12 := .split 75 0xb5408043a0428490b480a2538043a3418490a19791438043a732a341b4908490a3409340a197b097a09770638753a253914380439062a0426042a732a341543272618490a34093403240a197a097b5849264b0737563726342637063a2539143504393629062604265325432a341a3403240b098a197a097926442639143214390433240b39893644263614390627432603240313240 3 6 (80036237967893) box11104_13_gram93 box11104_13_gram94
private theorem box11104_13_gram92_checked : box11104_13_gram92.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram91_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram92_run box11104_13_gram92_left_eq box11104_13_gram92_right_eq box11104_13_gram93_checked box11104_13_gram94_checked

private def box11104_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram91_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_13_gram95_run0 : Option (Grid 12) := box11104_13_gram95_run0Rows.map Grid.ofRows
private theorem box11104_13_gram95_run0_eq : (box11104_13_gram91_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_13_gram95_run0 := by decide +kernel

private theorem box11104_13_gram95_run : box11104_13_gram91_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_13_gram95_run0 :=
  box11104_13_gram95_run0_eq

def box11104_13_gram95 : Tree 12 := .close 3 0x432032644031
private theorem box11104_13_gram95_checked : box11104_13_gram95.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram95_run (by decide +kernel)

def box11104_13_gram91 : Tree 12 := .split 4 0xa254546375626532 3 4 (85743634662212) box11104_13_gram92 box11104_13_gram95
private theorem box11104_13_gram91_checked : box11104_13_gram91.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box11104_13_gram91_run box11104_13_gram91_left_eq box11104_13_gram91_right_eq box11104_13_gram92_checked box11104_13_gram95_checked

private def box11104_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram90_right.bind (run row11104Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11104_13_gram96_run0 : Option (Grid 12) := box11104_13_gram96_run0Rows.map Grid.ofRows
private theorem box11104_13_gram96_run0_eq : (box11104_13_gram90_right.bind (run row11104Orientation.signs 2 0x43203264)) = box11104_13_gram96_run0 := by decide +kernel

private theorem box11104_13_gram96_run : box11104_13_gram90_right.bind (run row11104Orientation.signs 2 0x43203264) = box11104_13_gram96_run0 :=
  box11104_13_gram96_run0_eq

def box11104_13_gram96 : Tree 12 := .close 2 0x43203264
private theorem box11104_13_gram96_checked : box11104_13_gram96.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box11104_13_gram96_run (by decide +kernel)

def box11104_13_gram90 : Tree 12 := .split 6 0x726392433240936465434031 3 6 (90507027141006) box11104_13_gram91 box11104_13_gram96
theorem box11104_13_gram90_checked : box11104_13_gram90.checkToFrom row11104Orientation.signs (fun _ => false) box11104_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box11104_13_gram90_run box11104_13_gram90_left_eq box11104_13_gram90_right_eq box11104_13_gram91_checked box11104_13_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
