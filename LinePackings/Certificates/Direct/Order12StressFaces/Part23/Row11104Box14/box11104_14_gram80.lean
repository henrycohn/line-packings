module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram60_right.bind (run row11104Orientation.signs 9 0x75626532743272633240b397654390414031))).map Grid.toRows)
private def box11104_14_gram80_run0 : Option (Grid 12) := box11104_14_gram80_run0Rows.map Grid.ofRows
private theorem box11104_14_gram80_run0_eq : (box11104_14_gram60_right.bind (run row11104Orientation.signs 9 0x75626532743272633240b397654390414031)) = box11104_14_gram80_run0 := by decide +kernel

private theorem box11104_14_gram80_run : box11104_14_gram60_right.bind (run row11104Orientation.signs 9 0x75626532743272633240b397654390414031) = box11104_14_gram80_run0 :=
  box11104_14_gram80_run0_eq

private def box11104_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram80_run0 0 0 3 6 (80268637575026) false).map Grid.toRows)
private def box11104_14_gram80_left : Option (Grid 12) := box11104_14_gram80_leftRows.map Grid.ofRows
private theorem box11104_14_gram80_left_eq : splitChild? row11104Orientation.signs box11104_14_gram80_run0 0 0 3 6 (80268637575026) false = box11104_14_gram80_left := by decide +kernel

private def box11104_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram80_run0 0 0 3 6 (80268637575026) true).map Grid.toRows)
private def box11104_14_gram80_right : Option (Grid 12) := box11104_14_gram80_rightRows.map Grid.ofRows
private theorem box11104_14_gram80_right_eq : splitChild? row11104Orientation.signs box11104_14_gram80_run0 0 0 3 6 (80268637575026) true = box11104_14_gram80_right := by decide +kernel

private def box11104_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram80_left.bind (run row11104Orientation.signs 11 0xb183426381438493a7b9b39797649364a25474635463))).map Grid.toRows)
private def box11104_14_gram81_run0 : Option (Grid 12) := box11104_14_gram81_run0Rows.map Grid.ofRows
private theorem box11104_14_gram81_run0_eq : (box11104_14_gram80_left.bind (run row11104Orientation.signs 11 0xb183426381438493a7b9b39797649364a25474635463)) = box11104_14_gram81_run0 := by decide +kernel

private theorem box11104_14_gram81_run : box11104_14_gram80_left.bind (run row11104Orientation.signs 11 0xb183426381438493a7b9b39797649364a25474635463) = box11104_14_gram81_run0 :=
  box11104_14_gram81_run0_eq

private def box11104_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram81_run0 0 0 3 4 (57574464720651) false).map Grid.toRows)
private def box11104_14_gram81_left : Option (Grid 12) := box11104_14_gram81_leftRows.map Grid.ofRows
private theorem box11104_14_gram81_left_eq : splitChild? row11104Orientation.signs box11104_14_gram81_run0 0 0 3 4 (57574464720651) false = box11104_14_gram81_left := by decide +kernel

private def box11104_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram81_run0 0 0 3 4 (57574464720651) true).map Grid.toRows)
private def box11104_14_gram81_right : Option (Grid 12) := box11104_14_gram81_rightRows.map Grid.ofRows
private theorem box11104_14_gram81_right_eq : splitChild? row11104Orientation.signs box11104_14_gram81_run0 0 0 3 4 (57574464720651) true = box11104_14_gram81_right := by decide +kernel

private def box11104_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram81_left.bind (run row11104Orientation.signs 32 0x75a4a76475635463a6536532537675a45432a341324054bab497a364a164b483b573756342636532b4903240a7b9b39775a4a67497649364b073746354637063614390436043653240313240))).map Grid.toRows)
private def box11104_14_gram82_run0 : Option (Grid 12) := box11104_14_gram82_run0Rows.map Grid.ofRows
private theorem box11104_14_gram82_run0_eq : (box11104_14_gram81_left.bind (run row11104Orientation.signs 32 0x75a4a76475635463a6536532537675a45432a341324054bab497a364a164b483b573756342636532b4903240a7b9b39775a4a67497649364b073746354637063614390436043653240313240)) = box11104_14_gram82_run0 := by decide +kernel

private def box11104_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram82_run0.bind (run row11104Orientation.signs 6 0x75a4a76475635463a6536532))).map Grid.toRows)
private def box11104_14_gram82_run32 : Option (Grid 12) := box11104_14_gram82_run32Rows.map Grid.ofRows
private theorem box11104_14_gram82_run32_eq : (box11104_14_gram82_run0.bind (run row11104Orientation.signs 6 0x75a4a76475635463a6536532)) = box11104_14_gram82_run32 := by decide +kernel

private theorem box11104_14_gram82_run : box11104_14_gram81_left.bind (run row11104Orientation.signs 38 0x75a4a76475635463a6536532537675a45432a341324054bab497a364a164b483b573756342636532b4903240a7b9b39775a4a67497649364b073746354637063614390436043653240313240) = box11104_14_gram82_run32 :=
  run_from_eq row11104Orientation.signs 32 6 0x75a4a76475635463a6536532537675a45432a341324054bab497a364a164b483b573756342636532b4903240a7b9b39775a4a67497649364b073746354637063614390436043653240313240 box11104_14_gram82_run0_eq (box11104_14_gram82_run32_eq)

def box11104_14_gram82 : Tree 12 := .close 38 0x75a4a76475635463a6536532537675a45432a341324054bab497a364a164b483b573756342636532b4903240a7b9b39775a4a67497649364b073746354637063614390436043653240313240
private theorem box11104_14_gram82_checked : box11104_14_gram82.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram82_run (by decide +kernel)

private def box11104_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram81_right.bind (run row11104Orientation.signs 32 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243914365325432a3418490b540a3403240a7b9b497a197b097a09797649364b483b273b07374635463726342637163706391436143214390436043504340313240))).map Grid.toRows)
private def box11104_14_gram83_run0 : Option (Grid 12) := box11104_14_gram83_run0Rows.map Grid.ofRows
private theorem box11104_14_gram83_run0_eq : (box11104_14_gram81_right.bind (run row11104Orientation.signs 32 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243914365325432a3418490b540a3403240a7b9b497a197b097a09797649364b483b273b07374635463726342637163706391436143214390436043504340313240)) = box11104_14_gram83_run0 := by decide +kernel

private def box11104_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram83_run0.bind (run row11104Orientation.signs 32 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243))).map Grid.toRows)
private def box11104_14_gram83_run32 : Option (Grid 12) := box11104_14_gram83_run32Rows.map Grid.ofRows
private theorem box11104_14_gram83_run32_eq : (box11104_14_gram83_run0.bind (run row11104Orientation.signs 32 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243)) = box11104_14_gram83_run32 := by decide +kernel

private def box11104_14_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram83_run32.bind (run row11104Orientation.signs 3 0xb175b165b5a4))).map Grid.toRows)
private def box11104_14_gram83_run64 : Option (Grid 12) := box11104_14_gram83_run64Rows.map Grid.ofRows
private theorem box11104_14_gram83_run64_eq : (box11104_14_gram83_run32.bind (run row11104Orientation.signs 3 0xb175b165b5a4)) = box11104_14_gram83_run64 := by decide +kernel

private theorem box11104_14_gram83_run : box11104_14_gram81_right.bind (run row11104Orientation.signs 67 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243914365325432a3418490b540a3403240a7b9b497a197b097a09797649364b483b273b07374635463726342637163706391436143214390436043504340313240) = box11104_14_gram83_run64 :=
  run_from_eq row11104Orientation.signs 32 35 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243914365325432a3418490b540a3403240a7b9b497a197b097a09797649364b483b273b07374635463726342637163706391436143214390436043504340313240 box11104_14_gram83_run0_eq (run_from_eq row11104Orientation.signs 32 3 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243 box11104_14_gram83_run32_eq (box11104_14_gram83_run64_eq))

def box11104_14_gram83 : Tree 12 := .close 67 0xb175b165b5a475a451a454a3b483b673b57375635163a1b2b3a2b1a2b472b172653254323240b297b1975376b2a5a36575a4a674a274a7649264726342632163a653a2539243914365325432a3418490b540a3403240a7b9b497a197b097a09797649364b483b273b07374635463726342637163706391436143214390436043504340313240
private theorem box11104_14_gram83_checked : box11104_14_gram83.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram83_run (by decide +kernel)

def box11104_14_gram81 : Tree 12 := .split 11 0xb183426381438493a7b9b39797649364a25474635463 3 4 (57574464720651) box11104_14_gram82 box11104_14_gram83
private theorem box11104_14_gram81_checked : box11104_14_gram81.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram81_run box11104_14_gram81_left_eq box11104_14_gram81_right_eq box11104_14_gram82_checked box11104_14_gram83_checked

private def box11104_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram80_right.bind (run row11104Orientation.signs 7 0xb3869364a254b073546370636043))).map Grid.toRows)
private def box11104_14_gram84_run0 : Option (Grid 12) := box11104_14_gram84_run0Rows.map Grid.ofRows
private theorem box11104_14_gram84_run0_eq : (box11104_14_gram80_right.bind (run row11104Orientation.signs 7 0xb3869364a254b073546370636043)) = box11104_14_gram84_run0 := by decide +kernel

private theorem box11104_14_gram84_run : box11104_14_gram80_right.bind (run row11104Orientation.signs 7 0xb3869364a254b073546370636043) = box11104_14_gram84_run0 :=
  box11104_14_gram84_run0_eq

private def box11104_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram84_run0 0 0 3 4 (57574464720651) false).map Grid.toRows)
private def box11104_14_gram84_left : Option (Grid 12) := box11104_14_gram84_leftRows.map Grid.ofRows
private theorem box11104_14_gram84_left_eq : splitChild? row11104Orientation.signs box11104_14_gram84_run0 0 0 3 4 (57574464720651) false = box11104_14_gram84_left := by decide +kernel

private def box11104_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram84_run0 0 0 3 4 (57574464720651) true).map Grid.toRows)
private def box11104_14_gram84_right : Option (Grid 12) := box11104_14_gram84_rightRows.map Grid.ofRows
private theorem box11104_14_gram84_right_eq : splitChild? row11104Orientation.signs box11104_14_gram84_run0 0 0 3 4 (57574464720651) true = box11104_14_gram84_right := by decide +kernel

private def box11104_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram84_left.bind (run row11104Orientation.signs 32 0x74527542543254ba5376b4a542a575a454a3b573a76372634263a643a243a341b497a197a37575a4a364756365325432b4903240a7b9b398b097a674976493649164746342637163614390434031))).map Grid.toRows)
private def box11104_14_gram85_run0 : Option (Grid 12) := box11104_14_gram85_run0Rows.map Grid.ofRows
private theorem box11104_14_gram85_run0_eq : (box11104_14_gram84_left.bind (run row11104Orientation.signs 32 0x74527542543254ba5376b4a542a575a454a3b573a76372634263a643a243a341b497a197a37575a4a364756365325432b4903240a7b9b398b097a674976493649164746342637163614390434031)) = box11104_14_gram85_run0 := by decide +kernel

private def box11104_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram85_run0.bind (run row11104Orientation.signs 7 0x74527542543254ba5376b4a542a5))).map Grid.toRows)
private def box11104_14_gram85_run32 : Option (Grid 12) := box11104_14_gram85_run32Rows.map Grid.ofRows
private theorem box11104_14_gram85_run32_eq : (box11104_14_gram85_run0.bind (run row11104Orientation.signs 7 0x74527542543254ba5376b4a542a5)) = box11104_14_gram85_run32 := by decide +kernel

private theorem box11104_14_gram85_run : box11104_14_gram84_left.bind (run row11104Orientation.signs 39 0x74527542543254ba5376b4a542a575a454a3b573a76372634263a643a243a341b497a197a37575a4a364756365325432b4903240a7b9b398b097a674976493649164746342637163614390434031) = box11104_14_gram85_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x74527542543254ba5376b4a542a575a454a3b573a76372634263a643a243a341b497a197a37575a4a364756365325432b4903240a7b9b398b097a674976493649164746342637163614390434031 box11104_14_gram85_run0_eq (box11104_14_gram85_run32_eq)

def box11104_14_gram85 : Tree 12 := .close 39 0x74527542543254ba5376b4a542a575a454a3b573a76372634263a643a243a341b497a197a37575a4a364756365325432b4903240a7b9b398b097a674976493649164746342637163614390434031
private theorem box11104_14_gram85_checked : box11104_14_gram85.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram85_run (by decide +kernel)

private def box11104_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram84_right.bind (run row11104Orientation.signs 32 0xb372b352b53272b9b2975376b2a5a275327575a4a274a7649264756372634263a253a64365325432a341b5403240a7b9b398b098b497b397a197b09797649364b483b2738463746354637263426371637063924391439043604350434031))).map Grid.toRows)
private def box11104_14_gram86_run0 : Option (Grid 12) := box11104_14_gram86_run0Rows.map Grid.ofRows
private theorem box11104_14_gram86_run0_eq : (box11104_14_gram84_right.bind (run row11104Orientation.signs 32 0xb372b352b53272b9b2975376b2a5a275327575a4a274a7649264756372634263a253a64365325432a341b5403240a7b9b398b098b497b397a197b09797649364b483b2738463746354637263426371637063924391439043604350434031)) = box11104_14_gram86_run0 := by decide +kernel

private def box11104_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram86_run0.bind (run row11104Orientation.signs 15 0xb372b352b53272b9b2975376b2a5a275327575a4a274a764926475637263))).map Grid.toRows)
private def box11104_14_gram86_run32 : Option (Grid 12) := box11104_14_gram86_run32Rows.map Grid.ofRows
private theorem box11104_14_gram86_run32_eq : (box11104_14_gram86_run0.bind (run row11104Orientation.signs 15 0xb372b352b53272b9b2975376b2a5a275327575a4a274a764926475637263)) = box11104_14_gram86_run32 := by decide +kernel

private theorem box11104_14_gram86_run : box11104_14_gram84_right.bind (run row11104Orientation.signs 47 0xb372b352b53272b9b2975376b2a5a275327575a4a274a7649264756372634263a253a64365325432a341b5403240a7b9b398b098b497b397a197b09797649364b483b2738463746354637263426371637063924391439043604350434031) = box11104_14_gram86_run32 :=
  run_from_eq row11104Orientation.signs 32 15 0xb372b352b53272b9b2975376b2a5a275327575a4a274a7649264756372634263a253a64365325432a341b5403240a7b9b398b098b497b397a197b09797649364b483b2738463746354637263426371637063924391439043604350434031 box11104_14_gram86_run0_eq (box11104_14_gram86_run32_eq)

def box11104_14_gram86 : Tree 12 := .close 47 0xb372b352b53272b9b2975376b2a5a275327575a4a274a7649264756372634263a253a64365325432a341b5403240a7b9b398b098b497b397a197b09797649364b483b2738463746354637263426371637063924391439043604350434031
private theorem box11104_14_gram86_checked : box11104_14_gram86.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram86_run (by decide +kernel)

def box11104_14_gram84 : Tree 12 := .split 7 0xb3869364a254b073546370636043 3 4 (57574464720651) box11104_14_gram85 box11104_14_gram86
private theorem box11104_14_gram84_checked : box11104_14_gram84.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram84_run box11104_14_gram84_left_eq box11104_14_gram84_right_eq box11104_14_gram85_checked box11104_14_gram86_checked

def box11104_14_gram80 : Tree 12 := .split 9 0x75626532743272633240b397654390414031 3 6 (80268637575026) box11104_14_gram81 box11104_14_gram84
theorem box11104_14_gram80_checked : box11104_14_gram80.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram80_run box11104_14_gram80_left_eq box11104_14_gram80_right_eq box11104_14_gram81_checked box11104_14_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
