module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram672_right.bind (run row36653Orientation.signs 2 0x32606083))).map Grid.toRows)
private def box36653_15_gram760_run0 : Option (Grid 11) := box36653_15_gram760_run0Rows.map Grid.ofRows
private theorem box36653_15_gram760_run0_eq : (box36653_15_gram672_right.bind (run row36653Orientation.signs 2 0x32606083)) = box36653_15_gram760_run0 := by decide +kernel

private theorem box36653_15_gram760_run : box36653_15_gram672_right.bind (run row36653Orientation.signs 2 0x32606083) = box36653_15_gram760_run0 :=
  box36653_15_gram760_run0_eq

private def box36653_15_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram760_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram760_left : Option (Grid 11) := box36653_15_gram760_leftRows.map Grid.ofRows
private theorem box36653_15_gram760_left_eq : splitChild? row36653Orientation.signs box36653_15_gram760_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram760_left := by decide +kernel

private def box36653_15_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram760_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram760_right : Option (Grid 11) := box36653_15_gram760_rightRows.map Grid.ofRows
private theorem box36653_15_gram760_right_eq : splitChild? row36653Orientation.signs box36653_15_gram760_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram760_right := by decide +kernel

private def box36653_15_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram760_left.bind (run row36653Orientation.signs 1 0x6580))).map Grid.toRows)
private def box36653_15_gram761_run0 : Option (Grid 11) := box36653_15_gram761_run0Rows.map Grid.ofRows
private theorem box36653_15_gram761_run0_eq : (box36653_15_gram760_left.bind (run row36653Orientation.signs 1 0x6580)) = box36653_15_gram761_run0 := by decide +kernel

private theorem box36653_15_gram761_run : box36653_15_gram760_left.bind (run row36653Orientation.signs 1 0x6580) = box36653_15_gram761_run0 :=
  box36653_15_gram761_run0_eq

private def box36653_15_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram761_run0 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram761_left : Option (Grid 11) := box36653_15_gram761_leftRows.map Grid.ofRows
private theorem box36653_15_gram761_left_eq : splitChild? row36653Orientation.signs box36653_15_gram761_run0 0 0 0 5 (176538294099918) false = box36653_15_gram761_left := by decide +kernel

private def box36653_15_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram761_run0 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram761_right : Option (Grid 11) := box36653_15_gram761_rightRows.map Grid.ofRows
private theorem box36653_15_gram761_right_eq : splitChild? row36653Orientation.signs box36653_15_gram761_run0 0 0 0 5 (176538294099918) true = box36653_15_gram761_right := by decide +kernel

private def box36653_15_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram761_left.bind (run row36653Orientation.signs 8 0x61848260643081306520408380526052405143806520612031205410821040836052215065205320))).map Grid.toRows)
private def box36653_15_gram762_run0 : Option (Grid 11) := box36653_15_gram762_run0Rows.map Grid.ofRows
private theorem box36653_15_gram762_run0_eq : (box36653_15_gram761_left.bind (run row36653Orientation.signs 8 0x61848260643081306520408380526052405143806520612031205410821040836052215065205320)) = box36653_15_gram762_run0 := by decide +kernel

private def box36653_15_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram762_run0.bind (run row36653Orientation.signs 8 0x618482606430813065204083805260524051438065206120))).map Grid.toRows)
private def box36653_15_gram762_run8 : Option (Grid 11) := box36653_15_gram762_run8Rows.map Grid.ofRows
private theorem box36653_15_gram762_run8_eq : (box36653_15_gram762_run0.bind (run row36653Orientation.signs 8 0x618482606430813065204083805260524051438065206120)) = box36653_15_gram762_run8 := by decide +kernel

private def box36653_15_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram762_run8.bind (run row36653Orientation.signs 4 0x6184826064308130))).map Grid.toRows)
private def box36653_15_gram762_run16 : Option (Grid 11) := box36653_15_gram762_run16Rows.map Grid.ofRows
private theorem box36653_15_gram762_run16_eq : (box36653_15_gram762_run8.bind (run row36653Orientation.signs 4 0x6184826064308130)) = box36653_15_gram762_run16 := by decide +kernel

private theorem box36653_15_gram762_run : box36653_15_gram761_left.bind (run row36653Orientation.signs 20 0x61848260643081306520408380526052405143806520612031205410821040836052215065205320) = box36653_15_gram762_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x61848260643081306520408380526052405143806520612031205410821040836052215065205320 box36653_15_gram762_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x618482606430813065204083805260524051438065206120 box36653_15_gram762_run8_eq (box36653_15_gram762_run16_eq))

private def box36653_15_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram762_run16 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram762_left : Option (Grid 11) := box36653_15_gram762_leftRows.map Grid.ofRows
private theorem box36653_15_gram762_left_eq : splitChild? row36653Orientation.signs box36653_15_gram762_run16 0 0 5 8 (-78309170554478) false = box36653_15_gram762_left := by decide +kernel

private def box36653_15_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram762_run16 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram762_right : Option (Grid 11) := box36653_15_gram762_rightRows.map Grid.ofRows
private theorem box36653_15_gram762_right_eq : splitChild? row36653Orientation.signs box36653_15_gram762_run16 0 0 5 8 (-78309170554478) true = box36653_15_gram762_right := by decide +kernel

private def box36653_15_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram762_left.bind (run row36653Orientation.signs 8 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086a685a085408561848052605265808150))).map Grid.toRows)
private def box36653_15_gram763_run0 : Option (Grid 11) := box36653_15_gram763_run0Rows.map Grid.ofRows
private theorem box36653_15_gram763_run0_eq : (box36653_15_gram762_left.bind (run row36653Orientation.signs 8 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086a685a085408561848052605265808150)) = box36653_15_gram763_run0 := by decide +kernel

private def box36653_15_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram763_run0.bind (run row36653Orientation.signs 8 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086))).map Grid.toRows)
private def box36653_15_gram763_run8 : Option (Grid 11) := box36653_15_gram763_run8Rows.map Grid.ofRows
private theorem box36653_15_gram763_run8_eq : (box36653_15_gram763_run0.bind (run row36653Orientation.signs 8 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086)) = box36653_15_gram763_run8 := by decide +kernel

private def box36653_15_gram763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram763_run8.bind (run row36653Orientation.signs 8 0x504140a65486a685a083a64380526052))).map Grid.toRows)
private def box36653_15_gram763_run16 : Option (Grid 11) := box36653_15_gram763_run16Rows.map Grid.ofRows
private theorem box36653_15_gram763_run16_eq : (box36653_15_gram763_run8.bind (run row36653Orientation.signs 8 0x504140a65486a685a083a64380526052)) = box36653_15_gram763_run16 := by decide +kernel

private theorem box36653_15_gram763_run : box36653_15_gram762_left.bind (run row36653Orientation.signs 24 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086a685a085408561848052605265808150) = box36653_15_gram763_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086a685a085408561848052605265808150 box36653_15_gram763_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086 box36653_15_gram763_run8_eq (box36653_15_gram763_run16_eq))

def box36653_15_gram763 : Tree 11 := .close 24 0x504140a65486a685a083a6438052605264314380a3608260316065206120a086a685a085408561848052605265808150
private theorem box36653_15_gram763_checked : box36653_15_gram763.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram762_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram763_run (by decide +kernel)

private theorem box36653_15_gram764_run : box36653_15_gram762_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram762_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram762_right

private def box36653_15_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram762_right 0 0 0 8 (174577090856176) false).map Grid.toRows)
private def box36653_15_gram764_left : Option (Grid 11) := box36653_15_gram764_leftRows.map Grid.ofRows
private theorem box36653_15_gram764_left_eq : splitChild? row36653Orientation.signs box36653_15_gram762_right 0 0 0 8 (174577090856176) false = box36653_15_gram764_left := by decide +kernel

private def box36653_15_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram762_right 0 0 0 8 (174577090856176) true).map Grid.toRows)
private def box36653_15_gram764_right : Option (Grid 11) := box36653_15_gram764_rightRows.map Grid.ofRows
private theorem box36653_15_gram764_right_eq : splitChild? row36653Orientation.signs box36653_15_gram762_right 0 0 0 8 (174577090856176) true = box36653_15_gram764_right := by decide +kernel

private def box36653_15_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram764_left.bind (run row36653Orientation.signs 8 0x605454634063645365435062605254315360436031606520651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150))).map Grid.toRows)
private def box36653_15_gram765_run0 : Option (Grid 11) := box36653_15_gram765_run0Rows.map Grid.ofRows
private theorem box36653_15_gram765_run0_eq : (box36653_15_gram764_left.bind (run row36653Orientation.signs 8 0x605454634063645365435062605254315360436031606520651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150)) = box36653_15_gram765_run0 := by decide +kernel

private def box36653_15_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram765_run0.bind (run row36653Orientation.signs 8 0x605454634063645365435062605254315360436031606520651053a8a35461436052405154314380536031606510))).map Grid.toRows)
private def box36653_15_gram765_run8 : Option (Grid 11) := box36653_15_gram765_run8Rows.map Grid.ofRows
private theorem box36653_15_gram765_run8_eq : (box36653_15_gram765_run0.bind (run row36653Orientation.signs 8 0x605454634063645365435062605254315360436031606520651053a8a35461436052405154314380536031606510)) = box36653_15_gram765_run8 := by decide +kernel

private def box36653_15_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram765_run8.bind (run row36653Orientation.signs 8 0x605454634063645365435062605254315360436031606520651053a8a354))).map Grid.toRows)
private def box36653_15_gram765_run16 : Option (Grid 11) := box36653_15_gram765_run16Rows.map Grid.ofRows
private theorem box36653_15_gram765_run16_eq : (box36653_15_gram765_run8.bind (run row36653Orientation.signs 8 0x605454634063645365435062605254315360436031606520651053a8a354)) = box36653_15_gram765_run16 := by decide +kernel

private def box36653_15_gram765_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram765_run16.bind (run row36653Orientation.signs 7 0x6054546340636453654350626052))).map Grid.toRows)
private def box36653_15_gram765_run24 : Option (Grid 11) := box36653_15_gram765_run24Rows.map Grid.ofRows
private theorem box36653_15_gram765_run24_eq : (box36653_15_gram765_run16.bind (run row36653Orientation.signs 7 0x6054546340636453654350626052)) = box36653_15_gram765_run24 := by decide +kernel

private theorem box36653_15_gram765_run : box36653_15_gram764_left.bind (run row36653Orientation.signs 31 0x605454634063645365435062605254315360436031606520651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150) = box36653_15_gram765_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x605454634063645365435062605254315360436031606520651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150 box36653_15_gram765_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x605454634063645365435062605254315360436031606520651053a8a35461436052405154314380536031606510 box36653_15_gram765_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x605454634063645365435062605254315360436031606520651053a8a354 box36653_15_gram765_run16_eq (box36653_15_gram765_run24_eq)))

def box36653_15_gram765 : Tree 11 := .close 31 0x605454634063645365435062605254315360436031606520651053a8a3546143605240515431438053603160651053a8a384408361436431438031808150
private theorem box36653_15_gram765_checked : box36653_15_gram765.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram764_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram765_run (by decide +kernel)

private def box36653_15_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram764_right.bind (run row36653Orientation.signs 8 0x60416120408561846052643165804380318081508130))).map Grid.toRows)
private def box36653_15_gram766_run0 : Option (Grid 11) := box36653_15_gram766_run0Rows.map Grid.ofRows
private theorem box36653_15_gram766_run0_eq : (box36653_15_gram764_right.bind (run row36653Orientation.signs 8 0x60416120408561846052643165804380318081508130)) = box36653_15_gram766_run0 := by decide +kernel

private def box36653_15_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram766_run0.bind (run row36653Orientation.signs 3 0x604161204085))).map Grid.toRows)
private def box36653_15_gram766_run8 : Option (Grid 11) := box36653_15_gram766_run8Rows.map Grid.ofRows
private theorem box36653_15_gram766_run8_eq : (box36653_15_gram766_run0.bind (run row36653Orientation.signs 3 0x604161204085)) = box36653_15_gram766_run8 := by decide +kernel

private theorem box36653_15_gram766_run : box36653_15_gram764_right.bind (run row36653Orientation.signs 11 0x60416120408561846052643165804380318081508130) = box36653_15_gram766_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60416120408561846052643165804380318081508130 box36653_15_gram766_run0_eq (box36653_15_gram766_run8_eq)

def box36653_15_gram766 : Tree 11 := .close 11 0x60416120408561846052643165804380318081508130
private theorem box36653_15_gram766_checked : box36653_15_gram766.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram764_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram766_run (by decide +kernel)

def box36653_15_gram764 : Tree 11 := .split 0 0x0 0 8 (174577090856176) box36653_15_gram765 box36653_15_gram766
private theorem box36653_15_gram764_checked : box36653_15_gram764.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram762_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram764_run box36653_15_gram764_left_eq box36653_15_gram764_right_eq box36653_15_gram765_checked box36653_15_gram766_checked

def box36653_15_gram762 : Tree 11 := .split 20 0x61848260643081306520408380526052405143806520612031205410821040836052215065205320 5 8 (-78309170554478) box36653_15_gram763 box36653_15_gram764
private theorem box36653_15_gram762_checked : box36653_15_gram762.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram761_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram762_run box36653_15_gram762_left_eq box36653_15_gram762_right_eq box36653_15_gram763_checked box36653_15_gram764_checked

private def box36653_15_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram761_right.bind (run row36653Orientation.signs 8 0x5041548664534380536065205410408550626052658065205320))).map Grid.toRows)
private def box36653_15_gram767_run0 : Option (Grid 11) := box36653_15_gram767_run0Rows.map Grid.ofRows
private theorem box36653_15_gram767_run0_eq : (box36653_15_gram761_right.bind (run row36653Orientation.signs 8 0x5041548664534380536065205410408550626052658065205320)) = box36653_15_gram767_run0 := by decide +kernel

private def box36653_15_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram767_run0.bind (run row36653Orientation.signs 5 0x50415486645343805360))).map Grid.toRows)
private def box36653_15_gram767_run8 : Option (Grid 11) := box36653_15_gram767_run8Rows.map Grid.ofRows
private theorem box36653_15_gram767_run8_eq : (box36653_15_gram767_run0.bind (run row36653Orientation.signs 5 0x50415486645343805360)) = box36653_15_gram767_run8 := by decide +kernel

private theorem box36653_15_gram767_run : box36653_15_gram761_right.bind (run row36653Orientation.signs 13 0x5041548664534380536065205410408550626052658065205320) = box36653_15_gram767_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5041548664534380536065205410408550626052658065205320 box36653_15_gram767_run0_eq (box36653_15_gram767_run8_eq)

def box36653_15_gram767 : Tree 11 := .close 13 0x5041548664534380536065205410408550626052658065205320
private theorem box36653_15_gram767_checked : box36653_15_gram767.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram761_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram767_run (by decide +kernel)

def box36653_15_gram761 : Tree 11 := .split 1 0x6580 0 5 (176538294099918) box36653_15_gram762 box36653_15_gram767
private theorem box36653_15_gram761_checked : box36653_15_gram761.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram760_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram761_run box36653_15_gram761_left_eq box36653_15_gram761_right_eq box36653_15_gram762_checked box36653_15_gram767_checked

private theorem box36653_15_gram768_run : box36653_15_gram760_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram760_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram760_right

private def box36653_15_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram760_right 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram768_left : Option (Grid 11) := box36653_15_gram768_leftRows.map Grid.ofRows
private theorem box36653_15_gram768_left_eq : splitChild? row36653Orientation.signs box36653_15_gram760_right 0 0 0 5 (176538294099918) false = box36653_15_gram768_left := by decide +kernel

private def box36653_15_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram760_right 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram768_right : Option (Grid 11) := box36653_15_gram768_rightRows.map Grid.ofRows
private theorem box36653_15_gram768_right_eq : splitChild? row36653Orientation.signs box36653_15_gram760_right 0 0 0 5 (176538294099918) true = box36653_15_gram768_right := by decide +kernel

private def box36653_15_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram768_left.bind (run row36653Orientation.signs 6 0x408343804083612031202150))).map Grid.toRows)
private def box36653_15_gram769_run0 : Option (Grid 11) := box36653_15_gram769_run0Rows.map Grid.ofRows
private theorem box36653_15_gram769_run0_eq : (box36653_15_gram768_left.bind (run row36653Orientation.signs 6 0x408343804083612031202150)) = box36653_15_gram769_run0 := by decide +kernel

private theorem box36653_15_gram769_run : box36653_15_gram768_left.bind (run row36653Orientation.signs 6 0x408343804083612031202150) = box36653_15_gram769_run0 :=
  box36653_15_gram769_run0_eq

private def box36653_15_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram769_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram769_left : Option (Grid 11) := box36653_15_gram769_leftRows.map Grid.ofRows
private theorem box36653_15_gram769_left_eq : splitChild? row36653Orientation.signs box36653_15_gram769_run0 0 0 0 8 (176538294099918) false = box36653_15_gram769_left := by decide +kernel

private def box36653_15_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram769_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram769_right : Option (Grid 11) := box36653_15_gram769_rightRows.map Grid.ofRows
private theorem box36653_15_gram769_right_eq : splitChild? row36653Orientation.signs box36653_15_gram769_run0 0 0 0 8 (176538294099918) true = box36653_15_gram769_right := by decide +kernel

private def box36653_15_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram769_left.bind (run row36653Orientation.signs 8 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510541040836143405164314380541061844083405164316184658264314380823054103210618464834083438031808130))).map Grid.toRows)
private def box36653_15_gram770_run0 : Option (Grid 11) := box36653_15_gram770_run0Rows.map Grid.ofRows
private theorem box36653_15_gram770_run0_eq : (box36653_15_gram769_left.bind (run row36653Orientation.signs 8 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510541040836143405164314380541061844083405164316184658264314380823054103210618464834083438031808130)) = box36653_15_gram770_run0 := by decide +kernel

private def box36653_15_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram770_run0.bind (run row36653Orientation.signs 8 0x604360524361405163415431536043603160652053206120651061436052316065206510614360523160652065106143605265846431438065105410408361434051643143805410618440834051643161846582643143808230))).map Grid.toRows)
private def box36653_15_gram770_run8 : Option (Grid 11) := box36653_15_gram770_run8Rows.map Grid.ofRows
private theorem box36653_15_gram770_run8_eq : (box36653_15_gram770_run0.bind (run row36653Orientation.signs 8 0x604360524361405163415431536043603160652053206120651061436052316065206510614360523160652065106143605265846431438065105410408361434051643143805410618440834051643161846582643143808230)) = box36653_15_gram770_run8 := by decide +kernel

private def box36653_15_gram770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram770_run8.bind (run row36653Orientation.signs 8 0x6043605243614051634154315360436031606520532061206510614360523160652065106143605231606520651061436052658464314380651054104083614340516431438054106184))).map Grid.toRows)
private def box36653_15_gram770_run16 : Option (Grid 11) := box36653_15_gram770_run16Rows.map Grid.ofRows
private theorem box36653_15_gram770_run16_eq : (box36653_15_gram770_run8.bind (run row36653Orientation.signs 8 0x6043605243614051634154315360436031606520532061206510614360523160652065106143605231606520651061436052658464314380651054104083614340516431438054106184)) = box36653_15_gram770_run16 := by decide +kernel

private def box36653_15_gram770_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram770_run16.bind (run row36653Orientation.signs 8 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510))).map Grid.toRows)
private def box36653_15_gram770_run24 : Option (Grid 11) := box36653_15_gram770_run24Rows.map Grid.ofRows
private theorem box36653_15_gram770_run24_eq : (box36653_15_gram770_run16.bind (run row36653Orientation.signs 8 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510)) = box36653_15_gram770_run24 := by decide +kernel

private def box36653_15_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram770_run24.bind (run row36653Orientation.signs 8 0x604360524361405163415431536043603160652053206120651061436052316065206510614360523160))).map Grid.toRows)
private def box36653_15_gram770_run32 : Option (Grid 11) := box36653_15_gram770_run32Rows.map Grid.ofRows
private theorem box36653_15_gram770_run32_eq : (box36653_15_gram770_run24.bind (run row36653Orientation.signs 8 0x604360524361405163415431536043603160652053206120651061436052316065206510614360523160)) = box36653_15_gram770_run32 := by decide +kernel

private def box36653_15_gram770_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram770_run32.bind (run row36653Orientation.signs 8 0x6043605243614051634154315360436031606520532061206510))).map Grid.toRows)
private def box36653_15_gram770_run40 : Option (Grid 11) := box36653_15_gram770_run40Rows.map Grid.ofRows
private theorem box36653_15_gram770_run40_eq : (box36653_15_gram770_run32.bind (run row36653Orientation.signs 8 0x6043605243614051634154315360436031606520532061206510)) = box36653_15_gram770_run40 := by decide +kernel

private def box36653_15_gram770_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram770_run40.bind (run row36653Orientation.signs 5 0x60436052436140516341))).map Grid.toRows)
private def box36653_15_gram770_run48 : Option (Grid 11) := box36653_15_gram770_run48Rows.map Grid.ofRows
private theorem box36653_15_gram770_run48_eq : (box36653_15_gram770_run40.bind (run row36653Orientation.signs 5 0x60436052436140516341)) = box36653_15_gram770_run48 := by decide +kernel

private theorem box36653_15_gram770_run : box36653_15_gram769_left.bind (run row36653Orientation.signs 53 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510541040836143405164314380541061844083405164316184658264314380823054103210618464834083438031808130) = box36653_15_gram770_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510541040836143405164314380541061844083405164316184658264314380823054103210618464834083438031808130 box36653_15_gram770_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x604360524361405163415431536043603160652053206120651061436052316065206510614360523160652065106143605265846431438065105410408361434051643143805410618440834051643161846582643143808230 box36653_15_gram770_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x6043605243614051634154315360436031606520532061206510614360523160652065106143605231606520651061436052658464314380651054104083614340516431438054106184 box36653_15_gram770_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510 box36653_15_gram770_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x604360524361405163415431536043603160652053206120651061436052316065206510614360523160 box36653_15_gram770_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x6043605243614051634154315360436031606520532061206510 box36653_15_gram770_run40_eq (box36653_15_gram770_run48_eq))))))

def box36653_15_gram770 : Tree 11 := .close 53 0x60436052436140516341543153604360316065205320612065106143605231606520651061436052316065206510614360526584643143806510541040836143405164314380541061844083405164316184658264314380823054103210618464834083438031808130
private theorem box36653_15_gram770_checked : box36653_15_gram770.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram769_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram770_run (by decide +kernel)

private def box36653_15_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram769_right.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052438053603160652053206510541040836143605240516431438065206120541061846483408360526580438031808120))).map Grid.toRows)
private def box36653_15_gram771_run0 : Option (Grid 11) := box36653_15_gram771_run0Rows.map Grid.ofRows
private theorem box36653_15_gram771_run0_eq : (box36653_15_gram769_right.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052438053603160652053206510541040836143605240516431438065206120541061846483408360526580438031808120)) = box36653_15_gram771_run0 := by decide +kernel

private def box36653_15_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram771_run0.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a354614360524380536031606520532065105410408361436052405164314380652061205410))).map Grid.toRows)
private def box36653_15_gram771_run8 : Option (Grid 11) := box36653_15_gram771_run8Rows.map Grid.ofRows
private theorem box36653_15_gram771_run8_eq : (box36653_15_gram771_run0.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a354614360524380536031606520532065105410408361436052405164314380652061205410)) = box36653_15_gram771_run8 := by decide +kernel

private def box36653_15_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram771_run8.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a3546143605243805360316065205320651054104083))).map Grid.toRows)
private def box36653_15_gram771_run16 : Option (Grid 11) := box36653_15_gram771_run16Rows.map Grid.ofRows
private theorem box36653_15_gram771_run16_eq : (box36653_15_gram771_run8.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a3546143605243805360316065205320651054104083)) = box36653_15_gram771_run16 := by decide +kernel

private def box36653_15_gram771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram771_run16.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052))).map Grid.toRows)
private def box36653_15_gram771_run24 : Option (Grid 11) := box36653_15_gram771_run24Rows.map Grid.ofRows
private theorem box36653_15_gram771_run24_eq : (box36653_15_gram771_run16.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052)) = box36653_15_gram771_run24 := by decide +kernel

private def box36653_15_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram771_run24.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160))).map Grid.toRows)
private def box36653_15_gram771_run32 : Option (Grid 11) := box36653_15_gram771_run32Rows.map Grid.ofRows
private theorem box36653_15_gram771_run32_eq : (box36653_15_gram771_run24.bind (run row36653Orientation.signs 8 0x1065658485645463614350626431543153603160)) = box36653_15_gram771_run32 := by decide +kernel

private def box36653_15_gram771_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram771_run32.bind (run row36653Orientation.signs 2 0x10656584))).map Grid.toRows)
private def box36653_15_gram771_run40 : Option (Grid 11) := box36653_15_gram771_run40Rows.map Grid.ofRows
private theorem box36653_15_gram771_run40_eq : (box36653_15_gram771_run32.bind (run row36653Orientation.signs 2 0x10656584)) = box36653_15_gram771_run40 := by decide +kernel

private theorem box36653_15_gram771_run : box36653_15_gram769_right.bind (run row36653Orientation.signs 42 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052438053603160652053206510541040836143605240516431438065206120541061846483408360526580438031808120) = box36653_15_gram771_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052438053603160652053206510541040836143605240516431438065206120541061846483408360526580438031808120 box36653_15_gram771_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x1065658485645463614350626431543153603160652061206510438553a4a354614360524380536031606520532065105410408361436052405164314380652061205410 box36653_15_gram771_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x1065658485645463614350626431543153603160652061206510438553a4a3546143605243805360316065205320651054104083 box36653_15_gram771_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052 box36653_15_gram771_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x1065658485645463614350626431543153603160 box36653_15_gram771_run32_eq (box36653_15_gram771_run40_eq)))))

def box36653_15_gram771 : Tree 11 := .close 42 0x1065658485645463614350626431543153603160652061206510438553a4a35461436052438053603160652053206510541040836143605240516431438065206120541061846483408360526580438031808120
private theorem box36653_15_gram771_checked : box36653_15_gram771.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram769_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram771_run (by decide +kernel)

def box36653_15_gram769 : Tree 11 := .split 6 0x408343804083612031202150 0 8 (176538294099918) box36653_15_gram770 box36653_15_gram771
private theorem box36653_15_gram769_checked : box36653_15_gram769.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram768_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram769_run box36653_15_gram769_left_eq box36653_15_gram769_right_eq box36653_15_gram770_checked box36653_15_gram771_checked

private def box36653_15_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram768_right.bind (run row36653Orientation.signs 8 0x4051541040834051438054104083405143805410408340514380541040836120312021506520))).map Grid.toRows)
private def box36653_15_gram772_run0 : Option (Grid 11) := box36653_15_gram772_run0Rows.map Grid.ofRows
private theorem box36653_15_gram772_run0_eq : (box36653_15_gram768_right.bind (run row36653Orientation.signs 8 0x4051541040834051438054104083405143805410408340514380541040836120312021506520)) = box36653_15_gram772_run0 := by decide +kernel

private def box36653_15_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram772_run0.bind (run row36653Orientation.signs 8 0x40515410408340514380541040834051438054104083))).map Grid.toRows)
private def box36653_15_gram772_run8 : Option (Grid 11) := box36653_15_gram772_run8Rows.map Grid.ofRows
private theorem box36653_15_gram772_run8_eq : (box36653_15_gram772_run0.bind (run row36653Orientation.signs 8 0x40515410408340514380541040834051438054104083)) = box36653_15_gram772_run8 := by decide +kernel

private def box36653_15_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram772_run8.bind (run row36653Orientation.signs 3 0x405154104083))).map Grid.toRows)
private def box36653_15_gram772_run16 : Option (Grid 11) := box36653_15_gram772_run16Rows.map Grid.ofRows
private theorem box36653_15_gram772_run16_eq : (box36653_15_gram772_run8.bind (run row36653Orientation.signs 3 0x405154104083)) = box36653_15_gram772_run16 := by decide +kernel

private theorem box36653_15_gram772_run : box36653_15_gram768_right.bind (run row36653Orientation.signs 19 0x4051541040834051438054104083405143805410408340514380541040836120312021506520) = box36653_15_gram772_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4051541040834051438054104083405143805410408340514380541040836120312021506520 box36653_15_gram772_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40515410408340514380541040834051438054104083 box36653_15_gram772_run8_eq (box36653_15_gram772_run16_eq))

private def box36653_15_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram772_run16 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram772_left : Option (Grid 11) := box36653_15_gram772_leftRows.map Grid.ofRows
private theorem box36653_15_gram772_left_eq : splitChild? row36653Orientation.signs box36653_15_gram772_run16 0 0 0 8 (176538294099918) false = box36653_15_gram772_left := by decide +kernel

private def box36653_15_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram772_run16 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram772_right : Option (Grid 11) := box36653_15_gram772_rightRows.map Grid.ofRows
private theorem box36653_15_gram772_right_eq : splitChild? row36653Orientation.signs box36653_15_gram772_run16 0 0 0 8 (176538294099918) true = box36653_15_gram772_right := by decide +kernel

private def box36653_15_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram772_left.bind (run row36653Orientation.signs 8 0x605150416520612065105486406361436052438031606520651061436052405143805410658440834051643143805410618464834083438031808130))).map Grid.toRows)
private def box36653_15_gram773_run0 : Option (Grid 11) := box36653_15_gram773_run0Rows.map Grid.ofRows
private theorem box36653_15_gram773_run0_eq : (box36653_15_gram772_left.bind (run row36653Orientation.signs 8 0x605150416520612065105486406361436052438031606520651061436052405143805410658440834051643143805410618464834083438031808130)) = box36653_15_gram773_run0 := by decide +kernel

private def box36653_15_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram773_run0.bind (run row36653Orientation.signs 8 0x6051504165206120651054864063614360524380316065206510614360524051438054106584408340516431))).map Grid.toRows)
private def box36653_15_gram773_run8 : Option (Grid 11) := box36653_15_gram773_run8Rows.map Grid.ofRows
private theorem box36653_15_gram773_run8_eq : (box36653_15_gram773_run0.bind (run row36653Orientation.signs 8 0x6051504165206120651054864063614360524380316065206510614360524051438054106584408340516431)) = box36653_15_gram773_run8 := by decide +kernel

private def box36653_15_gram773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram773_run8.bind (run row36653Orientation.signs 8 0x60515041652061206510548640636143605243803160652065106143))).map Grid.toRows)
private def box36653_15_gram773_run16 : Option (Grid 11) := box36653_15_gram773_run16Rows.map Grid.ofRows
private theorem box36653_15_gram773_run16_eq : (box36653_15_gram773_run8.bind (run row36653Orientation.signs 8 0x60515041652061206510548640636143605243803160652065106143)) = box36653_15_gram773_run16 := by decide +kernel

private def box36653_15_gram773_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram773_run16.bind (run row36653Orientation.signs 6 0x605150416520612065105486))).map Grid.toRows)
private def box36653_15_gram773_run24 : Option (Grid 11) := box36653_15_gram773_run24Rows.map Grid.ofRows
private theorem box36653_15_gram773_run24_eq : (box36653_15_gram773_run16.bind (run row36653Orientation.signs 6 0x605150416520612065105486)) = box36653_15_gram773_run24 := by decide +kernel

private theorem box36653_15_gram773_run : box36653_15_gram772_left.bind (run row36653Orientation.signs 30 0x605150416520612065105486406361436052438031606520651061436052405143805410658440834051643143805410618464834083438031808130) = box36653_15_gram773_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x605150416520612065105486406361436052438031606520651061436052405143805410658440834051643143805410618464834083438031808130 box36653_15_gram773_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x6051504165206120651054864063614360524380316065206510614360524051438054106584408340516431 box36653_15_gram773_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x60515041652061206510548640636143605243803160652065106143 box36653_15_gram773_run16_eq (box36653_15_gram773_run24_eq)))

def box36653_15_gram773 : Tree 11 := .close 30 0x605150416520612065105486406361436052438031606520651061436052405143805410658440834051643143805410618464834083438031808130
private theorem box36653_15_gram773_checked : box36653_15_gram773.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram772_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram773_run (by decide +kernel)

private def box36653_15_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram772_right.bind (run row36653Orientation.signs 6 0x504154866430652060526580))).map Grid.toRows)
private def box36653_15_gram774_run0 : Option (Grid 11) := box36653_15_gram774_run0Rows.map Grid.ofRows
private theorem box36653_15_gram774_run0_eq : (box36653_15_gram772_right.bind (run row36653Orientation.signs 6 0x504154866430652060526580)) = box36653_15_gram774_run0 := by decide +kernel

private theorem box36653_15_gram774_run : box36653_15_gram772_right.bind (run row36653Orientation.signs 6 0x504154866430652060526580) = box36653_15_gram774_run0 :=
  box36653_15_gram774_run0_eq

def box36653_15_gram774 : Tree 11 := .close 6 0x504154866430652060526580
private theorem box36653_15_gram774_checked : box36653_15_gram774.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram772_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram774_run (by decide +kernel)

def box36653_15_gram772 : Tree 11 := .split 19 0x4051541040834051438054104083405143805410408340514380541040836120312021506520 0 8 (176538294099918) box36653_15_gram773 box36653_15_gram774
private theorem box36653_15_gram772_checked : box36653_15_gram772.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram768_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram772_run box36653_15_gram772_left_eq box36653_15_gram772_right_eq box36653_15_gram773_checked box36653_15_gram774_checked

def box36653_15_gram768 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram769 box36653_15_gram772
private theorem box36653_15_gram768_checked : box36653_15_gram768.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram760_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram768_run box36653_15_gram768_left_eq box36653_15_gram768_right_eq box36653_15_gram769_checked box36653_15_gram772_checked

def box36653_15_gram760 : Tree 11 := .split 2 0x32606083 5 8 (-53751889668118) box36653_15_gram761 box36653_15_gram768
theorem box36653_15_gram760_checked : box36653_15_gram760.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram672_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram760_run box36653_15_gram760_left_eq box36653_15_gram760_right_eq box36653_15_gram761_checked box36653_15_gram768_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
