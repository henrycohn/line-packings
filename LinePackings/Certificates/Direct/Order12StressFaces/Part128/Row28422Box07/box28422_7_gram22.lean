module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07.Bounds

/-! # Gram checks for row 28422 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram6_right.bind (run row28422Orientation.signs 2 0x97817140))).map Grid.toRows)
private def box28422_7_gram22_run0 : Option (Grid 12) := box28422_7_gram22_run0Rows.map Grid.ofRows
private theorem box28422_7_gram22_run0_eq : (box28422_7_gram6_right.bind (run row28422Orientation.signs 2 0x97817140)) = box28422_7_gram22_run0 := by decide +kernel

private theorem box28422_7_gram22_run : box28422_7_gram6_right.bind (run row28422Orientation.signs 2 0x97817140) = box28422_7_gram22_run0 :=
  box28422_7_gram22_run0_eq

private def box28422_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram22_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box28422_7_gram22_left : Option (Grid 12) := box28422_7_gram22_leftRows.map Grid.ofRows
private theorem box28422_7_gram22_left_eq : splitChild? row28422Orientation.signs box28422_7_gram22_run0 0 0 0 7 (160344178163677) false = box28422_7_gram22_left := by decide +kernel

private def box28422_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram22_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box28422_7_gram22_right : Option (Grid 12) := box28422_7_gram22_rightRows.map Grid.ofRows
private theorem box28422_7_gram22_right_eq : splitChild? row28422Orientation.signs box28422_7_gram22_run0 0 0 0 7 (160344178163677) true = box28422_7_gram22_right := by decide +kernel

private def box28422_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram22_left.bind (run row28422Orientation.signs 32 0x70848074849380917481987197a074a0a94071a970a9a097a091a190a940a097a940a097a940a087a893a940a072a29197817190219092709276a194a97476929781748171909781978373409276739071909740))).map Grid.toRows)
private def box28422_7_gram23_run0 : Option (Grid 12) := box28422_7_gram23_run0Rows.map Grid.ofRows
private theorem box28422_7_gram23_run0_eq : (box28422_7_gram22_left.bind (run row28422Orientation.signs 32 0x70848074849380917481987197a074a0a94071a970a9a097a091a190a940a097a940a097a940a087a893a940a072a29197817190219092709276a194a97476929781748171909781978373409276739071909740)) = box28422_7_gram23_run0 := by decide +kernel

private def box28422_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram23_run0.bind (run row28422Orientation.signs 10 0x70848074849380917481987197a074a0a94071a9))).map Grid.toRows)
private def box28422_7_gram23_run32 : Option (Grid 12) := box28422_7_gram23_run32Rows.map Grid.ofRows
private theorem box28422_7_gram23_run32_eq : (box28422_7_gram23_run0.bind (run row28422Orientation.signs 10 0x70848074849380917481987197a074a0a94071a9)) = box28422_7_gram23_run32 := by decide +kernel

private theorem box28422_7_gram23_run : box28422_7_gram22_left.bind (run row28422Orientation.signs 42 0x70848074849380917481987197a074a0a94071a970a9a097a091a190a940a097a940a097a940a087a893a940a072a29197817190219092709276a194a97476929781748171909781978373409276739071909740) = box28422_7_gram23_run32 :=
  run_from_eq row28422Orientation.signs 32 10 0x70848074849380917481987197a074a0a94071a970a9a097a091a190a940a097a940a097a940a087a893a940a072a29197817190219092709276a194a97476929781748171909781978373409276739071909740 box28422_7_gram23_run0_eq (box28422_7_gram23_run32_eq)

def box28422_7_gram23 : Tree 12 := .close 42 0x70848074849380917481987197a074a0a94071a970a9a097a091a190a940a097a940a097a940a087a893a940a072a29197817190219092709276a194a97476929781748171909781978373409276739071909740
private theorem box28422_7_gram23_checked : box28422_7_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram23_run (by decide +kernel)

private def box28422_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram22_right.bind (run row28422Orientation.signs 3 0x978171909740))).map Grid.toRows)
private def box28422_7_gram24_run0 : Option (Grid 12) := box28422_7_gram24_run0Rows.map Grid.ofRows
private theorem box28422_7_gram24_run0_eq : (box28422_7_gram22_right.bind (run row28422Orientation.signs 3 0x978171909740)) = box28422_7_gram24_run0 := by decide +kernel

private theorem box28422_7_gram24_run : box28422_7_gram22_right.bind (run row28422Orientation.signs 3 0x978171909740) = box28422_7_gram24_run0 :=
  box28422_7_gram24_run0_eq

private def box28422_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram24_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box28422_7_gram24_left : Option (Grid 12) := box28422_7_gram24_leftRows.map Grid.ofRows
private theorem box28422_7_gram24_left_eq : splitChild? row28422Orientation.signs box28422_7_gram24_run0 0 0 4 7 (-67545793703079) false = box28422_7_gram24_left := by decide +kernel

private def box28422_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram24_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box28422_7_gram24_right : Option (Grid 12) := box28422_7_gram24_rightRows.map Grid.ofRows
private theorem box28422_7_gram24_right_eq : splitChild? row28422Orientation.signs box28422_7_gram24_run0 0 0 4 7 (-67545793703079) true = box28422_7_gram24_right := by decide +kernel

private def box28422_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram24_left.bind (run row28422Orientation.signs 5 0x42979781739071909740))).map Grid.toRows)
private def box28422_7_gram25_run0 : Option (Grid 12) := box28422_7_gram25_run0Rows.map Grid.ofRows
private theorem box28422_7_gram25_run0_eq : (box28422_7_gram24_left.bind (run row28422Orientation.signs 5 0x42979781739071909740)) = box28422_7_gram25_run0 := by decide +kernel

private theorem box28422_7_gram25_run : box28422_7_gram24_left.bind (run row28422Orientation.signs 5 0x42979781739071909740) = box28422_7_gram25_run0 :=
  box28422_7_gram25_run0_eq

private def box28422_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram25_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box28422_7_gram25_left : Option (Grid 12) := box28422_7_gram25_leftRows.map Grid.ofRows
private theorem box28422_7_gram25_left_eq : splitChild? row28422Orientation.signs box28422_7_gram25_run0 0 0 0 7 (183543774278826) false = box28422_7_gram25_left := by decide +kernel

private def box28422_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram25_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box28422_7_gram25_right : Option (Grid 12) := box28422_7_gram25_rightRows.map Grid.ofRows
private theorem box28422_7_gram25_right_eq : splitChild? row28422Orientation.signs box28422_7_gram25_run0 0 0 0 7 (183543774278826) true = box28422_7_gram25_right := by decide +kernel

private def box28422_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram25_left.bind (run row28422Orientation.signs 32 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190a94063a9a697a097b084849381937692b4329781428198718271a041b0216390a190719021909270a940a097a0879276a9747692978198717190327097407340))).map Grid.toRows)
private def box28422_7_gram26_run0 : Option (Grid 12) := box28422_7_gram26_run0Rows.map Grid.ofRows
private theorem box28422_7_gram26_run0_eq : (box28422_7_gram25_left.bind (run row28422Orientation.signs 32 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190a94063a9a697a097b084849381937692b4329781428198718271a041b0216390a190719021909270a940a097a0879276a9747692978198717190327097407340)) = box28422_7_gram26_run0 := by decide +kernel

private def box28422_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram26_run0.bind (run row28422Orientation.signs 32 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190))).map Grid.toRows)
private def box28422_7_gram26_run32 : Option (Grid 12) := box28422_7_gram26_run32Rows.map Grid.ofRows
private theorem box28422_7_gram26_run32_eq : (box28422_7_gram26_run0.bind (run row28422Orientation.signs 32 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190)) = box28422_7_gram26_run32 := by decide +kernel

private def box28422_7_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram26_run32.bind (run row28422Orientation.signs 8 0xa36565a35391a690a940a340951063a9))).map Grid.toRows)
private def box28422_7_gram26_run64 : Option (Grid 12) := box28422_7_gram26_run64Rows.map Grid.ofRows
private theorem box28422_7_gram26_run64_eq : (box28422_7_gram26_run32.bind (run row28422Orientation.signs 8 0xa36565a35391a690a940a340951063a9)) = box28422_7_gram26_run64 := by decide +kernel

private theorem box28422_7_gram26_run : box28422_7_gram25_left.bind (run row28422Orientation.signs 72 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190a94063a9a697a097b084849381937692b4329781428198718271a041b0216390a190719021909270a940a097a0879276a9747692978198717190327097407340) = box28422_7_gram26_run64 :=
  run_from_eq row28422Orientation.signs 32 40 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190a94063a9a697a097b084849381937692b4329781428198718271a041b0216390a190719021909270a940a097a0879276a9747692978198717190327097407340 box28422_7_gram26_run0_eq (run_from_eq row28422Orientation.signs 32 8 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190 box28422_7_gram26_run32_eq (box28422_7_gram26_run64_eq))

def box28422_7_gram26 : Tree 12 := .close 72 0xa36565a35391a690a940a340951063a950a9a09795b6a694a6536543607254a19781b97150416490a1907190a940a340762063a960a9a097b1a5a69464938193607254a1a09197819871ba90a1907190a94063a9a697a097b084849381937692b4329781428198718271a041b0216390a190719021909270a940a097a0879276a9747692978198717190327097407340
private theorem box28422_7_gram26_checked : box28422_7_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram26_run (by decide +kernel)

private def box28422_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram25_right.bind (run row28422Orientation.signs 10 0xa0976390a940a097a094a9749781428171908270))).map Grid.toRows)
private def box28422_7_gram27_run0 : Option (Grid 12) := box28422_7_gram27_run0Rows.map Grid.ofRows
private theorem box28422_7_gram27_run0_eq : (box28422_7_gram25_right.bind (run row28422Orientation.signs 10 0xa0976390a940a097a094a9749781428171908270)) = box28422_7_gram27_run0 := by decide +kernel

private theorem box28422_7_gram27_run : box28422_7_gram25_right.bind (run row28422Orientation.signs 10 0xa0976390a940a097a094a9749781428171908270) = box28422_7_gram27_run0 :=
  box28422_7_gram27_run0_eq

private def box28422_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram27_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box28422_7_gram27_left : Option (Grid 12) := box28422_7_gram27_leftRows.map Grid.ofRows
private theorem box28422_7_gram27_left_eq : splitChild? row28422Orientation.signs box28422_7_gram27_run0 0 0 4 7 (-90745389818229) false = box28422_7_gram27_left := by decide +kernel

private def box28422_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram27_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box28422_7_gram27_right : Option (Grid 12) := box28422_7_gram27_rightRows.map Grid.ofRows
private theorem box28422_7_gram27_right_eq : splitChild? row28422Orientation.signs box28422_7_gram27_run0 0 0 4 7 (-90745389818229) true = box28422_7_gram27_right := by decide +kernel

private def box28422_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram27_left.bind (run row28422Orientation.signs 21 0x6493a94063a9a697a097a940a0976193a940a0977692a091a940a097b1a5a174a19071909270a9409740))).map Grid.toRows)
private def box28422_7_gram28_run0 : Option (Grid 12) := box28422_7_gram28_run0Rows.map Grid.ofRows
private theorem box28422_7_gram28_run0_eq : (box28422_7_gram27_left.bind (run row28422Orientation.signs 21 0x6493a94063a9a697a097a940a0976193a940a0977692a091a940a097b1a5a174a19071909270a9409740)) = box28422_7_gram28_run0 := by decide +kernel

private theorem box28422_7_gram28_run : box28422_7_gram27_left.bind (run row28422Orientation.signs 21 0x6493a94063a9a697a097a940a0976193a940a0977692a091a940a097b1a5a174a19071909270a9409740) = box28422_7_gram28_run0 :=
  box28422_7_gram28_run0_eq

private def box28422_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram28_run0 0 0 0 7 (195143572336401) false).map Grid.toRows)
private def box28422_7_gram28_left : Option (Grid 12) := box28422_7_gram28_leftRows.map Grid.ofRows
private theorem box28422_7_gram28_left_eq : splitChild? row28422Orientation.signs box28422_7_gram28_run0 0 0 0 7 (195143572336401) false = box28422_7_gram28_left := by decide +kernel

private def box28422_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_7_gram28_run0 0 0 0 7 (195143572336401) true).map Grid.toRows)
private def box28422_7_gram28_right : Option (Grid 12) := box28422_7_gram28_rightRows.map Grid.ofRows
private theorem box28422_7_gram28_right_eq : splitChild? row28422Orientation.signs box28422_7_gram28_run0 0 0 0 7 (195143572336401) true = box28422_7_gram28_right := by decide +kernel

private def box28422_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram28_left.bind (run row28422Orientation.signs 32 0xa6535321a6902160a94063a96197a097609752b65296927663a595a365a352a3a6536543607254a1a69076906490a290a1902190a940a3402130762063a9a697a097609792766072764292704270327097407340))).map Grid.toRows)
private def box28422_7_gram29_run0 : Option (Grid 12) := box28422_7_gram29_run0Rows.map Grid.ofRows
private theorem box28422_7_gram29_run0_eq : (box28422_7_gram28_left.bind (run row28422Orientation.signs 32 0xa6535321a6902160a94063a96197a097609752b65296927663a595a365a352a3a6536543607254a1a69076906490a290a1902190a940a3402130762063a9a697a097609792766072764292704270327097407340)) = box28422_7_gram29_run0 := by decide +kernel

private def box28422_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram29_run0.bind (run row28422Orientation.signs 10 0xa6535321a6902160a94063a96197a097609752b6))).map Grid.toRows)
private def box28422_7_gram29_run32 : Option (Grid 12) := box28422_7_gram29_run32Rows.map Grid.ofRows
private theorem box28422_7_gram29_run32_eq : (box28422_7_gram29_run0.bind (run row28422Orientation.signs 10 0xa6535321a6902160a94063a96197a097609752b6)) = box28422_7_gram29_run32 := by decide +kernel

private theorem box28422_7_gram29_run : box28422_7_gram28_left.bind (run row28422Orientation.signs 42 0xa6535321a6902160a94063a96197a097609752b65296927663a595a365a352a3a6536543607254a1a69076906490a290a1902190a940a3402130762063a9a697a097609792766072764292704270327097407340) = box28422_7_gram29_run32 :=
  run_from_eq row28422Orientation.signs 32 10 0xa6535321a6902160a94063a96197a097609752b65296927663a595a365a352a3a6536543607254a1a69076906490a290a1902190a940a3402130762063a9a697a097609792766072764292704270327097407340 box28422_7_gram29_run0_eq (box28422_7_gram29_run32_eq)

def box28422_7_gram29 : Tree 12 := .close 42 0xa6535321a6902160a94063a96197a097609752b65296927663a595a365a352a3a6536543607254a1a69076906490a290a1902190a940a3402130762063a9a697a097609792766072764292704270327097407340
private theorem box28422_7_gram29_checked : box28422_7_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box28422_7_gram29_run (by decide +kernel)

private def box28422_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram28_right.bind (run row28422Orientation.signs 32 0xa352a29152612130921052103210619721b6b2969276b1a561a5a16565a350a3a6536371a651b9a0ba90a6907690a19071909760a9406197a09765a36072b062b061a6907690a9406197a097609760727632a940213063a9a697a0977642719042703270974073407320))).map Grid.toRows)
private def box28422_7_gram30_run0 : Option (Grid 12) := box28422_7_gram30_run0Rows.map Grid.ofRows
private theorem box28422_7_gram30_run0_eq : (box28422_7_gram28_right.bind (run row28422Orientation.signs 32 0xa352a29152612130921052103210619721b6b2969276b1a561a5a16565a350a3a6536371a651b9a0ba90a6907690a19071909760a9406197a09765a36072b062b061a6907690a9406197a097609760727632a940213063a9a697a0977642719042703270974073407320)) = box28422_7_gram30_run0 := by decide +kernel

private def box28422_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram30_run0.bind (run row28422Orientation.signs 21 0xa352a29152612130921052103210619721b6b2969276b1a561a5a16565a350a3a6536371a651b9a0ba90))).map Grid.toRows)
private def box28422_7_gram30_run32 : Option (Grid 12) := box28422_7_gram30_run32Rows.map Grid.ofRows
private theorem box28422_7_gram30_run32_eq : (box28422_7_gram30_run0.bind (run row28422Orientation.signs 21 0xa352a29152612130921052103210619721b6b2969276b1a561a5a16565a350a3a6536371a651b9a0ba90)) = box28422_7_gram30_run32 := by decide +kernel

private theorem box28422_7_gram30_run : box28422_7_gram28_right.bind (run row28422Orientation.signs 53 0xa352a29152612130921052103210619721b6b2969276b1a561a5a16565a350a3a6536371a651b9a0ba90a6907690a19071909760a9406197a09765a36072b062b061a6907690a9406197a097609760727632a940213063a9a697a0977642719042703270974073407320) = box28422_7_gram30_run32 :=
  run_from_eq row28422Orientation.signs 32 21 0xa352a29152612130921052103210619721b6b2969276b1a561a5a16565a350a3a6536371a651b9a0ba90a6907690a19071909760a9406197a09765a36072b062b061a6907690a9406197a097609760727632a940213063a9a697a0977642719042703270974073407320 box28422_7_gram30_run0_eq (box28422_7_gram30_run32_eq)

def box28422_7_gram30 : Tree 12 := .close 53 0xa352a29152612130921052103210619721b6b2969276b1a561a5a16565a350a3a6536371a651b9a0ba90a6907690a19071909760a9406197a09765a36072b062b061a6907690a9406197a097609760727632a940213063a9a697a0977642719042703270974073407320
private theorem box28422_7_gram30_checked : box28422_7_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box28422_7_gram30_run (by decide +kernel)

def box28422_7_gram28 : Tree 12 := .split 21 0x6493a94063a9a697a097a940a0976193a940a0977692a091a940a097b1a5a174a19071909270a9409740 0 7 (195143572336401) box28422_7_gram29 box28422_7_gram30
private theorem box28422_7_gram28_checked : box28422_7_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box28422_7_gram28_run box28422_7_gram28_left_eq box28422_7_gram28_right_eq box28422_7_gram29_checked box28422_7_gram30_checked

private def box28422_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram27_right.bind (run row28422Orientation.signs 32 0x906464726072428182717690649021909720762064979276609476926492647260727642978192814281987182714231719021909270813097209276718480748493819376929781987197407140))).map Grid.toRows)
private def box28422_7_gram31_run0 : Option (Grid 12) := box28422_7_gram31_run0Rows.map Grid.ofRows
private theorem box28422_7_gram31_run0_eq : (box28422_7_gram27_right.bind (run row28422Orientation.signs 32 0x906464726072428182717690649021909720762064979276609476926492647260727642978192814281987182714231719021909270813097209276718480748493819376929781987197407140)) = box28422_7_gram31_run0 := by decide +kernel

private def box28422_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram31_run0.bind (run row28422Orientation.signs 7 0x9064647260724281827176906490))).map Grid.toRows)
private def box28422_7_gram31_run32 : Option (Grid 12) := box28422_7_gram31_run32Rows.map Grid.ofRows
private theorem box28422_7_gram31_run32_eq : (box28422_7_gram31_run0.bind (run row28422Orientation.signs 7 0x9064647260724281827176906490)) = box28422_7_gram31_run32 := by decide +kernel

private theorem box28422_7_gram31_run : box28422_7_gram27_right.bind (run row28422Orientation.signs 39 0x906464726072428182717690649021909720762064979276609476926492647260727642978192814281987182714231719021909270813097209276718480748493819376929781987197407140) = box28422_7_gram31_run32 :=
  run_from_eq row28422Orientation.signs 32 7 0x906464726072428182717690649021909720762064979276609476926492647260727642978192814281987182714231719021909270813097209276718480748493819376929781987197407140 box28422_7_gram31_run0_eq (box28422_7_gram31_run32_eq)

def box28422_7_gram31 : Tree 12 := .close 39 0x906464726072428182717690649021909720762064979276609476926492647260727642978192814281987182714231719021909270813097209276718480748493819376929781987197407140
private theorem box28422_7_gram31_checked : box28422_7_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box28422_7_gram31_run (by decide +kernel)

def box28422_7_gram27 : Tree 12 := .split 10 0xa0976390a940a097a094a9749781428171908270 4 7 (-90745389818229) box28422_7_gram28 box28422_7_gram31
private theorem box28422_7_gram27_checked : box28422_7_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram27_run box28422_7_gram27_left_eq box28422_7_gram27_right_eq box28422_7_gram28_checked box28422_7_gram31_checked

def box28422_7_gram25 : Tree 12 := .split 5 0x42979781739071909740 0 7 (183543774278826) box28422_7_gram26 box28422_7_gram27
private theorem box28422_7_gram25_checked : box28422_7_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box28422_7_gram25_run box28422_7_gram25_left_eq box28422_7_gram25_right_eq box28422_7_gram26_checked box28422_7_gram27_checked

private def box28422_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_7_gram24_right.bind (run row28422Orientation.signs 5 0x80748093987197407140))).map Grid.toRows)
private def box28422_7_gram32_run0 : Option (Grid 12) := box28422_7_gram32_run0Rows.map Grid.ofRows
private theorem box28422_7_gram32_run0_eq : (box28422_7_gram24_right.bind (run row28422Orientation.signs 5 0x80748093987197407140)) = box28422_7_gram32_run0 := by decide +kernel

private theorem box28422_7_gram32_run : box28422_7_gram24_right.bind (run row28422Orientation.signs 5 0x80748093987197407140) = box28422_7_gram32_run0 :=
  box28422_7_gram32_run0_eq

def box28422_7_gram32 : Tree 12 := .close 5 0x80748093987197407140
private theorem box28422_7_gram32_checked : box28422_7_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box28422_7_gram32_run (by decide +kernel)

def box28422_7_gram24 : Tree 12 := .split 3 0x978171909740 4 7 (-67545793703079) box28422_7_gram25 box28422_7_gram32
private theorem box28422_7_gram24_checked : box28422_7_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram24_run box28422_7_gram24_left_eq box28422_7_gram24_right_eq box28422_7_gram25_checked box28422_7_gram32_checked

def box28422_7_gram22 : Tree 12 := .split 2 0x97817140 0 7 (160344178163677) box28422_7_gram23 box28422_7_gram24
theorem box28422_7_gram22_checked : box28422_7_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_7_gram22_run box28422_7_gram22_left_eq box28422_7_gram22_right_eq box28422_7_gram23_checked box28422_7_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
