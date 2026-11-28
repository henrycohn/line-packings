module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.Bounds

/-! # Gram checks for row 12184 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_9_gram11_run : box12184_9_gram10_left.bind (run row12184Orientation.signs 0 0x0) = box12184_9_gram10_left :=
  run_from_zero row12184Orientation.signs 0 box12184_9_gram10_left

private def box12184_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram10_left 0 0 0 5 (161441033371359) false).map Grid.toRows)
private def box12184_9_gram11_left : Option (Grid 12) := box12184_9_gram11_leftRows.map Grid.ofRows
private theorem box12184_9_gram11_left_eq : splitChild? row12184Orientation.signs box12184_9_gram10_left 0 0 0 5 (161441033371359) false = box12184_9_gram11_left := by decide +kernel

private def box12184_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram10_left 0 0 0 5 (161441033371359) true).map Grid.toRows)
private def box12184_9_gram11_right : Option (Grid 12) := box12184_9_gram11_rightRows.map Grid.ofRows
private theorem box12184_9_gram11_right_eq : splitChild? row12184Orientation.signs box12184_9_gram10_left 0 0 0 5 (161441033371359) true = box12184_9_gram11_right := by decide +kernel

private theorem box12184_9_gram12_run : box12184_9_gram11_left.bind (run row12184Orientation.signs 0 0x0) = box12184_9_gram11_left :=
  run_from_zero row12184Orientation.signs 0 box12184_9_gram11_left

private def box12184_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram11_left 0 0 0 7 (72551732516032) false).map Grid.toRows)
private def box12184_9_gram12_left : Option (Grid 12) := box12184_9_gram12_leftRows.map Grid.ofRows
private theorem box12184_9_gram12_left_eq : splitChild? row12184Orientation.signs box12184_9_gram11_left 0 0 0 7 (72551732516032) false = box12184_9_gram12_left := by decide +kernel

private def box12184_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram11_left 0 0 0 7 (72551732516032) true).map Grid.toRows)
private def box12184_9_gram12_right : Option (Grid 12) := box12184_9_gram12_rightRows.map Grid.ofRows
private theorem box12184_9_gram12_right_eq : splitChild? row12184Orientation.signs box12184_9_gram11_left 0 0 0 7 (72551732516032) true = box12184_9_gram12_right := by decide +kernel

private def box12184_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram12_left.bind (run row12184Orientation.signs 6 0x8570875085b785a785708730))).map Grid.toRows)
private def box12184_9_gram13_run0 : Option (Grid 12) := box12184_9_gram13_run0Rows.map Grid.ofRows
private theorem box12184_9_gram13_run0_eq : (box12184_9_gram12_left.bind (run row12184Orientation.signs 6 0x8570875085b785a785708730)) = box12184_9_gram13_run0 := by decide +kernel

private theorem box12184_9_gram13_run : box12184_9_gram12_left.bind (run row12184Orientation.signs 6 0x8570875085b785a785708730) = box12184_9_gram13_run0 :=
  box12184_9_gram13_run0_eq

def box12184_9_gram13 : Tree 12 := .close 6 0x8570875085b785a785708730
private theorem box12184_9_gram13_checked : box12184_9_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram13_run (by decide +kernel)

private def box12184_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram12_right.bind (run row12184Orientation.signs 9 0x217072303210217072303210217072507130))).map Grid.toRows)
private def box12184_9_gram14_run0 : Option (Grid 12) := box12184_9_gram14_run0Rows.map Grid.ofRows
private theorem box12184_9_gram14_run0_eq : (box12184_9_gram12_right.bind (run row12184Orientation.signs 9 0x217072303210217072303210217072507130)) = box12184_9_gram14_run0 := by decide +kernel

private theorem box12184_9_gram14_run : box12184_9_gram12_right.bind (run row12184Orientation.signs 9 0x217072303210217072303210217072507130) = box12184_9_gram14_run0 :=
  box12184_9_gram14_run0_eq

private def box12184_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram14_run0 0 0 0 5 (138420428953118) false).map Grid.toRows)
private def box12184_9_gram14_left : Option (Grid 12) := box12184_9_gram14_leftRows.map Grid.ofRows
private theorem box12184_9_gram14_left_eq : splitChild? row12184Orientation.signs box12184_9_gram14_run0 0 0 0 5 (138420428953118) false = box12184_9_gram14_left := by decide +kernel

private def box12184_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram14_run0 0 0 0 5 (138420428953118) true).map Grid.toRows)
private def box12184_9_gram14_right : Option (Grid 12) := box12184_9_gram14_rightRows.map Grid.ofRows
private theorem box12184_9_gram14_right_eq : splitChild? row12184Orientation.signs box12184_9_gram14_run0 0 0 0 5 (138420428953118) true = box12184_9_gram14_right := by decide +kernel

private def box12184_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram14_left.bind (run row12184Orientation.signs 4 0x7530531051705120))).map Grid.toRows)
private def box12184_9_gram15_run0 : Option (Grid 12) := box12184_9_gram15_run0Rows.map Grid.ofRows
private theorem box12184_9_gram15_run0_eq : (box12184_9_gram14_left.bind (run row12184Orientation.signs 4 0x7530531051705120)) = box12184_9_gram15_run0 := by decide +kernel

private theorem box12184_9_gram15_run : box12184_9_gram14_left.bind (run row12184Orientation.signs 4 0x7530531051705120) = box12184_9_gram15_run0 :=
  box12184_9_gram15_run0_eq

def box12184_9_gram15 : Tree 12 := .close 4 0x7530531051705120
private theorem box12184_9_gram15_checked : box12184_9_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram15_run (by decide +kernel)

private def box12184_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram14_right.bind (run row12184Orientation.signs 32 0xb08787b5b0757083857387537053857187b081a0713051305320321053b7b3a5a175b075a07521537053325153705170532051203210b0a5a075a05232702170725072303210))).map Grid.toRows)
private def box12184_9_gram16_run0 : Option (Grid 12) := box12184_9_gram16_run0Rows.map Grid.ofRows
private theorem box12184_9_gram16_run0_eq : (box12184_9_gram14_right.bind (run row12184Orientation.signs 32 0xb08787b5b0757083857387537053857187b081a0713051305320321053b7b3a5a175b075a07521537053325153705170532051203210b0a5a075a05232702170725072303210)) = box12184_9_gram16_run0 := by decide +kernel

private def box12184_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram16_run0.bind (run row12184Orientation.signs 3 0xb08787b5b075))).map Grid.toRows)
private def box12184_9_gram16_run32 : Option (Grid 12) := box12184_9_gram16_run32Rows.map Grid.ofRows
private theorem box12184_9_gram16_run32_eq : (box12184_9_gram16_run0.bind (run row12184Orientation.signs 3 0xb08787b5b075)) = box12184_9_gram16_run32 := by decide +kernel

private theorem box12184_9_gram16_run : box12184_9_gram14_right.bind (run row12184Orientation.signs 35 0xb08787b5b0757083857387537053857187b081a0713051305320321053b7b3a5a175b075a07521537053325153705170532051203210b0a5a075a05232702170725072303210) = box12184_9_gram16_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0xb08787b5b0757083857387537053857187b081a0713051305320321053b7b3a5a175b075a07521537053325153705170532051203210b0a5a075a05232702170725072303210 box12184_9_gram16_run0_eq (box12184_9_gram16_run32_eq)

def box12184_9_gram16 : Tree 12 := .close 35 0xb08787b5b0757083857387537053857187b081a0713051305320321053b7b3a5a175b075a07521537053325153705170532051203210b0a5a075a05232702170725072303210
private theorem box12184_9_gram16_checked : box12184_9_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram16_run (by decide +kernel)

def box12184_9_gram14 : Tree 12 := .split 9 0x217072303210217072303210217072507130 0 5 (138420428953118) box12184_9_gram15 box12184_9_gram16
private theorem box12184_9_gram14_checked : box12184_9_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram14_run box12184_9_gram14_left_eq box12184_9_gram14_right_eq box12184_9_gram15_checked box12184_9_gram16_checked

def box12184_9_gram12 : Tree 12 := .split 0 0x0 0 7 (72551732516032) box12184_9_gram13 box12184_9_gram14
private theorem box12184_9_gram12_checked : box12184_9_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram12_run box12184_9_gram12_left_eq box12184_9_gram12_right_eq box12184_9_gram13_checked box12184_9_gram14_checked

private def box12184_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram11_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
private def box12184_9_gram17_run0 : Option (Grid 12) := box12184_9_gram17_run0Rows.map Grid.ofRows
private theorem box12184_9_gram17_run0_eq : (box12184_9_gram11_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_9_gram17_run0 := by decide +kernel

private theorem box12184_9_gram17_run : box12184_9_gram11_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_9_gram17_run0 :=
  box12184_9_gram17_run0_eq

private def box12184_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram17_run0 0 0 0 7 (72551732516032) false).map Grid.toRows)
private def box12184_9_gram17_left : Option (Grid 12) := box12184_9_gram17_leftRows.map Grid.ofRows
private theorem box12184_9_gram17_left_eq : splitChild? row12184Orientation.signs box12184_9_gram17_run0 0 0 0 7 (72551732516032) false = box12184_9_gram17_left := by decide +kernel

private def box12184_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram17_run0 0 0 0 7 (72551732516032) true).map Grid.toRows)
private def box12184_9_gram17_right : Option (Grid 12) := box12184_9_gram17_rightRows.map Grid.ofRows
private theorem box12184_9_gram17_right_eq : splitChild? row12184Orientation.signs box12184_9_gram17_run0 0 0 0 7 (72551732516032) true = box12184_9_gram17_right := by decide +kernel

private def box12184_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram17_left.bind (run row12184Orientation.signs 18 0x50a7a087a8b587b5a08570858075a083708380738570a8b785b787b585b785a785708730))).map Grid.toRows)
private def box12184_9_gram18_run0 : Option (Grid 12) := box12184_9_gram18_run0Rows.map Grid.ofRows
private theorem box12184_9_gram18_run0_eq : (box12184_9_gram17_left.bind (run row12184Orientation.signs 18 0x50a7a087a8b587b5a08570858075a083708380738570a8b785b787b585b785a785708730)) = box12184_9_gram18_run0 := by decide +kernel

private theorem box12184_9_gram18_run : box12184_9_gram17_left.bind (run row12184Orientation.signs 18 0x50a7a087a8b587b5a08570858075a083708380738570a8b785b787b585b785a785708730) = box12184_9_gram18_run0 :=
  box12184_9_gram18_run0_eq

def box12184_9_gram18 : Tree 12 := .close 18 0x50a7a087a8b587b5a08570858075a083708380738570a8b785b787b585b785a785708730
private theorem box12184_9_gram18_checked : box12184_9_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram18_run (by decide +kernel)

private theorem box12184_9_gram19_run : box12184_9_gram17_right.bind (run row12184Orientation.signs 0 0x0) = box12184_9_gram17_right :=
  run_from_zero row12184Orientation.signs 0 box12184_9_gram17_right

private def box12184_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram17_right 0 0 0 5 (184461637789600) false).map Grid.toRows)
private def box12184_9_gram19_left : Option (Grid 12) := box12184_9_gram19_leftRows.map Grid.ofRows
private theorem box12184_9_gram19_left_eq : splitChild? row12184Orientation.signs box12184_9_gram17_right 0 0 0 5 (184461637789600) false = box12184_9_gram19_left := by decide +kernel

private def box12184_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram17_right 0 0 0 5 (184461637789600) true).map Grid.toRows)
private def box12184_9_gram19_right : Option (Grid 12) := box12184_9_gram19_rightRows.map Grid.ofRows
private theorem box12184_9_gram19_right_eq : splitChild? row12184Orientation.signs box12184_9_gram17_right 0 0 0 5 (184461637789600) true = box12184_9_gram19_right := by decide +kernel

private def box12184_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram19_left.bind (run row12184Orientation.signs 32 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0b0757083b07387b0b170b075b1837083b073403187b081307130b0757083b07387b0b0757083b073807387b06120b387b0757083817387b0b0752170b0a5a075))).map Grid.toRows)
private def box12184_9_gram20_run0 : Option (Grid 12) := box12184_9_gram20_run0Rows.map Grid.ofRows
private theorem box12184_9_gram20_run0_eq : (box12184_9_gram19_left.bind (run row12184Orientation.signs 32 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0b0757083b07387b0b170b075b1837083b073403187b081307130b0757083b07387b0b0757083b073807387b06120b387b0757083817387b0b0752170b0a5a075)) = box12184_9_gram20_run0 := by decide +kernel

private def box12184_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram20_run0.bind (run row12184Orientation.signs 32 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0))).map Grid.toRows)
private def box12184_9_gram20_run32 : Option (Grid 12) := box12184_9_gram20_run32Rows.map Grid.ofRows
private theorem box12184_9_gram20_run32_eq : (box12184_9_gram20_run0.bind (run row12184Orientation.signs 32 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0)) = box12184_9_gram20_run32 := by decide +kernel

private def box12184_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram20_run32.bind (run row12184Orientation.signs 1 0x85b7))).map Grid.toRows)
private def box12184_9_gram20_run64 : Option (Grid 12) := box12184_9_gram20_run64Rows.map Grid.ofRows
private theorem box12184_9_gram20_run64_eq : (box12184_9_gram20_run32.bind (run row12184Orientation.signs 1 0x85b7)) = box12184_9_gram20_run64 := by decide +kernel

private theorem box12184_9_gram20_run : box12184_9_gram19_left.bind (run row12184Orientation.signs 65 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0b0757083b07387b0b170b075b1837083b073403187b081307130b0757083b07387b0b0757083b073807387b06120b387b0757083817387b0b0752170b0a5a075) = box12184_9_gram20_run64 :=
  run_from_eq row12184Orientation.signs 32 33 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0b0757083b07387b0b170b075b1837083b073403187b081307130b0757083b07387b0b0757083b073807387b06120b387b0757083817387b0b0752170b0a5a075 box12184_9_gram20_run0_eq (run_from_eq row12184Orientation.signs 32 1 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0 box12184_9_gram20_run32_eq (box12184_9_gram20_run64_eq))

private def box12184_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram20_run64 0 0 0 7 (99186257010715) false).map Grid.toRows)
private def box12184_9_gram20_left : Option (Grid 12) := box12184_9_gram20_leftRows.map Grid.ofRows
private theorem box12184_9_gram20_left_eq : splitChild? row12184Orientation.signs box12184_9_gram20_run64 0 0 0 7 (99186257010715) false = box12184_9_gram20_left := by decide +kernel

private def box12184_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram20_run64 0 0 0 7 (99186257010715) true).map Grid.toRows)
private def box12184_9_gram20_right : Option (Grid 12) := box12184_9_gram20_rightRows.map Grid.ofRows
private theorem box12184_9_gram20_right_eq : splitChild? row12184Orientation.signs box12184_9_gram20_run64 0 0 0 7 (99186257010715) true = box12184_9_gram20_right := by decide +kernel

private def box12184_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram20_left.bind (run row12184Orientation.signs 11 0x50b7b08787b5b0757083857187b08170517087307130))).map Grid.toRows)
private def box12184_9_gram21_run0 : Option (Grid 12) := box12184_9_gram21_run0Rows.map Grid.ofRows
private theorem box12184_9_gram21_run0_eq : (box12184_9_gram20_left.bind (run row12184Orientation.signs 11 0x50b7b08787b5b0757083857187b08170517087307130)) = box12184_9_gram21_run0 := by decide +kernel

private theorem box12184_9_gram21_run : box12184_9_gram20_left.bind (run row12184Orientation.signs 11 0x50b7b08787b5b0757083857187b08170517087307130) = box12184_9_gram21_run0 :=
  box12184_9_gram21_run0_eq

def box12184_9_gram21 : Tree 12 := .close 11 0x50b7b08787b5b0757083857187b08170517087307130
private theorem box12184_9_gram21_checked : box12184_9_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram21_run (by decide +kernel)

private def box12184_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram20_right.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652184b064b086706370617021708730649851b740b6849661b460b4b1838073607240b1725187b086b084b064b0217051b740b6b375b175b075b073607240b1725164b05370517021707130))).map Grid.toRows)
private def box12184_9_gram22_run0 : Option (Grid 12) := box12184_9_gram22_run0Rows.map Grid.ofRows
private theorem box12184_9_gram22_run0_eq : (box12184_9_gram20_right.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652184b064b086706370617021708730649851b740b6849661b460b4b1838073607240b1725187b086b084b064b0217051b740b6b375b175b075b073607240b1725164b05370517021707130)) = box12184_9_gram22_run0 := by decide +kernel

private def box12184_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram22_run0.bind (run row12184Orientation.signs 13 0x649886a78496a6758694a6536571652184b064b0867063706170))).map Grid.toRows)
private def box12184_9_gram22_run32 : Option (Grid 12) := box12184_9_gram22_run32Rows.map Grid.ofRows
private theorem box12184_9_gram22_run32_eq : (box12184_9_gram22_run0.bind (run row12184Orientation.signs 13 0x649886a78496a6758694a6536571652184b064b0867063706170)) = box12184_9_gram22_run32 := by decide +kernel

private theorem box12184_9_gram22_run : box12184_9_gram20_right.bind (run row12184Orientation.signs 45 0x649886a78496a6758694a6536571652184b064b086706370617021708730649851b740b6849661b460b4b1838073607240b1725187b086b084b064b0217051b740b6b375b175b075b073607240b1725164b05370517021707130) = box12184_9_gram22_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0x649886a78496a6758694a6536571652184b064b086706370617021708730649851b740b6849661b460b4b1838073607240b1725187b086b084b064b0217051b740b6b375b175b075b073607240b1725164b05370517021707130 box12184_9_gram22_run0_eq (box12184_9_gram22_run32_eq)

def box12184_9_gram22 : Tree 12 := .close 45 0x649886a78496a6758694a6536571652184b064b086706370617021708730649851b740b6849661b460b4b1838073607240b1725187b086b084b064b0217051b740b6b375b175b075b073607240b1725164b05370517021707130
private theorem box12184_9_gram22_checked : box12184_9_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram22_run (by decide +kernel)

def box12184_9_gram20 : Tree 12 := .split 65 0x85b76175b075b1837083b0738073725187b021708730b375b0757083b0738073725187b05310b0757083b07387b0517051b7b0757083b07387b0b0757083b07387b0b0757083b07387b0b170b075b1837083b073403187b081307130b0757083b07387b0b0757083b073807387b06120b387b0757083817387b0b0752170b0a5a075 0 7 (99186257010715) box12184_9_gram21 box12184_9_gram22
private theorem box12184_9_gram20_checked : box12184_9_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram20_run box12184_9_gram20_left_eq box12184_9_gram20_right_eq box12184_9_gram21_checked box12184_9_gram22_checked

private def box12184_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram19_right.bind (run row12184Orientation.signs 2 0x21705120))).map Grid.toRows)
private def box12184_9_gram23_run0 : Option (Grid 12) := box12184_9_gram23_run0Rows.map Grid.ofRows
private theorem box12184_9_gram23_run0_eq : (box12184_9_gram19_right.bind (run row12184Orientation.signs 2 0x21705120)) = box12184_9_gram23_run0 := by decide +kernel

private theorem box12184_9_gram23_run : box12184_9_gram19_right.bind (run row12184Orientation.signs 2 0x21705120) = box12184_9_gram23_run0 :=
  box12184_9_gram23_run0_eq

private def box12184_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram23_run0 0 0 0 7 (95040150798000) false).map Grid.toRows)
private def box12184_9_gram23_left : Option (Grid 12) := box12184_9_gram23_leftRows.map Grid.ofRows
private theorem box12184_9_gram23_left_eq : splitChild? row12184Orientation.signs box12184_9_gram23_run0 0 0 0 7 (95040150798000) false = box12184_9_gram23_left := by decide +kernel

private def box12184_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram23_run0 0 0 0 7 (95040150798000) true).map Grid.toRows)
private def box12184_9_gram23_right : Option (Grid 12) := box12184_9_gram23_rightRows.map Grid.ofRows
private theorem box12184_9_gram23_right_eq : splitChild? row12184Orientation.signs box12184_9_gram23_run0 0 0 0 7 (95040150798000) true = box12184_9_gram23_right := by decide +kernel

private def box12184_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram23_left.bind (run row12184Orientation.signs 32 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a1403187b064b042a07230213053204310321040b6b3a5b0a5a0756072a052a2514031537032702170723053103210a175437172515170217072507230713061203210))).map Grid.toRows)
private def box12184_9_gram24_run0 : Option (Grid 12) := box12184_9_gram24_run0Rows.map Grid.ofRows
private theorem box12184_9_gram24_run0_eq : (box12184_9_gram23_left.bind (run row12184Orientation.signs 32 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a1403187b064b042a07230213053204310321040b6b3a5b0a5a0756072a052a2514031537032702170723053103210a175437172515170217072507230713061203210)) = box12184_9_gram24_run0 := by decide +kernel

private def box12184_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram24_run0.bind (run row12184Orientation.signs 32 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a14031))).map Grid.toRows)
private def box12184_9_gram24_run32 : Option (Grid 12) := box12184_9_gram24_run32Rows.map Grid.ofRows
private theorem box12184_9_gram24_run32_eq : (box12184_9_gram24_run0.bind (run row12184Orientation.signs 32 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a14031)) = box12184_9_gram24_run32 := by decide +kernel

private def box12184_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram24_run32.bind (run row12184Orientation.signs 32 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387))).map Grid.toRows)
private def box12184_9_gram24_run64 : Option (Grid 12) := box12184_9_gram24_run64Rows.map Grid.ofRows
private theorem box12184_9_gram24_run64_eq : (box12184_9_gram24_run32.bind (run row12184Orientation.signs 32 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387)) = box12184_9_gram24_run64 := by decide +kernel

private def box12184_9_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram24_run64.bind (run row12184Orientation.signs 12 0x61a4a18361727261725164b05170217071306498a8b7a3b7))).map Grid.toRows)
private def box12184_9_gram24_run96 : Option (Grid 12) := box12184_9_gram24_run96Rows.map Grid.ofRows
private theorem box12184_9_gram24_run96_eq : (box12184_9_gram24_run64.bind (run row12184Orientation.signs 12 0x61a4a18361727261725164b05170217071306498a8b7a3b7)) = box12184_9_gram24_run96 := by decide +kernel

private theorem box12184_9_gram24_run : box12184_9_gram23_left.bind (run row12184Orientation.signs 108 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a1403187b064b042a07230213053204310321040b6b3a5b0a5a0756072a052a2514031537032702170723053103210a175437172515170217072507230713061203210) = box12184_9_gram24_run96 :=
  run_from_eq row12184Orientation.signs 32 76 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a1403187b064b042a07230213053204310321040b6b3a5b0a5a0756072a052a2514031537032702170723053103210a175437172515170217072507230713061203210 box12184_9_gram24_run0_eq (run_from_eq row12184Orientation.signs 32 44 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a14031 box12184_9_gram24_run32_eq (run_from_eq row12184Orientation.signs 32 12 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387 box12184_9_gram24_run64_eq (box12184_9_gram24_run96_eq)))

def box12184_9_gram24 : Tree 12 := .close 108 0x61a4a18361727261725164b05170217071306498a8b7a3b7b6a786a7b387b0878496a675b37561a4a18370836072a671726172514031652187b084b064b0867061705170873071302130532043103210a8b7a3b786a7b387b08740b6a675b07561b460b461a4b1837083807360726532a6714031432187b064b0817061708730723021304210321040b6b375b07580736372607242a1403187b064b042a07230213053204310321040b6b3a5b0a5a0756072a052a2514031537032702170723053103210a175437172515170217072507230713061203210
private theorem box12184_9_gram24_checked : box12184_9_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram24_run (by decide +kernel)

private def box12184_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram23_right.bind (run row12184Orientation.signs 3 0x612021707130))).map Grid.toRows)
private def box12184_9_gram25_run0 : Option (Grid 12) := box12184_9_gram25_run0Rows.map Grid.ofRows
private theorem box12184_9_gram25_run0_eq : (box12184_9_gram23_right.bind (run row12184Orientation.signs 3 0x612021707130)) = box12184_9_gram25_run0 := by decide +kernel

private theorem box12184_9_gram25_run : box12184_9_gram23_right.bind (run row12184Orientation.signs 3 0x612021707130) = box12184_9_gram25_run0 :=
  box12184_9_gram25_run0_eq

private def box12184_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram25_run0 0 0 0 5 (195971939998720) false).map Grid.toRows)
private def box12184_9_gram25_left : Option (Grid 12) := box12184_9_gram25_leftRows.map Grid.ofRows
private theorem box12184_9_gram25_left_eq : splitChild? row12184Orientation.signs box12184_9_gram25_run0 0 0 0 5 (195971939998720) false = box12184_9_gram25_left := by decide +kernel

private def box12184_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram25_run0 0 0 0 5 (195971939998720) true).map Grid.toRows)
private def box12184_9_gram25_right : Option (Grid 12) := box12184_9_gram25_rightRows.map Grid.ofRows
private theorem box12184_9_gram25_right_eq : splitChild? row12184Orientation.signs box12184_9_gram25_run0 0 0 0 5 (195971939998720) true = box12184_9_gram25_right := by decide +kernel

private def box12184_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram25_left.bind (run row12184Orientation.signs 32 0x61b4726164b0217061b460527261652164b0617021706052726165212170726161b464b061a46052653240b154a1a67164b063706170217085b7a1b7a67560b4b18380736052653240a187b064b06370a1b781b7b375b175b07540a153103210b3a5b1a5b0a5a175a075a0527251537032705170217072505310))).map Grid.toRows)
private def box12184_9_gram26_run0 : Option (Grid 12) := box12184_9_gram26_run0Rows.map Grid.ofRows
private theorem box12184_9_gram26_run0_eq : (box12184_9_gram25_left.bind (run row12184Orientation.signs 32 0x61b4726164b0217061b460527261652164b0617021706052726165212170726161b464b061a46052653240b154a1a67164b063706170217085b7a1b7a67560b4b18380736052653240a187b064b06370a1b781b7b375b175b07540a153103210b3a5b1a5b0a5a175a075a0527251537032705170217072505310)) = box12184_9_gram26_run0 := by decide +kernel

private def box12184_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram26_run0.bind (run row12184Orientation.signs 29 0x61b4726164b0217061b460527261652164b0617021706052726165212170726161b464b061a46052653240b154a1a67164b063706170217085b7))).map Grid.toRows)
private def box12184_9_gram26_run32 : Option (Grid 12) := box12184_9_gram26_run32Rows.map Grid.ofRows
private theorem box12184_9_gram26_run32_eq : (box12184_9_gram26_run0.bind (run row12184Orientation.signs 29 0x61b4726164b0217061b460527261652164b0617021706052726165212170726161b464b061a46052653240b154a1a67164b063706170217085b7)) = box12184_9_gram26_run32 := by decide +kernel

private theorem box12184_9_gram26_run : box12184_9_gram25_left.bind (run row12184Orientation.signs 61 0x61b4726164b0217061b460527261652164b0617021706052726165212170726161b464b061a46052653240b154a1a67164b063706170217085b7a1b7a67560b4b18380736052653240a187b064b06370a1b781b7b375b175b07540a153103210b3a5b1a5b0a5a175a075a0527251537032705170217072505310) = box12184_9_gram26_run32 :=
  run_from_eq row12184Orientation.signs 32 29 0x61b4726164b0217061b460527261652164b0617021706052726165212170726161b464b061a46052653240b154a1a67164b063706170217085b7a1b7a67560b4b18380736052653240a187b064b06370a1b781b7b375b175b07540a153103210b3a5b1a5b0a5a175a075a0527251537032705170217072505310 box12184_9_gram26_run0_eq (box12184_9_gram26_run32_eq)

private def box12184_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram26_run32 0 0 0 7 (106284359938984) false).map Grid.toRows)
private def box12184_9_gram26_left : Option (Grid 12) := box12184_9_gram26_leftRows.map Grid.ofRows
private theorem box12184_9_gram26_left_eq : splitChild? row12184Orientation.signs box12184_9_gram26_run32 0 0 0 7 (106284359938984) false = box12184_9_gram26_left := by decide +kernel

private def box12184_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram26_run32 0 0 0 7 (106284359938984) true).map Grid.toRows)
private def box12184_9_gram26_right : Option (Grid 12) := box12184_9_gram26_rightRows.map Grid.ofRows
private theorem box12184_9_gram26_right_eq : splitChild? row12184Orientation.signs box12184_9_gram26_run32 0 0 0 7 (106284359938984) true = box12184_9_gram26_right := by decide +kernel

private def box12184_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram26_left.bind (run row12184Orientation.signs 19 0x649886a764a78496a675867565728571657172617451725187b084b051702170725087307130))).map Grid.toRows)
private def box12184_9_gram27_run0 : Option (Grid 12) := box12184_9_gram27_run0Rows.map Grid.ofRows
private theorem box12184_9_gram27_run0_eq : (box12184_9_gram26_left.bind (run row12184Orientation.signs 19 0x649886a764a78496a675867565728571657172617451725187b084b051702170725087307130)) = box12184_9_gram27_run0 := by decide +kernel

private theorem box12184_9_gram27_run : box12184_9_gram26_left.bind (run row12184Orientation.signs 19 0x649886a764a78496a675867565728571657172617451725187b084b051702170725087307130) = box12184_9_gram27_run0 :=
  box12184_9_gram27_run0_eq

def box12184_9_gram27 : Tree 12 := .close 19 0x649886a764a78496a675867565728571657172617451725187b084b051702170725087307130
private theorem box12184_9_gram27_checked : box12184_9_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram27_run (by decide +kernel)

private def box12184_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram26_right.bind (run row12184Orientation.signs 19 0x217661a464b02170a1b7b6a7a675b075a6536572607272616521537061705170217072507130))).map Grid.toRows)
private def box12184_9_gram28_run0 : Option (Grid 12) := box12184_9_gram28_run0Rows.map Grid.ofRows
private theorem box12184_9_gram28_run0_eq : (box12184_9_gram26_right.bind (run row12184Orientation.signs 19 0x217661a464b02170a1b7b6a7a675b075a6536572607272616521537061705170217072507130)) = box12184_9_gram28_run0 := by decide +kernel

private theorem box12184_9_gram28_run : box12184_9_gram26_right.bind (run row12184Orientation.signs 19 0x217661a464b02170a1b7b6a7a675b075a6536572607272616521537061705170217072507130) = box12184_9_gram28_run0 :=
  box12184_9_gram28_run0_eq

def box12184_9_gram28 : Tree 12 := .close 19 0x217661a464b02170a1b7b6a7a675b075a6536572607272616521537061705170217072507130
private theorem box12184_9_gram28_checked : box12184_9_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram28_run (by decide +kernel)

def box12184_9_gram26 : Tree 12 := .split 61 0x61b4726164b0217061b460527261652164b0617021706052726165212170726161b464b061a46052653240b154a1a67164b063706170217085b7a1b7a67560b4b18380736052653240a187b064b06370a1b781b7b375b175b07540a153103210b3a5b1a5b0a5a175a075a0527251537032705170217072505310 0 7 (106284359938984) box12184_9_gram27 box12184_9_gram28
private theorem box12184_9_gram26_checked : box12184_9_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram26_run box12184_9_gram26_left_eq box12184_9_gram26_right_eq box12184_9_gram27_checked box12184_9_gram28_checked

private def box12184_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram25_right.bind (run row12184Orientation.signs 32 0x637561b460526071726164b06170217065206052726121706520726121706071726161b464b06052653240b16375b1756370537061705170531051b7b170b1a260526571b18081706170b2a5b075a183817387b0a2503210b0a56175b075a0756075a0523270217072505120))).map Grid.toRows)
private def box12184_9_gram29_run0 : Option (Grid 12) := box12184_9_gram29_run0Rows.map Grid.ofRows
private theorem box12184_9_gram29_run0_eq : (box12184_9_gram25_right.bind (run row12184Orientation.signs 32 0x637561b460526071726164b06170217065206052726121706520726121706071726161b464b06052653240b16375b1756370537061705170531051b7b170b1a260526571b18081706170b2a5b075a183817387b0a2503210b0a56175b075a0756075a0523270217072505120)) = box12184_9_gram29_run0 := by decide +kernel

private def box12184_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram29_run0.bind (run row12184Orientation.signs 22 0x637561b460526071726164b06170217065206052726121706520726121706071726161b464b06052653240b1))).map Grid.toRows)
private def box12184_9_gram29_run32 : Option (Grid 12) := box12184_9_gram29_run32Rows.map Grid.ofRows
private theorem box12184_9_gram29_run32_eq : (box12184_9_gram29_run0.bind (run row12184Orientation.signs 22 0x637561b460526071726164b06170217065206052726121706520726121706071726161b464b06052653240b1)) = box12184_9_gram29_run32 := by decide +kernel

private theorem box12184_9_gram29_run : box12184_9_gram25_right.bind (run row12184Orientation.signs 54 0x637561b460526071726164b06170217065206052726121706520726121706071726161b464b06052653240b16375b1756370537061705170531051b7b170b1a260526571b18081706170b2a5b075a183817387b0a2503210b0a56175b075a0756075a0523270217072505120) = box12184_9_gram29_run32 :=
  run_from_eq row12184Orientation.signs 32 22 0x637561b460526071726164b06170217065206052726121706520726121706071726161b464b06052653240b16375b1756370537061705170531051b7b170b1a260526571b18081706170b2a5b075a183817387b0a2503210b0a56175b075a0756075a0523270217072505120 box12184_9_gram29_run0_eq (box12184_9_gram29_run32_eq)

private def box12184_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram29_run32 0 0 0 7 (106284359938984) false).map Grid.toRows)
private def box12184_9_gram29_left : Option (Grid 12) := box12184_9_gram29_leftRows.map Grid.ofRows
private theorem box12184_9_gram29_left_eq : splitChild? row12184Orientation.signs box12184_9_gram29_run32 0 0 0 7 (106284359938984) false = box12184_9_gram29_left := by decide +kernel

private def box12184_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram29_run32 0 0 0 7 (106284359938984) true).map Grid.toRows)
private def box12184_9_gram29_right : Option (Grid 12) := box12184_9_gram29_rightRows.map Grid.ofRows
private theorem box12184_9_gram29_right_eq : splitChild? row12184Orientation.signs box12184_9_gram29_run32 0 0 0 7 (106284359938984) true = box12184_9_gram29_right := by decide +kernel

private def box12184_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram29_left.bind (run row12184Orientation.signs 32 0x716561a4645354a2657242a17261432142a0327021704310421072baa1b740b6a2b5b2a5b675a6756375b275a275b175b075a07561b4a6536572607264b1b671b2717261725165215370b17061705170217072507130))).map Grid.toRows)
private def box12184_9_gram30_run0 : Option (Grid 12) := box12184_9_gram30_run0Rows.map Grid.ofRows
private theorem box12184_9_gram30_run0_eq : (box12184_9_gram29_left.bind (run row12184Orientation.signs 32 0x716561a4645354a2657242a17261432142a0327021704310421072baa1b740b6a2b5b2a5b675a6756375b275a275b175b075a07561b4a6536572607264b1b671b2717261725165215370b17061705170217072507130)) = box12184_9_gram30_run0 := by decide +kernel

private def box12184_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram30_run0.bind (run row12184Orientation.signs 11 0x716561a4645354a2657242a17261432142a032702170))).map Grid.toRows)
private def box12184_9_gram30_run32 : Option (Grid 12) := box12184_9_gram30_run32Rows.map Grid.ofRows
private theorem box12184_9_gram30_run32_eq : (box12184_9_gram30_run0.bind (run row12184Orientation.signs 11 0x716561a4645354a2657242a17261432142a032702170)) = box12184_9_gram30_run32 := by decide +kernel

private theorem box12184_9_gram30_run : box12184_9_gram29_left.bind (run row12184Orientation.signs 43 0x716561a4645354a2657242a17261432142a0327021704310421072baa1b740b6a2b5b2a5b675a6756375b275a275b175b075a07561b4a6536572607264b1b671b2717261725165215370b17061705170217072507130) = box12184_9_gram30_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x716561a4645354a2657242a17261432142a0327021704310421072baa1b740b6a2b5b2a5b675a6756375b275a275b175b075a07561b4a6536572607264b1b671b2717261725165215370b17061705170217072507130 box12184_9_gram30_run0_eq (box12184_9_gram30_run32_eq)

def box12184_9_gram30 : Tree 12 := .close 43 0x716561a4645354a2657242a17261432142a0327021704310421072baa1b740b6a2b5b2a5b675a6756375b275a275b175b075a07561b4a6536572607264b1b671b2717261725165215370b17061705170217072507130
private theorem box12184_9_gram30_checked : box12184_9_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram30_run (by decide +kernel)

private def box12184_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram29_right.bind (run row12184Orientation.signs 32 0xa2412170a1207210421072ba40b62176a2b572b5b2a5b275a27561a46052653264b1b27172616370327061702170a1b7b6a7a6756375b175b075a07561b4a2536052653264b1b67160717261a6b0637053703270b17061705170217072507130))).map Grid.toRows)
private def box12184_9_gram31_run0 : Option (Grid 12) := box12184_9_gram31_run0Rows.map Grid.ofRows
private theorem box12184_9_gram31_run0_eq : (box12184_9_gram29_right.bind (run row12184Orientation.signs 32 0xa2412170a1207210421072ba40b62176a2b572b5b2a5b275a27561a46052653264b1b27172616370327061702170a1b7b6a7a6756375b175b075a07561b4a2536052653264b1b67160717261a6b0637053703270b17061705170217072507130)) = box12184_9_gram31_run0 := by decide +kernel

private def box12184_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram31_run0.bind (run row12184Orientation.signs 16 0xa2412170a1207210421072ba40b62176a2b572b5b2a5b275a27561a460526532))).map Grid.toRows)
private def box12184_9_gram31_run32 : Option (Grid 12) := box12184_9_gram31_run32Rows.map Grid.ofRows
private theorem box12184_9_gram31_run32_eq : (box12184_9_gram31_run0.bind (run row12184Orientation.signs 16 0xa2412170a1207210421072ba40b62176a2b572b5b2a5b275a27561a460526532)) = box12184_9_gram31_run32 := by decide +kernel

private theorem box12184_9_gram31_run : box12184_9_gram29_right.bind (run row12184Orientation.signs 48 0xa2412170a1207210421072ba40b62176a2b572b5b2a5b275a27561a46052653264b1b27172616370327061702170a1b7b6a7a6756375b175b075a07561b4a2536052653264b1b67160717261a6b0637053703270b17061705170217072507130) = box12184_9_gram31_run32 :=
  run_from_eq row12184Orientation.signs 32 16 0xa2412170a1207210421072ba40b62176a2b572b5b2a5b275a27561a46052653264b1b27172616370327061702170a1b7b6a7a6756375b175b075a07561b4a2536052653264b1b67160717261a6b0637053703270b17061705170217072507130 box12184_9_gram31_run0_eq (box12184_9_gram31_run32_eq)

def box12184_9_gram31 : Tree 12 := .close 48 0xa2412170a1207210421072ba40b62176a2b572b5b2a5b275a27561a46052653264b1b27172616370327061702170a1b7b6a7a6756375b175b075a07561b4a2536052653264b1b67160717261a6b0637053703270b17061705170217072507130
private theorem box12184_9_gram31_checked : box12184_9_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram31_run (by decide +kernel)

def box12184_9_gram29 : Tree 12 := .split 54 0x637561b460526071726164b06170217065206052726121706520726121706071726161b464b06052653240b16375b1756370537061705170531051b7b170b1a260526571b18081706170b2a5b075a183817387b0a2503210b0a56175b075a0756075a0523270217072505120 0 7 (106284359938984) box12184_9_gram30 box12184_9_gram31
private theorem box12184_9_gram29_checked : box12184_9_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram29_run box12184_9_gram29_left_eq box12184_9_gram29_right_eq box12184_9_gram30_checked box12184_9_gram31_checked

def box12184_9_gram25 : Tree 12 := .split 3 0x612021707130 0 5 (195971939998720) box12184_9_gram26 box12184_9_gram29
private theorem box12184_9_gram25_checked : box12184_9_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram25_run box12184_9_gram25_left_eq box12184_9_gram25_right_eq box12184_9_gram26_checked box12184_9_gram29_checked

def box12184_9_gram23 : Tree 12 := .split 2 0x21705120 0 7 (95040150798000) box12184_9_gram24 box12184_9_gram25
private theorem box12184_9_gram23_checked : box12184_9_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram23_run box12184_9_gram23_left_eq box12184_9_gram23_right_eq box12184_9_gram24_checked box12184_9_gram25_checked

def box12184_9_gram19 : Tree 12 := .split 0 0x0 0 5 (184461637789600) box12184_9_gram20 box12184_9_gram23
private theorem box12184_9_gram19_checked : box12184_9_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram19_run box12184_9_gram19_left_eq box12184_9_gram19_right_eq box12184_9_gram20_checked box12184_9_gram23_checked

def box12184_9_gram17 : Tree 12 := .split 3 0xa05260525120 0 7 (72551732516032) box12184_9_gram18 box12184_9_gram19
private theorem box12184_9_gram17_checked : box12184_9_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram17_run box12184_9_gram17_left_eq box12184_9_gram17_right_eq box12184_9_gram18_checked box12184_9_gram19_checked

def box12184_9_gram11 : Tree 12 := .split 0 0x0 0 5 (161441033371359) box12184_9_gram12 box12184_9_gram17
theorem box12184_9_gram11_checked : box12184_9_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram11_run box12184_9_gram11_left_eq box12184_9_gram11_right_eq box12184_9_gram12_checked box12184_9_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
