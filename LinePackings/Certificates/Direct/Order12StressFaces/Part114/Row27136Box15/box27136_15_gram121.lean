module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15.Bounds

/-! # Gram checks for row 27136 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_15_gram121_run : box27136_15_gram109_right.bind (run row27136Orientation.signs 0 0x0) = box27136_15_gram109_right :=
  run_from_zero row27136Orientation.signs 0 box27136_15_gram109_right

private def box27136_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram109_right 0 0 3 7 (154716053251767) false).map Grid.toRows)
private def box27136_15_gram121_left : Option (Grid 12) := box27136_15_gram121_leftRows.map Grid.ofRows
private theorem box27136_15_gram121_left_eq : splitChild? row27136Orientation.signs box27136_15_gram109_right 0 0 3 7 (154716053251767) false = box27136_15_gram121_left := by decide +kernel

private def box27136_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram109_right 0 0 3 7 (154716053251767) true).map Grid.toRows)
private def box27136_15_gram121_right : Option (Grid 12) := box27136_15_gram121_rightRows.map Grid.ofRows
private theorem box27136_15_gram121_right_eq : splitChild? row27136Orientation.signs box27136_15_gram109_right 0 0 3 7 (154716053251767) true = box27136_15_gram121_right := by decide +kernel

private def box27136_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram121_left.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_15_gram122_run0 : Option (Grid 12) := box27136_15_gram122_run0Rows.map Grid.ofRows
private theorem box27136_15_gram122_run0_eq : (box27136_15_gram121_left.bind (run row27136Orientation.signs 1 0x8473)) = box27136_15_gram122_run0 := by decide +kernel

private theorem box27136_15_gram122_run : box27136_15_gram121_left.bind (run row27136Orientation.signs 1 0x8473) = box27136_15_gram122_run0 :=
  box27136_15_gram122_run0_eq

private def box27136_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram122_run0 0 0 4 7 (-36436060177939) false).map Grid.toRows)
private def box27136_15_gram122_left : Option (Grid 12) := box27136_15_gram122_leftRows.map Grid.ofRows
private theorem box27136_15_gram122_left_eq : splitChild? row27136Orientation.signs box27136_15_gram122_run0 0 0 4 7 (-36436060177939) false = box27136_15_gram122_left := by decide +kernel

private def box27136_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram122_run0 0 0 4 7 (-36436060177939) true).map Grid.toRows)
private def box27136_15_gram122_right : Option (Grid 12) := box27136_15_gram122_rightRows.map Grid.ofRows
private theorem box27136_15_gram122_right_eq : splitChild? row27136Orientation.signs box27136_15_gram122_run0 0 0 4 7 (-36436060177939) true = box27136_15_gram122_right := by decide +kernel

private def box27136_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram122_left.bind (run row27136Orientation.signs 3 0x607270437140))).map Grid.toRows)
private def box27136_15_gram123_run0 : Option (Grid 12) := box27136_15_gram123_run0Rows.map Grid.ofRows
private theorem box27136_15_gram123_run0_eq : (box27136_15_gram122_left.bind (run row27136Orientation.signs 3 0x607270437140)) = box27136_15_gram123_run0 := by decide +kernel

private theorem box27136_15_gram123_run : box27136_15_gram122_left.bind (run row27136Orientation.signs 3 0x607270437140) = box27136_15_gram123_run0 :=
  box27136_15_gram123_run0_eq

private def box27136_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram123_run0 0 0 3 7 (149217772812000) false).map Grid.toRows)
private def box27136_15_gram123_left : Option (Grid 12) := box27136_15_gram123_leftRows.map Grid.ofRows
private theorem box27136_15_gram123_left_eq : splitChild? row27136Orientation.signs box27136_15_gram123_run0 0 0 3 7 (149217772812000) false = box27136_15_gram123_left := by decide +kernel

private def box27136_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram123_run0 0 0 3 7 (149217772812000) true).map Grid.toRows)
private def box27136_15_gram123_right : Option (Grid 12) := box27136_15_gram123_rightRows.map Grid.ofRows
private theorem box27136_15_gram123_right_eq : splitChild? row27136Orientation.signs box27136_15_gram123_run0 0 0 3 7 (149217772812000) true = box27136_15_gram123_right := by decide +kernel

private def box27136_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram123_left.bind (run row27136Orientation.signs 32 0x8094906292818271218060979276917490746074814380437692829197819281827121809276917484738143769297819281847182712180847382738173807371437043))).map Grid.toRows)
private def box27136_15_gram124_run0 : Option (Grid 12) := box27136_15_gram124_run0Rows.map Grid.ofRows
private theorem box27136_15_gram124_run0_eq : (box27136_15_gram123_left.bind (run row27136Orientation.signs 32 0x8094906292818271218060979276917490746074814380437692829197819281827121809276917484738143769297819281847182712180847382738173807371437043)) = box27136_15_gram124_run0 := by decide +kernel

private def box27136_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram124_run0.bind (run row27136Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box27136_15_gram124_run32 : Option (Grid 12) := box27136_15_gram124_run32Rows.map Grid.ofRows
private theorem box27136_15_gram124_run32_eq : (box27136_15_gram124_run0.bind (run row27136Orientation.signs 2 0x80949062)) = box27136_15_gram124_run32 := by decide +kernel

private theorem box27136_15_gram124_run : box27136_15_gram123_left.bind (run row27136Orientation.signs 34 0x8094906292818271218060979276917490746074814380437692829197819281827121809276917484738143769297819281847182712180847382738173807371437043) = box27136_15_gram124_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x8094906292818271218060979276917490746074814380437692829197819281827121809276917484738143769297819281847182712180847382738173807371437043 box27136_15_gram124_run0_eq (box27136_15_gram124_run32_eq)

def box27136_15_gram124 : Tree 12 := .close 34 0x8094906292818271218060979276917490746074814380437692829197819281827121809276917484738143769297819281847182712180847382738173807371437043
private theorem box27136_15_gram124_checked : box27136_15_gram124.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram124_run (by decide +kernel)

private def box27136_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram123_right.bind (run row27136Orientation.signs 8 0x80436072218084738273807371437043))).map Grid.toRows)
private def box27136_15_gram125_run0 : Option (Grid 12) := box27136_15_gram125_run0Rows.map Grid.ofRows
private theorem box27136_15_gram125_run0_eq : (box27136_15_gram123_right.bind (run row27136Orientation.signs 8 0x80436072218084738273807371437043)) = box27136_15_gram125_run0 := by decide +kernel

private theorem box27136_15_gram125_run : box27136_15_gram123_right.bind (run row27136Orientation.signs 8 0x80436072218084738273807371437043) = box27136_15_gram125_run0 :=
  box27136_15_gram125_run0_eq

private def box27136_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram125_run0 0 0 4 7 (-39715904290107) false).map Grid.toRows)
private def box27136_15_gram125_left : Option (Grid 12) := box27136_15_gram125_leftRows.map Grid.ofRows
private theorem box27136_15_gram125_left_eq : splitChild? row27136Orientation.signs box27136_15_gram125_run0 0 0 4 7 (-39715904290107) false = box27136_15_gram125_left := by decide +kernel

private def box27136_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram125_run0 0 0 4 7 (-39715904290107) true).map Grid.toRows)
private def box27136_15_gram125_right : Option (Grid 12) := box27136_15_gram125_rightRows.map Grid.ofRows
private theorem box27136_15_gram125_right_eq : splitChild? row27136Orientation.signs box27136_15_gram125_run0 0 0 4 7 (-39715904290107) true = box27136_15_gram125_right := by decide +kernel

private def box27136_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram125_left.bind (run row27136Orientation.signs 29 0x649742979276a1947692978192719276a9748143769297819271218084306394ba53804371406497a37491749074847381737143704382717140))).map Grid.toRows)
private def box27136_15_gram126_run0 : Option (Grid 12) := box27136_15_gram126_run0Rows.map Grid.ofRows
private theorem box27136_15_gram126_run0_eq : (box27136_15_gram125_left.bind (run row27136Orientation.signs 29 0x649742979276a1947692978192719276a9748143769297819271218084306394ba53804371406497a37491749074847381737143704382717140)) = box27136_15_gram126_run0 := by decide +kernel

private theorem box27136_15_gram126_run : box27136_15_gram125_left.bind (run row27136Orientation.signs 29 0x649742979276a1947692978192719276a9748143769297819271218084306394ba53804371406497a37491749074847381737143704382717140) = box27136_15_gram126_run0 :=
  box27136_15_gram126_run0_eq

private def box27136_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram126_run0 0 0 3 7 (151966913031883) false).map Grid.toRows)
private def box27136_15_gram126_left : Option (Grid 12) := box27136_15_gram126_leftRows.map Grid.ofRows
private theorem box27136_15_gram126_left_eq : splitChild? row27136Orientation.signs box27136_15_gram126_run0 0 0 3 7 (151966913031883) false = box27136_15_gram126_left := by decide +kernel

private def box27136_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram126_run0 0 0 3 7 (151966913031883) true).map Grid.toRows)
private def box27136_15_gram126_right : Option (Grid 12) := box27136_15_gram126_rightRows.map Grid.ofRows
private theorem box27136_15_gram126_right_eq : splitChild? row27136Orientation.signs box27136_15_gram126_run0 0 0 3 7 (151966913031883) true = box27136_15_gram126_right := by decide +kernel

private def box27136_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram126_left.bind (run row27136Orientation.signs 32 0x60a9a697a096a094a9749074a6b37692609260729062764297819281908182714271218064706370764063a9a6976497917460748173807371437043769260729340))).map Grid.toRows)
private def box27136_15_gram127_run0 : Option (Grid 12) := box27136_15_gram127_run0Rows.map Grid.ofRows
private theorem box27136_15_gram127_run0_eq : (box27136_15_gram126_left.bind (run row27136Orientation.signs 32 0x60a9a697a096a094a9749074a6b37692609260729062764297819281908182714271218064706370764063a9a6976497917460748173807371437043769260729340)) = box27136_15_gram127_run0 := by decide +kernel

private def box27136_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram127_run0.bind (run row27136Orientation.signs 1 0x60a9))).map Grid.toRows)
private def box27136_15_gram127_run32 : Option (Grid 12) := box27136_15_gram127_run32Rows.map Grid.ofRows
private theorem box27136_15_gram127_run32_eq : (box27136_15_gram127_run0.bind (run row27136Orientation.signs 1 0x60a9)) = box27136_15_gram127_run32 := by decide +kernel

private theorem box27136_15_gram127_run : box27136_15_gram126_left.bind (run row27136Orientation.signs 33 0x60a9a697a096a094a9749074a6b37692609260729062764297819281908182714271218064706370764063a9a6976497917460748173807371437043769260729340) = box27136_15_gram127_run32 :=
  run_from_eq row27136Orientation.signs 32 1 0x60a9a697a096a094a9749074a6b37692609260729062764297819281908182714271218064706370764063a9a6976497917460748173807371437043769260729340 box27136_15_gram127_run0_eq (box27136_15_gram127_run32_eq)

def box27136_15_gram127 : Tree 12 := .close 33 0x60a9a697a096a094a9749074a6b37692609260729062764297819281908182714271218064706370764063a9a6976497917460748173807371437043769260729340
private theorem box27136_15_gram127_checked : box27136_15_gram127.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram126_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram127_run (by decide +kernel)

private def box27136_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram126_right.bind (run row27136Orientation.signs 28 0xba63ba53534163a0a690a64063a960a9a6976497a974a07454a37692607254a1978192818271a0412180a3749374a1748173807371437043))).map Grid.toRows)
private def box27136_15_gram128_run0 : Option (Grid 12) := box27136_15_gram128_run0Rows.map Grid.ofRows
private theorem box27136_15_gram128_run0_eq : (box27136_15_gram126_right.bind (run row27136Orientation.signs 28 0xba63ba53534163a0a690a64063a960a9a6976497a974a07454a37692607254a1978192818271a0412180a3749374a1748173807371437043)) = box27136_15_gram128_run0 := by decide +kernel

private theorem box27136_15_gram128_run : box27136_15_gram126_right.bind (run row27136Orientation.signs 28 0xba63ba53534163a0a690a64063a960a9a6976497a974a07454a37692607254a1978192818271a0412180a3749374a1748173807371437043) = box27136_15_gram128_run0 :=
  box27136_15_gram128_run0_eq

def box27136_15_gram128 : Tree 12 := .close 28 0xba63ba53534163a0a690a64063a960a9a6976497a974a07454a37692607254a1978192818271a0412180a3749374a1748173807371437043
private theorem box27136_15_gram128_checked : box27136_15_gram128.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram128_run (by decide +kernel)

def box27136_15_gram126 : Tree 12 := .split 29 0x649742979276a1947692978192719276a9748143769297819271218084306394ba53804371406497a37491749074847381737143704382717140 3 7 (151966913031883) box27136_15_gram127 box27136_15_gram128
private theorem box27136_15_gram126_checked : box27136_15_gram126.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram125_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram126_run box27136_15_gram126_left_eq box27136_15_gram126_right_eq box27136_15_gram127_checked box27136_15_gram128_checked

private def box27136_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram125_right.bind (run row27136Orientation.signs 32 0x642060a9a697649742979276a9749074a6b3ba536472a0729062978142806370764063a960a9a697649763949384a974a27491748143769264729781928190818471827142714280218042a79276a094a974a374917481738073714370437692927182717140))).map Grid.toRows)
private def box27136_15_gram129_run0 : Option (Grid 12) := box27136_15_gram129_run0Rows.map Grid.ofRows
private theorem box27136_15_gram129_run0_eq : (box27136_15_gram125_right.bind (run row27136Orientation.signs 32 0x642060a9a697649742979276a9749074a6b3ba536472a0729062978142806370764063a960a9a697649763949384a974a27491748143769264729781928190818471827142714280218042a79276a094a974a374917481738073714370437692927182717140)) = box27136_15_gram129_run0 := by decide +kernel

private def box27136_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram129_run0.bind (run row27136Orientation.signs 19 0x642060a9a697649742979276a9749074a6b3ba536472a0729062978142806370764063a960a9))).map Grid.toRows)
private def box27136_15_gram129_run32 : Option (Grid 12) := box27136_15_gram129_run32Rows.map Grid.ofRows
private theorem box27136_15_gram129_run32_eq : (box27136_15_gram129_run0.bind (run row27136Orientation.signs 19 0x642060a9a697649742979276a9749074a6b3ba536472a0729062978142806370764063a960a9)) = box27136_15_gram129_run32 := by decide +kernel

private theorem box27136_15_gram129_run : box27136_15_gram125_right.bind (run row27136Orientation.signs 51 0x642060a9a697649742979276a9749074a6b3ba536472a0729062978142806370764063a960a9a697649763949384a974a27491748143769264729781928190818471827142714280218042a79276a094a974a374917481738073714370437692927182717140) = box27136_15_gram129_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0x642060a9a697649742979276a9749074a6b3ba536472a0729062978142806370764063a960a9a697649763949384a974a27491748143769264729781928190818471827142714280218042a79276a094a974a374917481738073714370437692927182717140 box27136_15_gram129_run0_eq (box27136_15_gram129_run32_eq)

def box27136_15_gram129 : Tree 12 := .close 51 0x642060a9a697649742979276a9749074a6b3ba536472a0729062978142806370764063a960a9a697649763949384a974a27491748143769264729781928190818471827142714280218042a79276a094a974a374917481738073714370437692927182717140
private theorem box27136_15_gram129_checked : box27136_15_gram129.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram129_run (by decide +kernel)

def box27136_15_gram125 : Tree 12 := .split 8 0x80436072218084738273807371437043 4 7 (-39715904290107) box27136_15_gram126 box27136_15_gram129
private theorem box27136_15_gram125_checked : box27136_15_gram125.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram123_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram125_run box27136_15_gram125_left_eq box27136_15_gram125_right_eq box27136_15_gram126_checked box27136_15_gram129_checked

def box27136_15_gram123 : Tree 12 := .split 3 0x607270437140 3 7 (149217772812000) box27136_15_gram124 box27136_15_gram125
private theorem box27136_15_gram123_checked : box27136_15_gram123.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram123_run box27136_15_gram123_left_eq box27136_15_gram123_right_eq box27136_15_gram124_checked box27136_15_gram125_checked

private def box27136_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram122_right.bind (run row27136Orientation.signs 32 0x907497629062706292818271218091407140927680947094609290627642829197819281908182714271218064974297927691746074769282919781928182712180649792769174769282919781928182712180927691748143804376929781928182712180847381438471827121809174827380737143704371403210))).map Grid.toRows)
private def box27136_15_gram130_run0 : Option (Grid 12) := box27136_15_gram130_run0Rows.map Grid.ofRows
private theorem box27136_15_gram130_run0_eq : (box27136_15_gram122_right.bind (run row27136Orientation.signs 32 0x907497629062706292818271218091407140927680947094609290627642829197819281908182714271218064974297927691746074769282919781928182712180649792769174769282919781928182712180927691748143804376929781928182712180847381438471827121809174827380737143704371403210)) = box27136_15_gram130_run0 := by decide +kernel

private def box27136_15_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram130_run0.bind (run row27136Orientation.signs 31 0x9074976290627062928182712180914071409276809470946092906276428291978192819081827142712180649742979276917460747692829197819281))).map Grid.toRows)
private def box27136_15_gram130_run32 : Option (Grid 12) := box27136_15_gram130_run32Rows.map Grid.ofRows
private theorem box27136_15_gram130_run32_eq : (box27136_15_gram130_run0.bind (run row27136Orientation.signs 31 0x9074976290627062928182712180914071409276809470946092906276428291978192819081827142712180649742979276917460747692829197819281)) = box27136_15_gram130_run32 := by decide +kernel

private theorem box27136_15_gram130_run : box27136_15_gram122_right.bind (run row27136Orientation.signs 63 0x907497629062706292818271218091407140927680947094609290627642829197819281908182714271218064974297927691746074769282919781928182712180649792769174769282919781928182712180927691748143804376929781928182712180847381438471827121809174827380737143704371403210) = box27136_15_gram130_run32 :=
  run_from_eq row27136Orientation.signs 32 31 0x907497629062706292818271218091407140927680947094609290627642829197819281908182714271218064974297927691746074769282919781928182712180649792769174769282919781928182712180927691748143804376929781928182712180847381438471827121809174827380737143704371403210 box27136_15_gram130_run0_eq (box27136_15_gram130_run32_eq)

def box27136_15_gram130 : Tree 12 := .close 63 0x907497629062706292818271218091407140927680947094609290627642829197819281908182714271218064974297927691746074769282919781928182712180649792769174769282919781928182712180927691748143804376929781928182712180847381438471827121809174827380737143704371403210
private theorem box27136_15_gram130_checked : box27136_15_gram130.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram130_run (by decide +kernel)

def box27136_15_gram122 : Tree 12 := .split 1 0x8473 4 7 (-36436060177939) box27136_15_gram123 box27136_15_gram130
private theorem box27136_15_gram122_checked : box27136_15_gram122.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram122_run box27136_15_gram122_left_eq box27136_15_gram122_right_eq box27136_15_gram123_checked box27136_15_gram130_checked

private def box27136_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram121_right.bind (run row27136Orientation.signs 9 0x218097818271218071408273807371437043))).map Grid.toRows)
private def box27136_15_gram131_run0 : Option (Grid 12) := box27136_15_gram131_run0Rows.map Grid.ofRows
private theorem box27136_15_gram131_run0_eq : (box27136_15_gram121_right.bind (run row27136Orientation.signs 9 0x218097818271218071408273807371437043)) = box27136_15_gram131_run0 := by decide +kernel

private theorem box27136_15_gram131_run : box27136_15_gram121_right.bind (run row27136Orientation.signs 9 0x218097818271218071408273807371437043) = box27136_15_gram131_run0 :=
  box27136_15_gram131_run0_eq

private def box27136_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram131_run0 0 0 4 7 (-36436060177939) false).map Grid.toRows)
private def box27136_15_gram131_left : Option (Grid 12) := box27136_15_gram131_leftRows.map Grid.ofRows
private theorem box27136_15_gram131_left_eq : splitChild? row27136Orientation.signs box27136_15_gram131_run0 0 0 4 7 (-36436060177939) false = box27136_15_gram131_left := by decide +kernel

private def box27136_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram131_run0 0 0 4 7 (-36436060177939) true).map Grid.toRows)
private def box27136_15_gram131_right : Option (Grid 12) := box27136_15_gram131_rightRows.map Grid.ofRows
private theorem box27136_15_gram131_right_eq : splitChild? row27136Orientation.signs box27136_15_gram131_run0 0 0 4 7 (-36436060177939) true = box27136_15_gram131_right := by decide +kernel

private def box27136_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram131_left.bind (run row27136Orientation.signs 32 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9a697927663946094a974ba538143804376926072978192818471827142712180714064979276a37493749174a074907484738173807371437043769292717140))).map Grid.toRows)
private def box27136_15_gram132_run0 : Option (Grid 12) := box27136_15_gram132_run0Rows.map Grid.ofRows
private theorem box27136_15_gram132_run0_eq : (box27136_15_gram131_left.bind (run row27136Orientation.signs 32 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9a697927663946094a974ba538143804376926072978192818471827142712180714064979276a37493749174a074907484738173807371437043769292717140)) = box27136_15_gram132_run0 := by decide +kernel

private def box27136_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram132_run0.bind (run row27136Orientation.signs 32 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9))).map Grid.toRows)
private def box27136_15_gram132_run32 : Option (Grid 12) := box27136_15_gram132_run32Rows.map Grid.ofRows
private theorem box27136_15_gram132_run32_eq : (box27136_15_gram132_run0.bind (run row27136Orientation.signs 32 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9)) = box27136_15_gram132_run32 := by decide +kernel

private def box27136_15_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram132_run32.bind (run row27136Orientation.signs 29 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a9))).map Grid.toRows)
private def box27136_15_gram132_run64 : Option (Grid 12) := box27136_15_gram132_run64Rows.map Grid.ofRows
private theorem box27136_15_gram132_run64_eq : (box27136_15_gram132_run32.bind (run row27136Orientation.signs 29 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a9)) = box27136_15_gram132_run64 := by decide +kernel

private theorem box27136_15_gram132_run : box27136_15_gram131_left.bind (run row27136Orientation.signs 93 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9a697927663946094a974ba538143804376926072978192818471827142712180714064979276a37493749174a074907484738173807371437043769292717140) = box27136_15_gram132_run64 :=
  run_from_eq row27136Orientation.signs 32 61 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9a697927663946094a974ba538143804376926072978192818471827142712180714064979276a37493749174a074907484738173807371437043769292717140 box27136_15_gram132_run0_eq (run_from_eq row27136Orientation.signs 32 29 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9 box27136_15_gram132_run32_eq (box27136_15_gram132_run64_eq))

def box27136_15_gram132 : Tree 12 := .close 93 0x70a4a074a064a6b36472a07260727062a69076906490a6407640634063a9a296a096a6946074a6b36472607290629271649042807640634063a964979276607464726072906276429781927182714280637060a9a697649742979276a094a974a6b38143769264726072978184719271827142802180637063a9a697927663946094a974ba538143804376926072978192818471827142712180714064979276a37493749174a074907484738173807371437043769292717140
private theorem box27136_15_gram132_checked : box27136_15_gram132.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram132_run (by decide +kernel)

private def box27136_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram131_right.bind (run row27136Orientation.signs 4 0x769242a792717140))).map Grid.toRows)
private def box27136_15_gram133_run0 : Option (Grid 12) := box27136_15_gram133_run0Rows.map Grid.ofRows
private theorem box27136_15_gram133_run0_eq : (box27136_15_gram131_right.bind (run row27136Orientation.signs 4 0x769242a792717140)) = box27136_15_gram133_run0 := by decide +kernel

private theorem box27136_15_gram133_run : box27136_15_gram131_right.bind (run row27136Orientation.signs 4 0x769242a792717140) = box27136_15_gram133_run0 :=
  box27136_15_gram133_run0_eq

private def box27136_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram133_run0 0 0 3 7 (160214333691534) false).map Grid.toRows)
private def box27136_15_gram133_left : Option (Grid 12) := box27136_15_gram133_leftRows.map Grid.ofRows
private theorem box27136_15_gram133_left_eq : splitChild? row27136Orientation.signs box27136_15_gram133_run0 0 0 3 7 (160214333691534) false = box27136_15_gram133_left := by decide +kernel

private def box27136_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram133_run0 0 0 3 7 (160214333691534) true).map Grid.toRows)
private def box27136_15_gram133_right : Option (Grid 12) := box27136_15_gram133_rightRows.map Grid.ofRows
private theorem box27136_15_gram133_right_eq : splitChild? row27136Orientation.signs box27136_15_gram133_run0 0 0 3 7 (160214333691534) true = box27136_15_gram133_right := by decide +kernel

private def box27136_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram133_left.bind (run row27136Orientation.signs 20 0x60726497927676929271927676929781814392818271218084308143804384309174847380737143))).map Grid.toRows)
private def box27136_15_gram134_run0 : Option (Grid 12) := box27136_15_gram134_run0Rows.map Grid.ofRows
private theorem box27136_15_gram134_run0_eq : (box27136_15_gram133_left.bind (run row27136Orientation.signs 20 0x60726497927676929271927676929781814392818271218084308143804384309174847380737143)) = box27136_15_gram134_run0 := by decide +kernel

private theorem box27136_15_gram134_run : box27136_15_gram133_left.bind (run row27136Orientation.signs 20 0x60726497927676929271927676929781814392818271218084308143804384309174847380737143) = box27136_15_gram134_run0 :=
  box27136_15_gram134_run0_eq

private def box27136_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram134_run0 0 0 4 7 (-33156216065771) false).map Grid.toRows)
private def box27136_15_gram134_left : Option (Grid 12) := box27136_15_gram134_leftRows.map Grid.ofRows
private theorem box27136_15_gram134_left_eq : splitChild? row27136Orientation.signs box27136_15_gram134_run0 0 0 4 7 (-33156216065771) false = box27136_15_gram134_left := by decide +kernel

private def box27136_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram134_run0 0 0 4 7 (-33156216065771) true).map Grid.toRows)
private def box27136_15_gram134_right : Option (Grid 12) := box27136_15_gram134_rightRows.map Grid.ofRows
private theorem box27136_15_gram134_right_eq : splitChild? row27136Orientation.signs box27136_15_gram134_run0 0 0 4 7 (-33156216065771) true = box27136_15_gram134_right := by decide +kernel

private def box27136_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram134_left.bind (run row27136Orientation.signs 32 0x6074706464726072706264904280764064977094907460748043647260729062978184906490428076409140649742979276907460746072906297817640649760748143769260729781928184718271649792768143804376929781928184718271218071408473807371437043))).map Grid.toRows)
private def box27136_15_gram135_run0 : Option (Grid 12) := box27136_15_gram135_run0Rows.map Grid.ofRows
private theorem box27136_15_gram135_run0_eq : (box27136_15_gram134_left.bind (run row27136Orientation.signs 32 0x6074706464726072706264904280764064977094907460748043647260729062978184906490428076409140649742979276907460746072906297817640649760748143769260729781928184718271649792768143804376929781928184718271218071408473807371437043)) = box27136_15_gram135_run0 := by decide +kernel

private def box27136_15_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram135_run0.bind (run row27136Orientation.signs 23 0x60747064647260727062649042807640649770949074607480436472607290629781849064904280764091406497))).map Grid.toRows)
private def box27136_15_gram135_run32 : Option (Grid 12) := box27136_15_gram135_run32Rows.map Grid.ofRows
private theorem box27136_15_gram135_run32_eq : (box27136_15_gram135_run0.bind (run row27136Orientation.signs 23 0x60747064647260727062649042807640649770949074607480436472607290629781849064904280764091406497)) = box27136_15_gram135_run32 := by decide +kernel

private theorem box27136_15_gram135_run : box27136_15_gram134_left.bind (run row27136Orientation.signs 55 0x6074706464726072706264904280764064977094907460748043647260729062978184906490428076409140649742979276907460746072906297817640649760748143769260729781928184718271649792768143804376929781928184718271218071408473807371437043) = box27136_15_gram135_run32 :=
  run_from_eq row27136Orientation.signs 32 23 0x6074706464726072706264904280764064977094907460748043647260729062978184906490428076409140649742979276907460746072906297817640649760748143769260729781928184718271649792768143804376929781928184718271218071408473807371437043 box27136_15_gram135_run0_eq (box27136_15_gram135_run32_eq)

def box27136_15_gram135 : Tree 12 := .close 55 0x6074706464726072706264904280764064977094907460748043647260729062978184906490428076409140649742979276907460746072906297817640649760748143769260729781928184718271649792768143804376929781928184718271218071408473807371437043
private theorem box27136_15_gram135_checked : box27136_15_gram135.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram135_run (by decide +kernel)

private def box27136_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram134_right.bind (run row27136Orientation.signs 32 0x7064709260926472607274629781928182716490428021807640914064976097927680947094917490748473814376926072906276429781928184718271427142802180647042a7649792769174607481738073714370437692978192717140))).map Grid.toRows)
private def box27136_15_gram136_run0 : Option (Grid 12) := box27136_15_gram136_run0Rows.map Grid.ofRows
private theorem box27136_15_gram136_run0_eq : (box27136_15_gram134_right.bind (run row27136Orientation.signs 32 0x7064709260926472607274629781928182716490428021807640914064976097927680947094917490748473814376926072906276429781928184718271427142802180647042a7649792769174607481738073714370437692978192717140)) = box27136_15_gram136_run0 := by decide +kernel

private def box27136_15_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram136_run0.bind (run row27136Orientation.signs 16 0x7064709260926472607274629781928182716490428021807640914064976097))).map Grid.toRows)
private def box27136_15_gram136_run32 : Option (Grid 12) := box27136_15_gram136_run32Rows.map Grid.ofRows
private theorem box27136_15_gram136_run32_eq : (box27136_15_gram136_run0.bind (run row27136Orientation.signs 16 0x7064709260926472607274629781928182716490428021807640914064976097)) = box27136_15_gram136_run32 := by decide +kernel

private theorem box27136_15_gram136_run : box27136_15_gram134_right.bind (run row27136Orientation.signs 48 0x7064709260926472607274629781928182716490428021807640914064976097927680947094917490748473814376926072906276429781928184718271427142802180647042a7649792769174607481738073714370437692978192717140) = box27136_15_gram136_run32 :=
  run_from_eq row27136Orientation.signs 32 16 0x7064709260926472607274629781928182716490428021807640914064976097927680947094917490748473814376926072906276429781928184718271427142802180647042a7649792769174607481738073714370437692978192717140 box27136_15_gram136_run0_eq (box27136_15_gram136_run32_eq)

def box27136_15_gram136 : Tree 12 := .close 48 0x7064709260926472607274629781928182716490428021807640914064976097927680947094917490748473814376926072906276429781928184718271427142802180647042a7649792769174607481738073714370437692978192717140
private theorem box27136_15_gram136_checked : box27136_15_gram136.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram136_run (by decide +kernel)

def box27136_15_gram134 : Tree 12 := .split 20 0x60726497927676929271927676929781814392818271218084308143804384309174847380737143 4 7 (-33156216065771) box27136_15_gram135 box27136_15_gram136
private theorem box27136_15_gram134_checked : box27136_15_gram134.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram134_run box27136_15_gram134_left_eq box27136_15_gram134_right_eq box27136_15_gram135_checked box27136_15_gram136_checked

private def box27136_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram133_right.bind (run row27136Orientation.signs 32 0x20969276769460949074906464726072764297819281649042806497429792769074607481438043769264926472607297819281827142714280218071408430917484738173807371437043))).map Grid.toRows)
private def box27136_15_gram137_run0 : Option (Grid 12) := box27136_15_gram137_run0Rows.map Grid.ofRows
private theorem box27136_15_gram137_run0_eq : (box27136_15_gram133_right.bind (run row27136Orientation.signs 32 0x20969276769460949074906464726072764297819281649042806497429792769074607481438043769264926472607297819281827142714280218071408430917484738173807371437043)) = box27136_15_gram137_run0 := by decide +kernel

private def box27136_15_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram137_run0.bind (run row27136Orientation.signs 6 0x209692767694609490749064))).map Grid.toRows)
private def box27136_15_gram137_run32 : Option (Grid 12) := box27136_15_gram137_run32Rows.map Grid.ofRows
private theorem box27136_15_gram137_run32_eq : (box27136_15_gram137_run0.bind (run row27136Orientation.signs 6 0x209692767694609490749064)) = box27136_15_gram137_run32 := by decide +kernel

private theorem box27136_15_gram137_run : box27136_15_gram133_right.bind (run row27136Orientation.signs 38 0x20969276769460949074906464726072764297819281649042806497429792769074607481438043769264926472607297819281827142714280218071408430917484738173807371437043) = box27136_15_gram137_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x20969276769460949074906464726072764297819281649042806497429792769074607481438043769264926472607297819281827142714280218071408430917484738173807371437043 box27136_15_gram137_run0_eq (box27136_15_gram137_run32_eq)

def box27136_15_gram137 : Tree 12 := .close 38 0x20969276769460949074906464726072764297819281649042806497429792769074607481438043769264926472607297819281827142714280218071408430917484738173807371437043
private theorem box27136_15_gram137_checked : box27136_15_gram137.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram133_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram137_run (by decide +kernel)

def box27136_15_gram133 : Tree 12 := .split 4 0x769242a792717140 3 7 (160214333691534) box27136_15_gram134 box27136_15_gram137
private theorem box27136_15_gram133_checked : box27136_15_gram133.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram131_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram133_run box27136_15_gram133_left_eq box27136_15_gram133_right_eq box27136_15_gram134_checked box27136_15_gram137_checked

def box27136_15_gram131 : Tree 12 := .split 9 0x218097818271218071408273807371437043 4 7 (-36436060177939) box27136_15_gram132 box27136_15_gram133
private theorem box27136_15_gram131_checked : box27136_15_gram131.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram131_run box27136_15_gram131_left_eq box27136_15_gram131_right_eq box27136_15_gram132_checked box27136_15_gram133_checked

def box27136_15_gram121 : Tree 12 := .split 0 0x0 3 7 (154716053251767) box27136_15_gram122 box27136_15_gram131
theorem box27136_15_gram121_checked : box27136_15_gram121.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram109_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram121_run box27136_15_gram121_left_eq box27136_15_gram121_right_eq box27136_15_gram122_checked box27136_15_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
