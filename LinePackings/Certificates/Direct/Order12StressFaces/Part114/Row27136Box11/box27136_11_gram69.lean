module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

/-! # Gram checks for row 27136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram59_right.bind (run row27136Orientation.signs 3 0x607280737043))).map Grid.toRows)
private def box27136_11_gram69_run0 : Option (Grid 12) := box27136_11_gram69_run0Rows.map Grid.ofRows
private theorem box27136_11_gram69_run0_eq : (box27136_11_gram59_right.bind (run row27136Orientation.signs 3 0x607280737043)) = box27136_11_gram69_run0 := by decide +kernel

private theorem box27136_11_gram69_run : box27136_11_gram59_right.bind (run row27136Orientation.signs 3 0x607280737043) = box27136_11_gram69_run0 :=
  box27136_11_gram69_run0_eq

private def box27136_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram69_run0 0 0 4 7 (-39794454195784) false).map Grid.toRows)
private def box27136_11_gram69_left : Option (Grid 12) := box27136_11_gram69_leftRows.map Grid.ofRows
private theorem box27136_11_gram69_left_eq : splitChild? row27136Orientation.signs box27136_11_gram69_run0 0 0 4 7 (-39794454195784) false = box27136_11_gram69_left := by decide +kernel

private def box27136_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram69_run0 0 0 4 7 (-39794454195784) true).map Grid.toRows)
private def box27136_11_gram69_right : Option (Grid 12) := box27136_11_gram69_rightRows.map Grid.ofRows
private theorem box27136_11_gram69_right_eq : splitChild? row27136Orientation.signs box27136_11_gram69_run0 0 0 4 7 (-39794454195784) true = box27136_11_gram69_right := by decide +kernel

private def box27136_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram69_left.bind (run row27136Orientation.signs 14 0x32102180827332106394804360722180649771949374847382737043))).map Grid.toRows)
private def box27136_11_gram70_run0 : Option (Grid 12) := box27136_11_gram70_run0Rows.map Grid.ofRows
private theorem box27136_11_gram70_run0_eq : (box27136_11_gram69_left.bind (run row27136Orientation.signs 14 0x32102180827332106394804360722180649771949374847382737043)) = box27136_11_gram70_run0 := by decide +kernel

private theorem box27136_11_gram70_run : box27136_11_gram69_left.bind (run row27136Orientation.signs 14 0x32102180827332106394804360722180649771949374847382737043) = box27136_11_gram70_run0 :=
  box27136_11_gram70_run0_eq

private def box27136_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram70_run0 0 0 3 7 (152409543678286) false).map Grid.toRows)
private def box27136_11_gram70_left : Option (Grid 12) := box27136_11_gram70_leftRows.map Grid.ofRows
private theorem box27136_11_gram70_left_eq : splitChild? row27136Orientation.signs box27136_11_gram70_run0 0 0 3 7 (152409543678286) false = box27136_11_gram70_left := by decide +kernel

private def box27136_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram70_run0 0 0 3 7 (152409543678286) true).map Grid.toRows)
private def box27136_11_gram70_right : Option (Grid 12) := box27136_11_gram70_rightRows.map Grid.ofRows
private theorem box27136_11_gram70_right_eq : splitChild? row27136Orientation.signs box27136_11_gram70_run0 0 0 3 7 (152409543678286) true = box27136_11_gram70_right := by decide +kernel

private def box27136_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram70_left.bind (run row27136Orientation.signs 5 0x32104231218082738073))).map Grid.toRows)
private def box27136_11_gram71_run0 : Option (Grid 12) := box27136_11_gram71_run0Rows.map Grid.ofRows
private theorem box27136_11_gram71_run0_eq : (box27136_11_gram70_left.bind (run row27136Orientation.signs 5 0x32104231218082738073)) = box27136_11_gram71_run0 := by decide +kernel

private theorem box27136_11_gram71_run : box27136_11_gram70_left.bind (run row27136Orientation.signs 5 0x32104231218082738073) = box27136_11_gram71_run0 :=
  box27136_11_gram71_run0_eq

private def box27136_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram71_run0 0 0 4 7 (-46943696091127) false).map Grid.toRows)
private def box27136_11_gram71_left : Option (Grid 12) := box27136_11_gram71_leftRows.map Grid.ofRows
private theorem box27136_11_gram71_left_eq : splitChild? row27136Orientation.signs box27136_11_gram71_run0 0 0 4 7 (-46943696091127) false = box27136_11_gram71_left := by decide +kernel

private def box27136_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram71_run0 0 0 4 7 (-46943696091127) true).map Grid.toRows)
private def box27136_11_gram71_right : Option (Grid 12) := box27136_11_gram71_rightRows.map Grid.ofRows
private theorem box27136_11_gram71_right_eq : splitChild? row27136Orientation.signs box27136_11_gram71_run0 0 0 4 7 (-46943696091127) true = box27136_11_gram71_right := by decide +kernel

private def box27136_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram71_left.bind (run row27136Orientation.signs 23 0xa697927676929271b0212180b29692766394b9a3ba53769260729781927171406497a094a974a374807371437043))).map Grid.toRows)
private def box27136_11_gram72_run0 : Option (Grid 12) := box27136_11_gram72_run0Rows.map Grid.ofRows
private theorem box27136_11_gram72_run0_eq : (box27136_11_gram71_left.bind (run row27136Orientation.signs 23 0xa697927676929271b0212180b29692766394b9a3ba53769260729781927171406497a094a974a374807371437043)) = box27136_11_gram72_run0 := by decide +kernel

private theorem box27136_11_gram72_run : box27136_11_gram71_left.bind (run row27136Orientation.signs 23 0xa697927676929271b0212180b29692766394b9a3ba53769260729781927171406497a094a974a374807371437043) = box27136_11_gram72_run0 :=
  box27136_11_gram72_run0_eq

private def box27136_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram72_run0 0 0 3 7 (146828386643944) false).map Grid.toRows)
private def box27136_11_gram72_left : Option (Grid 12) := box27136_11_gram72_leftRows.map Grid.ofRows
private theorem box27136_11_gram72_left_eq : splitChild? row27136Orientation.signs box27136_11_gram72_run0 0 0 3 7 (146828386643944) false = box27136_11_gram72_left := by decide +kernel

private def box27136_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram72_run0 0 0 3 7 (146828386643944) true).map Grid.toRows)
private def box27136_11_gram72_right : Option (Grid 12) := box27136_11_gram72_rightRows.map Grid.ofRows
private theorem box27136_11_gram72_right_eq : splitChild? row27136Orientation.signs box27136_11_gram72_run0 0 0 3 7 (146828386643944) true = box27136_11_gram72_right := by decide +kernel

private def box27136_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram72_left.bind (run row27136Orientation.signs 15 0x6394a6b38143843064978043769297819271218091748473807371436372))).map Grid.toRows)
private def box27136_11_gram73_run0 : Option (Grid 12) := box27136_11_gram73_run0Rows.map Grid.ofRows
private theorem box27136_11_gram73_run0_eq : (box27136_11_gram72_left.bind (run row27136Orientation.signs 15 0x6394a6b38143843064978043769297819271218091748473807371436372)) = box27136_11_gram73_run0 := by decide +kernel

private theorem box27136_11_gram73_run : box27136_11_gram72_left.bind (run row27136Orientation.signs 15 0x6394a6b38143843064978043769297819271218091748473807371436372) = box27136_11_gram73_run0 :=
  box27136_11_gram73_run0_eq

private def box27136_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram73_run0 0 0 4 7 (-50518317038799) false).map Grid.toRows)
private def box27136_11_gram73_left : Option (Grid 12) := box27136_11_gram73_leftRows.map Grid.ofRows
private theorem box27136_11_gram73_left_eq : splitChild? row27136Orientation.signs box27136_11_gram73_run0 0 0 4 7 (-50518317038799) false = box27136_11_gram73_left := by decide +kernel

private def box27136_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram73_run0 0 0 4 7 (-50518317038799) true).map Grid.toRows)
private def box27136_11_gram73_right : Option (Grid 12) := box27136_11_gram73_rightRows.map Grid.ofRows
private theorem box27136_11_gram73_right_eq : splitChild? row27136Orientation.signs box27136_11_gram73_run0 0 0 4 7 (-50518317038799) true = box27136_11_gram73_right := by decide +kernel

private def box27136_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram73_left.bind (run row27136Orientation.signs 32 0x42a7a2974297a29692767694a6b39781927164a063a0a690762063a960a9a697a974a6b381737692607297819281827121806370714063a960a9a6979276a974a37493749174a074907481738073714370437692978192717140))).map Grid.toRows)
private def box27136_11_gram74_run0 : Option (Grid 12) := box27136_11_gram74_run0Rows.map Grid.ofRows
private theorem box27136_11_gram74_run0_eq : (box27136_11_gram73_left.bind (run row27136Orientation.signs 32 0x42a7a2974297a29692767694a6b39781927164a063a0a690762063a960a9a697a974a6b381737692607297819281827121806370714063a960a9a6979276a974a37493749174a074907481738073714370437692978192717140)) = box27136_11_gram74_run0 := by decide +kernel

private def box27136_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram74_run0.bind (run row27136Orientation.signs 13 0x42a7a2974297a29692767694a6b39781927164a063a0a6907620))).map Grid.toRows)
private def box27136_11_gram74_run32 : Option (Grid 12) := box27136_11_gram74_run32Rows.map Grid.ofRows
private theorem box27136_11_gram74_run32_eq : (box27136_11_gram74_run0.bind (run row27136Orientation.signs 13 0x42a7a2974297a29692767694a6b39781927164a063a0a6907620)) = box27136_11_gram74_run32 := by decide +kernel

private theorem box27136_11_gram74_run : box27136_11_gram73_left.bind (run row27136Orientation.signs 45 0x42a7a2974297a29692767694a6b39781927164a063a0a690762063a960a9a697a974a6b381737692607297819281827121806370714063a960a9a6979276a974a37493749174a074907481738073714370437692978192717140) = box27136_11_gram74_run32 :=
  run_from_eq row27136Orientation.signs 32 13 0x42a7a2974297a29692767694a6b39781927164a063a0a690762063a960a9a697a974a6b381737692607297819281827121806370714063a960a9a6979276a974a37493749174a074907481738073714370437692978192717140 box27136_11_gram74_run0_eq (box27136_11_gram74_run32_eq)

def box27136_11_gram74 : Tree 12 := .close 45 0x42a7a2974297a29692767694a6b39781927164a063a0a690762063a960a9a697a974a6b381737692607297819281827121806370714063a960a9a6979276a974a37493749174a074907481738073714370437692978192717140
private theorem box27136_11_gram74_checked : box27136_11_gram74.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram74_run (by decide +kernel)

private def box27136_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram73_right.bind (run row27136Orientation.signs 31 0x632063ba32ba63a960a9b398a697a297b2969276a97493749074b9a3ba53769297819281827121803270a340a974a37493749174a0748173807371437043))).map Grid.toRows)
private def box27136_11_gram75_run0 : Option (Grid 12) := box27136_11_gram75_run0Rows.map Grid.ofRows
private theorem box27136_11_gram75_run0_eq : (box27136_11_gram73_right.bind (run row27136Orientation.signs 31 0x632063ba32ba63a960a9b398a697a297b2969276a97493749074b9a3ba53769297819281827121803270a340a974a37493749174a0748173807371437043)) = box27136_11_gram75_run0 := by decide +kernel

private theorem box27136_11_gram75_run : box27136_11_gram73_right.bind (run row27136Orientation.signs 31 0x632063ba32ba63a960a9b398a697a297b2969276a97493749074b9a3ba53769297819281827121803270a340a974a37493749174a0748173807371437043) = box27136_11_gram75_run0 :=
  box27136_11_gram75_run0_eq

def box27136_11_gram75 : Tree 12 := .close 31 0x632063ba32ba63a960a9b398a697a297b2969276a97493749074b9a3ba53769297819281827121803270a340a974a37493749174a0748173807371437043
private theorem box27136_11_gram75_checked : box27136_11_gram75.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram75_run (by decide +kernel)

def box27136_11_gram73 : Tree 12 := .split 15 0x6394a6b38143843064978043769297819271218091748473807371436372 4 7 (-50518317038799) box27136_11_gram74 box27136_11_gram75
private theorem box27136_11_gram73_checked : box27136_11_gram73.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram73_run box27136_11_gram73_left_eq box27136_11_gram73_right_eq box27136_11_gram74_checked box27136_11_gram75_checked

private def box27136_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram72_right.bind (run row27136Orientation.signs 32 0xb4a24271b4a0b46064302130632063ba32ba63a960a9b498a6976497a2974297b2969276a974a6b3a2b3b9a3b0a3ba5376926072978192818271218063703270714084306094a37493749174a07490748173b0738073714370436372))).map Grid.toRows)
private def box27136_11_gram76_run0 : Option (Grid 12) := box27136_11_gram76_run0Rows.map Grid.ofRows
private theorem box27136_11_gram76_run0_eq : (box27136_11_gram72_right.bind (run row27136Orientation.signs 32 0xb4a24271b4a0b46064302130632063ba32ba63a960a9b498a6976497a2974297b2969276a974a6b3a2b3b9a3b0a3ba5376926072978192818271218063703270714084306094a37493749174a07490748173b0738073714370436372)) = box27136_11_gram76_run0 := by decide +kernel

private def box27136_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram76_run0.bind (run row27136Orientation.signs 14 0xb4a24271b4a0b46064302130632063ba32ba63a960a9b498a6976497))).map Grid.toRows)
private def box27136_11_gram76_run32 : Option (Grid 12) := box27136_11_gram76_run32Rows.map Grid.ofRows
private theorem box27136_11_gram76_run32_eq : (box27136_11_gram76_run0.bind (run row27136Orientation.signs 14 0xb4a24271b4a0b46064302130632063ba32ba63a960a9b498a6976497)) = box27136_11_gram76_run32 := by decide +kernel

private theorem box27136_11_gram76_run : box27136_11_gram72_right.bind (run row27136Orientation.signs 46 0xb4a24271b4a0b46064302130632063ba32ba63a960a9b498a6976497a2974297b2969276a974a6b3a2b3b9a3b0a3ba5376926072978192818271218063703270714084306094a37493749174a07490748173b0738073714370436372) = box27136_11_gram76_run32 :=
  run_from_eq row27136Orientation.signs 32 14 0xb4a24271b4a0b46064302130632063ba32ba63a960a9b498a6976497a2974297b2969276a974a6b3a2b3b9a3b0a3ba5376926072978192818271218063703270714084306094a37493749174a07490748173b0738073714370436372 box27136_11_gram76_run0_eq (box27136_11_gram76_run32_eq)

def box27136_11_gram76 : Tree 12 := .close 46 0xb4a24271b4a0b46064302130632063ba32ba63a960a9b498a6976497a2974297b2969276a974a6b3a2b3b9a3b0a3ba5376926072978192818271218063703270714084306094a37493749174a07490748173b0738073714370436372
private theorem box27136_11_gram76_checked : box27136_11_gram76.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram76_run (by decide +kernel)

def box27136_11_gram72 : Tree 12 := .split 23 0xa697927676929271b0212180b29692766394b9a3ba53769260729781927171406497a094a974a374807371437043 3 7 (146828386643944) box27136_11_gram73 box27136_11_gram76
private theorem box27136_11_gram72_checked : box27136_11_gram72.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram72_run box27136_11_gram72_left_eq box27136_11_gram72_right_eq box27136_11_gram73_checked box27136_11_gram76_checked

private def box27136_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram71_right.bind (run row27136Orientation.signs 14 0x63729276a2744280b9a3ba5376929271a974a674a374a07471437140))).map Grid.toRows)
private def box27136_11_gram77_run0 : Option (Grid 12) := box27136_11_gram77_run0Rows.map Grid.ofRows
private theorem box27136_11_gram77_run0_eq : (box27136_11_gram71_right.bind (run row27136Orientation.signs 14 0x63729276a2744280b9a3ba5376929271a974a674a374a07471437140)) = box27136_11_gram77_run0 := by decide +kernel

private theorem box27136_11_gram77_run : box27136_11_gram71_right.bind (run row27136Orientation.signs 14 0x63729276a2744280b9a3ba5376929271a974a674a374a07471437140) = box27136_11_gram77_run0 :=
  box27136_11_gram77_run0_eq

private def box27136_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram77_run0 0 0 3 7 (146828386643944) false).map Grid.toRows)
private def box27136_11_gram77_left : Option (Grid 12) := box27136_11_gram77_leftRows.map Grid.ofRows
private theorem box27136_11_gram77_left_eq : splitChild? row27136Orientation.signs box27136_11_gram77_run0 0 0 3 7 (146828386643944) false = box27136_11_gram77_left := by decide +kernel

private def box27136_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram77_run0 0 0 3 7 (146828386643944) true).map Grid.toRows)
private def box27136_11_gram77_right : Option (Grid 12) := box27136_11_gram77_rightRows.map Grid.ofRows
private theorem box27136_11_gram77_right_eq : splitChild? row27136Orientation.signs box27136_11_gram77_run0 0 0 3 7 (146828386643944) true = box27136_11_gram77_right := by decide +kernel

private def box27136_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram77_left.bind (run row27136Orientation.signs 32 0x9074708290628291978192818271218060a9a6979276a97491749074a6b3ba53814380437692a0728291978192818471827121806370b3986394937491746074847382738173807371437043))).map Grid.toRows)
private def box27136_11_gram78_run0 : Option (Grid 12) := box27136_11_gram78_run0Rows.map Grid.ofRows
private theorem box27136_11_gram78_run0_eq : (box27136_11_gram77_left.bind (run row27136Orientation.signs 32 0x9074708290628291978192818271218060a9a6979276a97491749074a6b3ba53814380437692a0728291978192818471827121806370b3986394937491746074847382738173807371437043)) = box27136_11_gram78_run0 := by decide +kernel

private def box27136_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram78_run0.bind (run row27136Orientation.signs 6 0x907470829062829197819281))).map Grid.toRows)
private def box27136_11_gram78_run32 : Option (Grid 12) := box27136_11_gram78_run32Rows.map Grid.ofRows
private theorem box27136_11_gram78_run32_eq : (box27136_11_gram78_run0.bind (run row27136Orientation.signs 6 0x907470829062829197819281)) = box27136_11_gram78_run32 := by decide +kernel

private theorem box27136_11_gram78_run : box27136_11_gram77_left.bind (run row27136Orientation.signs 38 0x9074708290628291978192818271218060a9a6979276a97491749074a6b3ba53814380437692a0728291978192818471827121806370b3986394937491746074847382738173807371437043) = box27136_11_gram78_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x9074708290628291978192818271218060a9a6979276a97491749074a6b3ba53814380437692a0728291978192818471827121806370b3986394937491746074847382738173807371437043 box27136_11_gram78_run0_eq (box27136_11_gram78_run32_eq)

def box27136_11_gram78 : Tree 12 := .close 38 0x9074708290628291978192818271218060a9a6979276a97491749074a6b3ba53814380437692a0728291978192818471827121806370b3986394937491746074847382738173807371437043
private theorem box27136_11_gram78_checked : box27136_11_gram78.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram78_run (by decide +kernel)

private def box27136_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram77_right.bind (run row27136Orientation.signs 29 0x63a9a69792766394a974607476929781927164979276814376929781928182712180843081438043607271408430937491748473807371437043))).map Grid.toRows)
private def box27136_11_gram79_run0 : Option (Grid 12) := box27136_11_gram79_run0Rows.map Grid.ofRows
private theorem box27136_11_gram79_run0_eq : (box27136_11_gram77_right.bind (run row27136Orientation.signs 29 0x63a9a69792766394a974607476929781927164979276814376929781928182712180843081438043607271408430937491748473807371437043)) = box27136_11_gram79_run0 := by decide +kernel

private theorem box27136_11_gram79_run : box27136_11_gram77_right.bind (run row27136Orientation.signs 29 0x63a9a69792766394a974607476929781927164979276814376929781928182712180843081438043607271408430937491748473807371437043) = box27136_11_gram79_run0 :=
  box27136_11_gram79_run0_eq

private def box27136_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram79_run0 0 0 4 7 (-43369075143456) false).map Grid.toRows)
private def box27136_11_gram79_left : Option (Grid 12) := box27136_11_gram79_leftRows.map Grid.ofRows
private theorem box27136_11_gram79_left_eq : splitChild? row27136Orientation.signs box27136_11_gram79_run0 0 0 4 7 (-43369075143456) false = box27136_11_gram79_left := by decide +kernel

private def box27136_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram79_run0 0 0 4 7 (-43369075143456) true).map Grid.toRows)
private def box27136_11_gram79_right : Option (Grid 12) := box27136_11_gram79_rightRows.map Grid.ofRows
private theorem box27136_11_gram79_right_eq : splitChild? row27136Orientation.signs box27136_11_gram79_run0 0 0 4 7 (-43369075143456) true = box27136_11_gram79_right := by decide +kernel

private def box27136_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram79_left.bind (run row27136Orientation.signs 32 0x609490749064607270627642978164a0a6904280a64060a9a697649742979276a974a074a6b3ba538143769260729062978192818271218063707140a094a974a3749174847381738073714370437140))).map Grid.toRows)
private def box27136_11_gram80_run0 : Option (Grid 12) := box27136_11_gram80_run0Rows.map Grid.ofRows
private theorem box27136_11_gram80_run0_eq : (box27136_11_gram79_left.bind (run row27136Orientation.signs 32 0x609490749064607270627642978164a0a6904280a64060a9a697649742979276a974a074a6b3ba538143769260729062978192818271218063707140a094a974a3749174847381738073714370437140)) = box27136_11_gram80_run0 := by decide +kernel

private def box27136_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram80_run0.bind (run row27136Orientation.signs 8 0x609490749064607270627642978164a0))).map Grid.toRows)
private def box27136_11_gram80_run32 : Option (Grid 12) := box27136_11_gram80_run32Rows.map Grid.ofRows
private theorem box27136_11_gram80_run32_eq : (box27136_11_gram80_run0.bind (run row27136Orientation.signs 8 0x609490749064607270627642978164a0)) = box27136_11_gram80_run32 := by decide +kernel

private theorem box27136_11_gram80_run : box27136_11_gram79_left.bind (run row27136Orientation.signs 40 0x609490749064607270627642978164a0a6904280a64060a9a697649742979276a974a074a6b3ba538143769260729062978192818271218063707140a094a974a3749174847381738073714370437140) = box27136_11_gram80_run32 :=
  run_from_eq row27136Orientation.signs 32 8 0x609490749064607270627642978164a0a6904280a64060a9a697649742979276a974a074a6b3ba538143769260729062978192818271218063707140a094a974a3749174847381738073714370437140 box27136_11_gram80_run0_eq (box27136_11_gram80_run32_eq)

def box27136_11_gram80 : Tree 12 := .close 40 0x609490749064607270627642978164a0a6904280a64060a9a697649742979276a974a074a6b3ba538143769260729062978192818271218063707140a094a974a3749174847381738073714370437140
private theorem box27136_11_gram80_checked : box27136_11_gram80.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram80_run (by decide +kernel)

private def box27136_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram79_right.bind (run row27136Orientation.signs 25 0x809484739062928182712180843060a9a697a094a9749174a0749074a6b38173807371437043769290629781927163707140))).map Grid.toRows)
private def box27136_11_gram81_run0 : Option (Grid 12) := box27136_11_gram81_run0Rows.map Grid.ofRows
private theorem box27136_11_gram81_run0_eq : (box27136_11_gram79_right.bind (run row27136Orientation.signs 25 0x809484739062928182712180843060a9a697a094a9749174a0749074a6b38173807371437043769290629781927163707140)) = box27136_11_gram81_run0 := by decide +kernel

private theorem box27136_11_gram81_run : box27136_11_gram79_right.bind (run row27136Orientation.signs 25 0x809484739062928182712180843060a9a697a094a9749174a0749074a6b38173807371437043769290629781927163707140) = box27136_11_gram81_run0 :=
  box27136_11_gram81_run0_eq

def box27136_11_gram81 : Tree 12 := .close 25 0x809484739062928182712180843060a9a697a094a9749174a0749074a6b38173807371437043769290629781927163707140
private theorem box27136_11_gram81_checked : box27136_11_gram81.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram81_run (by decide +kernel)

def box27136_11_gram79 : Tree 12 := .split 29 0x63a9a69792766394a974607476929781927164979276814376929781928182712180843081438043607271408430937491748473807371437043 4 7 (-43369075143456) box27136_11_gram80 box27136_11_gram81
private theorem box27136_11_gram79_checked : box27136_11_gram79.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram79_run box27136_11_gram79_left_eq box27136_11_gram79_right_eq box27136_11_gram80_checked box27136_11_gram81_checked

def box27136_11_gram77 : Tree 12 := .split 14 0x63729276a2744280b9a3ba5376929271a974a674a374a07471437140 3 7 (146828386643944) box27136_11_gram78 box27136_11_gram79
private theorem box27136_11_gram77_checked : box27136_11_gram77.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram77_run box27136_11_gram77_left_eq box27136_11_gram77_right_eq box27136_11_gram78_checked box27136_11_gram79_checked

def box27136_11_gram71 : Tree 12 := .split 5 0x32104231218082738073 4 7 (-46943696091127) box27136_11_gram72 box27136_11_gram77
private theorem box27136_11_gram71_checked : box27136_11_gram71.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram71_run box27136_11_gram71_left_eq box27136_11_gram71_right_eq box27136_11_gram72_checked box27136_11_gram77_checked

private def box27136_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram70_right.bind (run row27136Orientation.signs 32 0x42a7a2974297a296927676a4a6b36472764297819271649042806370764063a960a9a697649742979276a094a974a6b3814376926472907260729781928182714280218063708430a6979276ba538143904380437692637260729781928182712180327071408430a374917484738273807371437043))).map Grid.toRows)
private def box27136_11_gram82_run0 : Option (Grid 12) := box27136_11_gram82_run0Rows.map Grid.ofRows
private theorem box27136_11_gram82_run0_eq : (box27136_11_gram70_right.bind (run row27136Orientation.signs 32 0x42a7a2974297a296927676a4a6b36472764297819271649042806370764063a960a9a697649742979276a094a974a6b3814376926472907260729781928182714280218063708430a6979276ba538143904380437692637260729781928182712180327071408430a374917484738273807371437043)) = box27136_11_gram82_run0 := by decide +kernel

private def box27136_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram82_run0.bind (run row27136Orientation.signs 27 0x42a7a2974297a296927676a4a6b36472764297819271649042806370764063a960a9a697649742979276a094a974a6b3814376926472))).map Grid.toRows)
private def box27136_11_gram82_run32 : Option (Grid 12) := box27136_11_gram82_run32Rows.map Grid.ofRows
private theorem box27136_11_gram82_run32_eq : (box27136_11_gram82_run0.bind (run row27136Orientation.signs 27 0x42a7a2974297a296927676a4a6b36472764297819271649042806370764063a960a9a697649742979276a094a974a6b3814376926472)) = box27136_11_gram82_run32 := by decide +kernel

private theorem box27136_11_gram82_run : box27136_11_gram70_right.bind (run row27136Orientation.signs 59 0x42a7a2974297a296927676a4a6b36472764297819271649042806370764063a960a9a697649742979276a094a974a6b3814376926472907260729781928182714280218063708430a6979276ba538143904380437692637260729781928182712180327071408430a374917484738273807371437043) = box27136_11_gram82_run32 :=
  run_from_eq row27136Orientation.signs 32 27 0x42a7a2974297a296927676a4a6b36472764297819271649042806370764063a960a9a697649742979276a094a974a6b3814376926472907260729781928182714280218063708430a6979276ba538143904380437692637260729781928182712180327071408430a374917484738273807371437043 box27136_11_gram82_run0_eq (box27136_11_gram82_run32_eq)

def box27136_11_gram82 : Tree 12 := .close 59 0x42a7a2974297a296927676a4a6b36472764297819271649042806370764063a960a9a697649742979276a094a974a6b3814376926472907260729781928182714280218063708430a6979276ba538143904380437692637260729781928182712180327071408430a374917484738273807371437043
private theorem box27136_11_gram82_checked : box27136_11_gram82.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram82_run (by decide +kernel)

def box27136_11_gram70 : Tree 12 := .split 14 0x32102180827332106394804360722180649771949374847382737043 3 7 (152409543678286) box27136_11_gram71 box27136_11_gram82
private theorem box27136_11_gram70_checked : box27136_11_gram70.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram70_run box27136_11_gram70_left_eq box27136_11_gram70_right_eq box27136_11_gram71_checked box27136_11_gram82_checked

private theorem box27136_11_gram83_run : box27136_11_gram69_right.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram69_right :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram69_right

private def box27136_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram69_right 0 0 3 7 (152409543678286) false).map Grid.toRows)
private def box27136_11_gram83_left : Option (Grid 12) := box27136_11_gram83_leftRows.map Grid.ofRows
private theorem box27136_11_gram83_left_eq : splitChild? row27136Orientation.signs box27136_11_gram69_right 0 0 3 7 (152409543678286) false = box27136_11_gram83_left := by decide +kernel

private def box27136_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram69_right 0 0 3 7 (152409543678286) true).map Grid.toRows)
private def box27136_11_gram83_right : Option (Grid 12) := box27136_11_gram83_rightRows.map Grid.ofRows
private theorem box27136_11_gram83_right_eq : splitChild? row27136Orientation.signs box27136_11_gram69_right 0 0 3 7 (152409543678286) true = box27136_11_gram83_right := by decide +kernel

private def box27136_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram83_left.bind (run row27136Orientation.signs 32 0x62404230642032106497428732876092607276428291423184902130321064973287927670946472906276428291928190818271423121303210649732879276917460747692647282919781928182714231218032106497927691747692829197819281827121808273814380433210847321808430917482738073714370437130))).map Grid.toRows)
private def box27136_11_gram84_run0 : Option (Grid 12) := box27136_11_gram84_run0Rows.map Grid.ofRows
private theorem box27136_11_gram84_run0_eq : (box27136_11_gram83_left.bind (run row27136Orientation.signs 32 0x62404230642032106497428732876092607276428291423184902130321064973287927670946472906276428291928190818271423121303210649732879276917460747692647282919781928182714231218032106497927691747692829197819281827121808273814380433210847321808430917482738073714370437130)) = box27136_11_gram84_run0 := by decide +kernel

private def box27136_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram84_run0.bind (run row27136Orientation.signs 32 0x624042306420321064974287328760926072764282914231849021303210649732879276709464729062764282919281908182714231213032106497328792769174))).map Grid.toRows)
private def box27136_11_gram84_run32 : Option (Grid 12) := box27136_11_gram84_run32Rows.map Grid.ofRows
private theorem box27136_11_gram84_run32_eq : (box27136_11_gram84_run0.bind (run row27136Orientation.signs 32 0x624042306420321064974287328760926072764282914231849021303210649732879276709464729062764282919281908182714231213032106497328792769174)) = box27136_11_gram84_run32 := by decide +kernel

private def box27136_11_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram84_run32.bind (run row27136Orientation.signs 1 0x6240))).map Grid.toRows)
private def box27136_11_gram84_run64 : Option (Grid 12) := box27136_11_gram84_run64Rows.map Grid.ofRows
private theorem box27136_11_gram84_run64_eq : (box27136_11_gram84_run32.bind (run row27136Orientation.signs 1 0x6240)) = box27136_11_gram84_run64 := by decide +kernel

private theorem box27136_11_gram84_run : box27136_11_gram83_left.bind (run row27136Orientation.signs 65 0x62404230642032106497428732876092607276428291423184902130321064973287927670946472906276428291928190818271423121303210649732879276917460747692647282919781928182714231218032106497927691747692829197819281827121808273814380433210847321808430917482738073714370437130) = box27136_11_gram84_run64 :=
  run_from_eq row27136Orientation.signs 32 33 0x62404230642032106497428732876092607276428291423184902130321064973287927670946472906276428291928190818271423121303210649732879276917460747692647282919781928182714231218032106497927691747692829197819281827121808273814380433210847321808430917482738073714370437130 box27136_11_gram84_run0_eq (run_from_eq row27136Orientation.signs 32 1 0x624042306420321064974287328760926072764282914231849021303210649732879276709464729062764282919281908182714231213032106497328792769174 box27136_11_gram84_run32_eq (box27136_11_gram84_run64_eq))

def box27136_11_gram84 : Tree 12 := .close 65 0x62404230642032106497428732876092607276428291423184902130321064973287927670946472906276428291928190818271423121303210649732879276917460747692647282919781928182714231218032106497927691747692829197819281827121808273814380433210847321808430917482738073714370437130
private theorem box27136_11_gram84_checked : box27136_11_gram84.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram84_run (by decide +kernel)

private def box27136_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram83_right.bind (run row27136Orientation.signs 11 0x21808043607282712180714084738273807371437043))).map Grid.toRows)
private def box27136_11_gram85_run0 : Option (Grid 12) := box27136_11_gram85_run0Rows.map Grid.ofRows
private theorem box27136_11_gram85_run0_eq : (box27136_11_gram83_right.bind (run row27136Orientation.signs 11 0x21808043607282712180714084738273807371437043)) = box27136_11_gram85_run0 := by decide +kernel

private theorem box27136_11_gram85_run : box27136_11_gram83_right.bind (run row27136Orientation.signs 11 0x21808043607282712180714084738273807371437043) = box27136_11_gram85_run0 :=
  box27136_11_gram85_run0_eq

private def box27136_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram85_run0 0 0 4 7 (-32645212300441) false).map Grid.toRows)
private def box27136_11_gram85_left : Option (Grid 12) := box27136_11_gram85_leftRows.map Grid.ofRows
private theorem box27136_11_gram85_left_eq : splitChild? row27136Orientation.signs box27136_11_gram85_run0 0 0 4 7 (-32645212300441) false = box27136_11_gram85_left := by decide +kernel

private def box27136_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram85_run0 0 0 4 7 (-32645212300441) true).map Grid.toRows)
private def box27136_11_gram85_right : Option (Grid 12) := box27136_11_gram85_rightRows.map Grid.ofRows
private theorem box27136_11_gram85_right_eq : splitChild? row27136Orientation.signs box27136_11_gram85_run0 0 0 4 7 (-32645212300441) true = box27136_11_gram85_right := by decide +kernel

private def box27136_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram85_left.bind (run row27136Orientation.signs 17 0x9781927681437692927182718430ba53804360727140a37493749174847371437043))).map Grid.toRows)
private def box27136_11_gram86_run0 : Option (Grid 12) := box27136_11_gram86_run0Rows.map Grid.ofRows
private theorem box27136_11_gram86_run0_eq : (box27136_11_gram85_left.bind (run row27136Orientation.signs 17 0x9781927681437692927182718430ba53804360727140a37493749174847371437043)) = box27136_11_gram86_run0 := by decide +kernel

private theorem box27136_11_gram86_run : box27136_11_gram85_left.bind (run row27136Orientation.signs 17 0x9781927681437692927182718430ba53804360727140a37493749174847371437043) = box27136_11_gram86_run0 :=
  box27136_11_gram86_run0_eq

private def box27136_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram86_run0 0 0 3 7 (157990700712628) false).map Grid.toRows)
private def box27136_11_gram86_left : Option (Grid 12) := box27136_11_gram86_leftRows.map Grid.ofRows
private theorem box27136_11_gram86_left_eq : splitChild? row27136Orientation.signs box27136_11_gram86_run0 0 0 3 7 (157990700712628) false = box27136_11_gram86_left := by decide +kernel

private def box27136_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram86_run0 0 0 3 7 (157990700712628) true).map Grid.toRows)
private def box27136_11_gram86_right : Option (Grid 12) := box27136_11_gram86_rightRows.map Grid.ofRows
private theorem box27136_11_gram86_right_eq : splitChild? row27136Orientation.signs box27136_11_gram86_run0 0 0 3 7 (157990700712628) true = box27136_11_gram86_right := by decide +kernel

private def box27136_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram86_left.bind (run row27136Orientation.signs 32 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b36472906297819281827142807640612063a9a697649792766394a974607481437692647297819281827142802180843064979276814380437692978192718271218084309174847380737143))).map Grid.toRows)
private def box27136_11_gram87_run0 : Option (Grid 12) := box27136_11_gram87_run0Rows.map Grid.ofRows
private theorem box27136_11_gram87_run0_eq : (box27136_11_gram86_left.bind (run row27136Orientation.signs 32 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b36472906297819281827142807640612063a9a697649792766394a974607481437692647297819281827142802180843064979276814380437692978192718271218084309174847380737143)) = box27136_11_gram87_run0 := by decide +kernel

private def box27136_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram87_run0.bind (run row27136Orientation.signs 32 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b3647290629781928182714280))).map Grid.toRows)
private def box27136_11_gram87_run32 : Option (Grid 12) := box27136_11_gram87_run32Rows.map Grid.ofRows
private theorem box27136_11_gram87_run32_eq : (box27136_11_gram87_run0.bind (run row27136Orientation.signs 32 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b3647290629781928182714280)) = box27136_11_gram87_run32 := by decide +kernel

private def box27136_11_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram87_run32.bind (run row27136Orientation.signs 13 0x321021973287927676a47184a6b3647282919781849064904280))).map Grid.toRows)
private def box27136_11_gram87_run64 : Option (Grid 12) := box27136_11_gram87_run64Rows.map Grid.ofRows
private theorem box27136_11_gram87_run64_eq : (box27136_11_gram87_run32.bind (run row27136Orientation.signs 13 0x321021973287927676a47184a6b3647282919781849064904280)) = box27136_11_gram87_run64 := by decide +kernel

private theorem box27136_11_gram87_run : box27136_11_gram86_left.bind (run row27136Orientation.signs 77 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b36472906297819281827142807640612063a9a697649792766394a974607481437692647297819281827142802180843064979276814380437692978192718271218084309174847380737143) = box27136_11_gram87_run64 :=
  run_from_eq row27136Orientation.signs 32 45 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b36472906297819281827142807640612063a9a697649792766394a974607481437692647297819281827142802180843064979276814380437692978192718271218084309174847380737143 box27136_11_gram87_run0_eq (run_from_eq row27136Orientation.signs 32 13 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b3647290629781928182714280 box27136_11_gram87_run32_eq (box27136_11_gram87_run64_eq))

def box27136_11_gram87 : Tree 12 := .close 77 0x321021973287927676a47184a6b3647282919781849064904280218076406340914071408430631063a9a6976497927670946174607481438043647290628291849042807640649792766074a6b36472906297819281827142807640612063a9a697649792766394a974607481437692647297819281827142802180843064979276814380437692978192718271218084309174847380737143
private theorem box27136_11_gram87_checked : box27136_11_gram87.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram87_run (by decide +kernel)

private def box27136_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram86_right.bind (run row27136Orientation.signs 14 0x74204297927676929781928182714271423121808173807371437043))).map Grid.toRows)
private def box27136_11_gram88_run0 : Option (Grid 12) := box27136_11_gram88_run0Rows.map Grid.ofRows
private theorem box27136_11_gram88_run0_eq : (box27136_11_gram86_right.bind (run row27136Orientation.signs 14 0x74204297927676929781928182714271423121808173807371437043)) = box27136_11_gram88_run0 := by decide +kernel

private theorem box27136_11_gram88_run : box27136_11_gram86_right.bind (run row27136Orientation.signs 14 0x74204297927676929781928182714271423121808173807371437043) = box27136_11_gram88_run0 :=
  box27136_11_gram88_run0_eq

def box27136_11_gram88 : Tree 12 := .close 14 0x74204297927676929781928182714271423121808173807371437043
private theorem box27136_11_gram88_checked : box27136_11_gram88.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram88_run (by decide +kernel)

def box27136_11_gram86 : Tree 12 := .split 17 0x9781927681437692927182718430ba53804360727140a37493749174847371437043 3 7 (157990700712628) box27136_11_gram87 box27136_11_gram88
private theorem box27136_11_gram86_checked : box27136_11_gram86.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram86_run box27136_11_gram86_left_eq box27136_11_gram86_right_eq box27136_11_gram87_checked box27136_11_gram88_checked

private def box27136_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram85_right.bind (run row27136Orientation.signs 6 0x827142a79276714376929271))).map Grid.toRows)
private def box27136_11_gram89_run0 : Option (Grid 12) := box27136_11_gram89_run0Rows.map Grid.ofRows
private theorem box27136_11_gram89_run0_eq : (box27136_11_gram85_right.bind (run row27136Orientation.signs 6 0x827142a79276714376929271)) = box27136_11_gram89_run0 := by decide +kernel

private theorem box27136_11_gram89_run : box27136_11_gram85_right.bind (run row27136Orientation.signs 6 0x827142a79276714376929271) = box27136_11_gram89_run0 :=
  box27136_11_gram89_run0_eq

private def box27136_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram89_run0 0 0 3 7 (157990700712628) false).map Grid.toRows)
private def box27136_11_gram89_left : Option (Grid 12) := box27136_11_gram89_leftRows.map Grid.ofRows
private theorem box27136_11_gram89_left_eq : splitChild? row27136Orientation.signs box27136_11_gram89_run0 0 0 3 7 (157990700712628) false = box27136_11_gram89_left := by decide +kernel

private def box27136_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram89_run0 0 0 3 7 (157990700712628) true).map Grid.toRows)
private def box27136_11_gram89_right : Option (Grid 12) := box27136_11_gram89_rightRows.map Grid.ofRows
private theorem box27136_11_gram89_right_eq : splitChild? row27136Orientation.signs box27136_11_gram89_run0 0 0 3 7 (157990700712628) true = box27136_11_gram89_right := by decide +kernel

private def box27136_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram89_left.bind (run row27136Orientation.signs 20 0x64206497429792766074769264926472978192818271427121808140841091748473807371437043))).map Grid.toRows)
private def box27136_11_gram90_run0 : Option (Grid 12) := box27136_11_gram90_run0Rows.map Grid.ofRows
private theorem box27136_11_gram90_run0_eq : (box27136_11_gram89_left.bind (run row27136Orientation.signs 20 0x64206497429792766074769264926472978192818271427121808140841091748473807371437043)) = box27136_11_gram90_run0 := by decide +kernel

private theorem box27136_11_gram90_run : box27136_11_gram89_left.bind (run row27136Orientation.signs 20 0x64206497429792766074769264926472978192818271427121808140841091748473807371437043) = box27136_11_gram90_run0 :=
  box27136_11_gram90_run0_eq

def box27136_11_gram90 : Tree 12 := .close 20 0x64206497429792766074769264926472978192818271427121808140841091748473807371437043
private theorem box27136_11_gram90_checked : box27136_11_gram90.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram90_run (by decide +kernel)

private def box27136_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram89_right.bind (run row27136Orientation.signs 32 0x6074706470926472906260429781649042907640649742979276917490746074647260729062978192817640649792766074814376926492647260729781928184718271427142802180917484738173807371437043))).map Grid.toRows)
private def box27136_11_gram91_run0 : Option (Grid 12) := box27136_11_gram91_run0Rows.map Grid.ofRows
private theorem box27136_11_gram91_run0_eq : (box27136_11_gram89_right.bind (run row27136Orientation.signs 32 0x6074706470926472906260429781649042907640649742979276917490746074647260729062978192817640649792766074814376926492647260729781928184718271427142802180917484738173807371437043)) = box27136_11_gram91_run0 := by decide +kernel

private def box27136_11_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram91_run0.bind (run row27136Orientation.signs 11 0x60747064709264729062604297816490429076406497))).map Grid.toRows)
private def box27136_11_gram91_run32 : Option (Grid 12) := box27136_11_gram91_run32Rows.map Grid.ofRows
private theorem box27136_11_gram91_run32_eq : (box27136_11_gram91_run0.bind (run row27136Orientation.signs 11 0x60747064709264729062604297816490429076406497)) = box27136_11_gram91_run32 := by decide +kernel

private theorem box27136_11_gram91_run : box27136_11_gram89_right.bind (run row27136Orientation.signs 43 0x6074706470926472906260429781649042907640649742979276917490746074647260729062978192817640649792766074814376926492647260729781928184718271427142802180917484738173807371437043) = box27136_11_gram91_run32 :=
  run_from_eq row27136Orientation.signs 32 11 0x6074706470926472906260429781649042907640649742979276917490746074647260729062978192817640649792766074814376926492647260729781928184718271427142802180917484738173807371437043 box27136_11_gram91_run0_eq (box27136_11_gram91_run32_eq)

def box27136_11_gram91 : Tree 12 := .close 43 0x6074706470926472906260429781649042907640649742979276917490746074647260729062978192817640649792766074814376926492647260729781928184718271427142802180917484738173807371437043
private theorem box27136_11_gram91_checked : box27136_11_gram91.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram91_run (by decide +kernel)

def box27136_11_gram89 : Tree 12 := .split 6 0x827142a79276714376929271 3 7 (157990700712628) box27136_11_gram90 box27136_11_gram91
private theorem box27136_11_gram89_checked : box27136_11_gram89.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram89_run box27136_11_gram89_left_eq box27136_11_gram89_right_eq box27136_11_gram90_checked box27136_11_gram91_checked

def box27136_11_gram85 : Tree 12 := .split 11 0x21808043607282712180714084738273807371437043 4 7 (-32645212300441) box27136_11_gram86 box27136_11_gram89
private theorem box27136_11_gram85_checked : box27136_11_gram85.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram85_run box27136_11_gram85_left_eq box27136_11_gram85_right_eq box27136_11_gram86_checked box27136_11_gram89_checked

def box27136_11_gram83 : Tree 12 := .split 0 0x0 3 7 (152409543678286) box27136_11_gram84 box27136_11_gram85
private theorem box27136_11_gram83_checked : box27136_11_gram83.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram83_run box27136_11_gram83_left_eq box27136_11_gram83_right_eq box27136_11_gram84_checked box27136_11_gram85_checked

def box27136_11_gram69 : Tree 12 := .split 3 0x607280737043 4 7 (-39794454195784) box27136_11_gram70 box27136_11_gram83
theorem box27136_11_gram69_checked : box27136_11_gram69.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram69_run box27136_11_gram69_left_eq box27136_11_gram69_right_eq box27136_11_gram70_checked box27136_11_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
