module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12.Bounds

/-! # Gram checks for row 27136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram69_right.bind (run row27136Orientation.signs 4 0x9043607293747043))).map Grid.toRows)
private def box27136_12_gram81_run0 : Option (Grid 12) := box27136_12_gram81_run0Rows.map Grid.ofRows
private theorem box27136_12_gram81_run0_eq : (box27136_12_gram69_right.bind (run row27136Orientation.signs 4 0x9043607293747043)) = box27136_12_gram81_run0 := by decide +kernel

private theorem box27136_12_gram81_run : box27136_12_gram69_right.bind (run row27136Orientation.signs 4 0x9043607293747043) = box27136_12_gram81_run0 :=
  box27136_12_gram81_run0_eq

private def box27136_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram81_run0 0 0 4 7 (-40593401796944) false).map Grid.toRows)
private def box27136_12_gram81_left : Option (Grid 12) := box27136_12_gram81_leftRows.map Grid.ofRows
private theorem box27136_12_gram81_left_eq : splitChild? row27136Orientation.signs box27136_12_gram81_run0 0 0 4 7 (-40593401796944) false = box27136_12_gram81_left := by decide +kernel

private def box27136_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram81_run0 0 0 4 7 (-40593401796944) true).map Grid.toRows)
private def box27136_12_gram81_right : Option (Grid 12) := box27136_12_gram81_rightRows.map Grid.ofRows
private theorem box27136_12_gram81_right_eq : splitChild? row27136Orientation.signs box27136_12_gram81_run0 0 0 4 7 (-40593401796944) true = box27136_12_gram81_right := by decide +kernel

private def box27136_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram81_left.bind (run row27136Orientation.signs 3 0x607264977043))).map Grid.toRows)
private def box27136_12_gram82_run0 : Option (Grid 12) := box27136_12_gram82_run0Rows.map Grid.ofRows
private theorem box27136_12_gram82_run0_eq : (box27136_12_gram81_left.bind (run row27136Orientation.signs 3 0x607264977043)) = box27136_12_gram82_run0 := by decide +kernel

private theorem box27136_12_gram82_run : box27136_12_gram81_left.bind (run row27136Orientation.signs 3 0x607264977043) = box27136_12_gram82_run0 :=
  box27136_12_gram82_run0_eq

private def box27136_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram82_run0 0 0 3 7 (152984946046492) false).map Grid.toRows)
private def box27136_12_gram82_left : Option (Grid 12) := box27136_12_gram82_leftRows.map Grid.ofRows
private theorem box27136_12_gram82_left_eq : splitChild? row27136Orientation.signs box27136_12_gram82_run0 0 0 3 7 (152984946046492) false = box27136_12_gram82_left := by decide +kernel

private def box27136_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram82_run0 0 0 3 7 (152984946046492) true).map Grid.toRows)
private def box27136_12_gram82_right : Option (Grid 12) := box27136_12_gram82_rightRows.map Grid.ofRows
private theorem box27136_12_gram82_right_eq : splitChild? row27136Orientation.signs box27136_12_gram82_run0 0 0 3 7 (152984946046492) true = box27136_12_gram82_right := by decide +kernel

private theorem box27136_12_gram83_run : box27136_12_gram82_left.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram82_left :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram82_left

private def box27136_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram82_left 0 0 4 7 (-47596021953187) false).map Grid.toRows)
private def box27136_12_gram83_left : Option (Grid 12) := box27136_12_gram83_leftRows.map Grid.ofRows
private theorem box27136_12_gram83_left_eq : splitChild? row27136Orientation.signs box27136_12_gram82_left 0 0 4 7 (-47596021953187) false = box27136_12_gram83_left := by decide +kernel

private def box27136_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram82_left 0 0 4 7 (-47596021953187) true).map Grid.toRows)
private def box27136_12_gram83_right : Option (Grid 12) := box27136_12_gram83_rightRows.map Grid.ofRows
private theorem box27136_12_gram83_right_eq : splitChild? row27136Orientation.signs box27136_12_gram82_left 0 0 4 7 (-47596021953187) true = box27136_12_gram83_right := by decide +kernel

private def box27136_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram83_left.bind (run row27136Orientation.signs 9 0x6394a094a974ba537140a674a37493747043))).map Grid.toRows)
private def box27136_12_gram84_run0 : Option (Grid 12) := box27136_12_gram84_run0Rows.map Grid.ofRows
private theorem box27136_12_gram84_run0_eq : (box27136_12_gram83_left.bind (run row27136Orientation.signs 9 0x6394a094a974ba537140a674a37493747043)) = box27136_12_gram84_run0 := by decide +kernel

private theorem box27136_12_gram84_run : box27136_12_gram83_left.bind (run row27136Orientation.signs 9 0x6394a094a974ba537140a674a37493747043) = box27136_12_gram84_run0 :=
  box27136_12_gram84_run0_eq

private def box27136_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram84_run0 0 0 3 7 (147424385658277) false).map Grid.toRows)
private def box27136_12_gram84_left : Option (Grid 12) := box27136_12_gram84_leftRows.map Grid.ofRows
private theorem box27136_12_gram84_left_eq : splitChild? row27136Orientation.signs box27136_12_gram84_run0 0 0 3 7 (147424385658277) false = box27136_12_gram84_left := by decide +kernel

private def box27136_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram84_run0 0 0 3 7 (147424385658277) true).map Grid.toRows)
private def box27136_12_gram84_right : Option (Grid 12) := box27136_12_gram84_rightRows.map Grid.ofRows
private theorem box27136_12_gram84_right_eq : splitChild? row27136Orientation.signs box27136_12_gram84_run0 0 0 3 7 (147424385658277) true = box27136_12_gram84_right := by decide +kernel

private def box27136_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram84_left.bind (run row27136Orientation.signs 28 0xa6b3637063a9a69792766394a974814376926072978192718430649781438043769297819271218084309174847382738173807371433270))).map Grid.toRows)
private def box27136_12_gram85_run0 : Option (Grid 12) := box27136_12_gram85_run0Rows.map Grid.ofRows
private theorem box27136_12_gram85_run0_eq : (box27136_12_gram84_left.bind (run row27136Orientation.signs 28 0xa6b3637063a9a69792766394a974814376926072978192718430649781438043769297819271218084309174847382738173807371433270)) = box27136_12_gram85_run0 := by decide +kernel

private theorem box27136_12_gram85_run : box27136_12_gram84_left.bind (run row27136Orientation.signs 28 0xa6b3637063a9a69792766394a974814376926072978192718430649781438043769297819271218084309174847382738173807371433270) = box27136_12_gram85_run0 :=
  box27136_12_gram85_run0_eq

private def box27136_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram85_run0 0 0 4 7 (-51097332031308) false).map Grid.toRows)
private def box27136_12_gram85_left : Option (Grid 12) := box27136_12_gram85_leftRows.map Grid.ofRows
private theorem box27136_12_gram85_left_eq : splitChild? row27136Orientation.signs box27136_12_gram85_run0 0 0 4 7 (-51097332031308) false = box27136_12_gram85_left := by decide +kernel

private def box27136_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram85_run0 0 0 4 7 (-51097332031308) true).map Grid.toRows)
private def box27136_12_gram85_right : Option (Grid 12) := box27136_12_gram85_rightRows.map Grid.ofRows
private theorem box27136_12_gram85_right_eq : splitChild? row27136Orientation.signs box27136_12_gram85_run0 0 0 4 7 (-51097332031308) true = box27136_12_gram85_right := by decide +kernel

private def box27136_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram85_left.bind (run row27136Orientation.signs 25 0x706276a960a9a697a974a6b3ba53769297819281827163a0714063a960a9a697a974a3749174a07490748173714370439781))).map Grid.toRows)
private def box27136_12_gram86_run0 : Option (Grid 12) := box27136_12_gram86_run0Rows.map Grid.ofRows
private theorem box27136_12_gram86_run0_eq : (box27136_12_gram85_left.bind (run row27136Orientation.signs 25 0x706276a960a9a697a974a6b3ba53769297819281827163a0714063a960a9a697a974a3749174a07490748173714370439781)) = box27136_12_gram86_run0 := by decide +kernel

private theorem box27136_12_gram86_run : box27136_12_gram85_left.bind (run row27136Orientation.signs 25 0x706276a960a9a697a974a6b3ba53769297819281827163a0714063a960a9a697a974a3749174a07490748173714370439781) = box27136_12_gram86_run0 :=
  box27136_12_gram86_run0_eq

def box27136_12_gram86 : Tree 12 := .close 25 0x706276a960a9a697a974a6b3ba53769297819281827163a0714063a960a9a697a974a3749174a07490748173714370439781
private theorem box27136_12_gram86_checked : box27136_12_gram86.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram86_run (by decide +kernel)

private def box27136_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram85_right.bind (run row27136Orientation.signs 31 0x706276a960a9a697a974a6b3ba537692906297819281827163a0218063a960a9a6979276a974a3749174a074907481738073714370437692978192717140))).map Grid.toRows)
private def box27136_12_gram87_run0 : Option (Grid 12) := box27136_12_gram87_run0Rows.map Grid.ofRows
private theorem box27136_12_gram87_run0_eq : (box27136_12_gram85_right.bind (run row27136Orientation.signs 31 0x706276a960a9a697a974a6b3ba537692906297819281827163a0218063a960a9a6979276a974a3749174a074907481738073714370437692978192717140)) = box27136_12_gram87_run0 := by decide +kernel

private theorem box27136_12_gram87_run : box27136_12_gram85_right.bind (run row27136Orientation.signs 31 0x706276a960a9a697a974a6b3ba537692906297819281827163a0218063a960a9a6979276a974a3749174a074907481738073714370437692978192717140) = box27136_12_gram87_run0 :=
  box27136_12_gram87_run0_eq

def box27136_12_gram87 : Tree 12 := .close 31 0x706276a960a9a697a974a6b3ba537692906297819281827163a0218063a960a9a6979276a974a3749174a074907481738073714370437692978192717140
private theorem box27136_12_gram87_checked : box27136_12_gram87.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram87_run (by decide +kernel)

def box27136_12_gram85 : Tree 12 := .split 28 0xa6b3637063a9a69792766394a974814376926072978192718430649781438043769297819271218084309174847382738173807371433270 4 7 (-51097332031308) box27136_12_gram86 box27136_12_gram87
private theorem box27136_12_gram85_checked : box27136_12_gram85.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram85_run box27136_12_gram85_left_eq box27136_12_gram85_right_eq box27136_12_gram86_checked box27136_12_gram87_checked

private def box27136_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram84_right.bind (run row27136Orientation.signs 31 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a3ba53769260729781928182712180827032707140a37493749174a07490748173807371437043))).map Grid.toRows)
private def box27136_12_gram88_run0 : Option (Grid 12) := box27136_12_gram88_run0Rows.map Grid.ofRows
private theorem box27136_12_gram88_run0_eq : (box27136_12_gram84_right.bind (run row27136Orientation.signs 31 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a3ba53769260729781928182712180827032707140a37493749174a07490748173807371437043)) = box27136_12_gram88_run0 := by decide +kernel

private theorem box27136_12_gram88_run : box27136_12_gram84_right.bind (run row27136Orientation.signs 31 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a3ba53769260729781928182712180827032707140a37493749174a07490748173807371437043) = box27136_12_gram88_run0 :=
  box27136_12_gram88_run0_eq

def box27136_12_gram88 : Tree 12 := .close 31 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a3ba53769260729781928182712180827032707140a37493749174a07490748173807371437043
private theorem box27136_12_gram88_checked : box27136_12_gram88.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram88_run (by decide +kernel)

def box27136_12_gram84 : Tree 12 := .split 9 0x6394a094a974ba537140a674a37493747043 3 7 (147424385658277) box27136_12_gram85 box27136_12_gram88
private theorem box27136_12_gram84_checked : box27136_12_gram84.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram84_run box27136_12_gram84_left_eq box27136_12_gram84_right_eq box27136_12_gram85_checked box27136_12_gram88_checked

private def box27136_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram83_right.bind (run row27136Orientation.signs 8 0xba539276a974a674a374a07476927140))).map Grid.toRows)
private def box27136_12_gram89_run0 : Option (Grid 12) := box27136_12_gram89_run0Rows.map Grid.ofRows
private theorem box27136_12_gram89_run0_eq : (box27136_12_gram83_right.bind (run row27136Orientation.signs 8 0xba539276a974a674a374a07476927140)) = box27136_12_gram89_run0 := by decide +kernel

private theorem box27136_12_gram89_run : box27136_12_gram83_right.bind (run row27136Orientation.signs 8 0xba539276a974a674a374a07476927140) = box27136_12_gram89_run0 :=
  box27136_12_gram89_run0_eq

private def box27136_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram89_run0 0 0 3 7 (147424385658277) false).map Grid.toRows)
private def box27136_12_gram89_left : Option (Grid 12) := box27136_12_gram89_leftRows.map Grid.ofRows
private theorem box27136_12_gram89_left_eq : splitChild? row27136Orientation.signs box27136_12_gram89_run0 0 0 3 7 (147424385658277) false = box27136_12_gram89_left := by decide +kernel

private def box27136_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram89_run0 0 0 3 7 (147424385658277) true).map Grid.toRows)
private def box27136_12_gram89_right : Option (Grid 12) := box27136_12_gram89_rightRows.map Grid.ofRows
private theorem box27136_12_gram89_right_eq : splitChild? row27136Orientation.signs box27136_12_gram89_run0 0 0 3 7 (147424385658277) true = box27136_12_gram89_right := by decide +kernel

private def box27136_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram89_left.bind (run row27136Orientation.signs 32 0x742042baa2974297b29692767094a974b9a3ba537692b482906282919781928182714271218060a9b498b398a6979276a0949084a9749374a27491749074a6b3b9a3847381438043769263729781928184718271218042703270639493749174847382738173807371437043))).map Grid.toRows)
private def box27136_12_gram90_run0 : Option (Grid 12) := box27136_12_gram90_run0Rows.map Grid.ofRows
private theorem box27136_12_gram90_run0_eq : (box27136_12_gram89_left.bind (run row27136Orientation.signs 32 0x742042baa2974297b29692767094a974b9a3ba537692b482906282919781928182714271218060a9b498b398a6979276a0949084a9749374a27491749074a6b3b9a3847381438043769263729781928184718271218042703270639493749174847382738173807371437043)) = box27136_12_gram90_run0 := by decide +kernel

private def box27136_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram90_run0.bind (run row27136Orientation.signs 22 0x742042baa2974297b29692767094a974b9a3ba537692b482906282919781928182714271218060a9b498b398))).map Grid.toRows)
private def box27136_12_gram90_run32 : Option (Grid 12) := box27136_12_gram90_run32Rows.map Grid.ofRows
private theorem box27136_12_gram90_run32_eq : (box27136_12_gram90_run0.bind (run row27136Orientation.signs 22 0x742042baa2974297b29692767094a974b9a3ba537692b482906282919781928182714271218060a9b498b398)) = box27136_12_gram90_run32 := by decide +kernel

private theorem box27136_12_gram90_run : box27136_12_gram89_left.bind (run row27136Orientation.signs 54 0x742042baa2974297b29692767094a974b9a3ba537692b482906282919781928182714271218060a9b498b398a6979276a0949084a9749374a27491749074a6b3b9a3847381438043769263729781928184718271218042703270639493749174847382738173807371437043) = box27136_12_gram90_run32 :=
  run_from_eq row27136Orientation.signs 32 22 0x742042baa2974297b29692767094a974b9a3ba537692b482906282919781928182714271218060a9b498b398a6979276a0949084a9749374a27491749074a6b3b9a3847381438043769263729781928184718271218042703270639493749174847382738173807371437043 box27136_12_gram90_run0_eq (box27136_12_gram90_run32_eq)

def box27136_12_gram90 : Tree 12 := .close 54 0x742042baa2974297b29692767094a974b9a3ba537692b482906282919781928182714271218060a9b498b398a6979276a0949084a9749374a27491749074a6b3b9a3847381438043769263729781928184718271218042703270639493749174847382738173807371437043
private theorem box27136_12_gram90_checked : box27136_12_gram90.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram90_run (by decide +kernel)

private def box27136_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram89_right.bind (run row27136Orientation.signs 32 0x9276a1946074769260729781927163a9a697649792766394a97481437692978192812180843064979276814380437692978192818271218071408430a3749374917484738273807371437043))).map Grid.toRows)
private def box27136_12_gram91_run0 : Option (Grid 12) := box27136_12_gram91_run0Rows.map Grid.ofRows
private theorem box27136_12_gram91_run0_eq : (box27136_12_gram89_right.bind (run row27136Orientation.signs 32 0x9276a1946074769260729781927163a9a697649792766394a97481437692978192812180843064979276814380437692978192818271218071408430a3749374917484738273807371437043)) = box27136_12_gram91_run0 := by decide +kernel

private def box27136_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram91_run0.bind (run row27136Orientation.signs 6 0x9276a1946074769260729781))).map Grid.toRows)
private def box27136_12_gram91_run32 : Option (Grid 12) := box27136_12_gram91_run32Rows.map Grid.ofRows
private theorem box27136_12_gram91_run32_eq : (box27136_12_gram91_run0.bind (run row27136Orientation.signs 6 0x9276a1946074769260729781)) = box27136_12_gram91_run32 := by decide +kernel

private theorem box27136_12_gram91_run : box27136_12_gram89_right.bind (run row27136Orientation.signs 38 0x9276a1946074769260729781927163a9a697649792766394a97481437692978192812180843064979276814380437692978192818271218071408430a3749374917484738273807371437043) = box27136_12_gram91_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x9276a1946074769260729781927163a9a697649792766394a97481437692978192812180843064979276814380437692978192818271218071408430a3749374917484738273807371437043 box27136_12_gram91_run0_eq (box27136_12_gram91_run32_eq)

private def box27136_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram91_run32 0 0 4 7 (-44094711875066) false).map Grid.toRows)
private def box27136_12_gram91_left : Option (Grid 12) := box27136_12_gram91_leftRows.map Grid.ofRows
private theorem box27136_12_gram91_left_eq : splitChild? row27136Orientation.signs box27136_12_gram91_run32 0 0 4 7 (-44094711875066) false = box27136_12_gram91_left := by decide +kernel

private def box27136_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram91_run32 0 0 4 7 (-44094711875066) true).map Grid.toRows)
private def box27136_12_gram91_right : Option (Grid 12) := box27136_12_gram91_rightRows.map Grid.ofRows
private theorem box27136_12_gram91_right_eq : splitChild? row27136Orientation.signs box27136_12_gram91_run32 0 0 4 7 (-44094711875066) true = box27136_12_gram91_right := by decide +kernel

private def box27136_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram91_left.bind (run row27136Orientation.signs 32 0xa960a64060a9a6976497a974a074a6b3ba53769260729062978192818271218063707140762060a9a6979276a094a974a3749174a074a6b38173807371437043769290629781927163707140))).map Grid.toRows)
private def box27136_12_gram92_run0 : Option (Grid 12) := box27136_12_gram92_run0Rows.map Grid.ofRows
private theorem box27136_12_gram92_run0_eq : (box27136_12_gram91_left.bind (run row27136Orientation.signs 32 0xa960a64060a9a6976497a974a074a6b3ba53769260729062978192818271218063707140762060a9a6979276a094a974a3749174a074a6b38173807371437043769290629781927163707140)) = box27136_12_gram92_run0 := by decide +kernel

private def box27136_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram92_run0.bind (run row27136Orientation.signs 6 0xa960a64060a9a6976497a974))).map Grid.toRows)
private def box27136_12_gram92_run32 : Option (Grid 12) := box27136_12_gram92_run32Rows.map Grid.ofRows
private theorem box27136_12_gram92_run32_eq : (box27136_12_gram92_run0.bind (run row27136Orientation.signs 6 0xa960a64060a9a6976497a974)) = box27136_12_gram92_run32 := by decide +kernel

private theorem box27136_12_gram92_run : box27136_12_gram91_left.bind (run row27136Orientation.signs 38 0xa960a64060a9a6976497a974a074a6b3ba53769260729062978192818271218063707140762060a9a6979276a094a974a3749174a074a6b38173807371437043769290629781927163707140) = box27136_12_gram92_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0xa960a64060a9a6976497a974a074a6b3ba53769260729062978192818271218063707140762060a9a6979276a094a974a3749174a074a6b38173807371437043769290629781927163707140 box27136_12_gram92_run0_eq (box27136_12_gram92_run32_eq)

def box27136_12_gram92 : Tree 12 := .close 38 0xa960a64060a9a6976497a974a074a6b3ba53769260729062978192818271218063707140762060a9a6979276a094a974a3749174a074a6b38173807371437043769290629781927163707140
private theorem box27136_12_gram92_checked : box27136_12_gram92.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram91_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram92_run (by decide +kernel)

private def box27136_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram91_right.bind (run row27136Orientation.signs 18 0xa960a64060a9a6976497a974a0749074a6b3ba5376929781a0416370a174817371437043))).map Grid.toRows)
private def box27136_12_gram93_run0 : Option (Grid 12) := box27136_12_gram93_run0Rows.map Grid.ofRows
private theorem box27136_12_gram93_run0_eq : (box27136_12_gram91_right.bind (run row27136Orientation.signs 18 0xa960a64060a9a6976497a974a0749074a6b3ba5376929781a0416370a174817371437043)) = box27136_12_gram93_run0 := by decide +kernel

private theorem box27136_12_gram93_run : box27136_12_gram91_right.bind (run row27136Orientation.signs 18 0xa960a64060a9a6976497a974a0749074a6b3ba5376929781a0416370a174817371437043) = box27136_12_gram93_run0 :=
  box27136_12_gram93_run0_eq

def box27136_12_gram93 : Tree 12 := .close 18 0xa960a64060a9a6976497a974a0749074a6b3ba5376929781a0416370a174817371437043
private theorem box27136_12_gram93_checked : box27136_12_gram93.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram93_run (by decide +kernel)

def box27136_12_gram91 : Tree 12 := .split 38 0x9276a1946074769260729781927163a9a697649792766394a97481437692978192812180843064979276814380437692978192818271218071408430a3749374917484738273807371437043 4 7 (-44094711875066) box27136_12_gram92 box27136_12_gram93
private theorem box27136_12_gram91_checked : box27136_12_gram91.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram89_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram91_run box27136_12_gram91_left_eq box27136_12_gram91_right_eq box27136_12_gram92_checked box27136_12_gram93_checked

def box27136_12_gram89 : Tree 12 := .split 8 0xba539276a974a674a374a07476927140 3 7 (147424385658277) box27136_12_gram90 box27136_12_gram91
private theorem box27136_12_gram89_checked : box27136_12_gram89.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram89_run box27136_12_gram89_left_eq box27136_12_gram89_right_eq box27136_12_gram90_checked box27136_12_gram91_checked

def box27136_12_gram83 : Tree 12 := .split 0 0x0 4 7 (-47596021953187) box27136_12_gram84 box27136_12_gram89
private theorem box27136_12_gram83_checked : box27136_12_gram83.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram83_run box27136_12_gram83_left_eq box27136_12_gram83_right_eq box27136_12_gram84_checked box27136_12_gram89_checked

private def box27136_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram82_right.bind (run row27136Orientation.signs 32 0xa074a064a6b360727062a04164906340762063a960a964a7a6976497a094a974a174a6b3769260729781927121806370813063a9a69792766394a1946094a974ba5390438043769260729781928182712180827081407140a37493749174a0748473807371437043))).map Grid.toRows)
private def box27136_12_gram94_run0 : Option (Grid 12) := box27136_12_gram94_run0Rows.map Grid.ofRows
private theorem box27136_12_gram94_run0_eq : (box27136_12_gram82_right.bind (run row27136Orientation.signs 32 0xa074a064a6b360727062a04164906340762063a960a964a7a6976497a094a974a174a6b3769260729781927121806370813063a9a69792766394a1946094a974ba5390438043769260729781928182712180827081407140a37493749174a0748473807371437043)) = box27136_12_gram94_run0 := by decide +kernel

private def box27136_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram94_run0.bind (run row27136Orientation.signs 20 0xa074a064a6b360727062a04164906340762063a960a964a7a6976497a094a974a174a6b376926072))).map Grid.toRows)
private def box27136_12_gram94_run32 : Option (Grid 12) := box27136_12_gram94_run32Rows.map Grid.ofRows
private theorem box27136_12_gram94_run32_eq : (box27136_12_gram94_run0.bind (run row27136Orientation.signs 20 0xa074a064a6b360727062a04164906340762063a960a964a7a6976497a094a974a174a6b376926072)) = box27136_12_gram94_run32 := by decide +kernel

private theorem box27136_12_gram94_run : box27136_12_gram82_right.bind (run row27136Orientation.signs 52 0xa074a064a6b360727062a04164906340762063a960a964a7a6976497a094a974a174a6b3769260729781927121806370813063a9a69792766394a1946094a974ba5390438043769260729781928182712180827081407140a37493749174a0748473807371437043) = box27136_12_gram94_run32 :=
  run_from_eq row27136Orientation.signs 32 20 0xa074a064a6b360727062a04164906340762063a960a964a7a6976497a094a974a174a6b3769260729781927121806370813063a9a69792766394a1946094a974ba5390438043769260729781928182712180827081407140a37493749174a0748473807371437043 box27136_12_gram94_run0_eq (box27136_12_gram94_run32_eq)

def box27136_12_gram94 : Tree 12 := .close 52 0xa074a064a6b360727062a04164906340762063a960a964a7a6976497a094a974a174a6b3769260729781927121806370813063a9a69792766394a1946094a974ba5390438043769260729781928182712180827081407140a37493749174a0748473807371437043
private theorem box27136_12_gram94_checked : box27136_12_gram94.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram94_run (by decide +kernel)

def box27136_12_gram82 : Tree 12 := .split 3 0x607264977043 3 7 (152984946046492) box27136_12_gram83 box27136_12_gram94
private theorem box27136_12_gram82_checked : box27136_12_gram82.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram82_run box27136_12_gram82_left_eq box27136_12_gram82_right_eq box27136_12_gram83_checked box27136_12_gram94_checked

private theorem box27136_12_gram95_run : box27136_12_gram81_right.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram81_right :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram81_right

private def box27136_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram81_right 0 0 3 7 (152984946046492) false).map Grid.toRows)
private def box27136_12_gram95_left : Option (Grid 12) := box27136_12_gram95_leftRows.map Grid.ofRows
private theorem box27136_12_gram95_left_eq : splitChild? row27136Orientation.signs box27136_12_gram81_right 0 0 3 7 (152984946046492) false = box27136_12_gram95_left := by decide +kernel

private def box27136_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram81_right 0 0 3 7 (152984946046492) true).map Grid.toRows)
private def box27136_12_gram95_right : Option (Grid 12) := box27136_12_gram95_rightRows.map Grid.ofRows
private theorem box27136_12_gram95_right_eq : splitChild? row27136Orientation.signs box27136_12_gram81_right 0 0 3 7 (152984946046492) true = box27136_12_gram95_right := by decide +kernel

private def box27136_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram95_left.bind (run row27136Orientation.signs 20 0x82738143847121803210827381438471218032108043827121808473827380737143704371407130))).map Grid.toRows)
private def box27136_12_gram96_run0 : Option (Grid 12) := box27136_12_gram96_run0Rows.map Grid.ofRows
private theorem box27136_12_gram96_run0_eq : (box27136_12_gram95_left.bind (run row27136Orientation.signs 20 0x82738143847121803210827381438471218032108043827121808473827380737143704371407130)) = box27136_12_gram96_run0 := by decide +kernel

private theorem box27136_12_gram96_run : box27136_12_gram95_left.bind (run row27136Orientation.signs 20 0x82738143847121803210827381438471218032108043827121808473827380737143704371407130) = box27136_12_gram96_run0 :=
  box27136_12_gram96_run0_eq

private def box27136_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram96_run0 0 0 4 7 (-33590781640701) false).map Grid.toRows)
private def box27136_12_gram96_left : Option (Grid 12) := box27136_12_gram96_leftRows.map Grid.ofRows
private theorem box27136_12_gram96_left_eq : splitChild? row27136Orientation.signs box27136_12_gram96_run0 0 0 4 7 (-33590781640701) false = box27136_12_gram96_left := by decide +kernel

private def box27136_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram96_run0 0 0 4 7 (-33590781640701) true).map Grid.toRows)
private def box27136_12_gram96_right : Option (Grid 12) := box27136_12_gram96_rightRows.map Grid.ofRows
private theorem box27136_12_gram96_right_eq : splitChild? row27136Orientation.signs box27136_12_gram96_run0 0 0 4 7 (-33590781640701) true = box27136_12_gram96_right := by decide +kernel

private def box27136_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram96_left.bind (run row27136Orientation.signs 32 0x8271218071408230813032878094709470829062829192818271218060a9a6979276a97491749074a6b37692a07282919781928163718271218061979276a274917461748143804361b27692637297819281827142712180b1986497b296b9a38473ba53814360729281847182712180a974a674a3749374847371437043))).map Grid.toRows)
private def box27136_12_gram97_run0 : Option (Grid 12) := box27136_12_gram97_run0Rows.map Grid.ofRows
private theorem box27136_12_gram97_run0_eq : (box27136_12_gram96_left.bind (run row27136Orientation.signs 32 0x8271218071408230813032878094709470829062829192818271218060a9a6979276a97491749074a6b37692a07282919781928163718271218061979276a274917461748143804361b27692637297819281827142712180b1986497b296b9a38473ba53814360729281847182712180a974a674a3749374847371437043)) = box27136_12_gram97_run0 := by decide +kernel

private def box27136_12_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram97_run0.bind (run row27136Orientation.signs 31 0x8271218071408230813032878094709470829062829192818271218060a9a6979276a97491749074a6b37692a07282919781928163718271218061979276))).map Grid.toRows)
private def box27136_12_gram97_run32 : Option (Grid 12) := box27136_12_gram97_run32Rows.map Grid.ofRows
private theorem box27136_12_gram97_run32_eq : (box27136_12_gram97_run0.bind (run row27136Orientation.signs 31 0x8271218071408230813032878094709470829062829192818271218060a9a6979276a97491749074a6b37692a07282919781928163718271218061979276)) = box27136_12_gram97_run32 := by decide +kernel

private theorem box27136_12_gram97_run : box27136_12_gram96_left.bind (run row27136Orientation.signs 63 0x8271218071408230813032878094709470829062829192818271218060a9a6979276a97491749074a6b37692a07282919781928163718271218061979276a274917461748143804361b27692637297819281827142712180b1986497b296b9a38473ba53814360729281847182712180a974a674a3749374847371437043) = box27136_12_gram97_run32 :=
  run_from_eq row27136Orientation.signs 32 31 0x8271218071408230813032878094709470829062829192818271218060a9a6979276a97491749074a6b37692a07282919781928163718271218061979276a274917461748143804361b27692637297819281827142712180b1986497b296b9a38473ba53814360729281847182712180a974a674a3749374847371437043 box27136_12_gram97_run0_eq (box27136_12_gram97_run32_eq)

def box27136_12_gram97 : Tree 12 := .close 63 0x8271218071408230813032878094709470829062829192818271218060a9a6979276a97491749074a6b37692a07282919781928163718271218061979276a274917461748143804361b27692637297819281827142712180b1986497b296b9a38473ba53814360729281847182712180a974a674a3749374847371437043
private theorem box27136_12_gram97_checked : box27136_12_gram97.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram96_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram97_run (by decide +kernel)

private def box27136_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram96_right.bind (run row27136Orientation.signs 32 0x6240423064203210649742976097328792767094907476927082906282919781928182714231218032109276917460748143804376926492829197819281827142714231218032109276917484738273807381437143704376929281847121803210))).map Grid.toRows)
private def box27136_12_gram98_run0 : Option (Grid 12) := box27136_12_gram98_run0Rows.map Grid.ofRows
private theorem box27136_12_gram98_run0_eq : (box27136_12_gram96_right.bind (run row27136Orientation.signs 32 0x6240423064203210649742976097328792767094907476927082906282919781928182714231218032109276917460748143804376926492829197819281827142714231218032109276917484738273807381437143704376929281847121803210)) = box27136_12_gram98_run0 := by decide +kernel

private def box27136_12_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram98_run0.bind (run row27136Orientation.signs 17 0x62404230642032106497429760973287927670949074769270829062829197819281))).map Grid.toRows)
private def box27136_12_gram98_run32 : Option (Grid 12) := box27136_12_gram98_run32Rows.map Grid.ofRows
private theorem box27136_12_gram98_run32_eq : (box27136_12_gram98_run0.bind (run row27136Orientation.signs 17 0x62404230642032106497429760973287927670949074769270829062829197819281)) = box27136_12_gram98_run32 := by decide +kernel

private theorem box27136_12_gram98_run : box27136_12_gram96_right.bind (run row27136Orientation.signs 49 0x6240423064203210649742976097328792767094907476927082906282919781928182714231218032109276917460748143804376926492829197819281827142714231218032109276917484738273807381437143704376929281847121803210) = box27136_12_gram98_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0x6240423064203210649742976097328792767094907476927082906282919781928182714231218032109276917460748143804376926492829197819281827142714231218032109276917484738273807381437143704376929281847121803210 box27136_12_gram98_run0_eq (box27136_12_gram98_run32_eq)

def box27136_12_gram98 : Tree 12 := .close 49 0x6240423064203210649742976097328792767094907476927082906282919781928182714231218032109276917460748143804376926492829197819281827142714231218032109276917484738273807381437143704376929281847121803210
private theorem box27136_12_gram98_checked : box27136_12_gram98.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram98_run (by decide +kernel)

def box27136_12_gram96 : Tree 12 := .split 20 0x82738143847121803210827381438471218032108043827121808473827380737143704371407130 4 7 (-33590781640701) box27136_12_gram97 box27136_12_gram98
private theorem box27136_12_gram96_checked : box27136_12_gram96.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram95_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram96_run box27136_12_gram96_left_eq box27136_12_gram96_right_eq box27136_12_gram97_checked box27136_12_gram98_checked

private def box27136_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram95_right.bind (run row27136Orientation.signs 5 0x60722180827380737043))).map Grid.toRows)
private def box27136_12_gram99_run0 : Option (Grid 12) := box27136_12_gram99_run0Rows.map Grid.ofRows
private theorem box27136_12_gram99_run0_eq : (box27136_12_gram95_right.bind (run row27136Orientation.signs 5 0x60722180827380737043)) = box27136_12_gram99_run0 := by decide +kernel

private theorem box27136_12_gram99_run : box27136_12_gram95_right.bind (run row27136Orientation.signs 5 0x60722180827380737043) = box27136_12_gram99_run0 :=
  box27136_12_gram99_run0_eq

private def box27136_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram99_run0 0 0 4 7 (-33590781640701) false).map Grid.toRows)
private def box27136_12_gram99_left : Option (Grid 12) := box27136_12_gram99_leftRows.map Grid.ofRows
private theorem box27136_12_gram99_left_eq : splitChild? row27136Orientation.signs box27136_12_gram99_run0 0 0 4 7 (-33590781640701) false = box27136_12_gram99_left := by decide +kernel

private def box27136_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram99_run0 0 0 4 7 (-33590781640701) true).map Grid.toRows)
private def box27136_12_gram99_right : Option (Grid 12) := box27136_12_gram99_rightRows.map Grid.ofRows
private theorem box27136_12_gram99_right_eq : splitChild? row27136Orientation.signs box27136_12_gram99_run0 0 0 4 7 (-33590781640701) true = box27136_12_gram99_right := by decide +kernel

private def box27136_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram99_left.bind (run row27136Orientation.signs 27 0x6497927676929276769292766394769292719781649781437692927121808430a974ba538043978182717140a3749174847371437043))).map Grid.toRows)
private def box27136_12_gram100_run0 : Option (Grid 12) := box27136_12_gram100_run0Rows.map Grid.ofRows
private theorem box27136_12_gram100_run0_eq : (box27136_12_gram99_left.bind (run row27136Orientation.signs 27 0x6497927676929276769292766394769292719781649781437692927121808430a974ba538043978182717140a3749174847371437043)) = box27136_12_gram100_run0 := by decide +kernel

private theorem box27136_12_gram100_run : box27136_12_gram99_left.bind (run row27136Orientation.signs 27 0x6497927676929276769292766394769292719781649781437692927121808430a974ba538043978182717140a3749174847371437043) = box27136_12_gram100_run0 :=
  box27136_12_gram100_run0_eq

private def box27136_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram100_run0 0 0 3 7 (158545506434707) false).map Grid.toRows)
private def box27136_12_gram100_left : Option (Grid 12) := box27136_12_gram100_leftRows.map Grid.ofRows
private theorem box27136_12_gram100_left_eq : splitChild? row27136Orientation.signs box27136_12_gram100_run0 0 0 3 7 (158545506434707) false = box27136_12_gram100_left := by decide +kernel

private def box27136_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram100_run0 0 0 3 7 (158545506434707) true).map Grid.toRows)
private def box27136_12_gram100_right : Option (Grid 12) := box27136_12_gram100_rightRows.map Grid.ofRows
private theorem box27136_12_gram100_right_eq : splitChild? row27136Orientation.signs box27136_12_gram100_run0 0 0 3 7 (158545506434707) true = box27136_12_gram100_right := by decide +kernel

private def box27136_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram100_left.bind (run row27136Orientation.signs 32 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a6976497607481438043769264726072906297819281827184904280218093408430649792766074814380437692906297819271827121808430649792769174607484738073714376926072))).map Grid.toRows)
private def box27136_12_gram101_run0 : Option (Grid 12) := box27136_12_gram101_run0Rows.map Grid.ofRows
private theorem box27136_12_gram101_run0_eq : (box27136_12_gram100_left.bind (run row27136Orientation.signs 32 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a6976497607481438043769264726072906297819281827184904280218093408430649792766074814380437692906297819271827121808430649792769174607484738073714376926072)) = box27136_12_gram101_run0 := by decide +kernel

private def box27136_12_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram101_run0.bind (run row27136Orientation.signs 32 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a69764976074814380437692))).map Grid.toRows)
private def box27136_12_gram101_run32 : Option (Grid 12) := box27136_12_gram101_run32Rows.map Grid.ofRows
private theorem box27136_12_gram101_run32_eq : (box27136_12_gram101_run0.bind (run row27136Orientation.signs 32 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a69764976074814380437692)) = box27136_12_gram101_run32 := by decide +kernel

private def box27136_12_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram101_run32.bind (run row27136Orientation.signs 10 0x642064a7a6974297927676a4a6946074a6b36472))).map Grid.toRows)
private def box27136_12_gram101_run64 : Option (Grid 12) := box27136_12_gram101_run64Rows.map Grid.ofRows
private theorem box27136_12_gram101_run64_eq : (box27136_12_gram101_run32.bind (run row27136Orientation.signs 10 0x642064a7a6974297927676a4a6946074a6b36472)) = box27136_12_gram101_run64 := by decide +kernel

private theorem box27136_12_gram101_run : box27136_12_gram100_left.bind (run row27136Orientation.signs 74 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a6976497607481438043769264726072906297819281827184904280218093408430649792766074814380437692906297819271827121808430649792769174607484738073714376926072) = box27136_12_gram101_run64 :=
  run_from_eq row27136Orientation.signs 32 42 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a6976497607481438043769264726072906297819281827184904280218093408430649792766074814380437692906297819271827121808430649792769174607484738073714376926072 box27136_12_gram101_run0_eq (run_from_eq row27136Orientation.signs 32 10 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a69764976074814380437692 box27136_12_gram101_run32_eq (box27136_12_gram101_run64_eq))

def box27136_12_gram101 : Tree 12 := .close 74 0x642064a7a6974297927676a4a6946074a6b364726490428076406340631063a9a6976497a97461746074a6b3804364726072906297819281827184904280218076409140612063a9a6976497607481438043769264726072906297819281827184904280218093408430649792766074814380437692906297819271827121808430649792769174607484738073714376926072
private theorem box27136_12_gram101_checked : box27136_12_gram101.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram100_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram101_run (by decide +kernel)

private def box27136_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram100_right.bind (run row27136Orientation.signs 31 0x642060a9a697649742979276a094a9749074a6b3769264729781928182714271423121806370714063a9a697a37493749174817380737143704376926072))).map Grid.toRows)
private def box27136_12_gram102_run0 : Option (Grid 12) := box27136_12_gram102_run0Rows.map Grid.ofRows
private theorem box27136_12_gram102_run0_eq : (box27136_12_gram100_right.bind (run row27136Orientation.signs 31 0x642060a9a697649742979276a094a9749074a6b3769264729781928182714271423121806370714063a9a697a37493749174817380737143704376926072)) = box27136_12_gram102_run0 := by decide +kernel

private theorem box27136_12_gram102_run : box27136_12_gram100_right.bind (run row27136Orientation.signs 31 0x642060a9a697649742979276a094a9749074a6b3769264729781928182714271423121806370714063a9a697a37493749174817380737143704376926072) = box27136_12_gram102_run0 :=
  box27136_12_gram102_run0_eq

def box27136_12_gram102 : Tree 12 := .close 31 0x642060a9a697649742979276a094a9749074a6b3769264729781928182714271423121806370714063a9a697a37493749174817380737143704376926072
private theorem box27136_12_gram102_checked : box27136_12_gram102.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram102_run (by decide +kernel)

def box27136_12_gram100 : Tree 12 := .split 27 0x6497927676929276769292766394769292719781649781437692927121808430a974ba538043978182717140a3749174847371437043 3 7 (158545506434707) box27136_12_gram101 box27136_12_gram102
private theorem box27136_12_gram100_checked : box27136_12_gram100.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram99_left = true :=
  Tree.checkToFrom_split_eq box27136_12_gram100_run box27136_12_gram100_left_eq box27136_12_gram100_right_eq box27136_12_gram101_checked box27136_12_gram102_checked

private def box27136_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram99_right.bind (run row27136Orientation.signs 2 0x82717140))).map Grid.toRows)
private def box27136_12_gram103_run0 : Option (Grid 12) := box27136_12_gram103_run0Rows.map Grid.ofRows
private theorem box27136_12_gram103_run0_eq : (box27136_12_gram99_right.bind (run row27136Orientation.signs 2 0x82717140)) = box27136_12_gram103_run0 := by decide +kernel

private theorem box27136_12_gram103_run : box27136_12_gram99_right.bind (run row27136Orientation.signs 2 0x82717140) = box27136_12_gram103_run0 :=
  box27136_12_gram103_run0_eq

private def box27136_12_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram103_run0 0 0 3 7 (158545506434707) false).map Grid.toRows)
private def box27136_12_gram103_left : Option (Grid 12) := box27136_12_gram103_leftRows.map Grid.ofRows
private theorem box27136_12_gram103_left_eq : splitChild? row27136Orientation.signs box27136_12_gram103_run0 0 0 3 7 (158545506434707) false = box27136_12_gram103_left := by decide +kernel

private def box27136_12_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram103_run0 0 0 3 7 (158545506434707) true).map Grid.toRows)
private def box27136_12_gram103_right : Option (Grid 12) := box27136_12_gram103_rightRows.map Grid.ofRows
private theorem box27136_12_gram103_right_eq : splitChild? row27136Orientation.signs box27136_12_gram103_run0 0 0 3 7 (158545506434707) true = box27136_12_gram103_right := by decide +kernel

private def box27136_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram103_left.bind (run row27136Orientation.signs 26 0x90629281908182712180609792769174907460748143804376926492978192818471827142712180917484738173807371437043))).map Grid.toRows)
private def box27136_12_gram104_run0 : Option (Grid 12) := box27136_12_gram104_run0Rows.map Grid.ofRows
private theorem box27136_12_gram104_run0_eq : (box27136_12_gram103_left.bind (run row27136Orientation.signs 26 0x90629281908182712180609792769174907460748143804376926492978192818471827142712180917484738173807371437043)) = box27136_12_gram104_run0 := by decide +kernel

private theorem box27136_12_gram104_run : box27136_12_gram103_left.bind (run row27136Orientation.signs 26 0x90629281908182712180609792769174907460748143804376926492978192818471827142712180917484738173807371437043) = box27136_12_gram104_run0 :=
  box27136_12_gram104_run0_eq

def box27136_12_gram104 : Tree 12 := .close 26 0x90629281908182712180609792769174907460748143804376926492978192818471827142712180917484738173807371437043
private theorem box27136_12_gram104_checked : box27136_12_gram104.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram103_left = true :=
  Tree.checkToFrom_close_eq box27136_12_gram104_run (by decide +kernel)

private def box27136_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram103_right.bind (run row27136Orientation.signs 32 0x742042979276709490629781928182714280218076406497607481437692607297819281843064979276814380437692978192818271218071408430917484738173807371437043))).map Grid.toRows)
private def box27136_12_gram105_run0 : Option (Grid 12) := box27136_12_gram105_run0Rows.map Grid.ofRows
private theorem box27136_12_gram105_run0_eq : (box27136_12_gram103_right.bind (run row27136Orientation.signs 32 0x742042979276709490629781928182714280218076406497607481437692607297819281843064979276814380437692978192818271218071408430917484738173807371437043)) = box27136_12_gram105_run0 := by decide +kernel

private def box27136_12_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram105_run0.bind (run row27136Orientation.signs 4 0x7420429792767094))).map Grid.toRows)
private def box27136_12_gram105_run32 : Option (Grid 12) := box27136_12_gram105_run32Rows.map Grid.ofRows
private theorem box27136_12_gram105_run32_eq : (box27136_12_gram105_run0.bind (run row27136Orientation.signs 4 0x7420429792767094)) = box27136_12_gram105_run32 := by decide +kernel

private theorem box27136_12_gram105_run : box27136_12_gram103_right.bind (run row27136Orientation.signs 36 0x742042979276709490629781928182714280218076406497607481437692607297819281843064979276814380437692978192818271218071408430917484738173807371437043) = box27136_12_gram105_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0x742042979276709490629781928182714280218076406497607481437692607297819281843064979276814380437692978192818271218071408430917484738173807371437043 box27136_12_gram105_run0_eq (box27136_12_gram105_run32_eq)

def box27136_12_gram105 : Tree 12 := .close 36 0x742042979276709490629781928182714280218076406497607481437692607297819281843064979276814380437692978192818271218071408430917484738173807371437043
private theorem box27136_12_gram105_checked : box27136_12_gram105.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram103_right = true :=
  Tree.checkToFrom_close_eq box27136_12_gram105_run (by decide +kernel)

def box27136_12_gram103 : Tree 12 := .split 2 0x82717140 3 7 (158545506434707) box27136_12_gram104 box27136_12_gram105
private theorem box27136_12_gram103_checked : box27136_12_gram103.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram99_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram103_run box27136_12_gram103_left_eq box27136_12_gram103_right_eq box27136_12_gram104_checked box27136_12_gram105_checked

def box27136_12_gram99 : Tree 12 := .split 5 0x60722180827380737043 4 7 (-33590781640701) box27136_12_gram100 box27136_12_gram103
private theorem box27136_12_gram99_checked : box27136_12_gram99.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram99_run box27136_12_gram99_left_eq box27136_12_gram99_right_eq box27136_12_gram100_checked box27136_12_gram103_checked

def box27136_12_gram95 : Tree 12 := .split 0 0x0 3 7 (152984946046492) box27136_12_gram96 box27136_12_gram99
private theorem box27136_12_gram95_checked : box27136_12_gram95.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram95_run box27136_12_gram95_left_eq box27136_12_gram95_right_eq box27136_12_gram96_checked box27136_12_gram99_checked

def box27136_12_gram81 : Tree 12 := .split 4 0x9043607293747043 4 7 (-40593401796944) box27136_12_gram82 box27136_12_gram95
theorem box27136_12_gram81_checked : box27136_12_gram81.checkToFrom row27136Orientation.signs (fun _ => false) box27136_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box27136_12_gram81_run box27136_12_gram81_left_eq box27136_12_gram81_right_eq box27136_12_gram82_checked box27136_12_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
