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
private def box27136_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram109_left.bind (run row27136Orientation.signs 6 0x60726497a194a97493747043))).map Grid.toRows)
private def box27136_15_gram110_run0 : Option (Grid 12) := box27136_15_gram110_run0Rows.map Grid.ofRows
private theorem box27136_15_gram110_run0_eq : (box27136_15_gram109_left.bind (run row27136Orientation.signs 6 0x60726497a194a97493747043)) = box27136_15_gram110_run0 := by decide +kernel

private theorem box27136_15_gram110_run : box27136_15_gram109_left.bind (run row27136Orientation.signs 6 0x60726497a194a97493747043) = box27136_15_gram110_run0 :=
  box27136_15_gram110_run0_eq

private def box27136_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram110_run0 0 0 3 7 (154716053251767) false).map Grid.toRows)
private def box27136_15_gram110_left : Option (Grid 12) := box27136_15_gram110_leftRows.map Grid.ofRows
private theorem box27136_15_gram110_left_eq : splitChild? row27136Orientation.signs box27136_15_gram110_run0 0 0 3 7 (154716053251767) false = box27136_15_gram110_left := by decide +kernel

private def box27136_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram110_run0 0 0 3 7 (154716053251767) true).map Grid.toRows)
private def box27136_15_gram110_right : Option (Grid 12) := box27136_15_gram110_rightRows.map Grid.ofRows
private theorem box27136_15_gram110_right_eq : splitChild? row27136Orientation.signs box27136_15_gram110_run0 0 0 3 7 (154716053251767) true = box27136_15_gram110_right := by decide +kernel

private def box27136_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram110_left.bind (run row27136Orientation.signs 4 0x2180827380733270))).map Grid.toRows)
private def box27136_15_gram111_run0 : Option (Grid 12) := box27136_15_gram111_run0Rows.map Grid.ofRows
private theorem box27136_15_gram111_run0_eq : (box27136_15_gram110_left.bind (run row27136Orientation.signs 4 0x2180827380733270)) = box27136_15_gram111_run0 := by decide +kernel

private theorem box27136_15_gram111_run : box27136_15_gram110_left.bind (run row27136Orientation.signs 4 0x2180827380733270) = box27136_15_gram111_run0 :=
  box27136_15_gram111_run0_eq

private def box27136_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram111_run0 0 0 4 7 (-49555436626611) false).map Grid.toRows)
private def box27136_15_gram111_left : Option (Grid 12) := box27136_15_gram111_leftRows.map Grid.ofRows
private theorem box27136_15_gram111_left_eq : splitChild? row27136Orientation.signs box27136_15_gram111_run0 0 0 4 7 (-49555436626611) false = box27136_15_gram111_left := by decide +kernel

private def box27136_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram111_run0 0 0 4 7 (-49555436626611) true).map Grid.toRows)
private def box27136_15_gram111_right : Option (Grid 12) := box27136_15_gram111_rightRows.map Grid.ofRows
private theorem box27136_15_gram111_right_eq : splitChild? row27136Orientation.signs box27136_15_gram111_run0 0 0 4 7 (-49555436626611) true = box27136_15_gram111_right := by decide +kernel

private def box27136_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram111_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a690762060a9a697a6b3607263a0762060a9a697a6b3ba53769260729271ba51637063a960a9b198a6979276a9747692b982607297819271218081309276b1a56394a174a0748043769297819271a0417140a374a174917490748473714370437140))).map Grid.toRows)
private def box27136_15_gram112_run0 : Option (Grid 12) := box27136_15_gram112_run0Rows.map Grid.ofRows
private theorem box27136_15_gram112_run0_eq : (box27136_15_gram111_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a690762060a9a697a6b3607263a0762060a9a697a6b3ba53769260729271ba51637063a960a9b198a6979276a9747692b982607297819271218081309276b1a56394a174a0748043769297819271a0417140a374a174917490748473714370437140)) = box27136_15_gram112_run0 := by decide +kernel

private def box27136_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram112_run0.bind (run row27136Orientation.signs 21 0x706276a960a9a697a690762060a9a697a6b3607263a0762060a9a697a6b3ba53769260729271ba516370))).map Grid.toRows)
private def box27136_15_gram112_run32 : Option (Grid 12) := box27136_15_gram112_run32Rows.map Grid.ofRows
private theorem box27136_15_gram112_run32_eq : (box27136_15_gram112_run0.bind (run row27136Orientation.signs 21 0x706276a960a9a697a690762060a9a697a6b3607263a0762060a9a697a6b3ba53769260729271ba516370)) = box27136_15_gram112_run32 := by decide +kernel

private theorem box27136_15_gram112_run : box27136_15_gram111_left.bind (run row27136Orientation.signs 53 0x706276a960a9a697a690762060a9a697a6b3607263a0762060a9a697a6b3ba53769260729271ba51637063a960a9b198a6979276a9747692b982607297819271218081309276b1a56394a174a0748043769297819271a0417140a374a174917490748473714370437140) = box27136_15_gram112_run32 :=
  run_from_eq row27136Orientation.signs 32 21 0x706276a960a9a697a690762060a9a697a6b3607263a0762060a9a697a6b3ba53769260729271ba51637063a960a9b198a6979276a9747692b982607297819271218081309276b1a56394a174a0748043769297819271a0417140a374a174917490748473714370437140 box27136_15_gram112_run0_eq (box27136_15_gram112_run32_eq)

def box27136_15_gram112 : Tree 12 := .close 53 0x706276a960a9a697a690762060a9a697a6b3607263a0762060a9a697a6b3ba53769260729271ba51637063a960a9b198a6979276a9747692b982607297819271218081309276b1a56394a174a0748043769297819271a0417140a374a174917490748473714370437140
private theorem box27136_15_gram112_checked : box27136_15_gram112.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram111_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram112_run (by decide +kernel)

private def box27136_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram111_right.bind (run row27136Orientation.signs 8 0x769292769271a6747143769292717140))).map Grid.toRows)
private def box27136_15_gram113_run0 : Option (Grid 12) := box27136_15_gram113_run0Rows.map Grid.ofRows
private theorem box27136_15_gram113_run0_eq : (box27136_15_gram111_right.bind (run row27136Orientation.signs 8 0x769292769271a6747143769292717140)) = box27136_15_gram113_run0 := by decide +kernel

private theorem box27136_15_gram113_run : box27136_15_gram111_right.bind (run row27136Orientation.signs 8 0x769292769271a6747143769292717140) = box27136_15_gram113_run0 :=
  box27136_15_gram113_run0_eq

private def box27136_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram113_run0 0 0 3 7 (149217772812000) false).map Grid.toRows)
private def box27136_15_gram113_left : Option (Grid 12) := box27136_15_gram113_leftRows.map Grid.ofRows
private theorem box27136_15_gram113_left_eq : splitChild? row27136Orientation.signs box27136_15_gram113_run0 0 0 3 7 (149217772812000) false = box27136_15_gram113_left := by decide +kernel

private def box27136_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram113_run0 0 0 3 7 (149217772812000) true).map Grid.toRows)
private def box27136_15_gram113_right : Option (Grid 12) := box27136_15_gram113_rightRows.map Grid.ofRows
private theorem box27136_15_gram113_right_eq : splitChild? row27136Orientation.signs box27136_15_gram113_run0 0 0 3 7 (149217772812000) true = box27136_15_gram113_right := by decide +kernel

private def box27136_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram113_left.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_15_gram114_run0 : Option (Grid 12) := box27136_15_gram114_run0Rows.map Grid.ofRows
private theorem box27136_15_gram114_run0_eq : (box27136_15_gram113_left.bind (run row27136Orientation.signs 1 0x8473)) = box27136_15_gram114_run0 := by decide +kernel

private theorem box27136_15_gram114_run : box27136_15_gram113_left.bind (run row27136Orientation.signs 1 0x8473) = box27136_15_gram114_run0 :=
  box27136_15_gram114_run0_eq

private def box27136_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram114_run0 0 0 4 7 (-46275592514443) false).map Grid.toRows)
private def box27136_15_gram114_left : Option (Grid 12) := box27136_15_gram114_leftRows.map Grid.ofRows
private theorem box27136_15_gram114_left_eq : splitChild? row27136Orientation.signs box27136_15_gram114_run0 0 0 4 7 (-46275592514443) false = box27136_15_gram114_left := by decide +kernel

private def box27136_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram114_run0 0 0 4 7 (-46275592514443) true).map Grid.toRows)
private def box27136_15_gram114_right : Option (Grid 12) := box27136_15_gram114_rightRows.map Grid.ofRows
private theorem box27136_15_gram114_right_eq : splitChild? row27136Orientation.signs box27136_15_gram114_run0 0 0 4 7 (-46275592514443) true = box27136_15_gram114_right := by decide +kernel

private def box27136_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram114_left.bind (run row27136Orientation.signs 32 0xa6b363a063a960a9a69792766174a6b361b2769260729781927150412180637063a9b198a6976497b296927663946094a974a074b9a354a38173ba538043769254a1978192818271a041218071406497a3749374a17491749074847381738073714370437140))).map Grid.toRows)
private def box27136_15_gram115_run0 : Option (Grid 12) := box27136_15_gram115_run0Rows.map Grid.ofRows
private theorem box27136_15_gram115_run0_eq : (box27136_15_gram114_left.bind (run row27136Orientation.signs 32 0xa6b363a063a960a9a69792766174a6b361b2769260729781927150412180637063a9b198a6976497b296927663946094a974a074b9a354a38173ba538043769254a1978192818271a041218071406497a3749374a17491749074847381738073714370437140)) = box27136_15_gram115_run0 := by decide +kernel

private def box27136_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram115_run0.bind (run row27136Orientation.signs 19 0xa6b363a063a960a9a69792766174a6b361b2769260729781927150412180637063a9b198a697))).map Grid.toRows)
private def box27136_15_gram115_run32 : Option (Grid 12) := box27136_15_gram115_run32Rows.map Grid.ofRows
private theorem box27136_15_gram115_run32_eq : (box27136_15_gram115_run0.bind (run row27136Orientation.signs 19 0xa6b363a063a960a9a69792766174a6b361b2769260729781927150412180637063a9b198a697)) = box27136_15_gram115_run32 := by decide +kernel

private theorem box27136_15_gram115_run : box27136_15_gram114_left.bind (run row27136Orientation.signs 51 0xa6b363a063a960a9a69792766174a6b361b2769260729781927150412180637063a9b198a6976497b296927663946094a974a074b9a354a38173ba538043769254a1978192818271a041218071406497a3749374a17491749074847381738073714370437140) = box27136_15_gram115_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0xa6b363a063a960a9a69792766174a6b361b2769260729781927150412180637063a9b198a6976497b296927663946094a974a074b9a354a38173ba538043769254a1978192818271a041218071406497a3749374a17491749074847381738073714370437140 box27136_15_gram115_run0_eq (box27136_15_gram115_run32_eq)

private def box27136_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram115_run32 0 0 3 7 (146468632592116) false).map Grid.toRows)
private def box27136_15_gram115_left : Option (Grid 12) := box27136_15_gram115_leftRows.map Grid.ofRows
private theorem box27136_15_gram115_left_eq : splitChild? row27136Orientation.signs box27136_15_gram115_run32 0 0 3 7 (146468632592116) false = box27136_15_gram115_left := by decide +kernel

private def box27136_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_15_gram115_run32 0 0 3 7 (146468632592116) true).map Grid.toRows)
private def box27136_15_gram115_right : Option (Grid 12) := box27136_15_gram115_rightRows.map Grid.ofRows
private theorem box27136_15_gram115_right_eq : splitChild? row27136Orientation.signs box27136_15_gram115_run32 0 0 3 7 (146468632592116) true = box27136_15_gram115_right := by decide +kernel

private def box27136_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram115_left.bind (run row27136Orientation.signs 32 0x631063ba61a960a9b398a6976197a974937491749074a6b3ba537692607290629781928182715341762154a02180637061a960a96197a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_15_gram116_run0 : Option (Grid 12) := box27136_15_gram116_run0Rows.map Grid.ofRows
private theorem box27136_15_gram116_run0_eq : (box27136_15_gram115_left.bind (run row27136Orientation.signs 32 0x631063ba61a960a9b398a6976197a974937491749074a6b3ba537692607290629781928182715341762154a02180637061a960a96197a1749174a0748173807371437043)) = box27136_15_gram116_run0 := by decide +kernel

private def box27136_15_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram116_run0.bind (run row27136Orientation.signs 2 0x631063ba))).map Grid.toRows)
private def box27136_15_gram116_run32 : Option (Grid 12) := box27136_15_gram116_run32Rows.map Grid.ofRows
private theorem box27136_15_gram116_run32_eq : (box27136_15_gram116_run0.bind (run row27136Orientation.signs 2 0x631063ba)) = box27136_15_gram116_run32 := by decide +kernel

private theorem box27136_15_gram116_run : box27136_15_gram115_left.bind (run row27136Orientation.signs 34 0x631063ba61a960a9b398a6976197a974937491749074a6b3ba537692607290629781928182715341762154a02180637061a960a96197a1749174a0748173807371437043) = box27136_15_gram116_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x631063ba61a960a9b398a6976197a974937491749074a6b3ba537692607290629781928182715341762154a02180637061a960a96197a1749174a0748173807371437043 box27136_15_gram116_run0_eq (box27136_15_gram116_run32_eq)

def box27136_15_gram116 : Tree 12 := .close 34 0x631063ba61a960a9b398a6976197a974937491749074a6b3ba537692607290629781928182715341762154a02180637061a960a96197a1749174a0748173807371437043
private theorem box27136_15_gram116_checked : box27136_15_gram116.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box27136_15_gram116_run (by decide +kernel)

private def box27136_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram115_right.bind (run row27136Orientation.signs 26 0xb1a5ba6363a0a64063a960a9b198a6976497a9747692607297819281827121807140a3749374a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_15_gram117_run0 : Option (Grid 12) := box27136_15_gram117_run0Rows.map Grid.ofRows
private theorem box27136_15_gram117_run0_eq : (box27136_15_gram115_right.bind (run row27136Orientation.signs 26 0xb1a5ba6363a0a64063a960a9b198a6976497a9747692607297819281827121807140a3749374a1749174a0748173807371437043)) = box27136_15_gram117_run0 := by decide +kernel

private theorem box27136_15_gram117_run : box27136_15_gram115_right.bind (run row27136Orientation.signs 26 0xb1a5ba6363a0a64063a960a9b198a6976497a9747692607297819281827121807140a3749374a1749174a0748173807371437043) = box27136_15_gram117_run0 :=
  box27136_15_gram117_run0_eq

def box27136_15_gram117 : Tree 12 := .close 26 0xb1a5ba6363a0a64063a960a9b198a6976497a9747692607297819281827121807140a3749374a1749174a0748173807371437043
private theorem box27136_15_gram117_checked : box27136_15_gram117.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram117_run (by decide +kernel)

def box27136_15_gram115 : Tree 12 := .split 51 0xa6b363a063a960a9a69792766174a6b361b2769260729781927150412180637063a9b198a6976497b296927663946094a974a074b9a354a38173ba538043769254a1978192818271a041218071406497a3749374a17491749074847381738073714370437140 3 7 (146468632592116) box27136_15_gram116 box27136_15_gram117
private theorem box27136_15_gram115_checked : box27136_15_gram115.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram115_run box27136_15_gram115_left_eq box27136_15_gram115_right_eq box27136_15_gram116_checked box27136_15_gram117_checked

private def box27136_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram114_right.bind (run row27136Orientation.signs 32 0xa690a960a64060a96497a0749074a6b3ba5390629781ba516370764063a960a9b198a69764976394a094a974a1749174907481437692b98297819281847182712180a37491748173807371437043))).map Grid.toRows)
private def box27136_15_gram118_run0 : Option (Grid 12) := box27136_15_gram118_run0Rows.map Grid.ofRows
private theorem box27136_15_gram118_run0_eq : (box27136_15_gram114_right.bind (run row27136Orientation.signs 32 0xa690a960a64060a96497a0749074a6b3ba5390629781ba516370764063a960a9b198a69764976394a094a974a1749174907481437692b98297819281847182712180a37491748173807371437043)) = box27136_15_gram118_run0 := by decide +kernel

private def box27136_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram118_run0.bind (run row27136Orientation.signs 7 0xa690a960a64060a96497a0749074))).map Grid.toRows)
private def box27136_15_gram118_run32 : Option (Grid 12) := box27136_15_gram118_run32Rows.map Grid.ofRows
private theorem box27136_15_gram118_run32_eq : (box27136_15_gram118_run0.bind (run row27136Orientation.signs 7 0xa690a960a64060a96497a0749074)) = box27136_15_gram118_run32 := by decide +kernel

private theorem box27136_15_gram118_run : box27136_15_gram114_right.bind (run row27136Orientation.signs 39 0xa690a960a64060a96497a0749074a6b3ba5390629781ba516370764063a960a9b198a69764976394a094a974a1749174907481437692b98297819281847182712180a37491748173807371437043) = box27136_15_gram118_run32 :=
  run_from_eq row27136Orientation.signs 32 7 0xa690a960a64060a96497a0749074a6b3ba5390629781ba516370764063a960a9b198a69764976394a094a974a1749174907481437692b98297819281847182712180a37491748173807371437043 box27136_15_gram118_run0_eq (box27136_15_gram118_run32_eq)

def box27136_15_gram118 : Tree 12 := .close 39 0xa690a960a64060a96497a0749074a6b3ba5390629781ba516370764063a960a9b198a69764976394a094a974a1749174907481437692b98297819281847182712180a37491748173807371437043
private theorem box27136_15_gram118_checked : box27136_15_gram118.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram118_run (by decide +kernel)

def box27136_15_gram114 : Tree 12 := .split 1 0x8473 4 7 (-46275592514443) box27136_15_gram115 box27136_15_gram118
private theorem box27136_15_gram114_checked : box27136_15_gram114.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram113_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram114_run box27136_15_gram114_left_eq box27136_15_gram114_right_eq box27136_15_gram115_checked box27136_15_gram118_checked

private def box27136_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram113_right.bind (run row27136Orientation.signs 32 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a960a9a697649742979276a974a174a074a6b354a3ba53804376926072978192818271a04121806370714063946094a374a1749174907484738173807371437043))).map Grid.toRows)
private def box27136_15_gram119_run0 : Option (Grid 12) := box27136_15_gram119_run0Rows.map Grid.ofRows
private theorem box27136_15_gram119_run0_eq : (box27136_15_gram113_right.bind (run row27136Orientation.signs 32 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a960a9a697649742979276a974a174a074a6b354a3ba53804376926072978192818271a04121806370714063946094a374a1749174907484738173807371437043)) = box27136_15_gram119_run0 := by decide +kernel

private def box27136_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram119_run0.bind (run row27136Orientation.signs 32 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a9))).map Grid.toRows)
private def box27136_15_gram119_run32 : Option (Grid 12) := box27136_15_gram119_run32Rows.map Grid.ofRows
private theorem box27136_15_gram119_run32_eq : (box27136_15_gram119_run0.bind (run row27136Orientation.signs 32 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a9)) = box27136_15_gram119_run32 := by decide +kernel

private def box27136_15_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram119_run32.bind (run row27136Orientation.signs 2 0x60a4a074))).map Grid.toRows)
private def box27136_15_gram119_run64 : Option (Grid 12) := box27136_15_gram119_run64Rows.map Grid.ofRows
private theorem box27136_15_gram119_run64_eq : (box27136_15_gram119_run32.bind (run row27136Orientation.signs 2 0x60a4a074)) = box27136_15_gram119_run64 := by decide +kernel

private theorem box27136_15_gram119_run : box27136_15_gram113_right.bind (run row27136Orientation.signs 66 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a960a9a697649742979276a974a174a074a6b354a3ba53804376926072978192818271a04121806370714063946094a374a1749174907484738173807371437043) = box27136_15_gram119_run64 :=
  run_from_eq row27136Orientation.signs 32 34 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a960a9a697649742979276a974a174a074a6b354a3ba53804376926072978192818271a04121806370714063946094a374a1749174907484738173807371437043 box27136_15_gram119_run0_eq (run_from_eq row27136Orientation.signs 32 2 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a9 box27136_15_gram119_run32_eq (box27136_15_gram119_run64_eq))

def box27136_15_gram119 : Tree 12 := .close 66 0x60a4a074a6b3ba53607270627642534164a063a064904280a64063a960a9a697649742979276a974a6b3769260729062764254a197819271827163a042802180813063a960a9a697649742979276a974a174a074a6b354a3ba53804376926072978192818271a04121806370714063946094a374a1749174907484738173807371437043
private theorem box27136_15_gram119_checked : box27136_15_gram119.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram119_run (by decide +kernel)

def box27136_15_gram113 : Tree 12 := .split 8 0x769292769271a6747143769292717140 3 7 (149217772812000) box27136_15_gram114 box27136_15_gram119
private theorem box27136_15_gram113_checked : box27136_15_gram113.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram111_right = true :=
  Tree.checkToFrom_split_eq box27136_15_gram113_run box27136_15_gram113_left_eq box27136_15_gram113_right_eq box27136_15_gram114_checked box27136_15_gram119_checked

def box27136_15_gram111 : Tree 12 := .split 4 0x2180827380733270 4 7 (-49555436626611) box27136_15_gram112 box27136_15_gram113
private theorem box27136_15_gram111_checked : box27136_15_gram111.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram110_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram111_run box27136_15_gram111_left_eq box27136_15_gram111_right_eq box27136_15_gram112_checked box27136_15_gram113_checked

private def box27136_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_15_gram110_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_15_gram120_run0 : Option (Grid 12) := box27136_15_gram120_run0Rows.map Grid.ofRows
private theorem box27136_15_gram120_run0_eq : (box27136_15_gram110_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_15_gram120_run0 := by decide +kernel

private theorem box27136_15_gram120_run : box27136_15_gram110_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_15_gram120_run0 :=
  box27136_15_gram120_run0_eq

def box27136_15_gram120 : Tree 12 := .close 1 0x7043
private theorem box27136_15_gram120_checked : box27136_15_gram120.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram110_right = true :=
  Tree.checkToFrom_close_eq box27136_15_gram120_run (by decide +kernel)

def box27136_15_gram110 : Tree 12 := .split 6 0x60726497a194a97493747043 3 7 (154716053251767) box27136_15_gram111 box27136_15_gram120
theorem box27136_15_gram110_checked : box27136_15_gram110.checkToFrom row27136Orientation.signs (fun _ => false) box27136_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box27136_15_gram110_run box27136_15_gram110_left_eq box27136_15_gram110_right_eq box27136_15_gram111_checked box27136_15_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
