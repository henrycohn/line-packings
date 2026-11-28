module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

/-! # Gram checks for row 27136 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram79_right.bind (run row27136Orientation.signs 4 0x9043607293747043))).map Grid.toRows)
private def box27136_14_gram101_run0 : Option (Grid 12) := box27136_14_gram101_run0Rows.map Grid.ofRows
private theorem box27136_14_gram101_run0_eq : (box27136_14_gram79_right.bind (run row27136Orientation.signs 4 0x9043607293747043)) = box27136_14_gram101_run0 := by decide +kernel

private theorem box27136_14_gram101_run : box27136_14_gram79_right.bind (run row27136Orientation.signs 4 0x9043607293747043) = box27136_14_gram101_run0 :=
  box27136_14_gram101_run0_eq

private def box27136_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram101_run0 0 0 4 7 (-42194052715701) false).map Grid.toRows)
private def box27136_14_gram101_left : Option (Grid 12) := box27136_14_gram101_leftRows.map Grid.ofRows
private theorem box27136_14_gram101_left_eq : splitChild? row27136Orientation.signs box27136_14_gram101_run0 0 0 4 7 (-42194052715701) false = box27136_14_gram101_left := by decide +kernel

private def box27136_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram101_run0 0 0 4 7 (-42194052715701) true).map Grid.toRows)
private def box27136_14_gram101_right : Option (Grid 12) := box27136_14_gram101_rightRows.map Grid.ofRows
private theorem box27136_14_gram101_right_eq : splitChild? row27136Orientation.signs box27136_14_gram101_run0 0 0 4 7 (-42194052715701) true = box27136_14_gram101_right := by decide +kernel

private def box27136_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram101_left.bind (run row27136Orientation.signs 3 0x6072a9747043))).map Grid.toRows)
private def box27136_14_gram102_run0 : Option (Grid 12) := box27136_14_gram102_run0Rows.map Grid.ofRows
private theorem box27136_14_gram102_run0_eq : (box27136_14_gram101_left.bind (run row27136Orientation.signs 3 0x6072a9747043)) = box27136_14_gram102_run0 := by decide +kernel

private theorem box27136_14_gram102_run : box27136_14_gram101_left.bind (run row27136Orientation.signs 3 0x6072a9747043) = box27136_14_gram102_run0 :=
  box27136_14_gram102_run0_eq

private def box27136_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram102_run0 0 0 3 7 (154138202082558) false).map Grid.toRows)
private def box27136_14_gram102_left : Option (Grid 12) := box27136_14_gram102_leftRows.map Grid.ofRows
private theorem box27136_14_gram102_left_eq : splitChild? row27136Orientation.signs box27136_14_gram102_run0 0 0 3 7 (154138202082558) false = box27136_14_gram102_left := by decide +kernel

private def box27136_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram102_run0 0 0 3 7 (154138202082558) true).map Grid.toRows)
private def box27136_14_gram102_right : Option (Grid 12) := box27136_14_gram102_rightRows.map Grid.ofRows
private theorem box27136_14_gram102_right_eq : splitChild? row27136Orientation.signs box27136_14_gram102_run0 0 0 3 7 (154138202082558) true = box27136_14_gram102_right := by decide +kernel

private def box27136_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram102_left.bind (run row27136Orientation.signs 2 0x82733270))).map Grid.toRows)
private def box27136_14_gram103_run0 : Option (Grid 12) := box27136_14_gram103_run0Rows.map Grid.ofRows
private theorem box27136_14_gram103_run0_eq : (box27136_14_gram102_left.bind (run row27136Orientation.signs 2 0x82733270)) = box27136_14_gram103_run0 := by decide +kernel

private theorem box27136_14_gram103_run : box27136_14_gram102_left.bind (run row27136Orientation.signs 2 0x82733270) = box27136_14_gram103_run0 :=
  box27136_14_gram103_run0_eq

private def box27136_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram103_run0 0 0 4 7 (-48901897944196) false).map Grid.toRows)
private def box27136_14_gram103_left : Option (Grid 12) := box27136_14_gram103_leftRows.map Grid.ofRows
private theorem box27136_14_gram103_left_eq : splitChild? row27136Orientation.signs box27136_14_gram103_run0 0 0 4 7 (-48901897944196) false = box27136_14_gram103_left := by decide +kernel

private def box27136_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram103_run0 0 0 4 7 (-48901897944196) true).map Grid.toRows)
private def box27136_14_gram103_right : Option (Grid 12) := box27136_14_gram103_rightRows.map Grid.ofRows
private theorem box27136_14_gram103_right_eq : splitChild? row27136Orientation.signs box27136_14_gram103_run0 0 0 4 7 (-48901897944196) true = box27136_14_gram103_right := by decide +kernel

private def box27136_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram103_left.bind (run row27136Orientation.signs 32 0xb2969276a6b3b9a3769260729271637063a9a69763946094a974769260729781927121808130a074ba538043978171406497a094a974a3749374917490748473807371437043))).map Grid.toRows)
private def box27136_14_gram104_run0 : Option (Grid 12) := box27136_14_gram104_run0Rows.map Grid.ofRows
private theorem box27136_14_gram104_run0_eq : (box27136_14_gram103_left.bind (run row27136Orientation.signs 32 0xb2969276a6b3b9a3769260729271637063a9a69763946094a974769260729781927121808130a074ba538043978171406497a094a974a3749374917490748473807371437043)) = box27136_14_gram104_run0 := by decide +kernel

private def box27136_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram104_run0.bind (run row27136Orientation.signs 3 0xb2969276a6b3))).map Grid.toRows)
private def box27136_14_gram104_run32 : Option (Grid 12) := box27136_14_gram104_run32Rows.map Grid.ofRows
private theorem box27136_14_gram104_run32_eq : (box27136_14_gram104_run0.bind (run row27136Orientation.signs 3 0xb2969276a6b3)) = box27136_14_gram104_run32 := by decide +kernel

private theorem box27136_14_gram104_run : box27136_14_gram103_left.bind (run row27136Orientation.signs 35 0xb2969276a6b3b9a3769260729271637063a9a69763946094a974769260729781927121808130a074ba538043978171406497a094a974a3749374917490748473807371437043) = box27136_14_gram104_run32 :=
  run_from_eq row27136Orientation.signs 32 3 0xb2969276a6b3b9a3769260729271637063a9a69763946094a974769260729781927121808130a074ba538043978171406497a094a974a3749374917490748473807371437043 box27136_14_gram104_run0_eq (box27136_14_gram104_run32_eq)

private def box27136_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram104_run32 0 0 3 7 (148619080116563) false).map Grid.toRows)
private def box27136_14_gram104_left : Option (Grid 12) := box27136_14_gram104_leftRows.map Grid.ofRows
private theorem box27136_14_gram104_left_eq : splitChild? row27136Orientation.signs box27136_14_gram104_run32 0 0 3 7 (148619080116563) false = box27136_14_gram104_left := by decide +kernel

private def box27136_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram104_run32 0 0 3 7 (148619080116563) true).map Grid.toRows)
private def box27136_14_gram104_right : Option (Grid 12) := box27136_14_gram104_rightRows.map Grid.ofRows
private theorem box27136_14_gram104_right_eq : splitChild? row27136Orientation.signs box27136_14_gram104_run32 0 0 3 7 (148619080116563) true = box27136_14_gram104_right := by decide +kernel

private def box27136_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram104_left.bind (run row27136Orientation.signs 32 0xa960a6406497a07460727062762076a960a9a6979062a690762060a9a697a974a6b37692607290629781927163a02180813063a960a9a6979276a9748043769297819271218091748473817380737143))).map Grid.toRows)
private def box27136_14_gram105_run0 : Option (Grid 12) := box27136_14_gram105_run0Rows.map Grid.ofRows
private theorem box27136_14_gram105_run0_eq : (box27136_14_gram104_left.bind (run row27136Orientation.signs 32 0xa960a6406497a07460727062762076a960a9a6979062a690762060a9a697a974a6b37692607290629781927163a02180813063a960a9a6979276a9748043769297819271218091748473817380737143)) = box27136_14_gram105_run0 := by decide +kernel

private def box27136_14_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram105_run0.bind (run row27136Orientation.signs 8 0xa960a6406497a07460727062762076a9))).map Grid.toRows)
private def box27136_14_gram105_run32 : Option (Grid 12) := box27136_14_gram105_run32Rows.map Grid.ofRows
private theorem box27136_14_gram105_run32_eq : (box27136_14_gram105_run0.bind (run row27136Orientation.signs 8 0xa960a6406497a07460727062762076a9)) = box27136_14_gram105_run32 := by decide +kernel

private theorem box27136_14_gram105_run : box27136_14_gram104_left.bind (run row27136Orientation.signs 40 0xa960a6406497a07460727062762076a960a9a6979062a690762060a9a697a974a6b37692607290629781927163a02180813063a960a9a6979276a9748043769297819271218091748473817380737143) = box27136_14_gram105_run32 :=
  run_from_eq row27136Orientation.signs 32 8 0xa960a6406497a07460727062762076a960a9a6979062a690762060a9a697a974a6b37692607290629781927163a02180813063a960a9a6979276a9748043769297819271218091748473817380737143 box27136_14_gram105_run0_eq (box27136_14_gram105_run32_eq)

def box27136_14_gram105 : Tree 12 := .close 40 0xa960a6406497a07460727062762076a960a9a6979062a690762060a9a697a974a6b37692607290629781927163a02180813063a960a9a6979276a9748043769297819271218091748473817380737143
private theorem box27136_14_gram105_checked : box27136_14_gram105.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram104_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram105_run (by decide +kernel)

private def box27136_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram104_right.bind (run row27136Orientation.signs 16 0x42a7a297429792b6a2b3b9a3b2a3ba53978132707140a3749374817371437043))).map Grid.toRows)
private def box27136_14_gram106_run0 : Option (Grid 12) := box27136_14_gram106_run0Rows.map Grid.ofRows
private theorem box27136_14_gram106_run0_eq : (box27136_14_gram104_right.bind (run row27136Orientation.signs 16 0x42a7a297429792b6a2b3b9a3b2a3ba53978132707140a3749374817371437043)) = box27136_14_gram106_run0 := by decide +kernel

private theorem box27136_14_gram106_run : box27136_14_gram104_right.bind (run row27136Orientation.signs 16 0x42a7a297429792b6a2b3b9a3b2a3ba53978132707140a3749374817371437043) = box27136_14_gram106_run0 :=
  box27136_14_gram106_run0_eq

def box27136_14_gram106 : Tree 12 := .close 16 0x42a7a297429792b6a2b3b9a3b2a3ba53978132707140a3749374817371437043
private theorem box27136_14_gram106_checked : box27136_14_gram106.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram106_run (by decide +kernel)

def box27136_14_gram104 : Tree 12 := .split 35 0xb2969276a6b3b9a3769260729271637063a9a69763946094a974769260729781927121808130a074ba538043978171406497a094a974a3749374917490748473807371437043 3 7 (148619080116563) box27136_14_gram105 box27136_14_gram106
private theorem box27136_14_gram104_checked : box27136_14_gram104.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram104_run box27136_14_gram104_left_eq box27136_14_gram104_right_eq box27136_14_gram105_checked box27136_14_gram106_checked

private def box27136_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram103_right.bind (run row27136Orientation.signs 6 0x9276a194a974a67476927140))).map Grid.toRows)
private def box27136_14_gram107_run0 : Option (Grid 12) := box27136_14_gram107_run0Rows.map Grid.ofRows
private theorem box27136_14_gram107_run0_eq : (box27136_14_gram103_right.bind (run row27136Orientation.signs 6 0x9276a194a974a67476927140)) = box27136_14_gram107_run0 := by decide +kernel

private theorem box27136_14_gram107_run : box27136_14_gram103_right.bind (run row27136Orientation.signs 6 0x9276a194a974a67476927140) = box27136_14_gram107_run0 :=
  box27136_14_gram107_run0_eq

private def box27136_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram107_run0 0 0 3 7 (148619080116563) false).map Grid.toRows)
private def box27136_14_gram107_left : Option (Grid 12) := box27136_14_gram107_leftRows.map Grid.ofRows
private theorem box27136_14_gram107_left_eq : splitChild? row27136Orientation.signs box27136_14_gram107_run0 0 0 3 7 (148619080116563) false = box27136_14_gram107_left := by decide +kernel

private def box27136_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram107_run0 0 0 3 7 (148619080116563) true).map Grid.toRows)
private def box27136_14_gram107_right : Option (Grid 12) := box27136_14_gram107_rightRows.map Grid.ofRows
private theorem box27136_14_gram107_right_eq : splitChild? row27136Orientation.signs box27136_14_gram107_run0 0 0 3 7 (148619080116563) true = box27136_14_gram107_right := by decide +kernel

private def box27136_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram107_left.bind (run row27136Orientation.signs 4 0x4231428084738073))).map Grid.toRows)
private def box27136_14_gram108_run0 : Option (Grid 12) := box27136_14_gram108_run0Rows.map Grid.ofRows
private theorem box27136_14_gram108_run0_eq : (box27136_14_gram107_left.bind (run row27136Orientation.signs 4 0x4231428084738073)) = box27136_14_gram108_run0 := by decide +kernel

private theorem box27136_14_gram108_run : box27136_14_gram107_left.bind (run row27136Orientation.signs 4 0x4231428084738073) = box27136_14_gram108_run0 :=
  box27136_14_gram108_run0_eq

private def box27136_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram108_run0 0 0 4 7 (-45547975329949) false).map Grid.toRows)
private def box27136_14_gram108_left : Option (Grid 12) := box27136_14_gram108_leftRows.map Grid.ofRows
private theorem box27136_14_gram108_left_eq : splitChild? row27136Orientation.signs box27136_14_gram108_run0 0 0 4 7 (-45547975329949) false = box27136_14_gram108_left := by decide +kernel

private def box27136_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram108_run0 0 0 4 7 (-45547975329949) true).map Grid.toRows)
private def box27136_14_gram108_right : Option (Grid 12) := box27136_14_gram108_rightRows.map Grid.ofRows
private theorem box27136_14_gram108_right_eq : splitChild? row27136Orientation.signs box27136_14_gram108_run0 0 0 4 7 (-45547975329949) true = box27136_14_gram108_right := by decide +kernel

private def box27136_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram108_left.bind (run row27136Orientation.signs 32 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b381437692607254a19781928184718271218092766394a174a07454a38173ba537143804376929271a041218071406497a3749374a17491748473807371437043))).map Grid.toRows)
private def box27136_14_gram109_run0 : Option (Grid 12) := box27136_14_gram109_run0Rows.map Grid.ofRows
private theorem box27136_14_gram109_run0_eq : (box27136_14_gram108_left.bind (run row27136Orientation.signs 32 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b381437692607254a19781928184718271218092766394a174a07454a38173ba537143804376929271a041218071406497a3749374a17491748473807371437043)) = box27136_14_gram109_run0 := by decide +kernel

private def box27136_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram109_run0.bind (run row27136Orientation.signs 32 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b3))).map Grid.toRows)
private def box27136_14_gram109_run32 : Option (Grid 12) := box27136_14_gram109_run32Rows.map Grid.ofRows
private theorem box27136_14_gram109_run32_eq : (box27136_14_gram109_run0.bind (run row27136Orientation.signs 32 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b3)) = box27136_14_gram109_run32 := by decide +kernel

private def box27136_14_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram109_run32.bind (run row27136Orientation.signs 8 0xa960a940a640649790a6a974a0749074))).map Grid.toRows)
private def box27136_14_gram109_run64 : Option (Grid 12) := box27136_14_gram109_run64Rows.map Grid.ofRows
private theorem box27136_14_gram109_run64_eq : (box27136_14_gram109_run32.bind (run row27136Orientation.signs 8 0xa960a940a640649790a6a974a0749074)) = box27136_14_gram109_run64 := by decide +kernel

private theorem box27136_14_gram109_run : box27136_14_gram108_left.bind (run row27136Orientation.signs 72 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b381437692607254a19781928184718271218092766394a174a07454a38173ba537143804376929271a041218071406497a3749374a17491748473807371437043) = box27136_14_gram109_run64 :=
  run_from_eq row27136Orientation.signs 32 40 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b381437692607254a19781928184718271218092766394a174a07454a38173ba537143804376929271a041218071406497a3749374a17491748473807371437043 box27136_14_gram109_run0_eq (run_from_eq row27136Orientation.signs 32 8 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b3 box27136_14_gram109_run32_eq (box27136_14_gram109_run64_eq))

def box27136_14_gram109 : Tree 12 := .close 72 0xa960a940a640649790a6a974a0749074a6b3607270627642978164a063a04280a64060a9a697649742979276a974a6b3ba538143769290629781847192718271534163a063a960a9a6979276a974a6b381437692607254a19781928184718271218092766394a174a07454a38173ba537143804376929271a041218071406497a3749374a17491748473807371437043
private theorem box27136_14_gram109_checked : box27136_14_gram109.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram109_run (by decide +kernel)

private def box27136_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram108_right.bind (run row27136Orientation.signs 25 0xba63ba5363a0a690a64063a9a69764976394a974a07490747692a0729781928182712180a374a27491748173807371437043))).map Grid.toRows)
private def box27136_14_gram110_run0 : Option (Grid 12) := box27136_14_gram110_run0Rows.map Grid.ofRows
private theorem box27136_14_gram110_run0_eq : (box27136_14_gram108_right.bind (run row27136Orientation.signs 25 0xba63ba5363a0a690a64063a9a69764976394a974a07490747692a0729781928182712180a374a27491748173807371437043)) = box27136_14_gram110_run0 := by decide +kernel

private theorem box27136_14_gram110_run : box27136_14_gram108_right.bind (run row27136Orientation.signs 25 0xba63ba5363a0a690a64063a9a69764976394a974a07490747692a0729781928182712180a374a27491748173807371437043) = box27136_14_gram110_run0 :=
  box27136_14_gram110_run0_eq

def box27136_14_gram110 : Tree 12 := .close 25 0xba63ba5363a0a690a64063a9a69764976394a974a07490747692a0729781928182712180a374a27491748173807371437043
private theorem box27136_14_gram110_checked : box27136_14_gram110.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram110_run (by decide +kernel)

def box27136_14_gram108 : Tree 12 := .split 4 0x4231428084738073 4 7 (-45547975329949) box27136_14_gram109 box27136_14_gram110
private theorem box27136_14_gram108_checked : box27136_14_gram108.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram108_run box27136_14_gram108_left_eq box27136_14_gram108_right_eq box27136_14_gram109_checked box27136_14_gram110_checked

private def box27136_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram107_right.bind (run row27136Orientation.signs 32 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b381437692607290629781927121806370843063a960a9a6979276a974a074a6b3ba538143804376926072978192818271a0412180714084306394a3749374a174917484738173807371437043))).map Grid.toRows)
private def box27136_14_gram111_run0 : Option (Grid 12) := box27136_14_gram111_run0Rows.map Grid.ofRows
private theorem box27136_14_gram111_run0_eq : (box27136_14_gram107_right.bind (run row27136Orientation.signs 32 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b381437692607290629781927121806370843063a960a9a6979276a974a074a6b3ba538143804376926072978192818271a0412180714084306394a3749374a174917484738173807371437043)) = box27136_14_gram111_run0 := by decide +kernel

private def box27136_14_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram111_run0.bind (run row27136Orientation.signs 32 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b3814376926072906297819271))).map Grid.toRows)
private def box27136_14_gram111_run32 : Option (Grid 12) := box27136_14_gram111_run32Rows.map Grid.ofRows
private theorem box27136_14_gram111_run32_eq : (box27136_14_gram111_run0.bind (run row27136Orientation.signs 32 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b3814376926072906297819271)) = box27136_14_gram111_run32 := by decide +kernel

private def box27136_14_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram111_run32.bind (run row27136Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27136_14_gram111_run64 : Option (Grid 12) := box27136_14_gram111_run64Rows.map Grid.ofRows
private theorem box27136_14_gram111_run64_eq : (box27136_14_gram111_run32.bind (run row27136Orientation.signs 1 0x9064)) = box27136_14_gram111_run64 := by decide +kernel

private theorem box27136_14_gram111_run : box27136_14_gram107_right.bind (run row27136Orientation.signs 65 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b381437692607290629781927121806370843063a960a9a6979276a974a074a6b3ba538143804376926072978192818271a0412180714084306394a3749374a174917484738173807371437043) = box27136_14_gram111_run64 :=
  run_from_eq row27136Orientation.signs 32 33 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b381437692607290629781927121806370843063a960a9a6979276a974a074a6b3ba538143804376926072978192818271a0412180714084306394a3749374a174917484738173807371437043 box27136_14_gram111_run0_eq (run_from_eq row27136Orientation.signs 32 1 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b3814376926072906297819271 box27136_14_gram111_run32_eq (box27136_14_gram111_run64_eq))

def box27136_14_gram111 : Tree 12 := .close 65 0x90646072764264a0a69064904280a64060a9a697649742979276a974a6b37692607290629781927163a0762060a9a6979276a974a6b381437692607290629781927121806370843063a960a9a6979276a974a074a6b3ba538143804376926072978192818271a0412180714084306394a3749374a174917484738173807371437043
private theorem box27136_14_gram111_checked : box27136_14_gram111.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram111_run (by decide +kernel)

def box27136_14_gram107 : Tree 12 := .split 6 0x9276a194a974a67476927140 3 7 (148619080116563) box27136_14_gram108 box27136_14_gram111
private theorem box27136_14_gram107_checked : box27136_14_gram107.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram107_run box27136_14_gram107_left_eq box27136_14_gram107_right_eq box27136_14_gram108_checked box27136_14_gram111_checked

def box27136_14_gram103 : Tree 12 := .split 2 0x82733270 4 7 (-48901897944196) box27136_14_gram104 box27136_14_gram107
private theorem box27136_14_gram103_checked : box27136_14_gram103.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram103_run box27136_14_gram103_left_eq box27136_14_gram103_right_eq box27136_14_gram104_checked box27136_14_gram107_checked

private def box27136_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram102_right.bind (run row27136Orientation.signs 26 0x312032baa2972197b2969276a974a374b9a3ba537692978192818271218082708140714074307130a37491748473807371437043))).map Grid.toRows)
private def box27136_14_gram112_run0 : Option (Grid 12) := box27136_14_gram112_run0Rows.map Grid.ofRows
private theorem box27136_14_gram112_run0_eq : (box27136_14_gram102_right.bind (run row27136Orientation.signs 26 0x312032baa2972197b2969276a974a374b9a3ba537692978192818271218082708140714074307130a37491748473807371437043)) = box27136_14_gram112_run0 := by decide +kernel

private theorem box27136_14_gram112_run : box27136_14_gram102_right.bind (run row27136Orientation.signs 26 0x312032baa2972197b2969276a974a374b9a3ba537692978192818271218082708140714074307130a37491748473807371437043) = box27136_14_gram112_run0 :=
  box27136_14_gram112_run0_eq

def box27136_14_gram112 : Tree 12 := .close 26 0x312032baa2972197b2969276a974a374b9a3ba537692978192818271218082708140714074307130a37491748473807371437043
private theorem box27136_14_gram112_checked : box27136_14_gram112.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram112_run (by decide +kernel)

def box27136_14_gram102 : Tree 12 := .split 3 0x6072a9747043 3 7 (154138202082558) box27136_14_gram103 box27136_14_gram112
private theorem box27136_14_gram102_checked : box27136_14_gram102.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram102_run box27136_14_gram102_left_eq box27136_14_gram102_right_eq box27136_14_gram103_checked box27136_14_gram112_checked

private theorem box27136_14_gram113_run : box27136_14_gram101_right.bind (run row27136Orientation.signs 0 0x0) = box27136_14_gram101_right :=
  run_from_zero row27136Orientation.signs 0 box27136_14_gram101_right

private def box27136_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram101_right 0 0 3 7 (154138202082558) false).map Grid.toRows)
private def box27136_14_gram113_left : Option (Grid 12) := box27136_14_gram113_leftRows.map Grid.ofRows
private theorem box27136_14_gram113_left_eq : splitChild? row27136Orientation.signs box27136_14_gram101_right 0 0 3 7 (154138202082558) false = box27136_14_gram113_left := by decide +kernel

private def box27136_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram101_right 0 0 3 7 (154138202082558) true).map Grid.toRows)
private def box27136_14_gram113_right : Option (Grid 12) := box27136_14_gram113_rightRows.map Grid.ofRows
private theorem box27136_14_gram113_right_eq : splitChild? row27136Orientation.signs box27136_14_gram101_right 0 0 3 7 (154138202082558) true = box27136_14_gram113_right := by decide +kernel

private def box27136_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram113_left.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_14_gram114_run0 : Option (Grid 12) := box27136_14_gram114_run0Rows.map Grid.ofRows
private theorem box27136_14_gram114_run0_eq : (box27136_14_gram113_left.bind (run row27136Orientation.signs 1 0x8473)) = box27136_14_gram114_run0 := by decide +kernel

private theorem box27136_14_gram114_run : box27136_14_gram113_left.bind (run row27136Orientation.signs 1 0x8473) = box27136_14_gram114_run0 :=
  box27136_14_gram114_run0_eq

private def box27136_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram114_run0 0 0 4 7 (-35486207487206) false).map Grid.toRows)
private def box27136_14_gram114_left : Option (Grid 12) := box27136_14_gram114_leftRows.map Grid.ofRows
private theorem box27136_14_gram114_left_eq : splitChild? row27136Orientation.signs box27136_14_gram114_run0 0 0 4 7 (-35486207487206) false = box27136_14_gram114_left := by decide +kernel

private def box27136_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram114_run0 0 0 4 7 (-35486207487206) true).map Grid.toRows)
private def box27136_14_gram114_right : Option (Grid 12) := box27136_14_gram114_rightRows.map Grid.ofRows
private theorem box27136_14_gram114_right_eq : splitChild? row27136Orientation.signs box27136_14_gram114_run0 0 0 4 7 (-35486207487206) true = box27136_14_gram114_right := by decide +kernel

private def box27136_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram114_left.bind (run row27136Orientation.signs 5 0x80436072714084737043))).map Grid.toRows)
private def box27136_14_gram115_run0 : Option (Grid 12) := box27136_14_gram115_run0Rows.map Grid.ofRows
private theorem box27136_14_gram115_run0_eq : (box27136_14_gram114_left.bind (run row27136Orientation.signs 5 0x80436072714084737043)) = box27136_14_gram115_run0 := by decide +kernel

private theorem box27136_14_gram115_run : box27136_14_gram114_left.bind (run row27136Orientation.signs 5 0x80436072714084737043) = box27136_14_gram115_run0 :=
  box27136_14_gram115_run0_eq

private def box27136_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram115_run0 0 0 3 7 (148619080116563) false).map Grid.toRows)
private def box27136_14_gram115_left : Option (Grid 12) := box27136_14_gram115_leftRows.map Grid.ofRows
private theorem box27136_14_gram115_left_eq : splitChild? row27136Orientation.signs box27136_14_gram115_run0 0 0 3 7 (148619080116563) false = box27136_14_gram115_left := by decide +kernel

private def box27136_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram115_run0 0 0 3 7 (148619080116563) true).map Grid.toRows)
private def box27136_14_gram115_right : Option (Grid 12) := box27136_14_gram115_rightRows.map Grid.ofRows
private theorem box27136_14_gram115_right_eq : splitChild? row27136Orientation.signs box27136_14_gram115_run0 0 0 3 7 (148619080116563) true = box27136_14_gram115_right := by decide +kernel

private def box27136_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram115_left.bind (run row27136Orientation.signs 32 0x604242818271849064902180642060a9a6976497429792768094a9749074a6b3ba53814380437692a6726472a07290628291978192818271ba5121806370b19892766394a194a9749374a274917460748473814376926492b98297819281847182714271218082708140843091748473807371437043))).map Grid.toRows)
private def box27136_14_gram116_run0 : Option (Grid 12) := box27136_14_gram116_run0Rows.map Grid.ofRows
private theorem box27136_14_gram116_run0_eq : (box27136_14_gram115_left.bind (run row27136Orientation.signs 32 0x604242818271849064902180642060a9a6976497429792768094a9749074a6b3ba53814380437692a6726472a07290628291978192818271ba5121806370b19892766394a194a9749374a274917460748473814376926492b98297819281847182714271218082708140843091748473807371437043)) = box27136_14_gram116_run0 := by decide +kernel

private def box27136_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram116_run0.bind (run row27136Orientation.signs 27 0x604242818271849064902180642060a9a6976497429792768094a9749074a6b3ba53814380437692a6726472a0729062829197819281))).map Grid.toRows)
private def box27136_14_gram116_run32 : Option (Grid 12) := box27136_14_gram116_run32Rows.map Grid.ofRows
private theorem box27136_14_gram116_run32_eq : (box27136_14_gram116_run0.bind (run row27136Orientation.signs 27 0x604242818271849064902180642060a9a6976497429792768094a9749074a6b3ba53814380437692a6726472a0729062829197819281)) = box27136_14_gram116_run32 := by decide +kernel

private theorem box27136_14_gram116_run : box27136_14_gram115_left.bind (run row27136Orientation.signs 59 0x604242818271849064902180642060a9a6976497429792768094a9749074a6b3ba53814380437692a6726472a07290628291978192818271ba5121806370b19892766394a194a9749374a274917460748473814376926492b98297819281847182714271218082708140843091748473807371437043) = box27136_14_gram116_run32 :=
  run_from_eq row27136Orientation.signs 32 27 0x604242818271849064902180642060a9a6976497429792768094a9749074a6b3ba53814380437692a6726472a07290628291978192818271ba5121806370b19892766394a194a9749374a274917460748473814376926492b98297819281847182714271218082708140843091748473807371437043 box27136_14_gram116_run0_eq (box27136_14_gram116_run32_eq)

def box27136_14_gram116 : Tree 12 := .close 59 0x604242818271849064902180642060a9a6976497429792768094a9749074a6b3ba53814380437692a6726472a07290628291978192818271ba5121806370b19892766394a194a9749374a274917460748473814376926492b98297819281847182714271218082708140843091748473807371437043
private theorem box27136_14_gram116_checked : box27136_14_gram116.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram116_run (by decide +kernel)

private def box27136_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram115_right.bind (run row27136Orientation.signs 32 0x6497927660748143769297819281847182716497927681437692978192818471827192768143769297819281847182719276639481437692928184718271218081437143804360728271218071408430917484738273807371437043))).map Grid.toRows)
private def box27136_14_gram117_run0 : Option (Grid 12) := box27136_14_gram117_run0Rows.map Grid.ofRows
private theorem box27136_14_gram117_run0_eq : (box27136_14_gram115_right.bind (run row27136Orientation.signs 32 0x6497927660748143769297819281847182716497927681437692978192818471827192768143769297819281847182719276639481437692928184718271218081437143804360728271218071408430917484738273807371437043)) = box27136_14_gram117_run0 := by decide +kernel

private def box27136_14_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram117_run0.bind (run row27136Orientation.signs 14 0x64979276607481437692978192818471827164979276814376929781))).map Grid.toRows)
private def box27136_14_gram117_run32 : Option (Grid 12) := box27136_14_gram117_run32Rows.map Grid.ofRows
private theorem box27136_14_gram117_run32_eq : (box27136_14_gram117_run0.bind (run row27136Orientation.signs 14 0x64979276607481437692978192818471827164979276814376929781)) = box27136_14_gram117_run32 := by decide +kernel

private theorem box27136_14_gram117_run : box27136_14_gram115_right.bind (run row27136Orientation.signs 46 0x6497927660748143769297819281847182716497927681437692978192818471827192768143769297819281847182719276639481437692928184718271218081437143804360728271218071408430917484738273807371437043) = box27136_14_gram117_run32 :=
  run_from_eq row27136Orientation.signs 32 14 0x6497927660748143769297819281847182716497927681437692978192818471827192768143769297819281847182719276639481437692928184718271218081437143804360728271218071408430917484738273807371437043 box27136_14_gram117_run0_eq (box27136_14_gram117_run32_eq)

private def box27136_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram117_run32 0 0 4 7 (-38840130101454) false).map Grid.toRows)
private def box27136_14_gram117_left : Option (Grid 12) := box27136_14_gram117_leftRows.map Grid.ofRows
private theorem box27136_14_gram117_left_eq : splitChild? row27136Orientation.signs box27136_14_gram117_run32 0 0 4 7 (-38840130101454) false = box27136_14_gram117_left := by decide +kernel

private def box27136_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram117_run32 0 0 4 7 (-38840130101454) true).map Grid.toRows)
private def box27136_14_gram117_right : Option (Grid 12) := box27136_14_gram117_rightRows.map Grid.ofRows
private theorem box27136_14_gram117_right_eq : splitChild? row27136Orientation.signs box27136_14_gram117_run32 0 0 4 7 (-38840130101454) true = box27136_14_gram117_right := by decide +kernel

private def box27136_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram117_left.bind (run row27136Orientation.signs 32 0x60a4a694a074a6b3a0726072706264907640634060a9a69764977094a974a2749074a6b36472607290627642978192818271428021806370764063a9a697649742979276a094a9746074ba53814380437692607290629781928184718271a374847371437043))).map Grid.toRows)
private def box27136_14_gram118_run0 : Option (Grid 12) := box27136_14_gram118_run0Rows.map Grid.ofRows
private theorem box27136_14_gram118_run0_eq : (box27136_14_gram117_left.bind (run row27136Orientation.signs 32 0x60a4a694a074a6b3a0726072706264907640634060a9a69764977094a974a2749074a6b36472607290627642978192818271428021806370764063a9a697649742979276a094a9746074ba53814380437692607290629781928184718271a374847371437043)) = box27136_14_gram118_run0 := by decide +kernel

private def box27136_14_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram118_run0.bind (run row27136Orientation.signs 19 0x60a4a694a074a6b3a0726072706264907640634060a9a69764977094a974a2749074a6b36472))).map Grid.toRows)
private def box27136_14_gram118_run32 : Option (Grid 12) := box27136_14_gram118_run32Rows.map Grid.ofRows
private theorem box27136_14_gram118_run32_eq : (box27136_14_gram118_run0.bind (run row27136Orientation.signs 19 0x60a4a694a074a6b3a0726072706264907640634060a9a69764977094a974a2749074a6b36472)) = box27136_14_gram118_run32 := by decide +kernel

private theorem box27136_14_gram118_run : box27136_14_gram117_left.bind (run row27136Orientation.signs 51 0x60a4a694a074a6b3a0726072706264907640634060a9a69764977094a974a2749074a6b36472607290627642978192818271428021806370764063a9a697649742979276a094a9746074ba53814380437692607290629781928184718271a374847371437043) = box27136_14_gram118_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0x60a4a694a074a6b3a0726072706264907640634060a9a69764977094a974a2749074a6b36472607290627642978192818271428021806370764063a9a697649742979276a094a9746074ba53814380437692607290629781928184718271a374847371437043 box27136_14_gram118_run0_eq (box27136_14_gram118_run32_eq)

def box27136_14_gram118 : Tree 12 := .close 51 0x60a4a694a074a6b3a0726072706264907640634060a9a69764977094a974a2749074a6b36472607290627642978192818271428021806370764063a9a697649742979276a094a9746074ba53814380437692607290629781928184718271a374847371437043
private theorem box27136_14_gram118_checked : box27136_14_gram118.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram118_run (by decide +kernel)

private def box27136_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram117_right.bind (run row27136Orientation.signs 30 0x607470647692709260926472976292819081827142716490218076408130649792768094908491746074847380737143704376929062978192818271))).map Grid.toRows)
private def box27136_14_gram119_run0 : Option (Grid 12) := box27136_14_gram119_run0Rows.map Grid.ofRows
private theorem box27136_14_gram119_run0_eq : (box27136_14_gram117_right.bind (run row27136Orientation.signs 30 0x607470647692709260926472976292819081827142716490218076408130649792768094908491746074847380737143704376929062978192818271)) = box27136_14_gram119_run0 := by decide +kernel

private theorem box27136_14_gram119_run : box27136_14_gram117_right.bind (run row27136Orientation.signs 30 0x607470647692709260926472976292819081827142716490218076408130649792768094908491746074847380737143704376929062978192818271) = box27136_14_gram119_run0 :=
  box27136_14_gram119_run0_eq

def box27136_14_gram119 : Tree 12 := .close 30 0x607470647692709260926472976292819081827142716490218076408130649792768094908491746074847380737143704376929062978192818271
private theorem box27136_14_gram119_checked : box27136_14_gram119.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram119_run (by decide +kernel)

def box27136_14_gram117 : Tree 12 := .split 46 0x6497927660748143769297819281847182716497927681437692978192818471827192768143769297819281847182719276639481437692928184718271218081437143804360728271218071408430917484738273807371437043 4 7 (-38840130101454) box27136_14_gram118 box27136_14_gram119
private theorem box27136_14_gram117_checked : box27136_14_gram117.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram115_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram117_run box27136_14_gram117_left_eq box27136_14_gram117_right_eq box27136_14_gram118_checked box27136_14_gram119_checked

def box27136_14_gram115 : Tree 12 := .split 5 0x80436072714084737043 3 7 (148619080116563) box27136_14_gram116 box27136_14_gram117
private theorem box27136_14_gram115_checked : box27136_14_gram115.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram115_run box27136_14_gram115_left_eq box27136_14_gram115_right_eq box27136_14_gram116_checked box27136_14_gram117_checked

private def box27136_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram114_right.bind (run row27136Orientation.signs 32 0x732032877094708290628291978192818271218060979276917490746074769282919781928182712180649792769174814380437692978192818271218091748473814384718271218082738073714370437140))).map Grid.toRows)
private def box27136_14_gram120_run0 : Option (Grid 12) := box27136_14_gram120_run0Rows.map Grid.ofRows
private theorem box27136_14_gram120_run0_eq : (box27136_14_gram114_right.bind (run row27136Orientation.signs 32 0x732032877094708290628291978192818271218060979276917490746074769282919781928182712180649792769174814380437692978192818271218091748473814384718271218082738073714370437140)) = box27136_14_gram120_run0 := by decide +kernel

private def box27136_14_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram120_run0.bind (run row27136Orientation.signs 10 0x7320328770947082906282919781928182712180))).map Grid.toRows)
private def box27136_14_gram120_run32 : Option (Grid 12) := box27136_14_gram120_run32Rows.map Grid.ofRows
private theorem box27136_14_gram120_run32_eq : (box27136_14_gram120_run0.bind (run row27136Orientation.signs 10 0x7320328770947082906282919781928182712180)) = box27136_14_gram120_run32 := by decide +kernel

private theorem box27136_14_gram120_run : box27136_14_gram114_right.bind (run row27136Orientation.signs 42 0x732032877094708290628291978192818271218060979276917490746074769282919781928182712180649792769174814380437692978192818271218091748473814384718271218082738073714370437140) = box27136_14_gram120_run32 :=
  run_from_eq row27136Orientation.signs 32 10 0x732032877094708290628291978192818271218060979276917490746074769282919781928182712180649792769174814380437692978192818271218091748473814384718271218082738073714370437140 box27136_14_gram120_run0_eq (box27136_14_gram120_run32_eq)

def box27136_14_gram120 : Tree 12 := .close 42 0x732032877094708290628291978192818271218060979276917490746074769282919781928182712180649792769174814380437692978192818271218091748473814384718271218082738073714370437140
private theorem box27136_14_gram120_checked : box27136_14_gram120.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram120_run (by decide +kernel)

def box27136_14_gram114 : Tree 12 := .split 1 0x8473 4 7 (-35486207487206) box27136_14_gram115 box27136_14_gram120
private theorem box27136_14_gram114_checked : box27136_14_gram114.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram114_run box27136_14_gram114_left_eq box27136_14_gram114_right_eq box27136_14_gram115_checked box27136_14_gram120_checked

private def box27136_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram113_right.bind (run row27136Orientation.signs 5 0x60722180827380737043))).map Grid.toRows)
private def box27136_14_gram121_run0 : Option (Grid 12) := box27136_14_gram121_run0Rows.map Grid.ofRows
private theorem box27136_14_gram121_run0_eq : (box27136_14_gram113_right.bind (run row27136Orientation.signs 5 0x60722180827380737043)) = box27136_14_gram121_run0 := by decide +kernel

private theorem box27136_14_gram121_run : box27136_14_gram113_right.bind (run row27136Orientation.signs 5 0x60722180827380737043) = box27136_14_gram121_run0 :=
  box27136_14_gram121_run0_eq

private def box27136_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram121_run0 0 0 4 7 (-35486207487206) false).map Grid.toRows)
private def box27136_14_gram121_left : Option (Grid 12) := box27136_14_gram121_leftRows.map Grid.ofRows
private theorem box27136_14_gram121_left_eq : splitChild? row27136Orientation.signs box27136_14_gram121_run0 0 0 4 7 (-35486207487206) false = box27136_14_gram121_left := by decide +kernel

private def box27136_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram121_run0 0 0 4 7 (-35486207487206) true).map Grid.toRows)
private def box27136_14_gram121_right : Option (Grid 12) := box27136_14_gram121_rightRows.map Grid.ofRows
private theorem box27136_14_gram121_right_eq : splitChild? row27136Orientation.signs box27136_14_gram121_run0 0 0 4 7 (-35486207487206) true = box27136_14_gram121_right := by decide +kernel

private def box27136_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram121_left.bind (run row27136Orientation.signs 32 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280637064979276639481437692978192718271218084309276ba538143804376926372978184719271218032707140a37493749174847380737143704382717140))).map Grid.toRows)
private def box27136_14_gram122_run0 : Option (Grid 12) := box27136_14_gram122_run0Rows.map Grid.ofRows
private theorem box27136_14_gram122_run0_eq : (box27136_14_gram121_left.bind (run row27136Orientation.signs 32 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280637064979276639481437692978192718271218084309276ba538143804376926372978184719271218032707140a37493749174847380737143704382717140)) = box27136_14_gram122_run0 := by decide +kernel

private def box27136_14_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram122_run0.bind (run row27136Orientation.signs 32 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280))).map Grid.toRows)
private def box27136_14_gram122_run32 : Option (Grid 12) := box27136_14_gram122_run32Rows.map Grid.ofRows
private theorem box27136_14_gram122_run32_eq : (box27136_14_gram122_run0.bind (run row27136Orientation.signs 32 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280)) = box27136_14_gram122_run32 := by decide +kernel

private def box27136_14_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram122_run32.bind (run row27136Orientation.signs 30 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b381438043647260729062))).map Grid.toRows)
private def box27136_14_gram122_run64 : Option (Grid 12) := box27136_14_gram122_run64Rows.map Grid.ofRows
private theorem box27136_14_gram122_run64_eq : (box27136_14_gram122_run32.bind (run row27136Orientation.signs 30 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b381438043647260729062)) = box27136_14_gram122_run64 := by decide +kernel

private theorem box27136_14_gram122_run : box27136_14_gram121_left.bind (run row27136Orientation.signs 94 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280637064979276639481437692978192718271218084309276ba538143804376926372978184719271218032707140a37493749174847380737143704382717140) = box27136_14_gram122_run64 :=
  run_from_eq row27136Orientation.signs 32 62 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280637064979276639481437692978192718271218084309276ba538143804376926372978184719271218032707140a37493749174847380737143704382717140 box27136_14_gram122_run0_eq (run_from_eq row27136Orientation.signs 32 30 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280 box27136_14_gram122_run32_eq (box27136_14_gram122_run64_eq))

def box27136_14_gram122 : Tree 12 := .close 94 0x2096927676a4a694a97490746074a6b364726072906270629781927164904280218076406340914063a99276a6946074a6b3814380436472607290629781847192718490649042807640914063a9a69764979276a9746074647260729062978192718271764064979276607481437692647260729781847192714280637064979276639481437692978192718271218084309276ba538143804376926372978184719271218032707140a37493749174847380737143704382717140
private theorem box27136_14_gram122_checked : box27136_14_gram122.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram122_run (by decide +kernel)

private def box27136_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram121_right.bind (run row27136Orientation.signs 7 0x9276769292719781714382717140))).map Grid.toRows)
private def box27136_14_gram123_run0 : Option (Grid 12) := box27136_14_gram123_run0Rows.map Grid.ofRows
private theorem box27136_14_gram123_run0_eq : (box27136_14_gram121_right.bind (run row27136Orientation.signs 7 0x9276769292719781714382717140)) = box27136_14_gram123_run0 := by decide +kernel

private theorem box27136_14_gram123_run : box27136_14_gram121_right.bind (run row27136Orientation.signs 7 0x9276769292719781714382717140) = box27136_14_gram123_run0 :=
  box27136_14_gram123_run0_eq

private def box27136_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram123_run0 0 0 3 7 (159657324048553) false).map Grid.toRows)
private def box27136_14_gram123_left : Option (Grid 12) := box27136_14_gram123_leftRows.map Grid.ofRows
private theorem box27136_14_gram123_left_eq : splitChild? row27136Orientation.signs box27136_14_gram123_run0 0 0 3 7 (159657324048553) false = box27136_14_gram123_left := by decide +kernel

private def box27136_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram123_run0 0 0 3 7 (159657324048553) true).map Grid.toRows)
private def box27136_14_gram123_right : Option (Grid 12) := box27136_14_gram123_rightRows.map Grid.ofRows
private theorem box27136_14_gram123_right_eq : splitChild? row27136Orientation.signs box27136_14_gram123_run0 0 0 3 7 (159657324048553) true = box27136_14_gram123_right := by decide +kernel

private def box27136_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram123_left.bind (run row27136Orientation.signs 32 0x2096927690746074647260729062706297819281827176409140714064979276709491746074906297819281649076406497927691749074607481436472906297819281847182714280764064979276607481437692978192818471827121806497927681438043769297819281847182712180917484738173807371437043))).map Grid.toRows)
private def box27136_14_gram124_run0 : Option (Grid 12) := box27136_14_gram124_run0Rows.map Grid.ofRows
private theorem box27136_14_gram124_run0_eq : (box27136_14_gram123_left.bind (run row27136Orientation.signs 32 0x2096927690746074647260729062706297819281827176409140714064979276709491746074906297819281649076406497927691749074607481436472906297819281847182714280764064979276607481437692978192818471827121806497927681438043769297819281847182712180917484738173807371437043)) = box27136_14_gram124_run0 := by decide +kernel

private def box27136_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram124_run0.bind (run row27136Orientation.signs 32 0x20969276907460746472607290627062978192818271764091407140649792767094917460749062978192816490764064979276917490746074814364729062))).map Grid.toRows)
private def box27136_14_gram124_run32 : Option (Grid 12) := box27136_14_gram124_run32Rows.map Grid.ofRows
private theorem box27136_14_gram124_run32_eq : (box27136_14_gram124_run0.bind (run row27136Orientation.signs 32 0x20969276907460746472607290627062978192818271764091407140649792767094917460749062978192816490764064979276917490746074814364729062)) = box27136_14_gram124_run32 := by decide +kernel

private theorem box27136_14_gram124_run : box27136_14_gram123_left.bind (run row27136Orientation.signs 64 0x2096927690746074647260729062706297819281827176409140714064979276709491746074906297819281649076406497927691749074607481436472906297819281847182714280764064979276607481437692978192818471827121806497927681438043769297819281847182712180917484738173807371437043) = box27136_14_gram124_run32 :=
  run_from_eq row27136Orientation.signs 32 32 0x2096927690746074647260729062706297819281827176409140714064979276709491746074906297819281649076406497927691749074607481436472906297819281847182714280764064979276607481437692978192818471827121806497927681438043769297819281847182712180917484738173807371437043 box27136_14_gram124_run0_eq (box27136_14_gram124_run32_eq)

def box27136_14_gram124 : Tree 12 := .close 64 0x2096927690746074647260729062706297819281827176409140714064979276709491746074906297819281649076406497927691749074607481436472906297819281847182714280764064979276607481437692978192818471827121806497927681438043769297819281847182712180917484738173807371437043
private theorem box27136_14_gram124_checked : box27136_14_gram124.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram123_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram124_run (by decide +kernel)

private def box27136_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram123_right.bind (run row27136Orientation.signs 32 0x609260727042764064974297927660949074647260729781928182714280764064978143804376926072978192818271218071408430917484738173807371437043))).map Grid.toRows)
private def box27136_14_gram125_run0 : Option (Grid 12) := box27136_14_gram125_run0Rows.map Grid.ofRows
private theorem box27136_14_gram125_run0_eq : (box27136_14_gram123_right.bind (run row27136Orientation.signs 32 0x609260727042764064974297927660949074647260729781928182714280764064978143804376926072978192818271218071408430917484738173807371437043)) = box27136_14_gram125_run0 := by decide +kernel

private def box27136_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram125_run0.bind (run row27136Orientation.signs 1 0x6092))).map Grid.toRows)
private def box27136_14_gram125_run32 : Option (Grid 12) := box27136_14_gram125_run32Rows.map Grid.ofRows
private theorem box27136_14_gram125_run32_eq : (box27136_14_gram125_run0.bind (run row27136Orientation.signs 1 0x6092)) = box27136_14_gram125_run32 := by decide +kernel

private theorem box27136_14_gram125_run : box27136_14_gram123_right.bind (run row27136Orientation.signs 33 0x609260727042764064974297927660949074647260729781928182714280764064978143804376926072978192818271218071408430917484738173807371437043) = box27136_14_gram125_run32 :=
  run_from_eq row27136Orientation.signs 32 1 0x609260727042764064974297927660949074647260729781928182714280764064978143804376926072978192818271218071408430917484738173807371437043 box27136_14_gram125_run0_eq (box27136_14_gram125_run32_eq)

def box27136_14_gram125 : Tree 12 := .close 33 0x609260727042764064974297927660949074647260729781928182714280764064978143804376926072978192818271218071408430917484738173807371437043
private theorem box27136_14_gram125_checked : box27136_14_gram125.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram123_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram125_run (by decide +kernel)

def box27136_14_gram123 : Tree 12 := .split 7 0x9276769292719781714382717140 3 7 (159657324048553) box27136_14_gram124 box27136_14_gram125
private theorem box27136_14_gram123_checked : box27136_14_gram123.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram121_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram123_run box27136_14_gram123_left_eq box27136_14_gram123_right_eq box27136_14_gram124_checked box27136_14_gram125_checked

def box27136_14_gram121 : Tree 12 := .split 5 0x60722180827380737043 4 7 (-35486207487206) box27136_14_gram122 box27136_14_gram123
private theorem box27136_14_gram121_checked : box27136_14_gram121.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram113_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram121_run box27136_14_gram121_left_eq box27136_14_gram121_right_eq box27136_14_gram122_checked box27136_14_gram123_checked

def box27136_14_gram113 : Tree 12 := .split 0 0x0 3 7 (154138202082558) box27136_14_gram114 box27136_14_gram121
private theorem box27136_14_gram113_checked : box27136_14_gram113.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram113_run box27136_14_gram113_left_eq box27136_14_gram113_right_eq box27136_14_gram114_checked box27136_14_gram121_checked

def box27136_14_gram101 : Tree 12 := .split 4 0x9043607293747043 4 7 (-42194052715701) box27136_14_gram102 box27136_14_gram113
theorem box27136_14_gram101_checked : box27136_14_gram101.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box27136_14_gram101_run box27136_14_gram101_left_eq box27136_14_gram101_right_eq box27136_14_gram102_checked box27136_14_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
