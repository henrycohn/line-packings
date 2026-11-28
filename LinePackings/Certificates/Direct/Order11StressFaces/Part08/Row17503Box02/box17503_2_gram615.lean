module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram567_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a8a0818431))).map Grid.toRows)
private def box17503_2_gram615_run0 : Option (Grid 11) := box17503_2_gram615_run0Rows.map Grid.ofRows
private theorem box17503_2_gram615_run0_eq : (box17503_2_gram567_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a8a0818431)) = box17503_2_gram615_run0 := by decide +kernel

private theorem box17503_2_gram615_run : box17503_2_gram567_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a8a0818431) = box17503_2_gram615_run0 :=
  box17503_2_gram615_run0_eq

private def box17503_2_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram615_run0 0 0 1 10 (169684363381540) false).map Grid.toRows)
private def box17503_2_gram615_left : Option (Grid 11) := box17503_2_gram615_leftRows.map Grid.ofRows
private theorem box17503_2_gram615_left_eq : splitChild? row17503Orientation.signs box17503_2_gram615_run0 0 0 1 10 (169684363381540) false = box17503_2_gram615_left := by decide +kernel

private def box17503_2_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram615_run0 0 0 1 10 (169684363381540) true).map Grid.toRows)
private def box17503_2_gram615_right : Option (Grid 11) := box17503_2_gram615_rightRows.map Grid.ofRows
private theorem box17503_2_gram615_right_eq : splitChild? row17503Orientation.signs box17503_2_gram615_run0 0 0 1 10 (169684363381540) true = box17503_2_gram615_right := by decide +kernel

private def box17503_2_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram615_left.bind (run row17503Orientation.signs 2 0x40a1a371))).map Grid.toRows)
private def box17503_2_gram616_run0 : Option (Grid 11) := box17503_2_gram616_run0Rows.map Grid.ofRows
private theorem box17503_2_gram616_run0_eq : (box17503_2_gram615_left.bind (run row17503Orientation.signs 2 0x40a1a371)) = box17503_2_gram616_run0 := by decide +kernel

private theorem box17503_2_gram616_run : box17503_2_gram615_left.bind (run row17503Orientation.signs 2 0x40a1a371) = box17503_2_gram616_run0 :=
  box17503_2_gram616_run0_eq

private def box17503_2_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram616_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram616_left : Option (Grid 11) := box17503_2_gram616_leftRows.map Grid.ofRows
private theorem box17503_2_gram616_left_eq : splitChild? row17503Orientation.signs box17503_2_gram616_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram616_left := by decide +kernel

private def box17503_2_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram616_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram616_right : Option (Grid 11) := box17503_2_gram616_rightRows.map Grid.ofRows
private theorem box17503_2_gram616_right_eq : splitChild? row17503Orientation.signs box17503_2_gram616_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram616_right := by decide +kernel

private def box17503_2_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram616_left.bind (run row17503Orientation.signs 8 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a94164a981a953a891a8a28591a487a1a981))).map Grid.toRows)
private def box17503_2_gram617_run0 : Option (Grid 11) := box17503_2_gram617_run0Rows.map Grid.ofRows
private theorem box17503_2_gram617_run0_eq : (box17503_2_gram616_left.bind (run row17503Orientation.signs 8 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a94164a981a953a891a8a28591a487a1a981)) = box17503_2_gram617_run0 := by decide +kernel

private def box17503_2_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram617_run0.bind (run row17503Orientation.signs 8 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a941))).map Grid.toRows)
private def box17503_2_gram617_run8 : Option (Grid 11) := box17503_2_gram617_run8Rows.map Grid.ofRows
private theorem box17503_2_gram617_run8_eq : (box17503_2_gram617_run0.bind (run row17503Orientation.signs 8 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a941)) = box17503_2_gram617_run8 := by decide +kernel

private def box17503_2_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram617_run8.bind (run row17503Orientation.signs 8 0x217661947183615265717251213064a932a981a9))).map Grid.toRows)
private def box17503_2_gram617_run16 : Option (Grid 11) := box17503_2_gram617_run16Rows.map Grid.ofRows
private theorem box17503_2_gram617_run16_eq : (box17503_2_gram617_run8.bind (run row17503Orientation.signs 8 0x217661947183615265717251213064a932a981a9)) = box17503_2_gram617_run16 := by decide +kernel

private def box17503_2_gram617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram617_run16.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_2_gram617_run24 : Option (Grid 11) := box17503_2_gram617_run24Rows.map Grid.ofRows
private theorem box17503_2_gram617_run24_eq : (box17503_2_gram617_run16.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_2_gram617_run24 := by decide +kernel

private theorem box17503_2_gram617_run : box17503_2_gram616_left.bind (run row17503Orientation.signs 26 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a94164a981a953a891a8a28591a487a1a981) = box17503_2_gram617_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a94164a981a953a891a8a28591a487a1a981 box17503_2_gram617_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a941 box17503_2_gram617_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x217661947183615265717251213064a932a981a9 box17503_2_gram617_run16_eq (box17503_2_gram617_run24_eq)))

def box17503_2_gram617 : Tree 11 := .close 26 0x217661947183615265717251213064a932a981a961a975a85198619495a3a3919381a94164a981a953a891a8a28591a487a1a981
private theorem box17503_2_gram617_checked : box17503_2_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram616_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram617_run (by decide +kernel)

private def box17503_2_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram616_right.bind (run row17503Orientation.signs 5 0x91a451a4a94153a891a8))).map Grid.toRows)
private def box17503_2_gram618_run0 : Option (Grid 11) := box17503_2_gram618_run0Rows.map Grid.ofRows
private theorem box17503_2_gram618_run0_eq : (box17503_2_gram616_right.bind (run row17503Orientation.signs 5 0x91a451a4a94153a891a8)) = box17503_2_gram618_run0 := by decide +kernel

private theorem box17503_2_gram618_run : box17503_2_gram616_right.bind (run row17503Orientation.signs 5 0x91a451a4a94153a891a8) = box17503_2_gram618_run0 :=
  box17503_2_gram618_run0_eq

private def box17503_2_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram618_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram618_left : Option (Grid 11) := box17503_2_gram618_leftRows.map Grid.ofRows
private theorem box17503_2_gram618_left_eq : splitChild? row17503Orientation.signs box17503_2_gram618_run0 0 0 1 8 (170531361739392) false = box17503_2_gram618_left := by decide +kernel

private def box17503_2_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram618_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram618_right : Option (Grid 11) := box17503_2_gram618_rightRows.map Grid.ofRows
private theorem box17503_2_gram618_right_eq : splitChild? row17503Orientation.signs box17503_2_gram618_run0 0 0 1 8 (170531361739392) true = box17503_2_gram618_right := by decide +kernel

private def box17503_2_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram618_left.bind (run row17503Orientation.signs 8 0x51a450a8504354a153a851a454a14381a310519895a384a19381a0818031))).map Grid.toRows)
private def box17503_2_gram619_run0 : Option (Grid 11) := box17503_2_gram619_run0Rows.map Grid.ofRows
private theorem box17503_2_gram619_run0_eq : (box17503_2_gram618_left.bind (run row17503Orientation.signs 8 0x51a450a8504354a153a851a454a14381a310519895a384a19381a0818031)) = box17503_2_gram619_run0 := by decide +kernel

private def box17503_2_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram619_run0.bind (run row17503Orientation.signs 7 0x51a450a8504354a153a851a454a1))).map Grid.toRows)
private def box17503_2_gram619_run8 : Option (Grid 11) := box17503_2_gram619_run8Rows.map Grid.ofRows
private theorem box17503_2_gram619_run8_eq : (box17503_2_gram619_run0.bind (run row17503Orientation.signs 7 0x51a450a8504354a153a851a454a1)) = box17503_2_gram619_run8 := by decide +kernel

private theorem box17503_2_gram619_run : box17503_2_gram618_left.bind (run row17503Orientation.signs 15 0x51a450a8504354a153a851a454a14381a310519895a384a19381a0818031) = box17503_2_gram619_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x51a450a8504354a153a851a454a14381a310519895a384a19381a0818031 box17503_2_gram619_run0_eq (box17503_2_gram619_run8_eq)

private def box17503_2_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram619_run8 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram619_left : Option (Grid 11) := box17503_2_gram619_leftRows.map Grid.ofRows
private theorem box17503_2_gram619_left_eq : splitChild? row17503Orientation.signs box17503_2_gram619_run8 0 0 1 10 (156772880508141) false = box17503_2_gram619_left := by decide +kernel

private def box17503_2_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram619_run8 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram619_right : Option (Grid 11) := box17503_2_gram619_rightRows.map Grid.ofRows
private theorem box17503_2_gram619_right_eq : splitChild? row17503Orientation.signs box17503_2_gram619_run8 0 0 1 10 (156772880508141) true = box17503_2_gram619_right := by decide +kernel

private def box17503_2_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram619_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4954354a1a941))).map Grid.toRows)
private def box17503_2_gram620_run0 : Option (Grid 11) := box17503_2_gram620_run0Rows.map Grid.ofRows
private theorem box17503_2_gram620_run0_eq : (box17503_2_gram619_left.bind (run row17503Orientation.signs 8 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4954354a1a941)) = box17503_2_gram620_run0 := by decide +kernel

private def box17503_2_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram620_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4))).map Grid.toRows)
private def box17503_2_gram620_run8 : Option (Grid 11) := box17503_2_gram620_run8Rows.map Grid.ofRows
private theorem box17503_2_gram620_run8_eq : (box17503_2_gram620_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4)) = box17503_2_gram620_run8 := by decide +kernel

private def box17503_2_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram620_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031931095a8519891a4905292a19381))).map Grid.toRows)
private def box17503_2_gram620_run16 : Option (Grid 11) := box17503_2_gram620_run16Rows.map Grid.ofRows
private theorem box17503_2_gram620_run16_eq : (box17503_2_gram620_run8.bind (run row17503Orientation.signs 8 0x905292a1a2519031931095a8519891a4905292a19381)) = box17503_2_gram620_run16 := by decide +kernel

private def box17503_2_gram620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram620_run16.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_2_gram620_run24 : Option (Grid 11) := box17503_2_gram620_run24Rows.map Grid.ofRows
private theorem box17503_2_gram620_run24_eq : (box17503_2_gram620_run16.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_2_gram620_run24 := by decide +kernel

private theorem box17503_2_gram620_run : box17503_2_gram619_left.bind (run row17503Orientation.signs 27 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4954354a1a941) = box17503_2_gram620_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4954354a1a941 box17503_2_gram620_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4 box17503_2_gram620_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a2519031931095a8519891a4905292a19381 box17503_2_gram620_run16_eq (box17503_2_gram620_run24_eq)))

def box17503_2_gram620 : Tree 11 := .close 27 0x905292a1a2519031931095a8519891a4905292a19381a251a941903195a891a85198a98591a4a94195a891a8a98591a4954354a1a941
private theorem box17503_2_gram620_checked : box17503_2_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram619_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram620_run (by decide +kernel)

private def box17503_2_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram619_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150519891a451a4a19491a850a8a98595a3a381a081a941))).map Grid.toRows)
private def box17503_2_gram621_run0 : Option (Grid 11) := box17503_2_gram621_run0Rows.map Grid.ofRows
private theorem box17503_2_gram621_run0_eq : (box17503_2_gram619_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150519891a451a4a19491a850a8a98595a3a381a081a941)) = box17503_2_gram621_run0 := by decide +kernel

private def box17503_2_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram621_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150519891a451a4))).map Grid.toRows)
private def box17503_2_gram621_run8 : Option (Grid 11) := box17503_2_gram621_run8Rows.map Grid.ofRows
private theorem box17503_2_gram621_run8_eq : (box17503_2_gram621_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150519891a451a4)) = box17503_2_gram621_run8 := by decide +kernel

private def box17503_2_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram621_run8.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_2_gram621_run16 : Option (Grid 11) := box17503_2_gram621_run16Rows.map Grid.ofRows
private theorem box17503_2_gram621_run16_eq : (box17503_2_gram621_run8.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_2_gram621_run16 := by decide +kernel

private theorem box17503_2_gram621_run : box17503_2_gram619_right.bind (run row17503Orientation.signs 18 0x905295a192a1a251a94190312150519891a451a4a19491a850a8a98595a3a381a081a941) = box17503_2_gram621_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905295a192a1a251a94190312150519891a451a4a19491a850a8a98595a3a381a081a941 box17503_2_gram621_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a1a251a94190312150519891a451a4 box17503_2_gram621_run8_eq (box17503_2_gram621_run16_eq))

def box17503_2_gram621 : Tree 11 := .close 18 0x905295a192a1a251a94190312150519891a451a4a19491a850a8a98595a3a381a081a941
private theorem box17503_2_gram621_checked : box17503_2_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram619_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram621_run (by decide +kernel)

def box17503_2_gram619 : Tree 11 := .split 15 0x51a450a8504354a153a851a454a14381a310519895a384a19381a0818031 1 10 (156772880508141) box17503_2_gram620 box17503_2_gram621
private theorem box17503_2_gram619_checked : box17503_2_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram618_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram619_run box17503_2_gram619_left_eq box17503_2_gram619_right_eq box17503_2_gram620_checked box17503_2_gram621_checked

private def box17503_2_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram618_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381))).map Grid.toRows)
private def box17503_2_gram622_run0 : Option (Grid 11) := box17503_2_gram622_run0Rows.map Grid.ofRows
private theorem box17503_2_gram622_run0_eq : (box17503_2_gram618_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381)) = box17503_2_gram622_run0 := by decide +kernel

private theorem box17503_2_gram622_run : box17503_2_gram618_right.bind (run row17503Orientation.signs 6 0xa19491a8a98595a3a9819381) = box17503_2_gram622_run0 :=
  box17503_2_gram622_run0_eq

def box17503_2_gram622 : Tree 11 := .close 6 0xa19491a8a98595a3a9819381
private theorem box17503_2_gram622_checked : box17503_2_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram618_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram622_run (by decide +kernel)

def box17503_2_gram618 : Tree 11 := .split 5 0x91a451a4a94153a891a8 1 8 (170531361739392) box17503_2_gram619 box17503_2_gram622
private theorem box17503_2_gram618_checked : box17503_2_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram616_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram618_run box17503_2_gram618_left_eq box17503_2_gram618_right_eq box17503_2_gram619_checked box17503_2_gram622_checked

def box17503_2_gram616 : Tree 11 := .split 2 0x40a1a371 8 10 (-118038431887948) box17503_2_gram617 box17503_2_gram618
private theorem box17503_2_gram616_checked : box17503_2_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram615_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram616_run box17503_2_gram616_left_eq box17503_2_gram616_right_eq box17503_2_gram617_checked box17503_2_gram618_checked

private def box17503_2_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram615_right.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a19886a7a38791a487a184a140a1a981a081))).map Grid.toRows)
private def box17503_2_gram623_run0 : Option (Grid 11) := box17503_2_gram623_run0Rows.map Grid.ofRows
private theorem box17503_2_gram623_run0_eq : (box17503_2_gram615_right.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a19886a7a38791a487a184a140a1a981a081)) = box17503_2_gram623_run0 := by decide +kernel

private def box17503_2_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram623_run0.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a198))).map Grid.toRows)
private def box17503_2_gram623_run8 : Option (Grid 11) := box17503_2_gram623_run8Rows.map Grid.ofRows
private theorem box17503_2_gram623_run8_eq : (box17503_2_gram623_run0.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a198)) = box17503_2_gram623_run8 := by decide +kernel

private def box17503_2_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram623_run8.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381))).map Grid.toRows)
private def box17503_2_gram623_run16 : Option (Grid 11) := box17503_2_gram623_run16Rows.map Grid.ofRows
private theorem box17503_2_gram623_run16_eq : (box17503_2_gram623_run8.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381)) = box17503_2_gram623_run16 := by decide +kernel

private def box17503_2_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram623_run16.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a46194))).map Grid.toRows)
private def box17503_2_gram623_run24 : Option (Grid 11) := box17503_2_gram623_run24Rows.map Grid.ofRows
private theorem box17503_2_gram623_run24_eq : (box17503_2_gram623_run16.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a46194)) = box17503_2_gram623_run24 := by decide +kernel

private def box17503_2_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram623_run24.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a8))).map Grid.toRows)
private def box17503_2_gram623_run32 : Option (Grid 11) := box17503_2_gram623_run32Rows.map Grid.ofRows
private theorem box17503_2_gram623_run32_eq : (box17503_2_gram623_run24.bind (run row17503Orientation.signs 8 0x42919271726172514251213061a975a8)) = box17503_2_gram623_run32 := by decide +kernel

private theorem box17503_2_gram623_run : box17503_2_gram615_right.bind (run row17503Orientation.signs 40 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a19886a7a38791a487a184a140a1a981a081) = box17503_2_gram623_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a19886a7a38791a487a184a140a1a981a081 box17503_2_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a198 box17503_2_gram623_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381 box17503_2_gram623_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x42919271726172514251213061a975a832a891a85198429682a5a98591a46194 box17503_2_gram623_run24_eq (box17503_2_gram623_run32_eq))))

def box17503_2_gram623 : Tree 11 := .close 40 0x42919271726172514251213061a975a832a891a85198429682a5a98591a4619495a354a392a3a293a891439197819381a9416480a31064a981a953a891a8a19886a7a38791a487a184a140a1a981a081
private theorem box17503_2_gram623_checked : box17503_2_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram615_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram623_run (by decide +kernel)

def box17503_2_gram615 : Tree 11 := .split 7 0x91a4a94191a4a94191a8a0818431 1 10 (169684363381540) box17503_2_gram616 box17503_2_gram623
theorem box17503_2_gram615_checked : box17503_2_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram567_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram615_run box17503_2_gram615_left_eq box17503_2_gram615_right_eq box17503_2_gram616_checked box17503_2_gram623_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
