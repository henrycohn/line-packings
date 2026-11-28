module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_15_gram107_run : box8141_15_gram95_right.bind (run row8141Orientation.signs 0 0x0) = box8141_15_gram95_right :=
  run_from_zero row8141Orientation.signs 0 box8141_15_gram95_right

private def box8141_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram95_right 0 0 1 7 (41234037614814) false).map Grid.toRows)
private def box8141_15_gram107_left : Option (Grid 12) := box8141_15_gram107_leftRows.map Grid.ofRows
private theorem box8141_15_gram107_left_eq : splitChild? row8141Orientation.signs box8141_15_gram95_right 0 0 1 7 (41234037614814) false = box8141_15_gram107_left := by decide +kernel

private def box8141_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram95_right 0 0 1 7 (41234037614814) true).map Grid.toRows)
private def box8141_15_gram107_right : Option (Grid 12) := box8141_15_gram107_rightRows.map Grid.ofRows
private theorem box8141_15_gram107_right_eq : splitChild? row8141Orientation.signs box8141_15_gram95_right 0 0 1 7 (41234037614814) true = box8141_15_gram107_right := by decide +kernel

private def box8141_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram107_left.bind (run row8141Orientation.signs 2 0xb197a173))).map Grid.toRows)
private def box8141_15_gram108_run0 : Option (Grid 12) := box8141_15_gram108_run0Rows.map Grid.ofRows
private theorem box8141_15_gram108_run0_eq : (box8141_15_gram107_left.bind (run row8141Orientation.signs 2 0xb197a173)) = box8141_15_gram108_run0 := by decide +kernel

private theorem box8141_15_gram108_run : box8141_15_gram107_left.bind (run row8141Orientation.signs 2 0xb197a173) = box8141_15_gram108_run0 :=
  box8141_15_gram108_run0_eq

private def box8141_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram108_run0 0 0 1 9 (153489276532321) false).map Grid.toRows)
private def box8141_15_gram108_left : Option (Grid 12) := box8141_15_gram108_leftRows.map Grid.ofRows
private theorem box8141_15_gram108_left_eq : splitChild? row8141Orientation.signs box8141_15_gram108_run0 0 0 1 9 (153489276532321) false = box8141_15_gram108_left := by decide +kernel

private def box8141_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram108_run0 0 0 1 9 (153489276532321) true).map Grid.toRows)
private def box8141_15_gram108_right : Option (Grid 12) := box8141_15_gram108_rightRows.map Grid.ofRows
private theorem box8141_15_gram108_right_eq : splitChild? row8141Orientation.signs box8141_15_gram108_run0 0 0 1 9 (153489276532321) true = box8141_15_gram108_right := by decide +kernel

private def box8141_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram108_left.bind (run row8141Orientation.signs 12 0x96b776b1617476b1b197b194b471b194b49696b776b1b194))).map Grid.toRows)
private def box8141_15_gram109_run0 : Option (Grid 12) := box8141_15_gram109_run0Rows.map Grid.ofRows
private theorem box8141_15_gram109_run0_eq : (box8141_15_gram108_left.bind (run row8141Orientation.signs 12 0x96b776b1617476b1b197b194b471b194b49696b776b1b194)) = box8141_15_gram109_run0 := by decide +kernel

private theorem box8141_15_gram109_run : box8141_15_gram108_left.bind (run row8141Orientation.signs 12 0x96b776b1617476b1b197b194b471b194b49696b776b1b194) = box8141_15_gram109_run0 :=
  box8141_15_gram109_run0_eq

private def box8141_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram109_run0 0 0 1 7 (35555204784208) false).map Grid.toRows)
private def box8141_15_gram109_left : Option (Grid 12) := box8141_15_gram109_leftRows.map Grid.ofRows
private theorem box8141_15_gram109_left_eq : splitChild? row8141Orientation.signs box8141_15_gram109_run0 0 0 1 7 (35555204784208) false = box8141_15_gram109_left := by decide +kernel

private def box8141_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram109_run0 0 0 1 7 (35555204784208) true).map Grid.toRows)
private def box8141_15_gram109_right : Option (Grid 12) := box8141_15_gram109_rightRows.map Grid.ofRows
private theorem box8141_15_gram109_right_eq : splitChild? row8141Orientation.signs box8141_15_gram109_run0 0 0 1 7 (35555204784208) true = box8141_15_gram109_right := by decide +kernel

private def box8141_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram109_left.bind (run row8141Orientation.signs 14 0x64a8a671a1b8a1846174816476b1b197819661949674617476b17491))).map Grid.toRows)
private def box8141_15_gram110_run0 : Option (Grid 12) := box8141_15_gram110_run0Rows.map Grid.ofRows
private theorem box8141_15_gram110_run0_eq : (box8141_15_gram109_left.bind (run row8141Orientation.signs 14 0x64a8a671a1b8a1846174816476b1b197819661949674617476b17491)) = box8141_15_gram110_run0 := by decide +kernel

private theorem box8141_15_gram110_run : box8141_15_gram109_left.bind (run row8141Orientation.signs 14 0x64a8a671a1b8a1846174816476b1b197819661949674617476b17491) = box8141_15_gram110_run0 :=
  box8141_15_gram110_run0_eq

def box8141_15_gram110 : Tree 12 := .close 14 0x64a8a671a1b8a1846174816476b1b197819661949674617476b17491
private theorem box8141_15_gram110_checked : box8141_15_gram110.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram110_run (by decide +kernel)

private def box8141_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram109_right.bind (run row8141Orientation.signs 13 0xa18481646194617496b78196b27676b172402140b19740717031))).map Grid.toRows)
private def box8141_15_gram111_run0 : Option (Grid 12) := box8141_15_gram111_run0Rows.map Grid.ofRows
private theorem box8141_15_gram111_run0_eq : (box8141_15_gram109_right.bind (run row8141Orientation.signs 13 0xa18481646194617496b78196b27676b172402140b19740717031)) = box8141_15_gram111_run0 := by decide +kernel

private theorem box8141_15_gram111_run : box8141_15_gram109_right.bind (run row8141Orientation.signs 13 0xa18481646194617496b78196b27676b172402140b19740717031) = box8141_15_gram111_run0 :=
  box8141_15_gram111_run0_eq

private def box8141_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram111_run0 0 0 1 9 (148757013063599) false).map Grid.toRows)
private def box8141_15_gram111_left : Option (Grid 12) := box8141_15_gram111_leftRows.map Grid.ofRows
private theorem box8141_15_gram111_left_eq : splitChild? row8141Orientation.signs box8141_15_gram111_run0 0 0 1 9 (148757013063599) false = box8141_15_gram111_left := by decide +kernel

private def box8141_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram111_run0 0 0 1 9 (148757013063599) true).map Grid.toRows)
private def box8141_15_gram111_right : Option (Grid 12) := box8141_15_gram111_rightRows.map Grid.ofRows
private theorem box8141_15_gram111_right_eq : splitChild? row8141Orientation.signs box8141_15_gram111_run0 0 0 1 9 (148757013063599) true = box8141_15_gram111_right := by decide +kernel

private def box8141_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram111_left.bind (run row8141Orientation.signs 32 0xa2959263a2b1ba716371632121703240a9b896b7a18772b6b276b2a56194a184637498648764816476b1a2b1ba7196716371437140717240a1b8b1976194749196719371))).map Grid.toRows)
private def box8141_15_gram112_run0 : Option (Grid 12) := box8141_15_gram112_run0Rows.map Grid.ofRows
private theorem box8141_15_gram112_run0_eq : (box8141_15_gram111_left.bind (run row8141Orientation.signs 32 0xa2959263a2b1ba716371632121703240a9b896b7a18772b6b276b2a56194a184637498648764816476b1a2b1ba7196716371437140717240a1b8b1976194749196719371)) = box8141_15_gram112_run0 := by decide +kernel

private def box8141_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram112_run0.bind (run row8141Orientation.signs 2 0xa2959263))).map Grid.toRows)
private def box8141_15_gram112_run32 : Option (Grid 12) := box8141_15_gram112_run32Rows.map Grid.ofRows
private theorem box8141_15_gram112_run32_eq : (box8141_15_gram112_run0.bind (run row8141Orientation.signs 2 0xa2959263)) = box8141_15_gram112_run32 := by decide +kernel

private theorem box8141_15_gram112_run : box8141_15_gram111_left.bind (run row8141Orientation.signs 34 0xa2959263a2b1ba716371632121703240a9b896b7a18772b6b276b2a56194a184637498648764816476b1a2b1ba7196716371437140717240a1b8b1976194749196719371) = box8141_15_gram112_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0xa2959263a2b1ba716371632121703240a9b896b7a18772b6b276b2a56194a184637498648764816476b1a2b1ba7196716371437140717240a1b8b1976194749196719371 box8141_15_gram112_run0_eq (box8141_15_gram112_run32_eq)

def box8141_15_gram112 : Tree 12 := .close 34 0xa2959263a2b1ba716371632121703240a9b896b7a18772b6b276b2a56194a184637498648764816476b1a2b1ba7196716371437140717240a1b8b1976194749196719371
private theorem box8141_15_gram112_checked : box8141_15_gram112.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram111_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram112_run (by decide +kernel)

private def box8141_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram111_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8816476b1b19761747491))).map Grid.toRows)
private def box8141_15_gram113_run0 : Option (Grid 12) := box8141_15_gram113_run0Rows.map Grid.ofRows
private theorem box8141_15_gram113_run0_eq : (box8141_15_gram111_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8816476b1b19761747491)) = box8141_15_gram113_run0 := by decide +kernel

private theorem box8141_15_gram113_run : box8141_15_gram111_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8816476b1b19761747491) = box8141_15_gram113_run0 :=
  box8141_15_gram113_run0_eq

def box8141_15_gram113 : Tree 12 := .close 8 0x64a8a671a1b8816476b1b19761747491
private theorem box8141_15_gram113_checked : box8141_15_gram113.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram113_run (by decide +kernel)

def box8141_15_gram111 : Tree 12 := .split 13 0xa18481646194617496b78196b27676b172402140b19740717031 1 9 (148757013063599) box8141_15_gram112 box8141_15_gram113
private theorem box8141_15_gram111_checked : box8141_15_gram111.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram109_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram111_run box8141_15_gram111_left_eq box8141_15_gram111_right_eq box8141_15_gram112_checked box8141_15_gram113_checked

def box8141_15_gram109 : Tree 12 := .split 12 0x96b776b1617476b1b197b194b471b194b49696b776b1b194 1 7 (35555204784208) box8141_15_gram110 box8141_15_gram111
private theorem box8141_15_gram109_checked : box8141_15_gram109.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram109_run box8141_15_gram109_left_eq box8141_15_gram109_right_eq box8141_15_gram110_checked box8141_15_gram111_checked

private def box8141_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram108_right.bind (run row8141Orientation.signs 14 0x617476b1b194b471b49696b776b1b194b49696b776b1b197b1949041))).map Grid.toRows)
private def box8141_15_gram114_run0 : Option (Grid 12) := box8141_15_gram114_run0Rows.map Grid.ofRows
private theorem box8141_15_gram114_run0_eq : (box8141_15_gram108_right.bind (run row8141Orientation.signs 14 0x617476b1b194b471b49696b776b1b194b49696b776b1b197b1949041)) = box8141_15_gram114_run0 := by decide +kernel

private theorem box8141_15_gram114_run : box8141_15_gram108_right.bind (run row8141Orientation.signs 14 0x617476b1b194b471b49696b776b1b194b49696b776b1b197b1949041) = box8141_15_gram114_run0 :=
  box8141_15_gram114_run0_eq

private def box8141_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram114_run0 0 0 1 7 (35555204784208) false).map Grid.toRows)
private def box8141_15_gram114_left : Option (Grid 12) := box8141_15_gram114_leftRows.map Grid.ofRows
private theorem box8141_15_gram114_left_eq : splitChild? row8141Orientation.signs box8141_15_gram114_run0 0 0 1 7 (35555204784208) false = box8141_15_gram114_left := by decide +kernel

private def box8141_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram114_run0 0 0 1 7 (35555204784208) true).map Grid.toRows)
private def box8141_15_gram114_right : Option (Grid 12) := box8141_15_gram114_rightRows.map Grid.ofRows
private theorem box8141_15_gram114_right_eq : splitChild? row8141Orientation.signs box8141_15_gram114_run0 0 0 1 7 (35555204784208) true = box8141_15_gram114_right := by decide +kernel

private def box8141_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram114_left.bind (run row8141Orientation.signs 32 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486a684617476b1a671a486b194b094a684617476b1a671b471a486b194617476b1a671b47140717240b197b194a17461749074a173a07376b17491b47140717031))).map Grid.toRows)
private def box8141_15_gram115_run0 : Option (Grid 12) := box8141_15_gram115_run0Rows.map Grid.ofRows
private theorem box8141_15_gram115_run0_eq : (box8141_15_gram114_left.bind (run row8141Orientation.signs 32 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486a684617476b1a671a486b194b094a684617476b1a671b471a486b194617476b1a671b47140717240b197b194a17461749074a173a07376b17491b47140717031)) = box8141_15_gram115_run0 := by decide +kernel

private def box8141_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram115_run0.bind (run row8141Orientation.signs 32 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486))).map Grid.toRows)
private def box8141_15_gram115_run32 : Option (Grid 12) := box8141_15_gram115_run32Rows.map Grid.ofRows
private theorem box8141_15_gram115_run32_eq : (box8141_15_gram115_run0.bind (run row8141Orientation.signs 32 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486)) = box8141_15_gram115_run32 := by decide +kernel

private def box8141_15_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram115_run32.bind (run row8141Orientation.signs 7 0xa486a176a684a174a074a042a486))).map Grid.toRows)
private def box8141_15_gram115_run64 : Option (Grid 12) := box8141_15_gram115_run64Rows.map Grid.ofRows
private theorem box8141_15_gram115_run64_eq : (box8141_15_gram115_run32.bind (run row8141Orientation.signs 7 0xa486a176a684a174a074a042a486)) = box8141_15_gram115_run64 := by decide +kernel

private theorem box8141_15_gram115_run : box8141_15_gram114_left.bind (run row8141Orientation.signs 71 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486a684617476b1a671a486b194b094a684617476b1a671b471a486b194617476b1a671b47140717240b197b194a17461749074a173a07376b17491b47140717031) = box8141_15_gram115_run64 :=
  run_from_eq row8141Orientation.signs 32 39 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486a684617476b1a671a486b194b094a684617476b1a671b471a486b194617476b1a671b47140717240b197b194a17461749074a173a07376b17491b47140717031 box8141_15_gram115_run0_eq (run_from_eq row8141Orientation.signs 32 7 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486 box8141_15_gram115_run32_eq (box8141_15_gram115_run64_eq))

private def box8141_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram115_run64 0 0 1 9 (158221540001043) false).map Grid.toRows)
private def box8141_15_gram115_left : Option (Grid 12) := box8141_15_gram115_leftRows.map Grid.ofRows
private theorem box8141_15_gram115_left_eq : splitChild? row8141Orientation.signs box8141_15_gram115_run64 0 0 1 9 (158221540001043) false = box8141_15_gram115_left := by decide +kernel

private def box8141_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram115_run64 0 0 1 9 (158221540001043) true).map Grid.toRows)
private def box8141_15_gram115_right : Option (Grid 12) := box8141_15_gram115_rightRows.map Grid.ofRows
private theorem box8141_15_gram115_right_eq : splitChild? row8141Orientation.signs box8141_15_gram115_run64 0 0 1 9 (158221540001043) true = box8141_15_gram115_right := by decide +kernel

private def box8141_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram115_left.bind (run row8141Orientation.signs 32 0xa064609290629042a07160714071a17096b774a64276a17692a5a29572a4a6846184a062a6b176b1ba71a9716071a940a240b1978196a486a17681a46194a6849674a1746174a0427491a071a240))).map Grid.toRows)
private def box8141_15_gram116_run0 : Option (Grid 12) := box8141_15_gram116_run0Rows.map Grid.ofRows
private theorem box8141_15_gram116_run0_eq : (box8141_15_gram115_left.bind (run row8141Orientation.signs 32 0xa064609290629042a07160714071a17096b774a64276a17692a5a29572a4a6846184a062a6b176b1ba71a9716071a940a240b1978196a486a17681a46194a6849674a1746174a0427491a071a240)) = box8141_15_gram116_run0 := by decide +kernel

private def box8141_15_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram116_run0.bind (run row8141Orientation.signs 7 0xa064609290629042a07160714071))).map Grid.toRows)
private def box8141_15_gram116_run32 : Option (Grid 12) := box8141_15_gram116_run32Rows.map Grid.ofRows
private theorem box8141_15_gram116_run32_eq : (box8141_15_gram116_run0.bind (run row8141Orientation.signs 7 0xa064609290629042a07160714071)) = box8141_15_gram116_run32 := by decide +kernel

private theorem box8141_15_gram116_run : box8141_15_gram115_left.bind (run row8141Orientation.signs 39 0xa064609290629042a07160714071a17096b774a64276a17692a5a29572a4a6846184a062a6b176b1ba71a9716071a940a240b1978196a486a17681a46194a6849674a1746174a0427491a071a240) = box8141_15_gram116_run32 :=
  run_from_eq row8141Orientation.signs 32 7 0xa064609290629042a07160714071a17096b774a64276a17692a5a29572a4a6846184a062a6b176b1ba71a9716071a940a240b1978196a486a17681a46194a6849674a1746174a0427491a071a240 box8141_15_gram116_run0_eq (box8141_15_gram116_run32_eq)

def box8141_15_gram116 : Tree 12 := .close 39 0xa064609290629042a07160714071a17096b774a64276a17692a5a29572a4a6846184a062a6b176b1ba71a9716071a940a240b1978196a486a17681a46194a6849674a1746174a0427491a071a240
private theorem box8141_15_gram116_checked : box8141_15_gram116.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram116_run (by decide +kernel)

private def box8141_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram115_right.bind (run row8141Orientation.signs 32 0xba61a6212190a170ba97a987a17692a5a295a68461848764a062904276b1a971a6716071b197a987a486a17692a5a29587a481a4a684a174617487647491a9719041a940a240))).map Grid.toRows)
private def box8141_15_gram117_run0 : Option (Grid 12) := box8141_15_gram117_run0Rows.map Grid.ofRows
private theorem box8141_15_gram117_run0_eq : (box8141_15_gram115_right.bind (run row8141Orientation.signs 32 0xba61a6212190a170ba97a987a17692a5a295a68461848764a062904276b1a971a6716071b197a987a486a17692a5a29587a481a4a684a174617487647491a9719041a940a240)) = box8141_15_gram117_run0 := by decide +kernel

private def box8141_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram117_run0.bind (run row8141Orientation.signs 3 0xba61a6212190))).map Grid.toRows)
private def box8141_15_gram117_run32 : Option (Grid 12) := box8141_15_gram117_run32Rows.map Grid.ofRows
private theorem box8141_15_gram117_run32_eq : (box8141_15_gram117_run0.bind (run row8141Orientation.signs 3 0xba61a6212190)) = box8141_15_gram117_run32 := by decide +kernel

private theorem box8141_15_gram117_run : box8141_15_gram115_right.bind (run row8141Orientation.signs 35 0xba61a6212190a170ba97a987a17692a5a295a68461848764a062904276b1a971a6716071b197a987a486a17692a5a29587a481a4a684a174617487647491a9719041a940a240) = box8141_15_gram117_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0xba61a6212190a170ba97a987a17692a5a295a68461848764a062904276b1a971a6716071b197a987a486a17692a5a29587a481a4a684a174617487647491a9719041a940a240 box8141_15_gram117_run0_eq (box8141_15_gram117_run32_eq)

def box8141_15_gram117 : Tree 12 := .close 35 0xba61a6212190a170ba97a987a17692a5a295a68461848764a062904276b1a971a6716071b197a987a486a17692a5a29587a481a4a684a174617487647491a9719041a940a240
private theorem box8141_15_gram117_checked : box8141_15_gram117.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram117_run (by decide +kernel)

def box8141_15_gram115 : Tree 12 := .split 71 0xa486a176a684a174a074a042a486a684a274a240a486a684a671a071a1b8a486a684a174a074a671a486a684a174a6718196a486a684a17496b7a486a684816490b7a486a68476b1a671b071a486a684617476b1a671a486b194b094a684617476b1a671b471a486b194617476b1a671b47140717240b197b194a17461749074a173a07376b17491b47140717031 1 9 (158221540001043) box8141_15_gram116 box8141_15_gram117
private theorem box8141_15_gram115_checked : box8141_15_gram115.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram115_run box8141_15_gram115_left_eq box8141_15_gram115_right_eq box8141_15_gram116_checked box8141_15_gram117_checked

private def box8141_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram114_right.bind (run row8141Orientation.signs 32 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a86174876474a8a4868764a67174a8876476b174a8a1b5b194a684a1746174876476b1b47151b874a861748764816474a8876476b1a487b1946174876476b1b471b1977491))).map Grid.toRows)
private def box8141_15_gram118_run0 : Option (Grid 12) := box8141_15_gram118_run0Rows.map Grid.ofRows
private theorem box8141_15_gram118_run0_eq : (box8141_15_gram114_right.bind (run row8141Orientation.signs 32 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a86174876474a8a4868764a67174a8876476b174a8a1b5b194a684a1746174876476b1b47151b874a861748764816474a8876476b1a487b1946174876476b1b471b1977491)) = box8141_15_gram118_run0 := by decide +kernel

private def box8141_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram118_run0.bind (run row8141Orientation.signs 32 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a861748764))).map Grid.toRows)
private def box8141_15_gram118_run32 : Option (Grid 12) := box8141_15_gram118_run32Rows.map Grid.ofRows
private theorem box8141_15_gram118_run32_eq : (box8141_15_gram118_run0.bind (run row8141Orientation.signs 32 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a861748764)) = box8141_15_gram118_run32 := by decide +kernel

private def box8141_15_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram118_run32.bind (run row8141Orientation.signs 7 0x74a896b7a486a6846174876476b1))).map Grid.toRows)
private def box8141_15_gram118_run64 : Option (Grid 12) := box8141_15_gram118_run64Rows.map Grid.ofRows
private theorem box8141_15_gram118_run64_eq : (box8141_15_gram118_run32.bind (run row8141Orientation.signs 7 0x74a896b7a486a6846174876476b1)) = box8141_15_gram118_run64 := by decide +kernel

private theorem box8141_15_gram118_run : box8141_15_gram114_right.bind (run row8141Orientation.signs 71 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a86174876474a8a4868764a67174a8876476b174a8a1b5b194a684a1746174876476b1b47151b874a861748764816474a8876476b1a487b1946174876476b1b471b1977491) = box8141_15_gram118_run64 :=
  run_from_eq row8141Orientation.signs 32 39 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a86174876474a8a4868764a67174a8876476b174a8a1b5b194a684a1746174876476b1b47151b874a861748764816474a8876476b1a487b1946174876476b1b471b1977491 box8141_15_gram118_run0_eq (run_from_eq row8141Orientation.signs 32 7 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a861748764 box8141_15_gram118_run32_eq (box8141_15_gram118_run64_eq))

private def box8141_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram118_run64 0 0 1 9 (158221540001043) false).map Grid.toRows)
private def box8141_15_gram118_left : Option (Grid 12) := box8141_15_gram118_leftRows.map Grid.ofRows
private theorem box8141_15_gram118_left_eq : splitChild? row8141Orientation.signs box8141_15_gram118_run64 0 0 1 9 (158221540001043) false = box8141_15_gram118_left := by decide +kernel

private def box8141_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram118_run64 0 0 1 9 (158221540001043) true).map Grid.toRows)
private def box8141_15_gram118_right : Option (Grid 12) := box8141_15_gram118_rightRows.map Grid.ofRows
private theorem box8141_15_gram118_right_eq : splitChild? row8141Orientation.signs box8141_15_gram118_run64 0 0 1 9 (158221540001043) true = box8141_15_gram118_right := by decide +kernel

private def box8141_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram118_left.bind (run row8141Orientation.signs 10 0x64a8a671a1b88196b19461949674a17481647491))).map Grid.toRows)
private def box8141_15_gram119_run0 : Option (Grid 12) := box8141_15_gram119_run0Rows.map Grid.ofRows
private theorem box8141_15_gram119_run0_eq : (box8141_15_gram118_left.bind (run row8141Orientation.signs 10 0x64a8a671a1b88196b19461949674a17481647491)) = box8141_15_gram119_run0 := by decide +kernel

private theorem box8141_15_gram119_run : box8141_15_gram118_left.bind (run row8141Orientation.signs 10 0x64a8a671a1b88196b19461949674a17481647491) = box8141_15_gram119_run0 :=
  box8141_15_gram119_run0_eq

def box8141_15_gram119 : Tree 12 := .close 10 0x64a8a671a1b88196b19461949674a17481647491
private theorem box8141_15_gram119_checked : box8141_15_gram119.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram119_run (by decide +kernel)

private def box8141_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram118_right.bind (run row8141Orientation.signs 3 0x74a887647491))).map Grid.toRows)
private def box8141_15_gram120_run0 : Option (Grid 12) := box8141_15_gram120_run0Rows.map Grid.ofRows
private theorem box8141_15_gram120_run0_eq : (box8141_15_gram118_right.bind (run row8141Orientation.signs 3 0x74a887647491)) = box8141_15_gram120_run0 := by decide +kernel

private theorem box8141_15_gram120_run : box8141_15_gram118_right.bind (run row8141Orientation.signs 3 0x74a887647491) = box8141_15_gram120_run0 :=
  box8141_15_gram120_run0_eq

def box8141_15_gram120 : Tree 12 := .close 3 0x74a887647491
private theorem box8141_15_gram120_checked : box8141_15_gram120.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram120_run (by decide +kernel)

def box8141_15_gram118 : Tree 12 := .split 71 0x74a896b7a486a6846174876476b1a67174a8a486a1b5a684a1746174876476b1a67151b874a8a486a1b5b194a684a17461748764816476b1a671b47151b874a861748764816476b174a86174876474a8a4868764a67174a8876476b174a8a1b5b194a684a1746174876476b1b47151b874a861748764816474a8876476b1a487b1946174876476b1b471b1977491 1 9 (158221540001043) box8141_15_gram119 box8141_15_gram120
private theorem box8141_15_gram118_checked : box8141_15_gram118.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram118_run box8141_15_gram118_left_eq box8141_15_gram118_right_eq box8141_15_gram119_checked box8141_15_gram120_checked

def box8141_15_gram114 : Tree 12 := .split 14 0x617476b1b194b471b49696b776b1b194b49696b776b1b197b1949041 1 7 (35555204784208) box8141_15_gram115 box8141_15_gram118
private theorem box8141_15_gram114_checked : box8141_15_gram114.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram114_run box8141_15_gram114_left_eq box8141_15_gram114_right_eq box8141_15_gram115_checked box8141_15_gram118_checked

def box8141_15_gram108 : Tree 12 := .split 2 0xb197a173 1 9 (153489276532321) box8141_15_gram109 box8141_15_gram114
private theorem box8141_15_gram108_checked : box8141_15_gram108.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram108_run box8141_15_gram108_left_eq box8141_15_gram108_right_eq box8141_15_gram109_checked box8141_15_gram114_checked

private def box8141_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram107_right.bind (run row8141Orientation.signs 18 0x76b1b471b194b471b496b194b47096b776b1b071b194b470b062b0716071b19740717031))).map Grid.toRows)
private def box8141_15_gram121_run0 : Option (Grid 12) := box8141_15_gram121_run0Rows.map Grid.ofRows
private theorem box8141_15_gram121_run0_eq : (box8141_15_gram107_right.bind (run row8141Orientation.signs 18 0x76b1b471b194b471b496b194b47096b776b1b071b194b470b062b0716071b19740717031)) = box8141_15_gram121_run0 := by decide +kernel

private theorem box8141_15_gram121_run : box8141_15_gram107_right.bind (run row8141Orientation.signs 18 0x76b1b471b194b471b496b194b47096b776b1b071b194b470b062b0716071b19740717031) = box8141_15_gram121_run0 :=
  box8141_15_gram121_run0_eq

private def box8141_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram121_run0 0 0 1 9 (153489276532321) false).map Grid.toRows)
private def box8141_15_gram121_left : Option (Grid 12) := box8141_15_gram121_leftRows.map Grid.ofRows
private theorem box8141_15_gram121_left_eq : splitChild? row8141Orientation.signs box8141_15_gram121_run0 0 0 1 9 (153489276532321) false = box8141_15_gram121_left := by decide +kernel

private def box8141_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram121_run0 0 0 1 9 (153489276532321) true).map Grid.toRows)
private def box8141_15_gram121_right : Option (Grid 12) := box8141_15_gram121_rightRows.map Grid.ofRows
private theorem box8141_15_gram121_right_eq : splitChild? row8141Orientation.signs box8141_15_gram121_run0 0 0 1 9 (153489276532321) true = box8141_15_gram121_right := by decide +kernel

private def box8141_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram121_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_15_gram122_run0 : Option (Grid 12) := box8141_15_gram122_run0Rows.map Grid.ofRows
private theorem box8141_15_gram122_run0_eq : (box8141_15_gram121_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_15_gram122_run0 := by decide +kernel

private theorem box8141_15_gram122_run : box8141_15_gram121_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_15_gram122_run0 :=
  box8141_15_gram122_run0_eq

private def box8141_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram122_run0 0 0 1 7 (46912870445420) false).map Grid.toRows)
private def box8141_15_gram122_left : Option (Grid 12) := box8141_15_gram122_leftRows.map Grid.ofRows
private theorem box8141_15_gram122_left_eq : splitChild? row8141Orientation.signs box8141_15_gram122_run0 0 0 1 7 (46912870445420) false = box8141_15_gram122_left := by decide +kernel

private def box8141_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram122_run0 0 0 1 7 (46912870445420) true).map Grid.toRows)
private def box8141_15_gram122_right : Option (Grid 12) := box8141_15_gram122_rightRows.map Grid.ofRows
private theorem box8141_15_gram122_right_eq : splitChild? row8141Orientation.signs box8141_15_gram122_run0 0 0 1 7 (46912870445420) true = box8141_15_gram122_right := by decide +kernel

private def box8141_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram122_left.bind (run row8141Orientation.signs 14 0x96b7819661948164806276b16071637096b7b197617476b160717031))).map Grid.toRows)
private def box8141_15_gram123_run0 : Option (Grid 12) := box8141_15_gram123_run0Rows.map Grid.ofRows
private theorem box8141_15_gram123_run0_eq : (box8141_15_gram122_left.bind (run row8141Orientation.signs 14 0x96b7819661948164806276b16071637096b7b197617476b160717031)) = box8141_15_gram123_run0 := by decide +kernel

private theorem box8141_15_gram123_run : box8141_15_gram122_left.bind (run row8141Orientation.signs 14 0x96b7819661948164806276b16071637096b7b197617476b160717031) = box8141_15_gram123_run0 :=
  box8141_15_gram123_run0_eq

private def box8141_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram123_run0 0 0 1 9 (148757013063599) false).map Grid.toRows)
private def box8141_15_gram123_left : Option (Grid 12) := box8141_15_gram123_leftRows.map Grid.ofRows
private theorem box8141_15_gram123_left_eq : splitChild? row8141Orientation.signs box8141_15_gram123_run0 0 0 1 9 (148757013063599) false = box8141_15_gram123_left := by decide +kernel

private def box8141_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram123_run0 0 0 1 9 (148757013063599) true).map Grid.toRows)
private def box8141_15_gram123_right : Option (Grid 12) := box8141_15_gram123_rightRows.map Grid.ofRows
private theorem box8141_15_gram123_right_eq : splitChild? row8141Orientation.signs box8141_15_gram123_run0 0 0 1 9 (148757013063599) true = box8141_15_gram123_right := by decide +kernel

private def box8141_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram123_left.bind (run row8141Orientation.signs 24 0x64a8a671a1b8a1b5a1846174816474a85198619498648764816476b151b896b76174816476b1b1976194967461747491))).map Grid.toRows)
private def box8141_15_gram124_run0 : Option (Grid 12) := box8141_15_gram124_run0Rows.map Grid.ofRows
private theorem box8141_15_gram124_run0_eq : (box8141_15_gram123_left.bind (run row8141Orientation.signs 24 0x64a8a671a1b8a1b5a1846174816474a85198619498648764816476b151b896b76174816476b1b1976194967461747491)) = box8141_15_gram124_run0 := by decide +kernel

private theorem box8141_15_gram124_run : box8141_15_gram123_left.bind (run row8141Orientation.signs 24 0x64a8a671a1b8a1b5a1846174816474a85198619498648764816476b151b896b76174816476b1b1976194967461747491) = box8141_15_gram124_run0 :=
  box8141_15_gram124_run0_eq

def box8141_15_gram124 : Tree 12 := .close 24 0x64a8a671a1b8a1b5a1846174816474a85198619498648764816476b151b896b76174816476b1b1976194967461747491
private theorem box8141_15_gram124_checked : box8141_15_gram124.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram124_run (by decide +kernel)

private def box8141_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram123_right.bind (run row8141Orientation.signs 32 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b16371437180716071407154905340324074a85098619496746174986487648164506276b1437180716071407174a896b790b76174876476b15091b07151b8b197b19496746174749193719071))).map Grid.toRows)
private def box8141_15_gram125_run0 : Option (Grid 12) := box8141_15_gram125_run0Rows.map Grid.ofRows
private theorem box8141_15_gram125_run0_eq : (box8141_15_gram123_right.bind (run row8141Orientation.signs 32 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b16371437180716071407154905340324074a85098619496746174986487648164506276b1437180716071407174a896b790b76174876476b15091b07151b8b197b19496746174749193719071)) = box8141_15_gram125_run0 := by decide +kernel

private def box8141_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram125_run0.bind (run row8141Orientation.signs 32 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b1637143718071607140715490))).map Grid.toRows)
private def box8141_15_gram125_run32 : Option (Grid 12) := box8141_15_gram125_run32Rows.map Grid.ofRows
private theorem box8141_15_gram125_run32_eq : (box8141_15_gram125_run0.bind (run row8141Orientation.signs 32 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b1637143718071607140715490)) = box8141_15_gram125_run32 := by decide +kernel

private def box8141_15_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram125_run32.bind (run row8141Orientation.signs 18 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b572959674))).map Grid.toRows)
private def box8141_15_gram125_run64 : Option (Grid 12) := box8141_15_gram125_run64Rows.map Grid.ofRows
private theorem box8141_15_gram125_run64_eq : (box8141_15_gram125_run32.bind (run row8141Orientation.signs 18 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b572959674)) = box8141_15_gram125_run64 := by decide +kernel

private theorem box8141_15_gram125_run : box8141_15_gram123_right.bind (run row8141Orientation.signs 82 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b16371437180716071407154905340324074a85098619496746174986487648164506276b1437180716071407174a896b790b76174876476b15091b07151b8b197b19496746174749193719071) = box8141_15_gram125_run64 :=
  run_from_eq row8141Orientation.signs 32 50 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b16371437180716071407154905340324074a85098619496746174986487648164506276b1437180716071407174a896b790b76174876476b15091b07151b8b197b19496746174749193719071 box8141_15_gram125_run0_eq (run_from_eq row8141Orientation.signs 32 18 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b1637143718071607140715490 box8141_15_gram125_run32_eq (box8141_15_gram125_run64_eq))

def box8141_15_gram125 : Tree 12 := .close 82 0x21b6b2a5a2956174926376b1ba71a9716371a271217072403240a1b874a8a1b5729596746174876481649263924376b163714371407175403240213074a85198509896b7a1849674617498648764816454935362506276b16371437180716071407154905340324074a85098619496746174986487648164506276b1437180716071407174a896b790b76174876476b15091b07151b8b197b19496746174749193719071
private theorem box8141_15_gram125_checked : box8141_15_gram125.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram125_run (by decide +kernel)

def box8141_15_gram123 : Tree 12 := .split 14 0x96b7819661948164806276b16071637096b7b197617476b160717031 1 9 (148757013063599) box8141_15_gram124 box8141_15_gram125
private theorem box8141_15_gram123_checked : box8141_15_gram123.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram123_run box8141_15_gram123_left_eq box8141_15_gram123_right_eq box8141_15_gram124_checked box8141_15_gram125_checked

private def box8141_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram122_right.bind (run row8141Orientation.signs 14 0x506276b1437160716370724051b890b7b19776b17491b07140717031))).map Grid.toRows)
private def box8141_15_gram126_run0 : Option (Grid 12) := box8141_15_gram126_run0Rows.map Grid.ofRows
private theorem box8141_15_gram126_run0_eq : (box8141_15_gram122_right.bind (run row8141Orientation.signs 14 0x506276b1437160716370724051b890b7b19776b17491b07140717031)) = box8141_15_gram126_run0 := by decide +kernel

private theorem box8141_15_gram126_run : box8141_15_gram122_right.bind (run row8141Orientation.signs 14 0x506276b1437160716370724051b890b7b19776b17491b07140717031) = box8141_15_gram126_run0 :=
  box8141_15_gram126_run0_eq

private def box8141_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram126_run0 0 0 1 9 (148757013063599) false).map Grid.toRows)
private def box8141_15_gram126_left : Option (Grid 12) := box8141_15_gram126_leftRows.map Grid.ofRows
private theorem box8141_15_gram126_left_eq : splitChild? row8141Orientation.signs box8141_15_gram126_run0 0 0 1 9 (148757013063599) false = box8141_15_gram126_left := by decide +kernel

private def box8141_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram126_run0 0 0 1 9 (148757013063599) true).map Grid.toRows)
private def box8141_15_gram126_right : Option (Grid 12) := box8141_15_gram126_rightRows.map Grid.ofRows
private theorem box8141_15_gram126_right_eq : splitChild? row8141Orientation.signs box8141_15_gram126_run0 0 0 1 9 (148757013063599) true = box8141_15_gram126_right := by decide +kernel

private def box8141_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram126_left.bind (run row8141Orientation.signs 7 0x619461745491b37096b7b071b194))).map Grid.toRows)
private def box8141_15_gram127_run0 : Option (Grid 12) := box8141_15_gram127_run0Rows.map Grid.ofRows
private theorem box8141_15_gram127_run0_eq : (box8141_15_gram126_left.bind (run row8141Orientation.signs 7 0x619461745491b37096b7b071b194)) = box8141_15_gram127_run0 := by decide +kernel

private theorem box8141_15_gram127_run : box8141_15_gram126_left.bind (run row8141Orientation.signs 7 0x619461745491b37096b7b071b194) = box8141_15_gram127_run0 :=
  box8141_15_gram127_run0_eq

private def box8141_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram127_run0 0 0 1 7 (49752286860723) false).map Grid.toRows)
private def box8141_15_gram127_left : Option (Grid 12) := box8141_15_gram127_leftRows.map Grid.ofRows
private theorem box8141_15_gram127_left_eq : splitChild? row8141Orientation.signs box8141_15_gram127_run0 0 0 1 7 (49752286860723) false = box8141_15_gram127_left := by decide +kernel

private def box8141_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram127_run0 0 0 1 7 (49752286860723) true).map Grid.toRows)
private def box8141_15_gram127_right : Option (Grid 12) := box8141_15_gram127_rightRows.map Grid.ofRows
private theorem box8141_15_gram127_right_eq : splitChild? row8141Orientation.signs box8141_15_gram127_run0 0 0 1 7 (49752286860723) true = box8141_15_gram127_right := by decide +kernel

private def box8141_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram127_left.bind (run row8141Orientation.signs 32 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b78276a285619496746174876454935362506276b163714371607140717240324053b974a896b793b7b19782766174876476b17491b37193714371907140717031))).map Grid.toRows)
private def box8141_15_gram128_run0 : Option (Grid 12) := box8141_15_gram128_run0Rows.map Grid.ofRows
private theorem box8141_15_gram128_run0_eq : (box8141_15_gram127_left.bind (run row8141Orientation.signs 32 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b78276a285619496746174876454935362506276b163714371607140717240324053b974a896b793b7b19782766174876476b17491b37193714371907140717031)) = box8141_15_gram128_run0 := by decide +kernel

private def box8141_15_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram128_run0.bind (run row8141Orientation.signs 32 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b7))).map Grid.toRows)
private def box8141_15_gram128_run32 : Option (Grid 12) := box8141_15_gram128_run32Rows.map Grid.ofRows
private theorem box8141_15_gram128_run32_eq : (box8141_15_gram128_run0.bind (run row8141Orientation.signs 32 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b7)) = box8141_15_gram128_run32 := by decide +kernel

private def box8141_15_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram128_run32.bind (run row8141Orientation.signs 9 0x7210729521959263925351b26371b2615190))).map Grid.toRows)
private def box8141_15_gram128_run64 : Option (Grid 12) := box8141_15_gram128_run64Rows.map Grid.ofRows
private theorem box8141_15_gram128_run64_eq : (box8141_15_gram128_run32.bind (run row8141Orientation.signs 9 0x7210729521959263925351b26371b2615190)) = box8141_15_gram128_run64 := by decide +kernel

private theorem box8141_15_gram128_run : box8141_15_gram127_left.bind (run row8141Orientation.signs 73 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b78276a285619496746174876454935362506276b163714371607140717240324053b974a896b793b7b19782766174876476b17491b37193714371907140717031) = box8141_15_gram128_run64 :=
  run_from_eq row8141Orientation.signs 32 41 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b78276a285619496746174876454935362506276b163714371607140717240324053b974a896b793b7b19782766174876476b17491b37193714371907140717031 box8141_15_gram128_run0_eq (run_from_eq row8141Orientation.signs 32 9 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b7 box8141_15_gram128_run32_eq (box8141_15_gram128_run64_eq))

def box8141_15_gram128 : Tree 12 := .close 73 0x7210729521959263925351b26371b26151902170754053407240324074a85398509896b7b2a572956194967461749864876483645493926392438062506276b1637143716071407190417540324074a896b78276a285619496746174876454935362506276b163714371607140717240324053b974a896b793b7b19782766174876476b17491b37193714371907140717031
private theorem box8141_15_gram128_checked : box8141_15_gram128.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram128_run (by decide +kernel)

private def box8141_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram127_right.bind (run row8141Orientation.signs 32 0x2195924351b24371b261519021707240324074a890b77295617487649243506276b150914371b071607140715190324051b874a87598b19761748764506276b174915091937143719071607140717031))).map Grid.toRows)
private def box8141_15_gram129_run0 : Option (Grid 12) := box8141_15_gram129_run0Rows.map Grid.ofRows
private theorem box8141_15_gram129_run0_eq : (box8141_15_gram127_right.bind (run row8141Orientation.signs 32 0x2195924351b24371b261519021707240324074a890b77295617487649243506276b150914371b071607140715190324051b874a87598b19761748764506276b174915091937143719071607140717031)) = box8141_15_gram129_run0 := by decide +kernel

private def box8141_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram129_run0.bind (run row8141Orientation.signs 8 0x2195924351b24371b261519021707240))).map Grid.toRows)
private def box8141_15_gram129_run32 : Option (Grid 12) := box8141_15_gram129_run32Rows.map Grid.ofRows
private theorem box8141_15_gram129_run32_eq : (box8141_15_gram129_run0.bind (run row8141Orientation.signs 8 0x2195924351b24371b261519021707240)) = box8141_15_gram129_run32 := by decide +kernel

private theorem box8141_15_gram129_run : box8141_15_gram127_right.bind (run row8141Orientation.signs 40 0x2195924351b24371b261519021707240324074a890b77295617487649243506276b150914371b071607140715190324051b874a87598b19761748764506276b174915091937143719071607140717031) = box8141_15_gram129_run32 :=
  run_from_eq row8141Orientation.signs 32 8 0x2195924351b24371b261519021707240324074a890b77295617487649243506276b150914371b071607140715190324051b874a87598b19761748764506276b174915091937143719071607140717031 box8141_15_gram129_run0_eq (box8141_15_gram129_run32_eq)

def box8141_15_gram129 : Tree 12 := .close 40 0x2195924351b24371b261519021707240324074a890b77295617487649243506276b150914371b071607140715190324051b874a87598b19761748764506276b174915091937143719071607140717031
private theorem box8141_15_gram129_checked : box8141_15_gram129.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram129_run (by decide +kernel)

def box8141_15_gram127 : Tree 12 := .split 7 0x619461745491b37096b7b071b194 1 7 (49752286860723) box8141_15_gram128 box8141_15_gram129
private theorem box8141_15_gram127_checked : box8141_15_gram127.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram127_run box8141_15_gram127_left_eq box8141_15_gram127_right_eq box8141_15_gram128_checked box8141_15_gram129_checked

private def box8141_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram126_right.bind (run row8141Orientation.signs 32 0x50b2506265b16071b2615190217051baa1b850988076a1b5b2a572958095a2856194617490746074b8649864876481649243506296b176b175b1b49150914371b0718071607140715190324051b874a8b19781978276b19496746174876474915091409193719071))).map Grid.toRows)
private def box8141_15_gram130_run0 : Option (Grid 12) := box8141_15_gram130_run0Rows.map Grid.ofRows
private theorem box8141_15_gram130_run0_eq : (box8141_15_gram126_right.bind (run row8141Orientation.signs 32 0x50b2506265b16071b2615190217051baa1b850988076a1b5b2a572958095a2856194617490746074b8649864876481649243506296b176b175b1b49150914371b0718071607140715190324051b874a8b19781978276b19496746174876474915091409193719071)) = box8141_15_gram130_run0 := by decide +kernel

private def box8141_15_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram130_run0.bind (run row8141Orientation.signs 20 0x50b2506265b16071b2615190217051baa1b850988076a1b5b2a572958095a2856194617490746074))).map Grid.toRows)
private def box8141_15_gram130_run32 : Option (Grid 12) := box8141_15_gram130_run32Rows.map Grid.ofRows
private theorem box8141_15_gram130_run32_eq : (box8141_15_gram130_run0.bind (run row8141Orientation.signs 20 0x50b2506265b16071b2615190217051baa1b850988076a1b5b2a572958095a2856194617490746074)) = box8141_15_gram130_run32 := by decide +kernel

private theorem box8141_15_gram130_run : box8141_15_gram126_right.bind (run row8141Orientation.signs 52 0x50b2506265b16071b2615190217051baa1b850988076a1b5b2a572958095a2856194617490746074b8649864876481649243506296b176b175b1b49150914371b0718071607140715190324051b874a8b19781978276b19496746174876474915091409193719071) = box8141_15_gram130_run32 :=
  run_from_eq row8141Orientation.signs 32 20 0x50b2506265b16071b2615190217051baa1b850988076a1b5b2a572958095a2856194617490746074b8649864876481649243506296b176b175b1b49150914371b0718071607140715190324051b874a8b19781978276b19496746174876474915091409193719071 box8141_15_gram130_run0_eq (box8141_15_gram130_run32_eq)

def box8141_15_gram130 : Tree 12 := .close 52 0x50b2506265b16071b2615190217051baa1b850988076a1b5b2a572958095a2856194617490746074b8649864876481649243506296b176b175b1b49150914371b0718071607140715190324051b874a8b19781978276b19496746174876474915091409193719071
private theorem box8141_15_gram130_checked : box8141_15_gram130.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram130_run (by decide +kernel)

def box8141_15_gram126 : Tree 12 := .split 14 0x506276b1437160716370724051b890b7b19776b17491b07140717031 1 9 (148757013063599) box8141_15_gram127 box8141_15_gram130
private theorem box8141_15_gram126_checked : box8141_15_gram126.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram126_run box8141_15_gram126_left_eq box8141_15_gram126_right_eq box8141_15_gram127_checked box8141_15_gram130_checked

def box8141_15_gram122 : Tree 12 := .split 1 0xb194 1 7 (46912870445420) box8141_15_gram123 box8141_15_gram126
private theorem box8141_15_gram122_checked : box8141_15_gram122.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram121_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram122_run box8141_15_gram122_left_eq box8141_15_gram122_right_eq box8141_15_gram123_checked box8141_15_gram126_checked

private def box8141_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram121_right.bind (run row8141Orientation.signs 32 0x9271721021b6b2a592a561949674ba71a971a27172402130a1b874a8a1b5a1848764816476b1407151b874a8819761748764816476b1324074a8b1946174876476b1b4914371b197b19461747491))).map Grid.toRows)
private def box8141_15_gram131_run0 : Option (Grid 12) := box8141_15_gram131_run0Rows.map Grid.ofRows
private theorem box8141_15_gram131_run0_eq : (box8141_15_gram121_right.bind (run row8141Orientation.signs 32 0x9271721021b6b2a592a561949674ba71a971a27172402130a1b874a8a1b5a1848764816476b1407151b874a8819761748764816476b1324074a8b1946174876476b1b4914371b197b19461747491)) = box8141_15_gram131_run0 := by decide +kernel

private def box8141_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram131_run0.bind (run row8141Orientation.signs 7 0x9271721021b6b2a592a561949674))).map Grid.toRows)
private def box8141_15_gram131_run32 : Option (Grid 12) := box8141_15_gram131_run32Rows.map Grid.ofRows
private theorem box8141_15_gram131_run32_eq : (box8141_15_gram131_run0.bind (run row8141Orientation.signs 7 0x9271721021b6b2a592a561949674)) = box8141_15_gram131_run32 := by decide +kernel

private theorem box8141_15_gram131_run : box8141_15_gram121_right.bind (run row8141Orientation.signs 39 0x9271721021b6b2a592a561949674ba71a971a27172402130a1b874a8a1b5a1848764816476b1407151b874a8819761748764816476b1324074a8b1946174876476b1b4914371b197b19461747491) = box8141_15_gram131_run32 :=
  run_from_eq row8141Orientation.signs 32 7 0x9271721021b6b2a592a561949674ba71a971a27172402130a1b874a8a1b5a1848764816476b1407151b874a8819761748764816476b1324074a8b1946174876476b1b4914371b197b19461747491 box8141_15_gram131_run0_eq (box8141_15_gram131_run32_eq)

def box8141_15_gram131 : Tree 12 := .close 39 0x9271721021b6b2a592a561949674ba71a971a27172402130a1b874a8a1b5a1848764816476b1407151b874a8819761748764816476b1324074a8b1946174876476b1b4914371b197b19461747491
private theorem box8141_15_gram131_checked : box8141_15_gram131.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram131_run (by decide +kernel)

def box8141_15_gram121 : Tree 12 := .split 18 0x76b1b471b194b471b496b194b47096b776b1b071b194b470b062b0716071b19740717031 1 9 (153489276532321) box8141_15_gram122 box8141_15_gram131
private theorem box8141_15_gram121_checked : box8141_15_gram121.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram121_run box8141_15_gram121_left_eq box8141_15_gram121_right_eq box8141_15_gram122_checked box8141_15_gram131_checked

def box8141_15_gram107 : Tree 12 := .split 0 0x0 1 7 (41234037614814) box8141_15_gram108 box8141_15_gram121
theorem box8141_15_gram107_checked : box8141_15_gram107.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram107_run box8141_15_gram107_left_eq box8141_15_gram107_right_eq box8141_15_gram108_checked box8141_15_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
