module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram772_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351))).map Grid.toRows)
private def box27686_6_gram816_run0 : Option (Grid 12) := box27686_6_gram816_run0Rows.map Grid.ofRows
private theorem box27686_6_gram816_run0_eq : (box27686_6_gram772_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351)) = box27686_6_gram816_run0 := by decide +kernel

private theorem box27686_6_gram816_run : box27686_6_gram772_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351) = box27686_6_gram816_run0 :=
  box27686_6_gram816_run0_eq

private def box27686_6_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram816_run0 0 0 3 7 (84315997921454) false).map Grid.toRows)
private def box27686_6_gram816_left : Option (Grid 12) := box27686_6_gram816_leftRows.map Grid.ofRows
private theorem box27686_6_gram816_left_eq : splitChild? row27686Orientation.signs box27686_6_gram816_run0 0 0 3 7 (84315997921454) false = box27686_6_gram816_left := by decide +kernel

private def box27686_6_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram816_run0 0 0 3 7 (84315997921454) true).map Grid.toRows)
private def box27686_6_gram816_right : Option (Grid 12) := box27686_6_gram816_rightRows.map Grid.ofRows
private theorem box27686_6_gram816_right_eq : splitChild? row27686Orientation.signs box27686_6_gram816_run0 0 0 3 7 (84315997921454) true = box27686_6_gram816_right := by decide +kernel

private def box27686_6_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram816_left.bind (run row27686Orientation.signs 3 0x9541543143a7))).map Grid.toRows)
private def box27686_6_gram817_run0 : Option (Grid 12) := box27686_6_gram817_run0Rows.map Grid.ofRows
private theorem box27686_6_gram817_run0_eq : (box27686_6_gram816_left.bind (run row27686Orientation.signs 3 0x9541543143a7)) = box27686_6_gram817_run0 := by decide +kernel

private theorem box27686_6_gram817_run : box27686_6_gram816_left.bind (run row27686Orientation.signs 3 0x9541543143a7) = box27686_6_gram817_run0 :=
  box27686_6_gram817_run0_eq

private def box27686_6_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram817_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram817_left : Option (Grid 12) := box27686_6_gram817_leftRows.map Grid.ofRows
private theorem box27686_6_gram817_left_eq : splitChild? row27686Orientation.signs box27686_6_gram817_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram817_left := by decide +kernel

private def box27686_6_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram817_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram817_right : Option (Grid 12) := box27686_6_gram817_rightRows.map Grid.ofRows
private theorem box27686_6_gram817_right_eq : splitChild? row27686Orientation.signs box27686_6_gram817_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram817_right := by decide +kernel

private def box27686_6_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram817_left.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531))).map Grid.toRows)
private def box27686_6_gram818_run0 : Option (Grid 12) := box27686_6_gram818_run0Rows.map Grid.ofRows
private theorem box27686_6_gram818_run0_eq : (box27686_6_gram817_left.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531)) = box27686_6_gram818_run0 := by decide +kernel

private theorem box27686_6_gram818_run : box27686_6_gram817_left.bind (run row27686Orientation.signs 5 0x753171a5a17575a37531) = box27686_6_gram818_run0 :=
  box27686_6_gram818_run0_eq

def box27686_6_gram818 : Tree 12 := .close 5 0x753171a5a17575a37531
private theorem box27686_6_gram818_checked : box27686_6_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram817_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram818_run (by decide +kernel)

private theorem box27686_6_gram819_run : box27686_6_gram817_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram817_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram817_right

private def box27686_6_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram817_right 0 0 1 10 (181412733312198) false).map Grid.toRows)
private def box27686_6_gram819_left : Option (Grid 12) := box27686_6_gram819_leftRows.map Grid.ofRows
private theorem box27686_6_gram819_left_eq : splitChild? row27686Orientation.signs box27686_6_gram817_right 0 0 1 10 (181412733312198) false = box27686_6_gram819_left := by decide +kernel

private def box27686_6_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram817_right 0 0 1 10 (181412733312198) true).map Grid.toRows)
private def box27686_6_gram819_right : Option (Grid 12) := box27686_6_gram819_rightRows.map Grid.ofRows
private theorem box27686_6_gram819_right_eq : splitChild? row27686Orientation.signs box27686_6_gram817_right 0 0 1 10 (181412733312198) true = box27686_6_gram819_right := by decide +kernel

private def box27686_6_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram819_left.bind (run row27686Orientation.signs 16 0xa27332a09540a351a05154314031507354715371705143a761a5a27375a1a471))).map Grid.toRows)
private def box27686_6_gram820_run0 : Option (Grid 12) := box27686_6_gram820_run0Rows.map Grid.ofRows
private theorem box27686_6_gram820_run0_eq : (box27686_6_gram819_left.bind (run row27686Orientation.signs 16 0xa27332a09540a351a05154314031507354715371705143a761a5a27375a1a471)) = box27686_6_gram820_run0 := by decide +kernel

private theorem box27686_6_gram820_run : box27686_6_gram819_left.bind (run row27686Orientation.signs 16 0xa27332a09540a351a05154314031507354715371705143a761a5a27375a1a471) = box27686_6_gram820_run0 :=
  box27686_6_gram820_run0_eq

private def box27686_6_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram820_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram820_left : Option (Grid 12) := box27686_6_gram820_leftRows.map Grid.ofRows
private theorem box27686_6_gram820_left_eq : splitChild? row27686Orientation.signs box27686_6_gram820_run0 0 0 3 7 (72239506832321) false = box27686_6_gram820_left := by decide +kernel

private def box27686_6_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram820_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram820_right : Option (Grid 12) := box27686_6_gram820_rightRows.map Grid.ofRows
private theorem box27686_6_gram820_right_eq : splitChild? row27686Orientation.signs box27686_6_gram820_run0 0 0 3 7 (72239506832321) true = box27686_6_gram820_right := by decide +kernel

private def box27686_6_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram820_left.bind (run row27686Orientation.signs 1 0x9753))).map Grid.toRows)
private def box27686_6_gram821_run0 : Option (Grid 12) := box27686_6_gram821_run0Rows.map Grid.ofRows
private theorem box27686_6_gram821_run0_eq : (box27686_6_gram820_left.bind (run row27686Orientation.signs 1 0x9753)) = box27686_6_gram821_run0 := by decide +kernel

private theorem box27686_6_gram821_run : box27686_6_gram820_left.bind (run row27686Orientation.signs 1 0x9753) = box27686_6_gram821_run0 :=
  box27686_6_gram821_run0_eq

private def box27686_6_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram821_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram821_left : Option (Grid 12) := box27686_6_gram821_leftRows.map Grid.ofRows
private theorem box27686_6_gram821_left_eq : splitChild? row27686Orientation.signs box27686_6_gram821_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram821_left := by decide +kernel

private def box27686_6_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram821_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram821_right : Option (Grid 12) := box27686_6_gram821_rightRows.map Grid.ofRows
private theorem box27686_6_gram821_right_eq : splitChild? row27686Orientation.signs box27686_6_gram821_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram821_right := by decide +kernel

private def box27686_6_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram821_left.bind (run row27686Orientation.signs 32 0x98b6862186b998b6967561759671862176219540213061a5a67575a3819398739573827376a254315031a62132a0213061a58793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a3414031327043a732a787a3a471a3715371437175317031))).map Grid.toRows)
private def box27686_6_gram822_run0 : Option (Grid 12) := box27686_6_gram822_run0Rows.map Grid.ofRows
private theorem box27686_6_gram822_run0_eq : (box27686_6_gram821_left.bind (run row27686Orientation.signs 32 0x98b6862186b998b6967561759671862176219540213061a5a67575a3819398739573827376a254315031a62132a0213061a58793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a3414031327043a732a787a3a471a3715371437175317031)) = box27686_6_gram822_run0 := by decide +kernel

private def box27686_6_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram822_run0.bind (run row27686Orientation.signs 23 0x98b6862186b998b6967561759671862176219540213061a5a67575a3819398739573827376a254315031a62132a0))).map Grid.toRows)
private def box27686_6_gram822_run32 : Option (Grid 12) := box27686_6_gram822_run32Rows.map Grid.ofRows
private theorem box27686_6_gram822_run32_eq : (box27686_6_gram822_run0.bind (run row27686Orientation.signs 23 0x98b6862186b998b6967561759671862176219540213061a5a67575a3819398739573827376a254315031a62132a0)) = box27686_6_gram822_run32 := by decide +kernel

private theorem box27686_6_gram822_run : box27686_6_gram821_left.bind (run row27686Orientation.signs 55 0x98b6862186b998b6967561759671862176219540213061a5a67575a3819398739573827376a254315031a62132a0213061a58793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a3414031327043a732a787a3a471a3715371437175317031) = box27686_6_gram822_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b6862186b998b6967561759671862176219540213061a5a67575a3819398739573827376a254315031a62132a0213061a58793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a3414031327043a732a787a3a471a3715371437175317031 box27686_6_gram822_run0_eq (box27686_6_gram822_run32_eq)

def box27686_6_gram822 : Tree 12 := .close 55 0x98b6862186b998b6967561759671862176219540213061a5a67575a3819398739573827376a254315031a62132a0213061a58793a2735371a62132a0984097409140213084a732a761a5a67587a375a3a27380739143a3414031327043a732a787a3a471a3715371437175317031
private theorem box27686_6_gram822_checked : box27686_6_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram821_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram822_run (by decide +kernel)

private def box27686_6_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram821_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b9967561759671957176219840974091402130321021a761a575a3a2738273807376a2a62132a0213084a721a787a3a2734031327082a732a79143a07287a1a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram823_run0 : Option (Grid 12) := box27686_6_gram823_run0Rows.map Grid.ofRows
private theorem box27686_6_gram823_run0_eq : (box27686_6_gram821_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b9967561759671957176219840974091402130321021a761a575a3a2738273807376a2a62132a0213084a721a787a3a2734031327082a732a79143a07287a1a471a371537143717031)) = box27686_6_gram823_run0 := by decide +kernel

private def box27686_6_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram823_run0.bind (run row27686Orientation.signs 10 0x96b898b696718621762186b99675617596719571))).map Grid.toRows)
private def box27686_6_gram823_run32 : Option (Grid 12) := box27686_6_gram823_run32Rows.map Grid.ofRows
private theorem box27686_6_gram823_run32_eq : (box27686_6_gram823_run0.bind (run row27686Orientation.signs 10 0x96b898b696718621762186b99675617596719571)) = box27686_6_gram823_run32 := by decide +kernel

private theorem box27686_6_gram823_run : box27686_6_gram821_right.bind (run row27686Orientation.signs 42 0x96b898b696718621762186b9967561759671957176219840974091402130321021a761a575a3a2738273807376a2a62132a0213084a721a787a3a2734031327082a732a79143a07287a1a471a371537143717031) = box27686_6_gram823_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b696718621762186b9967561759671957176219840974091402130321021a761a575a3a2738273807376a2a62132a0213084a721a787a3a2734031327082a732a79143a07287a1a471a371537143717031 box27686_6_gram823_run0_eq (box27686_6_gram823_run32_eq)

def box27686_6_gram823 : Tree 12 := .close 42 0x96b898b696718621762186b9967561759671957176219840974091402130321021a761a575a3a2738273807376a2a62132a0213084a721a787a3a2734031327082a732a79143a07287a1a471a371537143717031
private theorem box27686_6_gram823_checked : box27686_6_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram821_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram823_run (by decide +kernel)

def box27686_6_gram821 : Tree 12 := .split 1 0x9753 1 7 (-75657216299185) box27686_6_gram822 box27686_6_gram823
private theorem box27686_6_gram821_checked : box27686_6_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram820_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram821_run box27686_6_gram821_left_eq box27686_6_gram821_right_eq box27686_6_gram822_checked box27686_6_gram823_checked

private def box27686_6_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram820_right.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0213032a761a575a3a2735371a351a62132a0213075a3a27391435371403132a043a732a775a3a273a451a351543132a043a732a7a273807397535371703132a0))).map Grid.toRows)
private def box27686_6_gram824_run0 : Option (Grid 12) := box27686_6_gram824_run0Rows.map Grid.ofRows
private theorem box27686_6_gram824_run0_eq : (box27686_6_gram820_right.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0213032a761a575a3a2735371a351a62132a0213075a3a27391435371403132a043a732a775a3a273a451a351543132a043a732a7a273807397535371703132a0)) = box27686_6_gram824_run0 := by decide +kernel

private def box27686_6_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram824_run0.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0))).map Grid.toRows)
private def box27686_6_gram824_run32 : Option (Grid 12) := box27686_6_gram824_run32Rows.map Grid.ofRows
private theorem box27686_6_gram824_run32_eq : (box27686_6_gram824_run0.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0)) = box27686_6_gram824_run32 := by decide +kernel

private def box27686_6_gram824_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram824_run32.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351))).map Grid.toRows)
private def box27686_6_gram824_run64 : Option (Grid 12) := box27686_6_gram824_run64Rows.map Grid.ofRows
private theorem box27686_6_gram824_run64_eq : (box27686_6_gram824_run32.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351)) = box27686_6_gram824_run64 := by decide +kernel

private def box27686_6_gram824_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram824_run64.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b9))).map Grid.toRows)
private def box27686_6_gram824_run96 : Option (Grid 12) := box27686_6_gram824_run96Rows.map Grid.ofRows
private theorem box27686_6_gram824_run96_eq : (box27686_6_gram824_run64.bind (run row27686Orientation.signs 32 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b9)) = box27686_6_gram824_run96 := by decide +kernel

private def box27686_6_gram824_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram824_run96.bind (run row27686Orientation.signs 24 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273))).map Grid.toRows)
private def box27686_6_gram824_run128 : Option (Grid 12) := box27686_6_gram824_run128Rows.map Grid.ofRows
private theorem box27686_6_gram824_run128_eq : (box27686_6_gram824_run96.bind (run row27686Orientation.signs 24 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273)) = box27686_6_gram824_run128 := by decide +kernel

private theorem box27686_6_gram824_run : box27686_6_gram820_right.bind (run row27686Orientation.signs 152 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0213032a761a575a3a2735371a351a62132a0213075a3a27391435371403132a043a732a775a3a273a451a351543132a043a732a7a273807397535371703132a0) = box27686_6_gram824_run128 :=
  run_from_eq row27686Orientation.signs 32 120 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0213032a761a575a3a2735371a351a62132a0213075a3a27391435371403132a043a732a775a3a273a451a351543132a043a732a7a273807397535371703132a0 box27686_6_gram824_run0_eq (run_from_eq row27686Orientation.signs 32 88 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0 box27686_6_gram824_run32_eq (run_from_eq row27686Orientation.signs 32 56 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351 box27686_6_gram824_run64_eq (run_from_eq row27686Orientation.signs 32 24 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b9 box27686_6_gram824_run96_eq (box27686_6_gram824_run128_eq))))

private def box27686_6_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram824_run128 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram824_left : Option (Grid 12) := box27686_6_gram824_leftRows.map Grid.ofRows
private theorem box27686_6_gram824_left_eq : splitChild? row27686Orientation.signs box27686_6_gram824_run128 0 0 1 7 (-75657216299185) false = box27686_6_gram824_left := by decide +kernel

private def box27686_6_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram824_run128 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram824_right : Option (Grid 12) := box27686_6_gram824_rightRows.map Grid.ofRows
private theorem box27686_6_gram824_right_eq : splitChild? row27686Orientation.signs box27686_6_gram824_run128 0 0 1 7 (-75657216299185) true = box27686_6_gram824_right := by decide +kernel

private def box27686_6_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram824_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_6_gram825_run0 : Option (Grid 12) := box27686_6_gram825_run0Rows.map Grid.ofRows
private theorem box27686_6_gram825_run0_eq : (box27686_6_gram824_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_6_gram825_run0 := by decide +kernel

private theorem box27686_6_gram825_run : box27686_6_gram824_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_6_gram825_run0 :=
  box27686_6_gram825_run0_eq

def box27686_6_gram825 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_6_gram825_checked : box27686_6_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram824_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram825_run (by decide +kernel)

private def box27686_6_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram824_right.bind (run row27686Orientation.signs 32 0x7196917696a561a5a9749174976497a36493a193a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130))).map Grid.toRows)
private def box27686_6_gram826_run0 : Option (Grid 12) := box27686_6_gram826_run0Rows.map Grid.ofRows
private theorem box27686_6_gram826_run0_eq : (box27686_6_gram824_right.bind (run row27686Orientation.signs 32 0x7196917696a561a5a9749174976497a36493a193a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130)) = box27686_6_gram826_run0 := by decide +kernel

private def box27686_6_gram826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram826_run0.bind (run row27686Orientation.signs 28 0x7196917696a561a5a9749174976497a36493a193a983a6739543a472a3729671647154715371a6519741543142317621a3216321a9409840))).map Grid.toRows)
private def box27686_6_gram826_run32 : Option (Grid 12) := box27686_6_gram826_run32Rows.map Grid.ofRows
private theorem box27686_6_gram826_run32_eq : (box27686_6_gram826_run0.bind (run row27686Orientation.signs 28 0x7196917696a561a5a9749174976497a36493a193a983a6739543a472a3729671647154715371a6519741543142317621a3216321a9409840)) = box27686_6_gram826_run32 := by decide +kernel

private theorem box27686_6_gram826_run : box27686_6_gram824_right.bind (run row27686Orientation.signs 60 0x7196917696a561a5a9749174976497a36493a193a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130) = box27686_6_gram826_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7196917696a561a5a9749174976497a36493a193a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130 box27686_6_gram826_run0_eq (box27686_6_gram826_run32_eq)

def box27686_6_gram826 : Tree 12 := .close 60 0x7196917696a561a5a9749174976497a36493a193a983a6739543a472a3729671647154715371a6519741543142317621a3216321a94098402130321084a742a732a721a798b69576917661a563756394a273a07380739143a07275a1a67196719571a4716471a37143718761a65170318621762132a02130
private theorem box27686_6_gram826_checked : box27686_6_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram824_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram826_run (by decide +kernel)

def box27686_6_gram824 : Tree 12 := .split 152 0x86b932a798b6917661a5a27382739671a651a351a6218621762132a09840213086b984a732a798b6917661a587a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a09840213086b984a732a798b6917661a587a375a3a273827396715371a651a351a6218621762132a098409740213084a732a7917661a587a375a3a273827396715371a651a351a62161a575a3a2735371a651a35170515031a621762132a09740213032a7617587a375a3a27353716451a351762132a061a575a3a27376a25371a351a62132a0213032a761a575a3a2735371a351a62132a0213075a3a27391435371403132a043a732a775a3a273a451a351543132a043a732a7a273807397535371703132a0 1 7 (-75657216299185) box27686_6_gram825 box27686_6_gram826
private theorem box27686_6_gram824_checked : box27686_6_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram820_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram824_run box27686_6_gram824_left_eq box27686_6_gram824_right_eq box27686_6_gram825_checked box27686_6_gram826_checked

def box27686_6_gram820 : Tree 12 := .split 16 0xa27332a09540a351a05154314031507354715371705143a761a5a27375a1a471 3 7 (72239506832321) box27686_6_gram821 box27686_6_gram824
private theorem box27686_6_gram820_checked : box27686_6_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram819_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram820_run box27686_6_gram820_left_eq box27686_6_gram820_right_eq box27686_6_gram821_checked box27686_6_gram824_checked

private def box27686_6_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram819_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_6_gram827_run0 : Option (Grid 12) := box27686_6_gram827_run0Rows.map Grid.ofRows
private theorem box27686_6_gram827_run0_eq : (box27686_6_gram819_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_6_gram827_run0 := by decide +kernel

private theorem box27686_6_gram827_run : box27686_6_gram819_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_6_gram827_run0 :=
  box27686_6_gram827_run0_eq

def box27686_6_gram827 : Tree 12 := .close 1 0xa031
private theorem box27686_6_gram827_checked : box27686_6_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram819_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram827_run (by decide +kernel)

def box27686_6_gram819 : Tree 12 := .split 0 0x0 1 10 (181412733312198) box27686_6_gram820 box27686_6_gram827
private theorem box27686_6_gram819_checked : box27686_6_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram819_run box27686_6_gram819_left_eq box27686_6_gram819_right_eq box27686_6_gram820_checked box27686_6_gram827_checked

def box27686_6_gram817 : Tree 12 := .split 3 0x9541543143a7 1 7 (-87423006527693) box27686_6_gram818 box27686_6_gram819
private theorem box27686_6_gram817_checked : box27686_6_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram816_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram817_run box27686_6_gram817_left_eq box27686_6_gram817_right_eq box27686_6_gram818_checked box27686_6_gram819_checked

private def box27686_6_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram816_right.bind (run row27686Orientation.signs 5 0xa175753171a575a37531))).map Grid.toRows)
private def box27686_6_gram828_run0 : Option (Grid 12) := box27686_6_gram828_run0Rows.map Grid.ofRows
private theorem box27686_6_gram828_run0_eq : (box27686_6_gram816_right.bind (run row27686Orientation.signs 5 0xa175753171a575a37531)) = box27686_6_gram828_run0 := by decide +kernel

private theorem box27686_6_gram828_run : box27686_6_gram816_right.bind (run row27686Orientation.signs 5 0xa175753171a575a37531) = box27686_6_gram828_run0 :=
  box27686_6_gram828_run0_eq

def box27686_6_gram828 : Tree 12 := .close 5 0xa175753171a575a37531
private theorem box27686_6_gram828_checked : box27686_6_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram816_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram828_run (by decide +kernel)

def box27686_6_gram816 : Tree 12 := .split 4 0x75a154a1a451a351 3 7 (84315997921454) box27686_6_gram817 box27686_6_gram828
theorem box27686_6_gram816_checked : box27686_6_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram772_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram816_run box27686_6_gram816_left_eq box27686_6_gram816_right_eq box27686_6_gram817_checked box27686_6_gram828_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
