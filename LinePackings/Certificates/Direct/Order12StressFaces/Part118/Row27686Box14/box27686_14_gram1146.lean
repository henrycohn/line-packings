module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1100_right.bind (run row27686Orientation.signs 4 0x75a154a1a471a351))).map Grid.toRows)
private def box27686_14_gram1146_run0 : Option (Grid 12) := box27686_14_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1146_run0_eq : (box27686_14_gram1100_right.bind (run row27686Orientation.signs 4 0x75a154a1a471a351)) = box27686_14_gram1146_run0 := by decide +kernel

private theorem box27686_14_gram1146_run : box27686_14_gram1100_right.bind (run row27686Orientation.signs 4 0x75a154a1a471a351) = box27686_14_gram1146_run0 :=
  box27686_14_gram1146_run0_eq

private def box27686_14_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1146_run0 0 0 3 7 (86900645242856) false).map Grid.toRows)
private def box27686_14_gram1146_left : Option (Grid 12) := box27686_14_gram1146_leftRows.map Grid.ofRows
private theorem box27686_14_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1146_run0 0 0 3 7 (86900645242856) false = box27686_14_gram1146_left := by decide +kernel

private def box27686_14_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1146_run0 0 0 3 7 (86900645242856) true).map Grid.toRows)
private def box27686_14_gram1146_right : Option (Grid 12) := box27686_14_gram1146_rightRows.map Grid.ofRows
private theorem box27686_14_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1146_run0 0 0 3 7 (86900645242856) true = box27686_14_gram1146_right := by decide +kernel

private def box27686_14_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1146_left.bind (run row27686Orientation.signs 3 0x9541543143a7))).map Grid.toRows)
private def box27686_14_gram1147_run0 : Option (Grid 12) := box27686_14_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1147_run0_eq : (box27686_14_gram1146_left.bind (run row27686Orientation.signs 3 0x9541543143a7)) = box27686_14_gram1147_run0 := by decide +kernel

private theorem box27686_14_gram1147_run : box27686_14_gram1146_left.bind (run row27686Orientation.signs 3 0x9541543143a7) = box27686_14_gram1147_run0 :=
  box27686_14_gram1147_run0_eq

private def box27686_14_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1147_run0 0 0 1 10 (183382146069542) false).map Grid.toRows)
private def box27686_14_gram1147_left : Option (Grid 12) := box27686_14_gram1147_leftRows.map Grid.ofRows
private theorem box27686_14_gram1147_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1147_run0 0 0 1 10 (183382146069542) false = box27686_14_gram1147_left := by decide +kernel

private def box27686_14_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1147_run0 0 0 1 10 (183382146069542) true).map Grid.toRows)
private def box27686_14_gram1147_right : Option (Grid 12) := box27686_14_gram1147_rightRows.map Grid.ofRows
private theorem box27686_14_gram1147_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1147_run0 0 0 1 10 (183382146069542) true = box27686_14_gram1147_right := by decide +kernel

private theorem box27686_14_gram1148_run : box27686_14_gram1147_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram1147_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram1147_left

private def box27686_14_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1147_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram1148_left : Option (Grid 12) := box27686_14_gram1148_leftRows.map Grid.ofRows
private theorem box27686_14_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1147_left 0 0 1 7 (-90676120585679) false = box27686_14_gram1148_left := by decide +kernel

private def box27686_14_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1147_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram1148_right : Option (Grid 12) := box27686_14_gram1148_rightRows.map Grid.ofRows
private theorem box27686_14_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1147_left 0 0 1 7 (-90676120585679) true = box27686_14_gram1148_right := by decide +kernel

private def box27686_14_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1148_left.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_14_gram1149_run0 : Option (Grid 12) := box27686_14_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1149_run0_eq : (box27686_14_gram1148_left.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_14_gram1149_run0 := by decide +kernel

private theorem box27686_14_gram1149_run : box27686_14_gram1148_left.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_14_gram1149_run0 :=
  box27686_14_gram1149_run0_eq

def box27686_14_gram1149 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_14_gram1149_checked : box27686_14_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1148_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1149_run (by decide +kernel)

private def box27686_14_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1148_right.bind (run row27686Orientation.signs 14 0x32a775a3a27332a0a273a351a05153713270507375a1a47170319230))).map Grid.toRows)
private def box27686_14_gram1150_run0 : Option (Grid 12) := box27686_14_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1150_run0_eq : (box27686_14_gram1148_right.bind (run row27686Orientation.signs 14 0x32a775a3a27332a0a273a351a05153713270507375a1a47170319230)) = box27686_14_gram1150_run0 := by decide +kernel

private theorem box27686_14_gram1150_run : box27686_14_gram1148_right.bind (run row27686Orientation.signs 14 0x32a775a3a27332a0a273a351a05153713270507375a1a47170319230) = box27686_14_gram1150_run0 :=
  box27686_14_gram1150_run0_eq

private def box27686_14_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1150_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1150_left : Option (Grid 12) := box27686_14_gram1150_leftRows.map Grid.ofRows
private theorem box27686_14_gram1150_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1150_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1150_left := by decide +kernel

private def box27686_14_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1150_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1150_right : Option (Grid 12) := box27686_14_gram1150_rightRows.map Grid.ofRows
private theorem box27686_14_gram1150_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1150_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1150_right := by decide +kernel

private def box27686_14_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1150_left.bind (run row27686Orientation.signs 1 0x9753))).map Grid.toRows)
private def box27686_14_gram1151_run0 : Option (Grid 12) := box27686_14_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1151_run0_eq : (box27686_14_gram1150_left.bind (run row27686Orientation.signs 1 0x9753)) = box27686_14_gram1151_run0 := by decide +kernel

private theorem box27686_14_gram1151_run : box27686_14_gram1150_left.bind (run row27686Orientation.signs 1 0x9753) = box27686_14_gram1151_run0 :=
  box27686_14_gram1151_run0_eq

private def box27686_14_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1151_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram1151_left : Option (Grid 12) := box27686_14_gram1151_leftRows.map Grid.ofRows
private theorem box27686_14_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1151_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram1151_left := by decide +kernel

private def box27686_14_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1151_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram1151_right : Option (Grid 12) := box27686_14_gram1151_rightRows.map Grid.ofRows
private theorem box27686_14_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1151_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram1151_right := by decide +kernel

private def box27686_14_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1151_left.bind (run row27686Orientation.signs 32 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a743a732a7a675a17587a375a35273a073807363725371a451a3517051543150314031327043a732a787a375a376536372a471a371637153717051753170315031))).map Grid.toRows)
private def box27686_14_gram1152_run0 : Option (Grid 12) := box27686_14_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1152_run0_eq : (box27686_14_gram1151_left.bind (run row27686Orientation.signs 32 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a743a732a7a675a17587a375a35273a073807363725371a451a3517051543150314031327043a732a787a375a376536372a471a371637153717051753170315031)) = box27686_14_gram1152_run0 := by decide +kernel

private def box27686_14_gram1152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1152_run0.bind (run row27686Orientation.signs 32 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a7))).map Grid.toRows)
private def box27686_14_gram1152_run32 : Option (Grid 12) := box27686_14_gram1152_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1152_run32_eq : (box27686_14_gram1152_run0.bind (run row27686Orientation.signs 32 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a7)) = box27686_14_gram1152_run32 := by decide +kernel

private def box27686_14_gram1152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1152_run32.bind (run row27686Orientation.signs 21 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a0))).map Grid.toRows)
private def box27686_14_gram1152_run64 : Option (Grid 12) := box27686_14_gram1152_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1152_run64_eq : (box27686_14_gram1152_run32.bind (run row27686Orientation.signs 21 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a0)) = box27686_14_gram1152_run64 := by decide +kernel

private theorem box27686_14_gram1152_run : box27686_14_gram1151_left.bind (run row27686Orientation.signs 85 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a743a732a7a675a17587a375a35273a073807363725371a451a3517051543150314031327043a732a787a375a376536372a471a371637153717051753170315031) = box27686_14_gram1152_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a743a732a7a675a17587a375a35273a073807363725371a451a3517051543150314031327043a732a787a375a376536372a471a371637153717051753170315031 box27686_14_gram1152_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a7 box27686_14_gram1152_run32_eq (box27686_14_gram1152_run64_eq))

def box27686_14_gram1152 : Tree 12 := .close 85 0x98b6967575a39873954354715371a351862176219740213086b9957696756175987382734031762132a097409540213043a732a761a5a17587a396a375a390a381939873a273a073a6537653954391436352a47154715371a351a051503140313270a9409840974084a743a732a7a675a17587a375a35273a073807363725371a451a3517051543150314031327043a732a787a375a376536372a471a371637153717051753170315031
private theorem box27686_14_gram1152_checked : box27686_14_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1151_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1152_run (by decide +kernel)

private def box27686_14_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1151_right.bind (run row27686Orientation.signs 14 0x213021a761a5a67575a3a2735031327043a732a787a3a471a3717031))).map Grid.toRows)
private def box27686_14_gram1153_run0 : Option (Grid 12) := box27686_14_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1153_run0_eq : (box27686_14_gram1151_right.bind (run row27686Orientation.signs 14 0x213021a761a5a67575a3a2735031327043a732a787a3a471a3717031)) = box27686_14_gram1153_run0 := by decide +kernel

private theorem box27686_14_gram1153_run : box27686_14_gram1151_right.bind (run row27686Orientation.signs 14 0x213021a761a5a67575a3a2735031327043a732a787a3a471a3717031) = box27686_14_gram1153_run0 :=
  box27686_14_gram1153_run0_eq

private def box27686_14_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1153_run0 0 0 1 10 (171793892884059) false).map Grid.toRows)
private def box27686_14_gram1153_left : Option (Grid 12) := box27686_14_gram1153_leftRows.map Grid.ofRows
private theorem box27686_14_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1153_run0 0 0 1 10 (171793892884059) false = box27686_14_gram1153_left := by decide +kernel

private def box27686_14_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1153_run0 0 0 1 10 (171793892884059) true).map Grid.toRows)
private def box27686_14_gram1153_right : Option (Grid 12) := box27686_14_gram1153_rightRows.map Grid.ofRows
private theorem box27686_14_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1153_run0 0 0 1 10 (171793892884059) true = box27686_14_gram1153_right := by decide +kernel

private def box27686_14_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1153_left.bind (run row27686Orientation.signs 32 0x98b698739671876186217621974086b998b661a5827370a29671a0515031a6218621762132a098409740213084a732a721a761a587a3a2738273914390435371a3414031a62132a043a761a5a67580a387a175a180a1a471a051a621))).map Grid.toRows)
private def box27686_14_gram1154_run0 : Option (Grid 12) := box27686_14_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1154_run0_eq : (box27686_14_gram1153_left.bind (run row27686Orientation.signs 32 0x98b698739671876186217621974086b998b661a5827370a29671a0515031a6218621762132a098409740213084a732a721a761a587a3a2738273914390435371a3414031a62132a043a761a5a67580a387a175a180a1a471a051a621)) = box27686_14_gram1154_run0 := by decide +kernel

private def box27686_14_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1154_run0.bind (run row27686Orientation.signs 14 0x98b698739671876186217621974086b998b661a5827370a29671a051))).map Grid.toRows)
private def box27686_14_gram1154_run32 : Option (Grid 12) := box27686_14_gram1154_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1154_run32_eq : (box27686_14_gram1154_run0.bind (run row27686Orientation.signs 14 0x98b698739671876186217621974086b998b661a5827370a29671a051)) = box27686_14_gram1154_run32 := by decide +kernel

private theorem box27686_14_gram1154_run : box27686_14_gram1153_left.bind (run row27686Orientation.signs 46 0x98b698739671876186217621974086b998b661a5827370a29671a0515031a6218621762132a098409740213084a732a721a761a587a3a2738273914390435371a3414031a62132a043a761a5a67580a387a175a180a1a471a051a621) = box27686_14_gram1154_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b698739671876186217621974086b998b661a5827370a29671a0515031a6218621762132a098409740213084a732a721a761a587a3a2738273914390435371a3414031a62132a043a761a5a67580a387a175a180a1a471a051a621 box27686_14_gram1154_run0_eq (box27686_14_gram1154_run32_eq)

def box27686_14_gram1154 : Tree 12 := .close 46 0x98b698739671876186217621974086b998b661a5827370a29671a0515031a6218621762132a098409740213084a732a721a761a587a3a2738273914390435371a3414031a62132a043a761a5a67580a387a175a180a1a471a051a621
private theorem box27686_14_gram1154_checked : box27686_14_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1153_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1154_run (by decide +kernel)

private def box27686_14_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1153_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a341))).map Grid.toRows)
private def box27686_14_gram1155_run0 : Option (Grid 12) := box27686_14_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1155_run0_eq : (box27686_14_gram1153_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a341)) = box27686_14_gram1155_run0 := by decide +kernel

private theorem box27686_14_gram1155_run : box27686_14_gram1153_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a341) = box27686_14_gram1155_run0 :=
  box27686_14_gram1155_run0_eq

def box27686_14_gram1155 : Tree 12 := .close 5 0x312032a721a7a273a341
private theorem box27686_14_gram1155_checked : box27686_14_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1153_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1155_run (by decide +kernel)

def box27686_14_gram1153 : Tree 12 := .split 14 0x213021a761a5a67575a3a2735031327043a732a787a3a471a3717031 1 10 (171793892884059) box27686_14_gram1154 box27686_14_gram1155
private theorem box27686_14_gram1153_checked : box27686_14_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1151_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1153_run box27686_14_gram1153_left_eq box27686_14_gram1153_right_eq box27686_14_gram1154_checked box27686_14_gram1155_checked

def box27686_14_gram1151 : Tree 12 := .split 1 0x9753 1 7 (-79087867400196) box27686_14_gram1152 box27686_14_gram1153
private theorem box27686_14_gram1151_checked : box27686_14_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1150_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1151_run box27686_14_gram1151_left_eq box27686_14_gram1151_right_eq box27686_14_gram1152_checked box27686_14_gram1153_checked

private def box27686_14_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1150_right.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0213032a761a5a67587a375a3a273527363725371a3515031403132a043a742a732a775a3a2735371a451a351543132a043a732a775a3a27397535371753132a0))).map Grid.toRows)
private def box27686_14_gram1156_run0 : Option (Grid 12) := box27686_14_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1156_run0_eq : (box27686_14_gram1150_right.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0213032a761a5a67587a375a3a273527363725371a3515031403132a043a742a732a775a3a2735371a451a351543132a043a732a775a3a27397535371753132a0)) = box27686_14_gram1156_run0 := by decide +kernel

private def box27686_14_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1156_run0.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0))).map Grid.toRows)
private def box27686_14_gram1156_run32 : Option (Grid 12) := box27686_14_gram1156_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1156_run32_eq : (box27686_14_gram1156_run0.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0)) = box27686_14_gram1156_run32 := by decide +kernel

private def box27686_14_gram1156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1156_run32.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540))).map Grid.toRows)
private def box27686_14_gram1156_run64 : Option (Grid 12) := box27686_14_gram1156_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1156_run64_eq : (box27686_14_gram1156_run32.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540)) = box27686_14_gram1156_run64 := by decide +kernel

private def box27686_14_gram1156_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1156_run64.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a9409840))).map Grid.toRows)
private def box27686_14_gram1156_run96 : Option (Grid 12) := box27686_14_gram1156_run96Rows.map Grid.ofRows
private theorem box27686_14_gram1156_run96_eq : (box27686_14_gram1156_run64.bind (run row27686Orientation.signs 32 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a9409840)) = box27686_14_gram1156_run96 := by decide +kernel

private def box27686_14_gram1156_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1156_run96.bind (run row27686Orientation.signs 26 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a0984095402130))).map Grid.toRows)
private def box27686_14_gram1156_run128 : Option (Grid 12) := box27686_14_gram1156_run128Rows.map Grid.ofRows
private theorem box27686_14_gram1156_run128_eq : (box27686_14_gram1156_run96.bind (run row27686Orientation.signs 26 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a0984095402130)) = box27686_14_gram1156_run128 := by decide +kernel

private theorem box27686_14_gram1156_run : box27686_14_gram1150_right.bind (run row27686Orientation.signs 154 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0213032a761a5a67587a375a3a273527363725371a3515031403132a043a742a732a775a3a2735371a451a351543132a043a732a775a3a27397535371753132a0) = box27686_14_gram1156_run128 :=
  run_from_eq row27686Orientation.signs 32 122 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0213032a761a5a67587a375a3a273527363725371a3515031403132a043a742a732a775a3a2735371a451a351543132a043a732a775a3a27397535371753132a0 box27686_14_gram1156_run0_eq (run_from_eq row27686Orientation.signs 32 90 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0 box27686_14_gram1156_run32_eq (run_from_eq row27686Orientation.signs 32 58 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540 box27686_14_gram1156_run64_eq (run_from_eq row27686Orientation.signs 32 26 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a9409840 box27686_14_gram1156_run96_eq (box27686_14_gram1156_run128_eq))))

def box27686_14_gram1156 : Tree 12 := .close 154 0x916363b996b898b6b3a661a5967563759174975475a39753a653b3a2ba9254715371a351a62186217621632132a098409540213086b984a732a798b6b296957661a5967587a375a392a3a2738273a0738073a9539753a65381a2a472703254715371a3514231a62186217621632132a0a940984097409540213086b984a732a7957661a5967587a396a375a3a2738273a0738073a65381a2703254715371a35170515031a6217621632132a0a940984097409540213084a732a7617587a375a3a2738273a0738073703254715371a3515031762132a0213032a761a575a3a273a653765363525371a35170515231a621632132a0213032a761a5a67587a375a3a273527363725371a3515031403132a043a742a732a775a3a2735371a451a351543132a043a732a775a3a27397535371753132a0
private theorem box27686_14_gram1156_checked : box27686_14_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1150_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1156_run (by decide +kernel)

def box27686_14_gram1150 : Tree 12 := .split 14 0x32a775a3a27332a0a273a351a05153713270507375a1a47170319230 3 7 (74934844523091) box27686_14_gram1151 box27686_14_gram1156
private theorem box27686_14_gram1150_checked : box27686_14_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1148_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1150_run box27686_14_gram1150_left_eq box27686_14_gram1150_right_eq box27686_14_gram1151_checked box27686_14_gram1156_checked

def box27686_14_gram1148 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram1149 box27686_14_gram1150
private theorem box27686_14_gram1148_checked : box27686_14_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1147_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1148_run box27686_14_gram1148_left_eq box27686_14_gram1148_right_eq box27686_14_gram1149_checked box27686_14_gram1150_checked

private def box27686_14_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1147_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_14_gram1157_run0 : Option (Grid 12) := box27686_14_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1157_run0_eq : (box27686_14_gram1147_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_14_gram1157_run0 := by decide +kernel

private theorem box27686_14_gram1157_run : box27686_14_gram1147_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_14_gram1157_run0 :=
  box27686_14_gram1157_run0_eq

def box27686_14_gram1157 : Tree 12 := .close 1 0xa031
private theorem box27686_14_gram1157_checked : box27686_14_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1147_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1157_run (by decide +kernel)

def box27686_14_gram1147 : Tree 12 := .split 3 0x9541543143a7 1 10 (183382146069542) box27686_14_gram1148 box27686_14_gram1157
private theorem box27686_14_gram1147_checked : box27686_14_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1146_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1147_run box27686_14_gram1147_left_eq box27686_14_gram1147_right_eq box27686_14_gram1148_checked box27686_14_gram1157_checked

private def box27686_14_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1146_right.bind (run row27686Orientation.signs 4 0x753171a575a37531))).map Grid.toRows)
private def box27686_14_gram1158_run0 : Option (Grid 12) := box27686_14_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1158_run0_eq : (box27686_14_gram1146_right.bind (run row27686Orientation.signs 4 0x753171a575a37531)) = box27686_14_gram1158_run0 := by decide +kernel

private theorem box27686_14_gram1158_run : box27686_14_gram1146_right.bind (run row27686Orientation.signs 4 0x753171a575a37531) = box27686_14_gram1158_run0 :=
  box27686_14_gram1158_run0_eq

def box27686_14_gram1158 : Tree 12 := .close 4 0x753171a575a37531
private theorem box27686_14_gram1158_checked : box27686_14_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1146_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1158_run (by decide +kernel)

def box27686_14_gram1146 : Tree 12 := .split 4 0x75a154a1a471a351 3 7 (86900645242856) box27686_14_gram1147 box27686_14_gram1158
theorem box27686_14_gram1146_checked : box27686_14_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1100_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1146_run box27686_14_gram1146_left_eq box27686_14_gram1146_right_eq box27686_14_gram1147_checked box27686_14_gram1158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
