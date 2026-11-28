module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1136_right.bind (run row27686Orientation.signs 4 0x9230a0317031a351))).map Grid.toRows)
private def box27686_17_gram1264_run0 : Option (Grid 12) := box27686_17_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1264_run0_eq : (box27686_17_gram1136_right.bind (run row27686Orientation.signs 4 0x9230a0317031a351)) = box27686_17_gram1264_run0 := by decide +kernel

private theorem box27686_17_gram1264_run : box27686_17_gram1136_right.bind (run row27686Orientation.signs 4 0x9230a0317031a351) = box27686_17_gram1264_run0 :=
  box27686_17_gram1264_run0_eq

private def box27686_17_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1264_run0 0 0 3 7 (40188086196931) false).map Grid.toRows)
private def box27686_17_gram1264_left : Option (Grid 12) := box27686_17_gram1264_leftRows.map Grid.ofRows
private theorem box27686_17_gram1264_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1264_run0 0 0 3 7 (40188086196931) false = box27686_17_gram1264_left := by decide +kernel

private def box27686_17_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1264_run0 0 0 3 7 (40188086196931) true).map Grid.toRows)
private def box27686_17_gram1264_right : Option (Grid 12) := box27686_17_gram1264_rightRows.map Grid.ofRows
private theorem box27686_17_gram1264_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1264_run0 0 0 3 7 (40188086196931) true = box27686_17_gram1264_right := by decide +kernel

private def box27686_17_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1264_left.bind (run row27686Orientation.signs 32 0xa653635232a0a94090a3a273527332a0a27332a0b375b79497a3a273a072705132a0a94071a350a3b783a27387a1a4714371a0315031403143a781a787a375a3a1736372a07287a1a3715371703132a075a371a3a273a173a072a471a371703132a071a3a273a073a37170313270))).map Grid.toRows)
private def box27686_17_gram1265_run0 : Option (Grid 12) := box27686_17_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1265_run0_eq : (box27686_17_gram1264_left.bind (run row27686Orientation.signs 32 0xa653635232a0a94090a3a273527332a0a27332a0b375b79497a3a273a072705132a0a94071a350a3b783a27387a1a4714371a0315031403143a781a787a375a3a1736372a07287a1a3715371703132a075a371a3a273a173a072a471a371703132a071a3a273a073a37170313270)) = box27686_17_gram1265_run0 := by decide +kernel

private def box27686_17_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1265_run0.bind (run row27686Orientation.signs 23 0xa653635232a0a94090a3a273527332a0a27332a0b375b79497a3a273a072705132a0a94071a350a3b783a27387a1))).map Grid.toRows)
private def box27686_17_gram1265_run32 : Option (Grid 12) := box27686_17_gram1265_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1265_run32_eq : (box27686_17_gram1265_run0.bind (run row27686Orientation.signs 23 0xa653635232a0a94090a3a273527332a0a27332a0b375b79497a3a273a072705132a0a94071a350a3b783a27387a1)) = box27686_17_gram1265_run32 := by decide +kernel

private theorem box27686_17_gram1265_run : box27686_17_gram1264_left.bind (run row27686Orientation.signs 55 0xa653635232a0a94090a3a273527332a0a27332a0b375b79497a3a273a072705132a0a94071a350a3b783a27387a1a4714371a0315031403143a781a787a375a3a1736372a07287a1a3715371703132a075a371a3a273a173a072a471a371703132a071a3a273a073a37170313270) = box27686_17_gram1265_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa653635232a0a94090a3a273527332a0a27332a0b375b79497a3a273a072705132a0a94071a350a3b783a27387a1a4714371a0315031403143a781a787a375a3a1736372a07287a1a3715371703132a075a371a3a273a173a072a471a371703132a071a3a273a073a37170313270 box27686_17_gram1265_run0_eq (box27686_17_gram1265_run32_eq)

private def box27686_17_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1265_run32 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram1265_left : Option (Grid 12) := box27686_17_gram1265_leftRows.map Grid.ofRows
private theorem box27686_17_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1265_run32 0 0 3 7 (28264891903790) false = box27686_17_gram1265_left := by decide +kernel

private def box27686_17_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1265_run32 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram1265_right : Option (Grid 12) := box27686_17_gram1265_rightRows.map Grid.ofRows
private theorem box27686_17_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1265_run32 0 0 3 7 (28264891903790) true = box27686_17_gram1265_right := by decide +kernel

private def box27686_17_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1265_left.bind (run row27686Orientation.signs 32 0x536232a063b952969675b37597a375a392a352a3b783a273a073a9539543956287a173a196715471a3715371437197419731a0317031762192a032a0a940914043a781a761a5a675b37575a352a371a321a390a3a2735273a1732173a073914376a2a371537143717031))).map Grid.toRows)
private def box27686_17_gram1266_run0 : Option (Grid 12) := box27686_17_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1266_run0_eq : (box27686_17_gram1265_left.bind (run row27686Orientation.signs 32 0x536232a063b952969675b37597a375a392a352a3b783a273a073a9539543956287a173a196715471a3715371437197419731a0317031762192a032a0a940914043a781a761a5a675b37575a352a371a321a390a3a2735273a1732173a073914376a2a371537143717031)) = box27686_17_gram1266_run0 := by decide +kernel

private def box27686_17_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1266_run0.bind (run row27686Orientation.signs 21 0x536232a063b952969675b37597a375a392a352a3b783a273a073a9539543956287a173a196715471a371))).map Grid.toRows)
private def box27686_17_gram1266_run32 : Option (Grid 12) := box27686_17_gram1266_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1266_run32_eq : (box27686_17_gram1266_run0.bind (run row27686Orientation.signs 21 0x536232a063b952969675b37597a375a392a352a3b783a273a073a9539543956287a173a196715471a371)) = box27686_17_gram1266_run32 := by decide +kernel

private theorem box27686_17_gram1266_run : box27686_17_gram1265_left.bind (run row27686Orientation.signs 53 0x536232a063b952969675b37597a375a392a352a3b783a273a073a9539543956287a173a196715471a3715371437197419731a0317031762192a032a0a940914043a781a761a5a675b37575a352a371a321a390a3a2735273a1732173a073914376a2a371537143717031) = box27686_17_gram1266_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x536232a063b952969675b37597a375a392a352a3b783a273a073a9539543956287a173a196715471a3715371437197419731a0317031762192a032a0a940914043a781a761a5a675b37575a352a371a321a390a3a2735273a1732173a073914376a2a371537143717031 box27686_17_gram1266_run0_eq (box27686_17_gram1266_run32_eq)

def box27686_17_gram1266 : Tree 12 := .close 53 0x536232a063b952969675b37597a375a392a352a3b783a273a073a9539543956287a173a196715471a3715371437197419731a0317031762192a032a0a940914043a781a761a5a675b37575a352a371a321a390a3a2735273a1732173a073914376a2a371537143717031
private theorem box27686_17_gram1266_checked : box27686_17_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1265_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1266_run (by decide +kernel)

private def box27686_17_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1265_right.bind (run row27686Orientation.signs 32 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a184715471a37153714371a03170314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a3b783a273a1732173a65376a2a072a37153717031))).map Grid.toRows)
private def box27686_17_gram1267_run0 : Option (Grid 12) := box27686_17_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1267_run0_eq : (box27686_17_gram1265_right.bind (run row27686Orientation.signs 32 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a184715471a37153714371a03170314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a3b783a273a1732173a65376a2a072a37153717031)) = box27686_17_gram1267_run0 := by decide +kernel

private def box27686_17_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1267_run0.bind (run row27686Orientation.signs 32 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a18471))).map Grid.toRows)
private def box27686_17_gram1267_run32 : Option (Grid 12) := box27686_17_gram1267_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1267_run32_eq : (box27686_17_gram1267_run0.bind (run row27686Orientation.signs 32 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a18471)) = box27686_17_gram1267_run32 := by decide +kernel

private def box27686_17_gram1267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1267_run32.bind (run row27686Orientation.signs 32 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a3715371))).map Grid.toRows)
private def box27686_17_gram1267_run64 : Option (Grid 12) := box27686_17_gram1267_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1267_run64_eq : (box27686_17_gram1267_run32.bind (run row27686Orientation.signs 32 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a3715371)) = box27686_17_gram1267_run64 := by decide +kernel

private def box27686_17_gram1267_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1267_run64.bind (run row27686Orientation.signs 25 0x4065609450848564906480648654605490a384936493968385739863a382a072605287328571847164715471437182614031))).map Grid.toRows)
private def box27686_17_gram1267_run96 : Option (Grid 12) := box27686_17_gram1267_run96Rows.map Grid.ofRows
private theorem box27686_17_gram1267_run96_eq : (box27686_17_gram1267_run64.bind (run row27686Orientation.signs 25 0x4065609450848564906480648654605490a384936493968385739863a382a072605287328571847164715471437182614031)) = box27686_17_gram1267_run96 := by decide +kernel

private theorem box27686_17_gram1267_run : box27686_17_gram1265_right.bind (run row27686Orientation.signs 121 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a184715471a37153714371a03170314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a3b783a273a1732173a65376a2a072a37153717031) = box27686_17_gram1267_run96 :=
  run_from_eq row27686Orientation.signs 32 89 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a184715471a37153714371a03170314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a3b783a273a1732173a65376a2a072a37153717031 box27686_17_gram1267_run0_eq (run_from_eq row27686Orientation.signs 32 57 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a18471 box27686_17_gram1267_run32_eq (run_from_eq row27686Orientation.signs 32 25 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a3715371 box27686_17_gram1267_run64_eq (box27686_17_gram1267_run96_eq)))

def box27686_17_gram1267 : Tree 12 := .close 121 0x4065609450848564906480648654605490a384936493968385739863a382a0726052873285718471647154714371826140318621762132a0a940984086b963b996b843a781a798b66475b3756375617575a371a321a390a380a3a273827352732173807387a1b7819671a4718471a37153714371645197419731a0317031503140318621762132a0a9409840914081a7617587a375a371a321a390a380a3b193a2738273a173217380739143a07287a184715471a37153714371a03170314031762132a0a940914084a743a781a761a5a675b37587a375a371a321a390a3b783a273a1732173a65376a2a072a37153717031
private theorem box27686_17_gram1267_checked : box27686_17_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1265_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1267_run (by decide +kernel)

def box27686_17_gram1265 : Tree 12 := .split 55 0xa653635232a0a94090a3a273527332a0a27332a0b375b79497a3a273a072705132a0a94071a350a3b783a27387a1a4714371a0315031403143a781a787a375a3a1736372a07287a1a3715371703132a075a371a3a273a173a072a471a371703132a071a3a273a073a37170313270 3 7 (28264891903790) box27686_17_gram1266 box27686_17_gram1267
private theorem box27686_17_gram1265_checked : box27686_17_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1264_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1265_run box27686_17_gram1265_left_eq box27686_17_gram1265_right_eq box27686_17_gram1266_checked box27686_17_gram1267_checked

private def box27686_17_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1264_right.bind (run row27686Orientation.signs 8 0x327070a2a0317031a17575a371a3a273))).map Grid.toRows)
private def box27686_17_gram1268_run0 : Option (Grid 12) := box27686_17_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1268_run0_eq : (box27686_17_gram1264_right.bind (run row27686Orientation.signs 8 0x327070a2a0317031a17575a371a3a273)) = box27686_17_gram1268_run0 := by decide +kernel

private theorem box27686_17_gram1268_run : box27686_17_gram1264_right.bind (run row27686Orientation.signs 8 0x327070a2a0317031a17575a371a3a273) = box27686_17_gram1268_run0 :=
  box27686_17_gram1268_run0_eq

private def box27686_17_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1268_run0 0 0 1 7 (-48106617224593) false).map Grid.toRows)
private def box27686_17_gram1268_left : Option (Grid 12) := box27686_17_gram1268_leftRows.map Grid.ofRows
private theorem box27686_17_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1268_run0 0 0 1 7 (-48106617224593) false = box27686_17_gram1268_left := by decide +kernel

private def box27686_17_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1268_run0 0 0 1 7 (-48106617224593) true).map Grid.toRows)
private def box27686_17_gram1268_right : Option (Grid 12) := box27686_17_gram1268_rightRows.map Grid.ofRows
private theorem box27686_17_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1268_run0 0 0 1 7 (-48106617224593) true = box27686_17_gram1268_right := by decide +kernel

private def box27686_17_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1268_left.bind (run row27686Orientation.signs 9 0xa27376a232a0a27332a0a273a072a3717031))).map Grid.toRows)
private def box27686_17_gram1269_run0 : Option (Grid 12) := box27686_17_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1269_run0_eq : (box27686_17_gram1268_left.bind (run row27686Orientation.signs 9 0xa27376a232a0a27332a0a273a072a3717031)) = box27686_17_gram1269_run0 := by decide +kernel

private theorem box27686_17_gram1269_run : box27686_17_gram1268_left.bind (run row27686Orientation.signs 9 0xa27376a232a0a27332a0a273a072a3717031) = box27686_17_gram1269_run0 :=
  box27686_17_gram1269_run0_eq

private def box27686_17_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1269_run0 0 0 1 10 (175099027991079) false).map Grid.toRows)
private def box27686_17_gram1269_left : Option (Grid 12) := box27686_17_gram1269_leftRows.map Grid.ofRows
private theorem box27686_17_gram1269_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1269_run0 0 0 1 10 (175099027991079) false = box27686_17_gram1269_left := by decide +kernel

private def box27686_17_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1269_run0 0 0 1 10 (175099027991079) true).map Grid.toRows)
private def box27686_17_gram1269_right : Option (Grid 12) := box27686_17_gram1269_rightRows.map Grid.ofRows
private theorem box27686_17_gram1269_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1269_run0 0 0 1 10 (175099027991079) true = box27686_17_gram1269_right := by decide +kernel

private def box27686_17_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1269_left.bind (run row27686Orientation.signs 6 0x637287a175a1a471a03132a0))).map Grid.toRows)
private def box27686_17_gram1270_run0 : Option (Grid 12) := box27686_17_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1270_run0_eq : (box27686_17_gram1269_left.bind (run row27686Orientation.signs 6 0x637287a175a1a471a03132a0)) = box27686_17_gram1270_run0 := by decide +kernel

private theorem box27686_17_gram1270_run : box27686_17_gram1269_left.bind (run row27686Orientation.signs 6 0x637287a175a1a471a03132a0) = box27686_17_gram1270_run0 :=
  box27686_17_gram1270_run0_eq

private def box27686_17_gram1270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1270_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1270_left : Option (Grid 12) := box27686_17_gram1270_leftRows.map Grid.ofRows
private theorem box27686_17_gram1270_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1270_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1270_left := by decide +kernel

private def box27686_17_gram1270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1270_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1270_right : Option (Grid 12) := box27686_17_gram1270_rightRows.map Grid.ofRows
private theorem box27686_17_gram1270_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1270_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1270_right := by decide +kernel

private def box27686_17_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1270_left.bind (run row27686Orientation.signs 32 0xa94084a7617521a38273762132a081a761a5a273217376a2a62132a021a761a5a67521a3a273a65363525371a031403132a043a787a375a3a2735273a072a37153717031))).map Grid.toRows)
private def box27686_17_gram1271_run0 : Option (Grid 12) := box27686_17_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1271_run0_eq : (box27686_17_gram1270_left.bind (run row27686Orientation.signs 32 0xa94084a7617521a38273762132a081a761a5a273217376a2a62132a021a761a5a67521a3a273a65363525371a031403132a043a787a375a3a2735273a072a37153717031)) = box27686_17_gram1271_run0 := by decide +kernel

private def box27686_17_gram1271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1271_run0.bind (run row27686Orientation.signs 2 0xa94084a7))).map Grid.toRows)
private def box27686_17_gram1271_run32 : Option (Grid 12) := box27686_17_gram1271_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1271_run32_eq : (box27686_17_gram1271_run0.bind (run row27686Orientation.signs 2 0xa94084a7)) = box27686_17_gram1271_run32 := by decide +kernel

private theorem box27686_17_gram1271_run : box27686_17_gram1270_left.bind (run row27686Orientation.signs 34 0xa94084a7617521a38273762132a081a761a5a273217376a2a62132a021a761a5a67521a3a273a65363525371a031403132a043a787a375a3a2735273a072a37153717031) = box27686_17_gram1271_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa94084a7617521a38273762132a081a761a5a273217376a2a62132a021a761a5a67521a3a273a65363525371a031403132a043a787a375a3a2735273a072a37153717031 box27686_17_gram1271_run0_eq (box27686_17_gram1271_run32_eq)

private def box27686_17_gram1271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1271_run32 0 0 1 7 (-58482651220294) false).map Grid.toRows)
private def box27686_17_gram1271_left : Option (Grid 12) := box27686_17_gram1271_leftRows.map Grid.ofRows
private theorem box27686_17_gram1271_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1271_run32 0 0 1 7 (-58482651220294) false = box27686_17_gram1271_left := by decide +kernel

private def box27686_17_gram1271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1271_run32 0 0 1 7 (-58482651220294) true).map Grid.toRows)
private def box27686_17_gram1271_right : Option (Grid 12) := box27686_17_gram1271_rightRows.map Grid.ofRows
private theorem box27686_17_gram1271_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1271_run32 0 0 1 7 (-58482651220294) true = box27686_17_gram1271_right := by decide +kernel

private def box27686_17_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1271_left.bind (run row27686Orientation.signs 32 0x76917681967197617621974086b996b898b6617597a375a32173914396715371973140318621762132a0a9409840914043a781a721a7617597a387a375a390a380a3a273217380739143a072a4718471a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram1272_run0 : Option (Grid 12) := box27686_17_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1272_run0_eq : (box27686_17_gram1271_left.bind (run row27686Orientation.signs 32 0x76917681967197617621974086b996b898b6617597a375a32173914396715371973140318621762132a0a9409840914043a781a721a7617597a387a375a390a380a3a273217380739143a072a4718471a3715371437170317621)) = box27686_17_gram1272_run0 := by decide +kernel

private def box27686_17_gram1272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1272_run0.bind (run row27686Orientation.signs 13 0x76917681967197617621974086b996b898b6617597a375a32173))).map Grid.toRows)
private def box27686_17_gram1272_run32 : Option (Grid 12) := box27686_17_gram1272_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1272_run32_eq : (box27686_17_gram1272_run0.bind (run row27686Orientation.signs 13 0x76917681967197617621974086b996b898b6617597a375a32173)) = box27686_17_gram1272_run32 := by decide +kernel

private theorem box27686_17_gram1272_run : box27686_17_gram1271_left.bind (run row27686Orientation.signs 45 0x76917681967197617621974086b996b898b6617597a375a32173914396715371973140318621762132a0a9409840914043a781a721a7617597a387a375a390a380a3a273217380739143a072a4718471a3715371437170317621) = box27686_17_gram1272_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x76917681967197617621974086b996b898b6617597a375a32173914396715371973140318621762132a0a9409840914043a781a721a7617597a387a375a390a380a3a273217380739143a072a4718471a3715371437170317621 box27686_17_gram1272_run0_eq (box27686_17_gram1272_run32_eq)

def box27686_17_gram1272 : Tree 12 := .close 45 0x76917681967197617621974086b996b898b6617597a375a32173914396715371973140318621762132a0a9409840914043a781a721a7617597a387a375a390a380a3a273217380739143a072a4718471a3715371437170317621
private theorem box27686_17_gram1272_checked : box27686_17_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1271_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1272_run (by decide +kernel)

private def box27686_17_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1271_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617521a3a2738273967197318621762132a09840914081a721a7617587a375a321a390a380a3a2739143a07287a18471a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram1273_run0 : Option (Grid 12) := box27686_17_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1273_run0_eq : (box27686_17_gram1271_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617521a3a2738273967197318621762132a09840914081a721a7617587a375a321a390a380a3a2739143a07287a18471a3715371437170317621)) = box27686_17_gram1273_run0 := by decide +kernel

private def box27686_17_gram1273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1273_run0.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_17_gram1273_run32 : Option (Grid 12) := box27686_17_gram1273_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1273_run32_eq : (box27686_17_gram1273_run0.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_17_gram1273_run32 := by decide +kernel

private theorem box27686_17_gram1273_run : box27686_17_gram1271_right.bind (run row27686Orientation.signs 34 0x862186b996b821a798b6617521a3a2738273967197318621762132a09840914081a721a7617587a375a321a390a380a3a2739143a07287a18471a3715371437170317621) = box27686_17_gram1273_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862186b996b821a798b6617521a3a2738273967197318621762132a09840914081a721a7617587a375a321a390a380a3a2739143a07287a18471a3715371437170317621 box27686_17_gram1273_run0_eq (box27686_17_gram1273_run32_eq)

def box27686_17_gram1273 : Tree 12 := .close 34 0x862186b996b821a798b6617521a3a2738273967197318621762132a09840914081a721a7617587a375a321a390a380a3a2739143a07287a18471a3715371437170317621
private theorem box27686_17_gram1273_checked : box27686_17_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1271_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1273_run (by decide +kernel)

def box27686_17_gram1271 : Tree 12 := .split 34 0xa94084a7617521a38273762132a081a761a5a273217376a2a62132a021a761a5a67521a3a273a65363525371a031403132a043a787a375a3a2735273a072a37153717031 1 7 (-58482651220294) box27686_17_gram1272 box27686_17_gram1273
private theorem box27686_17_gram1271_checked : box27686_17_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1270_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1271_run box27686_17_gram1271_left_eq box27686_17_gram1271_right_eq box27686_17_gram1272_checked box27686_17_gram1273_checked

private def box27686_17_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1270_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a651a62161a582732173a62132a021a761a5a2732173a62132a061a5a273a62132a021a761a5a2732173a65376a2635232a0a940a2735273403132a043a787a3a2736372a072a37153717031))).map Grid.toRows)
private def box27686_17_gram1274_run0 : Option (Grid 12) := box27686_17_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1274_run0_eq : (box27686_17_gram1270_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a651a62161a582732173a62132a021a761a5a2732173a62132a061a5a273a62132a021a761a5a2732173a65376a2635232a0a940a2735273403132a043a787a3a2736372a072a37153717031)) = box27686_17_gram1274_run0 := by decide +kernel

private def box27686_17_gram1274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1274_run0.bind (run row27686Orientation.signs 10 0x61a5a651a62161a5a651a62161a582732173a621))).map Grid.toRows)
private def box27686_17_gram1274_run32 : Option (Grid 12) := box27686_17_gram1274_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1274_run32_eq : (box27686_17_gram1274_run0.bind (run row27686Orientation.signs 10 0x61a5a651a62161a5a651a62161a582732173a621)) = box27686_17_gram1274_run32 := by decide +kernel

private theorem box27686_17_gram1274_run : box27686_17_gram1270_right.bind (run row27686Orientation.signs 42 0x61a5a651a62161a5a651a62161a582732173a62132a021a761a5a2732173a62132a061a5a273a62132a021a761a5a2732173a65376a2635232a0a940a2735273403132a043a787a3a2736372a072a37153717031) = box27686_17_gram1274_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a651a62161a5a651a62161a582732173a62132a021a761a5a2732173a62132a061a5a273a62132a021a761a5a2732173a65376a2635232a0a940a2735273403132a043a787a3a2736372a072a37153717031 box27686_17_gram1274_run0_eq (box27686_17_gram1274_run32_eq)

private def box27686_17_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1274_run32 0 0 1 7 (-58482651220294) false).map Grid.toRows)
private def box27686_17_gram1274_left : Option (Grid 12) := box27686_17_gram1274_leftRows.map Grid.ofRows
private theorem box27686_17_gram1274_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1274_run32 0 0 1 7 (-58482651220294) false = box27686_17_gram1274_left := by decide +kernel

private def box27686_17_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1274_run32 0 0 1 7 (-58482651220294) true).map Grid.toRows)
private def box27686_17_gram1274_right : Option (Grid 12) := box27686_17_gram1274_rightRows.map Grid.ofRows
private theorem box27686_17_gram1274_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1274_run32 0 0 1 7 (-58482651220294) true = box27686_17_gram1274_right := by decide +kernel

private def box27686_17_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1274_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617597a390a380a3a2738273914381a270a280a196718471a05197419731503140318621762132a0a94098402130321084a743a732a721a7617587a381a390a380a3a2732173a07350739143a07275a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram1275_run0 : Option (Grid 12) := box27686_17_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1275_run0_eq : (box27686_17_gram1274_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617597a390a380a3a2738273914381a270a280a196718471a05197419731503140318621762132a0a94098402130321084a743a732a721a7617587a381a390a380a3a2732173a07350739143a07275a1a471a3715371437170317621)) = box27686_17_gram1275_run0 := by decide +kernel

private def box27686_17_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1275_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617597a390a380a3a2738273914381a270a280a196718471a0519741))).map Grid.toRows)
private def box27686_17_gram1275_run32 : Option (Grid 12) := box27686_17_gram1275_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1275_run32_eq : (box27686_17_gram1275_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617597a390a380a3a2738273914381a270a280a196718471a0519741)) = box27686_17_gram1275_run32 := by decide +kernel

private theorem box27686_17_gram1275_run : box27686_17_gram1274_left.bind (run row27686Orientation.signs 61 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617597a390a380a3a2738273914381a270a280a196718471a05197419731503140318621762132a0a94098402130321084a743a732a721a7617587a381a390a380a3a2732173a07350739143a07275a1a471a3715371437170317621) = box27686_17_gram1275_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617597a390a380a3a2738273914381a270a280a196718471a05197419731503140318621762132a0a94098402130321084a743a732a721a7617587a381a390a380a3a2732173a07350739143a07275a1a471a3715371437170317621 box27686_17_gram1275_run0_eq (box27686_17_gram1275_run32_eq)

def box27686_17_gram1275 : Tree 12 := .close 61 0x63b8b39898b696718621762163219840974091402130321086b921a798b6617597a390a380a3a2738273914381a270a280a196718471a05197419731503140318621762132a0a94098402130321084a743a732a721a7617587a381a390a380a3a2732173a07350739143a07275a1a471a3715371437170317621
private theorem box27686_17_gram1275_checked : box27686_17_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1274_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1275_run (by decide +kernel)

private def box27686_17_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1274_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_17_gram1276_run0 : Option (Grid 12) := box27686_17_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1276_run0_eq : (box27686_17_gram1274_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_17_gram1276_run0 := by decide +kernel

private theorem box27686_17_gram1276_run : box27686_17_gram1274_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_17_gram1276_run0 :=
  box27686_17_gram1276_run0_eq

def box27686_17_gram1276 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_17_gram1276_checked : box27686_17_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1274_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1276_run (by decide +kernel)

def box27686_17_gram1274 : Tree 12 := .split 42 0x61a5a651a62161a5a651a62161a582732173a62132a021a761a5a2732173a62132a061a5a273a62132a021a761a5a2732173a65376a2635232a0a940a2735273403132a043a787a3a2736372a072a37153717031 1 7 (-58482651220294) box27686_17_gram1275 box27686_17_gram1276
private theorem box27686_17_gram1274_checked : box27686_17_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1270_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1274_run box27686_17_gram1274_left_eq box27686_17_gram1274_right_eq box27686_17_gram1275_checked box27686_17_gram1276_checked

def box27686_17_gram1270 : Tree 12 := .split 6 0x637287a175a1a471a03132a0 3 7 (52111280490072) box27686_17_gram1271 box27686_17_gram1274
private theorem box27686_17_gram1270_checked : box27686_17_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1269_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1270_run box27686_17_gram1270_left_eq box27686_17_gram1270_right_eq box27686_17_gram1271_checked box27686_17_gram1274_checked

private def box27686_17_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1269_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram1277_run0 : Option (Grid 12) := box27686_17_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1277_run0_eq : (box27686_17_gram1269_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram1277_run0 := by decide +kernel

private theorem box27686_17_gram1277_run : box27686_17_gram1269_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram1277_run0 :=
  box27686_17_gram1277_run0_eq

def box27686_17_gram1277 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram1277_checked : box27686_17_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1269_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1277_run (by decide +kernel)

def box27686_17_gram1269 : Tree 12 := .split 9 0xa27376a232a0a27332a0a273a072a3717031 1 10 (175099027991079) box27686_17_gram1270 box27686_17_gram1277
private theorem box27686_17_gram1269_checked : box27686_17_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1268_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1269_run box27686_17_gram1269_left_eq box27686_17_gram1269_right_eq box27686_17_gram1270_checked box27686_17_gram1277_checked

private def box27686_17_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1268_right.bind (run row27686Orientation.signs 20 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a175a273a07273a1a3717031))).map Grid.toRows)
private def box27686_17_gram1278_run0 : Option (Grid 12) := box27686_17_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1278_run0_eq : (box27686_17_gram1268_right.bind (run row27686Orientation.signs 20 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a175a273a07273a1a3717031)) = box27686_17_gram1278_run0 := by decide +kernel

private theorem box27686_17_gram1278_run : box27686_17_gram1268_right.bind (run row27686Orientation.signs 20 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a175a273a07273a1a3717031) = box27686_17_gram1278_run0 :=
  box27686_17_gram1278_run0_eq

def box27686_17_gram1278 : Tree 12 := .close 20 0xa37273a132a1a231a321321021a7a17575a321a3a27373a1a37132a0a175a273a07273a1a3717031
private theorem box27686_17_gram1278_checked : box27686_17_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1268_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1278_run (by decide +kernel)

def box27686_17_gram1268 : Tree 12 := .split 8 0x327070a2a0317031a17575a371a3a273 1 7 (-48106617224593) box27686_17_gram1269 box27686_17_gram1278
private theorem box27686_17_gram1268_checked : box27686_17_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1264_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1268_run box27686_17_gram1268_left_eq box27686_17_gram1268_right_eq box27686_17_gram1269_checked box27686_17_gram1278_checked

def box27686_17_gram1264 : Tree 12 := .split 4 0x9230a0317031a351 3 7 (40188086196931) box27686_17_gram1265 box27686_17_gram1268
theorem box27686_17_gram1264_checked : box27686_17_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1136_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1264_run box27686_17_gram1264_left_eq box27686_17_gram1264_right_eq box27686_17_gram1265_checked box27686_17_gram1268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
