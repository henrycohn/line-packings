module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1360_right.bind (run row27686Orientation.signs 6 0x327087a3a273a072a3717031))).map Grid.toRows)
private def box27686_23_gram1374_run0 : Option (Grid 12) := box27686_23_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1374_run0_eq : (box27686_23_gram1360_right.bind (run row27686Orientation.signs 6 0x327087a3a273a072a3717031)) = box27686_23_gram1374_run0 := by decide +kernel

private theorem box27686_23_gram1374_run : box27686_23_gram1360_right.bind (run row27686Orientation.signs 6 0x327087a3a273a072a3717031) = box27686_23_gram1374_run0 :=
  box27686_23_gram1374_run0_eq

private def box27686_23_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1374_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1374_left : Option (Grid 12) := box27686_23_gram1374_leftRows.map Grid.ofRows
private theorem box27686_23_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1374_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1374_left := by decide +kernel

private def box27686_23_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1374_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1374_right : Option (Grid 12) := box27686_23_gram1374_rightRows.map Grid.ofRows
private theorem box27686_23_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1374_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1374_right := by decide +kernel

private def box27686_23_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1374_left.bind (run row27686Orientation.signs 3 0x9830807375a1))).map Grid.toRows)
private def box27686_23_gram1375_run0 : Option (Grid 12) := box27686_23_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1375_run0_eq : (box27686_23_gram1374_left.bind (run row27686Orientation.signs 3 0x9830807375a1)) = box27686_23_gram1375_run0 := by decide +kernel

private theorem box27686_23_gram1375_run : box27686_23_gram1374_left.bind (run row27686Orientation.signs 3 0x9830807375a1) = box27686_23_gram1375_run0 :=
  box27686_23_gram1375_run0_eq

private def box27686_23_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1375_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1375_left : Option (Grid 12) := box27686_23_gram1375_leftRows.map Grid.ofRows
private theorem box27686_23_gram1375_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1375_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1375_left := by decide +kernel

private def box27686_23_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1375_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1375_right : Option (Grid 12) := box27686_23_gram1375_rightRows.map Grid.ofRows
private theorem box27686_23_gram1375_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1375_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1375_right := by decide +kernel

private def box27686_23_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1375_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031))).map Grid.toRows)
private def box27686_23_gram1376_run0 : Option (Grid 12) := box27686_23_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1376_run0_eq : (box27686_23_gram1375_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031)) = box27686_23_gram1376_run0 := by decide +kernel

private theorem box27686_23_gram1376_run : box27686_23_gram1375_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031) = box27686_23_gram1376_run0 :=
  box27686_23_gram1376_run0_eq

private def box27686_23_gram1376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1376_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1376_left : Option (Grid 12) := box27686_23_gram1376_leftRows.map Grid.ofRows
private theorem box27686_23_gram1376_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1376_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1376_left := by decide +kernel

private def box27686_23_gram1376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1376_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1376_right : Option (Grid 12) := box27686_23_gram1376_rightRows.map Grid.ofRows
private theorem box27686_23_gram1376_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1376_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1376_right := by decide +kernel

private def box27686_23_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1376_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_23_gram1377_run0 : Option (Grid 12) := box27686_23_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1377_run0_eq : (box27686_23_gram1376_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607287a175a1a4715471a37153717031)) = box27686_23_gram1377_run0 := by decide +kernel

private def box27686_23_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1377_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69675867597539843867195418541762184a061a58493))).map Grid.toRows)
private def box27686_23_gram1377_run32 : Option (Grid 12) := box27686_23_gram1377_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1377_run32_eq : (box27686_23_gram1377_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69675867597539843867195418541762184a061a58493)) = box27686_23_gram1377_run32 := by decide +kernel

private theorem box27686_23_gram1377_run : box27686_23_gram1376_left.bind (run row27686Orientation.signs 46 0x86b996b898b69675867597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607287a175a1a4715471a37153717031) = box27686_23_gram1377_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b69675867597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607287a175a1a4715471a37153717031 box27686_23_gram1377_run0_eq (box27686_23_gram1377_run32_eq)

def box27686_23_gram1377 : Tree 12 := .close 46 0x86b996b898b69675867597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607287a175a1a4715471a37153717031
private theorem box27686_23_gram1377_checked : box27686_23_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1376_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1377_run (by decide +kernel)

private def box27686_23_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1376_right.bind (run row27686Orientation.signs 32 0x8621618086b996b898b6967586756175978360739541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1378_run0 : Option (Grid 12) := box27686_23_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1378_run0_eq : (box27686_23_gram1376_right.bind (run row27686Orientation.signs 32 0x8621618086b996b898b6967586756175978360739541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a3716371537143717031)) = box27686_23_gram1378_run0 := by decide +kernel

private def box27686_23_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1378_run0.bind (run row27686Orientation.signs 7 0x8621618086b996b898b696758675))).map Grid.toRows)
private def box27686_23_gram1378_run32 : Option (Grid 12) := box27686_23_gram1378_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1378_run32_eq : (box27686_23_gram1378_run0.bind (run row27686Orientation.signs 7 0x8621618086b996b898b696758675)) = box27686_23_gram1378_run32 := by decide +kernel

private theorem box27686_23_gram1378_run : box27686_23_gram1376_right.bind (run row27686Orientation.signs 39 0x8621618086b996b898b6967586756175978360739541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a3716371537143717031) = box27686_23_gram1378_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x8621618086b996b898b6967586756175978360739541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a3716371537143717031 box27686_23_gram1378_run0_eq (box27686_23_gram1378_run32_eq)

def box27686_23_gram1378 : Tree 12 := .close 39 0x8621618086b996b898b6967586756175978360739541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a3716371537143717031
private theorem box27686_23_gram1378_checked : box27686_23_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1376_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1378_run (by decide +kernel)

def box27686_23_gram1376 : Tree 12 := .split 4 0x327032a7a3717031 1 7 (-31734926331189) box27686_23_gram1377 box27686_23_gram1378
private theorem box27686_23_gram1376_checked : box27686_23_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1375_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1376_run box27686_23_gram1376_left_eq box27686_23_gram1376_right_eq box27686_23_gram1377_checked box27686_23_gram1378_checked

private def box27686_23_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1375_right.bind (run row27686Orientation.signs 8 0x21309143327032a7a983a37143717031))).map Grid.toRows)
private def box27686_23_gram1379_run0 : Option (Grid 12) := box27686_23_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1379_run0_eq : (box27686_23_gram1375_right.bind (run row27686Orientation.signs 8 0x21309143327032a7a983a37143717031)) = box27686_23_gram1379_run0 := by decide +kernel

private theorem box27686_23_gram1379_run : box27686_23_gram1375_right.bind (run row27686Orientation.signs 8 0x21309143327032a7a983a37143717031) = box27686_23_gram1379_run0 :=
  box27686_23_gram1379_run0_eq

private def box27686_23_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1379_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1379_left : Option (Grid 12) := box27686_23_gram1379_leftRows.map Grid.ofRows
private theorem box27686_23_gram1379_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1379_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1379_left := by decide +kernel

private def box27686_23_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1379_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1379_right : Option (Grid 12) := box27686_23_gram1379_rightRows.map Grid.ofRows
private theorem box27686_23_gram1379_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1379_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1379_right := by decide +kernel

private def box27686_23_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1379_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597539843954185418621762184a0213021a761a58493a65391437692635252a18571547153714371a2715271405198a092a082a021a03270a940632043a732a78173a07380735073a072607287a175a1a4715471a371a27197317031))).map Grid.toRows)
private def box27686_23_gram1380_run0 : Option (Grid 12) := box27686_23_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1380_run0_eq : (box27686_23_gram1379_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597539843954185418621762184a0213021a761a58493a65391437692635252a18571547153714371a2715271405198a092a082a021a03270a940632043a732a78173a07380735073a072607287a175a1a4715471a371a27197317031)) = box27686_23_gram1380_run0 := by decide +kernel

private def box27686_23_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1380_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675867597539843954185418621762184a0213021a761a58493a65391437692))).map Grid.toRows)
private def box27686_23_gram1380_run32 : Option (Grid 12) := box27686_23_gram1380_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1380_run32_eq : (box27686_23_gram1380_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675867597539843954185418621762184a0213021a761a58493a65391437692)) = box27686_23_gram1380_run32 := by decide +kernel

private theorem box27686_23_gram1380_run : box27686_23_gram1379_left.bind (run row27686Orientation.signs 51 0x86b996b898b69675867597539843954185418621762184a0213021a761a58493a65391437692635252a18571547153714371a2715271405198a092a082a021a03270a940632043a732a78173a07380735073a072607287a175a1a4715471a371a27197317031) = box27686_23_gram1380_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b69675867597539843954185418621762184a0213021a761a58493a65391437692635252a18571547153714371a2715271405198a092a082a021a03270a940632043a732a78173a07380735073a072607287a175a1a4715471a371a27197317031 box27686_23_gram1380_run0_eq (box27686_23_gram1380_run32_eq)

def box27686_23_gram1380 : Tree 12 := .close 51 0x86b996b898b69675867597539843954185418621762184a0213021a761a58493a65391437692635252a18571547153714371a2715271405198a092a082a021a03270a940632043a732a78173a07380735073a072607287a175a1a4715471a371a27197317031
private theorem box27686_23_gram1380_checked : box27686_23_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1379_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1380_run (by decide +kernel)

private def box27686_23_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1379_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978395719741762198a02130861021a761a5978385738073a653635252a1a9715371a2715271973198a03270a9402130632032a721a787a3a073807391439043a072607287a175a1a971a471a3714371a271974197317031))).map Grid.toRows)
private def box27686_23_gram1381_run0 : Option (Grid 12) := box27686_23_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1381_run0_eq : (box27686_23_gram1379_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978395719741762198a02130861021a761a5978385738073a653635252a1a9715371a2715271973198a03270a9402130632032a721a787a3a073807391439043a072607287a175a1a971a471a3714371a271974197317031)) = box27686_23_gram1381_run0 := by decide +kernel

private def box27686_23_gram1381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1381_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967586756375978395719741762198a02130861021a761a5978385738073))).map Grid.toRows)
private def box27686_23_gram1381_run32 : Option (Grid 12) := box27686_23_gram1381_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1381_run32_eq : (box27686_23_gram1381_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967586756375978395719741762198a02130861021a761a5978385738073)) = box27686_23_gram1381_run32 := by decide +kernel

private theorem box27686_23_gram1381_run : box27686_23_gram1379_right.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6967586756375978395719741762198a02130861021a761a5978385738073a653635252a1a9715371a2715271973198a03270a9402130632032a721a787a3a073807391439043a072607287a175a1a971a471a3714371a271974197317031) = box27686_23_gram1381_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6967586756375978395719741762198a02130861021a761a5978385738073a653635252a1a9715371a2715271973198a03270a9402130632032a721a787a3a073807391439043a072607287a175a1a971a471a3714371a271974197317031 box27686_23_gram1381_run0_eq (box27686_23_gram1381_run32_eq)

def box27686_23_gram1381 : Tree 12 := .close 51 0x63b996b8b39898b6967586756375978395719741762198a02130861021a761a5978385738073a653635252a1a9715371a2715271973198a03270a9402130632032a721a787a3a073807391439043a072607287a175a1a971a471a3714371a271974197317031
private theorem box27686_23_gram1381_checked : box27686_23_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1379_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1381_run (by decide +kernel)

def box27686_23_gram1379 : Tree 12 := .split 8 0x21309143327032a7a983a37143717031 1 7 (-31734926331189) box27686_23_gram1380 box27686_23_gram1381
private theorem box27686_23_gram1379_checked : box27686_23_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1375_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1379_run box27686_23_gram1379_left_eq box27686_23_gram1379_right_eq box27686_23_gram1380_checked box27686_23_gram1381_checked

def box27686_23_gram1375 : Tree 12 := .split 3 0x9830807375a1 3 7 (107613615115600) box27686_23_gram1376 box27686_23_gram1379
private theorem box27686_23_gram1375_checked : box27686_23_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1374_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1375_run box27686_23_gram1375_left_eq box27686_23_gram1375_right_eq box27686_23_gram1376_checked box27686_23_gram1379_checked

private def box27686_23_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1374_right.bind (run row27686Orientation.signs 20 0x21a7a27121a7a27121a7a2714051503154715371213084a732a7507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_23_gram1382_run0 : Option (Grid 12) := box27686_23_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1382_run0_eq : (box27686_23_gram1374_right.bind (run row27686Orientation.signs 20 0x21a7a27121a7a27121a7a2714051503154715371213084a732a7507387a175a154a150a1a471a371)) = box27686_23_gram1382_run0 := by decide +kernel

private theorem box27686_23_gram1382_run : box27686_23_gram1374_right.bind (run row27686Orientation.signs 20 0x21a7a27121a7a27121a7a2714051503154715371213084a732a7507387a175a154a150a1a471a371) = box27686_23_gram1382_run0 :=
  box27686_23_gram1382_run0_eq

private def box27686_23_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1382_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1382_left : Option (Grid 12) := box27686_23_gram1382_leftRows.map Grid.ofRows
private theorem box27686_23_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1382_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1382_left := by decide +kernel

private def box27686_23_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1382_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1382_right : Option (Grid 12) := box27686_23_gram1382_rightRows.map Grid.ofRows
private theorem box27686_23_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1382_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1382_right := by decide +kernel

private def box27686_23_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1382_left.bind (run row27686Orientation.signs 32 0x108381a280a2a27182612130321086b996b898b6967561758671762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a2713270213043a732a787a35273a0739753a072a371537170313270))).map Grid.toRows)
private def box27686_23_gram1383_run0 : Option (Grid 12) := box27686_23_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1383_run0_eq : (box27686_23_gram1382_left.bind (run row27686Orientation.signs 32 0x108381a280a2a27182612130321086b996b898b6967561758671762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a2713270213043a732a787a35273a0739753a072a371537170313270)) = box27686_23_gram1383_run0 := by decide +kernel

private def box27686_23_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1383_run0.bind (run row27686Orientation.signs 20 0x108381a280a2a27182612130321086b996b898b6967561758671762182a0984097402130321021a7))).map Grid.toRows)
private def box27686_23_gram1383_run32 : Option (Grid 12) := box27686_23_gram1383_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1383_run32_eq : (box27686_23_gram1383_run0.bind (run row27686Orientation.signs 20 0x108381a280a2a27182612130321086b996b898b6967561758671762182a0984097402130321021a7)) = box27686_23_gram1383_run32 := by decide +kernel

private theorem box27686_23_gram1383_run : box27686_23_gram1382_left.bind (run row27686Orientation.signs 52 0x108381a280a2a27182612130321086b996b898b6967561758671762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a2713270213043a732a787a35273a0739753a072a371537170313270) = box27686_23_gram1383_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x108381a280a2a27182612130321086b996b898b6967561758671762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a2713270213043a732a787a35273a0739753a072a371537170313270 box27686_23_gram1383_run0_eq (box27686_23_gram1383_run32_eq)

def box27686_23_gram1383 : Tree 12 := .close 52 0x108381a280a2a27182612130321086b996b898b6967561758671762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a2713270213043a732a787a35273a0739753a072a371537170313270
private theorem box27686_23_gram1383_checked : box27686_23_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1382_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1383_run (by decide +kernel)

private def box27686_23_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1382_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b882a721a798b69675617598a387a382a3867382739753a372635252a1a2715271954176216321984021306320321021a7807391437692615252a1a271527184a092a0a9409740213043a732a787a3a0738073a072a3715371973170313270))).map Grid.toRows)
private def box27686_23_gram1384_run0 : Option (Grid 12) := box27686_23_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1384_run0_eq : (box27686_23_gram1382_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b882a721a798b69675617598a387a382a3867382739753a372635252a1a2715271954176216321984021306320321021a7807391437692615252a1a271527184a092a0a9409740213043a732a787a3a0738073a072a3715371973170313270)) = box27686_23_gram1384_run0 := by decide +kernel

private def box27686_23_gram1384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1384_run0.bind (run row27686Orientation.signs 20 0x86212130321086b996b882a721a798b69675617598a387a382a3867382739753a372635252a1a271))).map Grid.toRows)
private def box27686_23_gram1384_run32 : Option (Grid 12) := box27686_23_gram1384_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1384_run32_eq : (box27686_23_gram1384_run0.bind (run row27686Orientation.signs 20 0x86212130321086b996b882a721a798b69675617598a387a382a3867382739753a372635252a1a271)) = box27686_23_gram1384_run32 := by decide +kernel

private theorem box27686_23_gram1384_run : box27686_23_gram1382_right.bind (run row27686Orientation.signs 52 0x86212130321086b996b882a721a798b69675617598a387a382a3867382739753a372635252a1a2715271954176216321984021306320321021a7807391437692615252a1a271527184a092a0a9409740213043a732a787a3a0738073a072a3715371973170313270) = box27686_23_gram1384_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86212130321086b996b882a721a798b69675617598a387a382a3867382739753a372635252a1a2715271954176216321984021306320321021a7807391437692615252a1a271527184a092a0a9409740213043a732a787a3a0738073a072a3715371973170313270 box27686_23_gram1384_run0_eq (box27686_23_gram1384_run32_eq)

def box27686_23_gram1384 : Tree 12 := .close 52 0x86212130321086b996b882a721a798b69675617598a387a382a3867382739753a372635252a1a2715271954176216321984021306320321021a7807391437692615252a1a271527184a092a0a9409740213043a732a787a3a0738073a072a3715371973170313270
private theorem box27686_23_gram1384_checked : box27686_23_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1382_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1384_run (by decide +kernel)

def box27686_23_gram1382 : Tree 12 := .split 20 0x21a7a27121a7a27121a7a2714051503154715371213084a732a7507387a175a154a150a1a471a371 3 7 (107613615115600) box27686_23_gram1383 box27686_23_gram1384
private theorem box27686_23_gram1382_checked : box27686_23_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1374_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1382_run box27686_23_gram1382_left_eq box27686_23_gram1382_right_eq box27686_23_gram1383_checked box27686_23_gram1384_checked

def box27686_23_gram1374 : Tree 12 := .split 6 0x327087a3a273a072a3717031 1 10 (105745263104631) box27686_23_gram1375 box27686_23_gram1382
theorem box27686_23_gram1374_checked : box27686_23_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1360_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1374_run box27686_23_gram1374_left_eq box27686_23_gram1374_right_eq box27686_23_gram1375_checked box27686_23_gram1382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
