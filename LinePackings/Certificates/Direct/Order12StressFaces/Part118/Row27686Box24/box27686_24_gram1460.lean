module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1446_right.bind (run row27686Orientation.signs 3 0x3270a2737031))).map Grid.toRows)
private def box27686_24_gram1460_run0 : Option (Grid 12) := box27686_24_gram1460_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1460_run0_eq : (box27686_24_gram1446_right.bind (run row27686Orientation.signs 3 0x3270a2737031)) = box27686_24_gram1460_run0 := by decide +kernel

private theorem box27686_24_gram1460_run : box27686_24_gram1446_right.bind (run row27686Orientation.signs 3 0x3270a2737031) = box27686_24_gram1460_run0 :=
  box27686_24_gram1460_run0_eq

private def box27686_24_gram1460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1460_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1460_left : Option (Grid 12) := box27686_24_gram1460_leftRows.map Grid.ofRows
private theorem box27686_24_gram1460_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1460_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1460_left := by decide +kernel

private def box27686_24_gram1460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1460_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1460_right : Option (Grid 12) := box27686_24_gram1460_rightRows.map Grid.ofRows
private theorem box27686_24_gram1460_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1460_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1460_right := by decide +kernel

private def box27686_24_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1460_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1461_run0 : Option (Grid 12) := box27686_24_gram1461_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1461_run0_eq : (box27686_24_gram1460_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1461_run0 := by decide +kernel

private theorem box27686_24_gram1461_run : box27686_24_gram1460_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1461_run0 :=
  box27686_24_gram1461_run0_eq

private def box27686_24_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1461_run0 0 0 3 7 (107923603365868) false).map Grid.toRows)
private def box27686_24_gram1461_left : Option (Grid 12) := box27686_24_gram1461_leftRows.map Grid.ofRows
private theorem box27686_24_gram1461_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1461_run0 0 0 3 7 (107923603365868) false = box27686_24_gram1461_left := by decide +kernel

private def box27686_24_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1461_run0 0 0 3 7 (107923603365868) true).map Grid.toRows)
private def box27686_24_gram1461_right : Option (Grid 12) := box27686_24_gram1461_rightRows.map Grid.ofRows
private theorem box27686_24_gram1461_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1461_run0 0 0 3 7 (107923603365868) true = box27686_24_gram1461_right := by decide +kernel

private def box27686_24_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1461_left.bind (run row27686Orientation.signs 6 0x6320327032a76072a3717031))).map Grid.toRows)
private def box27686_24_gram1462_run0 : Option (Grid 12) := box27686_24_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1462_run0_eq : (box27686_24_gram1461_left.bind (run row27686Orientation.signs 6 0x6320327032a76072a3717031)) = box27686_24_gram1462_run0 := by decide +kernel

private theorem box27686_24_gram1462_run : box27686_24_gram1461_left.bind (run row27686Orientation.signs 6 0x6320327032a76072a3717031) = box27686_24_gram1462_run0 :=
  box27686_24_gram1462_run0_eq

private def box27686_24_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1462_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1462_left : Option (Grid 12) := box27686_24_gram1462_leftRows.map Grid.ofRows
private theorem box27686_24_gram1462_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1462_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1462_left := by decide +kernel

private def box27686_24_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1462_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1462_right : Option (Grid 12) := box27686_24_gram1462_rightRows.map Grid.ofRows
private theorem box27686_24_gram1462_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1462_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1462_right := by decide +kernel

private def box27686_24_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1462_left.bind (run row27686Orientation.signs 32 0x64909680648086b996b864a59675867586736073984390436471954185414031762184a0984061a58573817321738073a65391436352547153714371405184a084906370327043a732a787a35273a073807350737653a072607287a175a1a4715471a3716371537197317031))).map Grid.toRows)
private def box27686_24_gram1463_run0 : Option (Grid 12) := box27686_24_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1463_run0_eq : (box27686_24_gram1462_left.bind (run row27686Orientation.signs 32 0x64909680648086b996b864a59675867586736073984390436471954185414031762184a0984061a58573817321738073a65391436352547153714371405184a084906370327043a732a787a35273a073807350737653a072607287a175a1a4715471a3716371537197317031)) = box27686_24_gram1463_run0 := by decide +kernel

private def box27686_24_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1463_run0.bind (run row27686Orientation.signs 22 0x64909680648086b996b864a59675867586736073984390436471954185414031762184a0984061a585738173))).map Grid.toRows)
private def box27686_24_gram1463_run32 : Option (Grid 12) := box27686_24_gram1463_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1463_run32_eq : (box27686_24_gram1463_run0.bind (run row27686Orientation.signs 22 0x64909680648086b996b864a59675867586736073984390436471954185414031762184a0984061a585738173)) = box27686_24_gram1463_run32 := by decide +kernel

private theorem box27686_24_gram1463_run : box27686_24_gram1462_left.bind (run row27686Orientation.signs 54 0x64909680648086b996b864a59675867586736073984390436471954185414031762184a0984061a58573817321738073a65391436352547153714371405184a084906370327043a732a787a35273a073807350737653a072607287a175a1a4715471a3716371537197317031) = box27686_24_gram1463_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x64909680648086b996b864a59675867586736073984390436471954185414031762184a0984061a58573817321738073a65391436352547153714371405184a084906370327043a732a787a35273a073807350737653a072607287a175a1a4715471a3716371537197317031 box27686_24_gram1463_run0_eq (box27686_24_gram1463_run32_eq)

def box27686_24_gram1463 : Tree 12 := .close 54 0x64909680648086b996b864a59675867586736073984390436471954185414031762184a0984061a58573817321738073a65391436352547153714371405184a084906370327043a732a787a35273a073807350737653a072607287a175a1a4715471a3716371537197317031
private theorem box27686_24_gram1463_checked : box27686_24_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1462_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1463_run (by decide +kernel)

private def box27686_24_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1462_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696758675617597839541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a371537143717031))).map Grid.toRows)
private def box27686_24_gram1464_run0 : Option (Grid 12) := box27686_24_gram1464_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1464_run0_eq : (box27686_24_gram1462_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696758675617597839541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a371537143717031)) = box27686_24_gram1464_run0 := by decide +kernel

private def box27686_24_gram1464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1464_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6))).map Grid.toRows)
private def box27686_24_gram1464_run32 : Option (Grid 12) := box27686_24_gram1464_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1464_run32_eq : (box27686_24_gram1464_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6)) = box27686_24_gram1464_run32 := by decide +kernel

private theorem box27686_24_gram1464_run : box27686_24_gram1462_right.bind (run row27686Orientation.signs 36 0x826186b996b898b696758675617597839541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a371537143717031) = box27686_24_gram1464_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b898b696758675617597839541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a371537143717031 box27686_24_gram1464_run0_eq (box27686_24_gram1464_run32_eq)

def box27686_24_gram1464 : Tree 12 := .close 36 0x826186b996b898b696758675617597839541862176219830213021a761a58573a27382738073a653765391436352547153713270632032a787a35273607275a1a371537143717031
private theorem box27686_24_gram1464_checked : box27686_24_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1462_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1464_run (by decide +kernel)

def box27686_24_gram1462 : Tree 12 := .split 6 0x6320327032a76072a3717031 1 7 (-32269963687293) box27686_24_gram1463 box27686_24_gram1464
private theorem box27686_24_gram1462_checked : box27686_24_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1461_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1462_run box27686_24_gram1462_left_eq box27686_24_gram1462_right_eq box27686_24_gram1463_checked box27686_24_gram1464_checked

private def box27686_24_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1461_right.bind (run row27686Orientation.signs 9 0x6021213061203270213032a76072a3717031))).map Grid.toRows)
private def box27686_24_gram1465_run0 : Option (Grid 12) := box27686_24_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1465_run0_eq : (box27686_24_gram1461_right.bind (run row27686Orientation.signs 9 0x6021213061203270213032a76072a3717031)) = box27686_24_gram1465_run0 := by decide +kernel

private theorem box27686_24_gram1465_run : box27686_24_gram1461_right.bind (run row27686Orientation.signs 9 0x6021213061203270213032a76072a3717031) = box27686_24_gram1465_run0 :=
  box27686_24_gram1465_run0_eq

private def box27686_24_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1465_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1465_left : Option (Grid 12) := box27686_24_gram1465_leftRows.map Grid.ofRows
private theorem box27686_24_gram1465_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1465_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1465_left := by decide +kernel

private def box27686_24_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1465_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1465_right : Option (Grid 12) := box27686_24_gram1465_rightRows.map Grid.ofRows
private theorem box27686_24_gram1465_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1465_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1465_right := by decide +kernel

private def box27686_24_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1465_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597539843954185418621762184a082a0213061a584939783857381738073a65391437692635252a15471537143715271405198a092a021a03270a940632043a732a787a3a07380735073a07275a1a4715471a371a271974197317031))).map Grid.toRows)
private def box27686_24_gram1466_run0 : Option (Grid 12) := box27686_24_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1466_run0_eq : (box27686_24_gram1465_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597539843954185418621762184a082a0213061a584939783857381738073a65391437692635252a15471537143715271405198a092a021a03270a940632043a732a787a3a07380735073a07275a1a4715471a371a271974197317031)) = box27686_24_gram1466_run0 := by decide +kernel

private def box27686_24_gram1466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1466_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675867597539843954185418621762184a082a0213061a58493978385738173))).map Grid.toRows)
private def box27686_24_gram1466_run32 : Option (Grid 12) := box27686_24_gram1466_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1466_run32_eq : (box27686_24_gram1466_run0.bind (run row27686Orientation.signs 19 0x86b996b898b69675867597539843954185418621762184a082a0213061a58493978385738173)) = box27686_24_gram1466_run32 := by decide +kernel

private theorem box27686_24_gram1466_run : box27686_24_gram1465_left.bind (run row27686Orientation.signs 51 0x86b996b898b69675867597539843954185418621762184a082a0213061a584939783857381738073a65391437692635252a15471537143715271405198a092a021a03270a940632043a732a787a3a07380735073a07275a1a4715471a371a271974197317031) = box27686_24_gram1466_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b69675867597539843954185418621762184a082a0213061a584939783857381738073a65391437692635252a15471537143715271405198a092a021a03270a940632043a732a787a3a07380735073a07275a1a4715471a371a271974197317031 box27686_24_gram1466_run0_eq (box27686_24_gram1466_run32_eq)

def box27686_24_gram1466 : Tree 12 := .close 51 0x86b996b898b69675867597539843954185418621762184a082a0213061a584939783857381738073a65391437692635252a15471537143715271405198a092a021a03270a940632043a732a787a3a07380735073a07275a1a4715471a371a271974197317031
private theorem box27686_24_gram1466_checked : box27686_24_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1465_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1466_run (by decide +kernel)

private def box27686_24_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1465_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386719571974176219830213061a585738073a65391437692635252a192a032702130632032a721a7a97487a35273a073904375a1a471a37153714371a271974197317031))).map Grid.toRows)
private def box27686_24_gram1467_run0 : Option (Grid 12) := box27686_24_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1467_run0_eq : (box27686_24_gram1465_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978386719571974176219830213061a585738073a65391437692635252a192a032702130632032a721a7a97487a35273a073904375a1a471a37153714371a271974197317031)) = box27686_24_gram1467_run0 := by decide +kernel

private def box27686_24_gram1467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1467_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978386719571))).map Grid.toRows)
private def box27686_24_gram1467_run32 : Option (Grid 12) := box27686_24_gram1467_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1467_run32_eq : (box27686_24_gram1467_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978386719571)) = box27686_24_gram1467_run32 := by decide +kernel

private theorem box27686_24_gram1467_run : box27686_24_gram1465_right.bind (run row27686Orientation.signs 40 0x86b996b898b696758675978386719571974176219830213061a585738073a65391437692635252a192a032702130632032a721a7a97487a35273a073904375a1a471a37153714371a271974197317031) = box27686_24_gram1467_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696758675978386719571974176219830213061a585738073a65391437692635252a192a032702130632032a721a7a97487a35273a073904375a1a471a37153714371a271974197317031 box27686_24_gram1467_run0_eq (box27686_24_gram1467_run32_eq)

def box27686_24_gram1467 : Tree 12 := .close 40 0x86b996b898b696758675978386719571974176219830213061a585738073a65391437692635252a192a032702130632032a721a7a97487a35273a073904375a1a471a37153714371a271974197317031
private theorem box27686_24_gram1467_checked : box27686_24_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1465_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1467_run (by decide +kernel)

def box27686_24_gram1465 : Tree 12 := .split 9 0x6021213061203270213032a76072a3717031 1 7 (-32269963687293) box27686_24_gram1466 box27686_24_gram1467
private theorem box27686_24_gram1465_checked : box27686_24_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1461_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1465_run box27686_24_gram1465_left_eq box27686_24_gram1465_right_eq box27686_24_gram1466_checked box27686_24_gram1467_checked

def box27686_24_gram1461 : Tree 12 := .split 1 0x75a1 3 7 (107923603365868) box27686_24_gram1462 box27686_24_gram1465
private theorem box27686_24_gram1461_checked : box27686_24_gram1461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1460_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1461_run box27686_24_gram1461_left_eq box27686_24_gram1461_right_eq box27686_24_gram1462_checked box27686_24_gram1465_checked

private def box27686_24_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1460_right.bind (run row27686Orientation.signs 15 0x21a7a271405121a750735471a271213084a732a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1468_run0 : Option (Grid 12) := box27686_24_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1468_run0_eq : (box27686_24_gram1460_right.bind (run row27686Orientation.signs 15 0x21a7a271405121a750735471a271213084a732a787a175a154a1a471a371)) = box27686_24_gram1468_run0 := by decide +kernel

private theorem box27686_24_gram1468_run : box27686_24_gram1460_right.bind (run row27686Orientation.signs 15 0x21a7a271405121a750735471a271213084a732a787a175a154a1a471a371) = box27686_24_gram1468_run0 :=
  box27686_24_gram1468_run0_eq

private def box27686_24_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1468_run0 0 0 3 7 (107923603365868) false).map Grid.toRows)
private def box27686_24_gram1468_left : Option (Grid 12) := box27686_24_gram1468_leftRows.map Grid.ofRows
private theorem box27686_24_gram1468_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1468_run0 0 0 3 7 (107923603365868) false = box27686_24_gram1468_left := by decide +kernel

private def box27686_24_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1468_run0 0 0 3 7 (107923603365868) true).map Grid.toRows)
private def box27686_24_gram1468_right : Option (Grid 12) := box27686_24_gram1468_rightRows.map Grid.ofRows
private theorem box27686_24_gram1468_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1468_run0 0 0 3 7 (107923603365868) true = box27686_24_gram1468_right := by decide +kernel

private def box27686_24_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1468_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a271405150313270213043a732a787a382735273a0739753a072a371537170313270))).map Grid.toRows)
private def box27686_24_gram1469_run0 : Option (Grid 12) := box27686_24_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1469_run0_eq : (box27686_24_gram1468_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a271405150313270213043a732a787a382735273a0739753a072a371537170313270)) = box27686_24_gram1469_run0 := by decide +kernel

private def box27686_24_gram1469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1469_run0.bind (run row27686Orientation.signs 20 0x96b898b696718671762186b996b8967561758621762182a0984097402130321021a761a597537692))).map Grid.toRows)
private def box27686_24_gram1469_run32 : Option (Grid 12) := box27686_24_gram1469_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1469_run32_eq : (box27686_24_gram1469_run0.bind (run row27686Orientation.signs 20 0x96b898b696718671762186b996b8967561758621762182a0984097402130321021a761a597537692)) = box27686_24_gram1469_run32 := by decide +kernel

private theorem box27686_24_gram1469_run : box27686_24_gram1468_left.bind (run row27686Orientation.signs 52 0x96b898b696718671762186b996b8967561758621762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a271405150313270213043a732a787a382735273a0739753a072a371537170313270) = box27686_24_gram1469_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b696718671762186b996b8967561758621762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a271405150313270213043a732a787a382735273a0739753a072a371537170313270 box27686_24_gram1469_run0_eq (box27686_24_gram1469_run32_eq)

def box27686_24_gram1469 : Tree 12 := .close 52 0x96b898b696718671762186b996b8967561758621762182a0984097402130321021a761a597537692a271405195419231a62184a092a0a940213021a780739143615252a150a1a271405150313270213043a732a787a382735273a0739753a072a371537170313270
private theorem box27686_24_gram1469_checked : box27686_24_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1468_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1469_run (by decide +kernel)

private def box27686_24_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1468_right.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a79675617586738273635252a1a271527195417621632198a02130321021a7807391437692615252a1a2715271923192a0a9402130632043a732a787a3a073a0726072a37197317031))).map Grid.toRows)
private def box27686_24_gram1470_run0 : Option (Grid 12) := box27686_24_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1470_run0_eq : (box27686_24_gram1468_right.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a79675617586738273635252a1a271527195417621632198a02130321021a7807391437692615252a1a2715271923192a0a9402130632043a732a787a3a073a0726072a37197317031)) = box27686_24_gram1470_run0 := by decide +kernel

private def box27686_24_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1470_run0.bind (run row27686Orientation.signs 13 0xa382a372a27182612130321086b996b821a79675617586738273))).map Grid.toRows)
private def box27686_24_gram1470_run32 : Option (Grid 12) := box27686_24_gram1470_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1470_run32_eq : (box27686_24_gram1470_run0.bind (run row27686Orientation.signs 13 0xa382a372a27182612130321086b996b821a79675617586738273)) = box27686_24_gram1470_run32 := by decide +kernel

private theorem box27686_24_gram1470_run : box27686_24_gram1468_right.bind (run row27686Orientation.signs 45 0xa382a372a27182612130321086b996b821a79675617586738273635252a1a271527195417621632198a02130321021a7807391437692615252a1a2715271923192a0a9402130632043a732a787a3a073a0726072a37197317031) = box27686_24_gram1470_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa382a372a27182612130321086b996b821a79675617586738273635252a1a271527195417621632198a02130321021a7807391437692615252a1a2715271923192a0a9402130632043a732a787a3a073a0726072a37197317031 box27686_24_gram1470_run0_eq (box27686_24_gram1470_run32_eq)

def box27686_24_gram1470 : Tree 12 := .close 45 0xa382a372a27182612130321086b996b821a79675617586738273635252a1a271527195417621632198a02130321021a7807391437692615252a1a2715271923192a0a9402130632043a732a787a3a073a0726072a37197317031
private theorem box27686_24_gram1470_checked : box27686_24_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1468_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1470_run (by decide +kernel)

def box27686_24_gram1468 : Tree 12 := .split 15 0x21a7a271405121a750735471a271213084a732a787a175a154a1a471a371 3 7 (107923603365868) box27686_24_gram1469 box27686_24_gram1470
private theorem box27686_24_gram1468_checked : box27686_24_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1460_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1468_run box27686_24_gram1468_left_eq box27686_24_gram1468_right_eq box27686_24_gram1469_checked box27686_24_gram1470_checked

def box27686_24_gram1460 : Tree 12 := .split 3 0x3270a2737031 1 10 (106133392324145) box27686_24_gram1461 box27686_24_gram1468
theorem box27686_24_gram1460_checked : box27686_24_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1446_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1460_run box27686_24_gram1460_left_eq box27686_24_gram1460_right_eq box27686_24_gram1461_checked box27686_24_gram1468_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
