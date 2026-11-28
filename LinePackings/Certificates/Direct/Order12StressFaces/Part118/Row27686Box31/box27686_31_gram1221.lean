module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1220_left.bind (run row27686Orientation.signs 10 0x3210213032102130321092302130321021a73271))).map Grid.toRows)
private def box27686_31_gram1221_run0 : Option (Grid 12) := box27686_31_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1221_run0_eq : (box27686_31_gram1220_left.bind (run row27686Orientation.signs 10 0x3210213032102130321092302130321021a73271)) = box27686_31_gram1221_run0 := by decide +kernel

private theorem box27686_31_gram1221_run : box27686_31_gram1220_left.bind (run row27686Orientation.signs 10 0x3210213032102130321092302130321021a73271) = box27686_31_gram1221_run0 :=
  box27686_31_gram1221_run0_eq

private def box27686_31_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1221_run0 0 0 1 10 (75244292508352) false).map Grid.toRows)
private def box27686_31_gram1221_left : Option (Grid 12) := box27686_31_gram1221_leftRows.map Grid.ofRows
private theorem box27686_31_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1221_run0 0 0 1 10 (75244292508352) false = box27686_31_gram1221_left := by decide +kernel

private def box27686_31_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1221_run0 0 0 1 10 (75244292508352) true).map Grid.toRows)
private def box27686_31_gram1221_right : Option (Grid 12) := box27686_31_gram1221_rightRows.map Grid.ofRows
private theorem box27686_31_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1221_run0 0 0 1 10 (75244292508352) true = box27686_31_gram1221_right := by decide +kernel

private theorem box27686_31_gram1222_run : box27686_31_gram1221_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1221_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1221_left

private def box27686_31_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1221_left 0 0 3 7 (58565922186961) false).map Grid.toRows)
private def box27686_31_gram1222_left : Option (Grid 12) := box27686_31_gram1222_leftRows.map Grid.ofRows
private theorem box27686_31_gram1222_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1221_left 0 0 3 7 (58565922186961) false = box27686_31_gram1222_left := by decide +kernel

private def box27686_31_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1221_left 0 0 3 7 (58565922186961) true).map Grid.toRows)
private def box27686_31_gram1222_right : Option (Grid 12) := box27686_31_gram1222_rightRows.map Grid.ofRows
private theorem box27686_31_gram1222_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1221_left 0 0 3 7 (58565922186961) true = box27686_31_gram1222_right := by decide +kernel

private def box27686_31_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1222_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_31_gram1223_run0 : Option (Grid 12) := box27686_31_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1223_run0_eq : (box27686_31_gram1222_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_31_gram1223_run0 := by decide +kernel

private theorem box27686_31_gram1223_run : box27686_31_gram1222_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_31_gram1223_run0 :=
  box27686_31_gram1223_run0_eq

private def box27686_31_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1223_run0 0 0 1 7 (-145295781845112) false).map Grid.toRows)
private def box27686_31_gram1223_left : Option (Grid 12) := box27686_31_gram1223_leftRows.map Grid.ofRows
private theorem box27686_31_gram1223_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1223_run0 0 0 1 7 (-145295781845112) false = box27686_31_gram1223_left := by decide +kernel

private def box27686_31_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1223_run0 0 0 1 7 (-145295781845112) true).map Grid.toRows)
private def box27686_31_gram1223_right : Option (Grid 12) := box27686_31_gram1223_rightRows.map Grid.ofRows
private theorem box27686_31_gram1223_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1223_run0 0 0 1 7 (-145295781845112) true = box27686_31_gram1223_right := by decide +kernel

private def box27686_31_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1223_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_31_gram1224_run0 : Option (Grid 12) := box27686_31_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1224_run0_eq : (box27686_31_gram1223_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_31_gram1224_run0 := by decide +kernel

private theorem box27686_31_gram1224_run : box27686_31_gram1223_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_31_gram1224_run0 :=
  box27686_31_gram1224_run0_eq

def box27686_31_gram1224 : Tree 12 := .close 1 0x3271
private theorem box27686_31_gram1224_checked : box27686_31_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1223_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1224_run (by decide +kernel)

private def box27686_31_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1223_right.bind (run row27686Orientation.signs 2 0x97417031))).map Grid.toRows)
private def box27686_31_gram1225_run0 : Option (Grid 12) := box27686_31_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1225_run0_eq : (box27686_31_gram1223_right.bind (run row27686Orientation.signs 2 0x97417031)) = box27686_31_gram1225_run0 := by decide +kernel

private theorem box27686_31_gram1225_run : box27686_31_gram1223_right.bind (run row27686Orientation.signs 2 0x97417031) = box27686_31_gram1225_run0 :=
  box27686_31_gram1225_run0_eq

private def box27686_31_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1225_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram1225_left : Option (Grid 12) := box27686_31_gram1225_leftRows.map Grid.ofRows
private theorem box27686_31_gram1225_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1225_run0 0 0 1 10 (52835198318171) false = box27686_31_gram1225_left := by decide +kernel

private def box27686_31_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1225_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram1225_right : Option (Grid 12) := box27686_31_gram1225_rightRows.map Grid.ofRows
private theorem box27686_31_gram1225_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1225_run0 0 0 1 10 (52835198318171) true = box27686_31_gram1225_right := by decide +kernel

private def box27686_31_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1225_left.bind (run row27686Orientation.signs 17 0x64515471a651637061a5a67561737563632060727652635275a154a152a1a471a271))).map Grid.toRows)
private def box27686_31_gram1226_run0 : Option (Grid 12) := box27686_31_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1226_run0_eq : (box27686_31_gram1225_left.bind (run row27686Orientation.signs 17 0x64515471a651637061a5a67561737563632060727652635275a154a152a1a471a271)) = box27686_31_gram1226_run0 := by decide +kernel

private theorem box27686_31_gram1226_run : box27686_31_gram1225_left.bind (run row27686Orientation.signs 17 0x64515471a651637061a5a67561737563632060727652635275a154a152a1a471a271) = box27686_31_gram1226_run0 :=
  box27686_31_gram1226_run0_eq

private def box27686_31_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1226_run0 0 0 3 7 (40401273349596) false).map Grid.toRows)
private def box27686_31_gram1226_left : Option (Grid 12) := box27686_31_gram1226_leftRows.map Grid.ofRows
private theorem box27686_31_gram1226_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1226_run0 0 0 3 7 (40401273349596) false = box27686_31_gram1226_left := by decide +kernel

private def box27686_31_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1226_run0 0 0 3 7 (40401273349596) true).map Grid.toRows)
private def box27686_31_gram1226_right : Option (Grid 12) := box27686_31_gram1226_rightRows.map Grid.ofRows
private theorem box27686_31_gram1226_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1226_run0 0 0 3 7 (40401273349596) true = box27686_31_gram1226_right := by decide +kernel

private def box27686_31_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1226_left.bind (run row27686Orientation.signs 20 0x90839873807387a1974087a3a3414031437171a5756376536370437664a563757563765360727031))).map Grid.toRows)
private def box27686_31_gram1227_run0 : Option (Grid 12) := box27686_31_gram1227_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1227_run0_eq : (box27686_31_gram1226_left.bind (run row27686Orientation.signs 20 0x90839873807387a1974087a3a3414031437171a5756376536370437664a563757563765360727031)) = box27686_31_gram1227_run0 := by decide +kernel

private theorem box27686_31_gram1227_run : box27686_31_gram1226_left.bind (run row27686Orientation.signs 20 0x90839873807387a1974087a3a3414031437171a5756376536370437664a563757563765360727031) = box27686_31_gram1227_run0 :=
  box27686_31_gram1227_run0_eq

def box27686_31_gram1227 : Tree 12 := .close 20 0x90839873807387a1974087a3a3414031437171a5756376536370437664a563757563765360727031
private theorem box27686_31_gram1227_checked : box27686_31_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1226_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1227_run (by decide +kernel)

private def box27686_31_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1226_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a2519541923170314031852121303210437664a571a561a5a675957361737563765352a18230213063206073637143713271))).map Grid.toRows)
private def box27686_31_gram1228_run0 : Option (Grid 12) := box27686_31_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1228_run0_eq : (box27686_31_gram1226_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a2519541923170314031852121303210437664a571a561a5a675957361737563765352a18230213063206073637143713271)) = box27686_31_gram1228_run0 := by decide +kernel

private def box27686_31_gram1228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1228_run0.bind (run row27686Orientation.signs 1 0x9074))).map Grid.toRows)
private def box27686_31_gram1228_run32 : Option (Grid 12) := box27686_31_gram1228_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1228_run32_eq : (box27686_31_gram1228_run0.bind (run row27686Orientation.signs 1 0x9074)) = box27686_31_gram1228_run32 := by decide +kernel

private theorem box27686_31_gram1228_run : box27686_31_gram1226_right.bind (run row27686Orientation.signs 33 0x9074978387a2985282a152a1a2718261a2519541923170314031852121303210437664a571a561a5a675957361737563765352a18230213063206073637143713271) = box27686_31_gram1228_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9074978387a2985282a152a1a2718261a2519541923170314031852121303210437664a571a561a5a675957361737563765352a18230213063206073637143713271 box27686_31_gram1228_run0_eq (box27686_31_gram1228_run32_eq)

def box27686_31_gram1228 : Tree 12 := .close 33 0x9074978387a2985282a152a1a2718261a2519541923170314031852121303210437664a571a561a5a675957361737563765352a18230213063206073637143713271
private theorem box27686_31_gram1228_checked : box27686_31_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1226_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1228_run (by decide +kernel)

def box27686_31_gram1226 : Tree 12 := .split 17 0x64515471a651637061a5a67561737563632060727652635275a154a152a1a471a271 3 7 (40401273349596) box27686_31_gram1227 box27686_31_gram1228
private theorem box27686_31_gram1226_checked : box27686_31_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1225_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1226_run box27686_31_gram1226_left_eq box27686_31_gram1226_right_eq box27686_31_gram1227_checked box27686_31_gram1228_checked

private theorem box27686_31_gram1229_run : box27686_31_gram1225_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1225_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1225_right

private def box27686_31_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1225_right 0 0 3 7 (40401273349596) false).map Grid.toRows)
private def box27686_31_gram1229_left : Option (Grid 12) := box27686_31_gram1229_leftRows.map Grid.ofRows
private theorem box27686_31_gram1229_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1225_right 0 0 3 7 (40401273349596) false = box27686_31_gram1229_left := by decide +kernel

private def box27686_31_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1225_right 0 0 3 7 (40401273349596) true).map Grid.toRows)
private def box27686_31_gram1229_right : Option (Grid 12) := box27686_31_gram1229_rightRows.map Grid.ofRows
private theorem box27686_31_gram1229_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1225_right 0 0 3 7 (40401273349596) true = box27686_31_gram1229_right := by decide +kernel

private def box27686_31_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1229_left.bind (run row27686Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27686_31_gram1230_run0 : Option (Grid 12) := box27686_31_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1230_run0_eq : (box27686_31_gram1229_left.bind (run row27686Orientation.signs 2 0x43707031)) = box27686_31_gram1230_run0 := by decide +kernel

private theorem box27686_31_gram1230_run : box27686_31_gram1229_left.bind (run row27686Orientation.signs 2 0x43707031) = box27686_31_gram1230_run0 :=
  box27686_31_gram1230_run0_eq

private def box27686_31_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1230_run0 0 0 1 7 (-131358136763336) false).map Grid.toRows)
private def box27686_31_gram1230_left : Option (Grid 12) := box27686_31_gram1230_leftRows.map Grid.ofRows
private theorem box27686_31_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1230_run0 0 0 1 7 (-131358136763336) false = box27686_31_gram1230_left := by decide +kernel

private def box27686_31_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1230_run0 0 0 1 7 (-131358136763336) true).map Grid.toRows)
private def box27686_31_gram1230_right : Option (Grid 12) := box27686_31_gram1230_rightRows.map Grid.ofRows
private theorem box27686_31_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1230_run0 0 0 1 7 (-131358136763336) true = box27686_31_gram1230_right := by decide +kernel

private def box27686_31_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1230_left.bind (run row27686Orientation.signs 18 0xa094a983a083a34140319870974087a380a3a0734371a941a34140314370a47143717031))).map Grid.toRows)
private def box27686_31_gram1231_run0 : Option (Grid 12) := box27686_31_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1231_run0_eq : (box27686_31_gram1230_left.bind (run row27686Orientation.signs 18 0xa094a983a083a34140319870974087a380a3a0734371a941a34140314370a47143717031)) = box27686_31_gram1231_run0 := by decide +kernel

private theorem box27686_31_gram1231_run : box27686_31_gram1230_left.bind (run row27686Orientation.signs 18 0xa094a983a083a34140319870974087a380a3a0734371a941a34140314370a47143717031) = box27686_31_gram1231_run0 :=
  box27686_31_gram1231_run0_eq

def box27686_31_gram1231 : Tree 12 := .close 18 0xa094a983a083a34140319870974087a380a3a0734371a941a34140314370a47143717031
private theorem box27686_31_gram1231_checked : box27686_31_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1230_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1231_run (by decide +kernel)

private def box27686_31_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1230_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_31_gram1232_run0 : Option (Grid 12) := box27686_31_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1232_run0_eq : (box27686_31_gram1230_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371)) = box27686_31_gram1232_run0 := by decide +kernel

private theorem box27686_31_gram1232_run : box27686_31_gram1230_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371) = box27686_31_gram1232_run0 :=
  box27686_31_gram1232_run0_eq

def box27686_31_gram1232 : Tree 12 := .close 9 0x987387a19870974087a3a3414031a4714371
private theorem box27686_31_gram1232_checked : box27686_31_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1230_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1232_run (by decide +kernel)

def box27686_31_gram1230 : Tree 12 := .split 2 0x43707031 1 7 (-131358136763336) box27686_31_gram1231 box27686_31_gram1232
private theorem box27686_31_gram1230_checked : box27686_31_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1229_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1230_run box27686_31_gram1230_left_eq box27686_31_gram1230_right_eq box27686_31_gram1231_checked box27686_31_gram1232_checked

private def box27686_31_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1229_right.bind (run row27686Orientation.signs 8 0x437242a1a471a2512130321021303271))).map Grid.toRows)
private def box27686_31_gram1233_run0 : Option (Grid 12) := box27686_31_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1233_run0_eq : (box27686_31_gram1229_right.bind (run row27686Orientation.signs 8 0x437242a1a471a2512130321021303271)) = box27686_31_gram1233_run0 := by decide +kernel

private theorem box27686_31_gram1233_run : box27686_31_gram1229_right.bind (run row27686Orientation.signs 8 0x437242a1a471a2512130321021303271) = box27686_31_gram1233_run0 :=
  box27686_31_gram1233_run0_eq

private def box27686_31_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1233_run0 0 0 1 7 (-130975004229762) false).map Grid.toRows)
private def box27686_31_gram1233_left : Option (Grid 12) := box27686_31_gram1233_leftRows.map Grid.ofRows
private theorem box27686_31_gram1233_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1233_run0 0 0 1 7 (-130975004229762) false = box27686_31_gram1233_left := by decide +kernel

private def box27686_31_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1233_run0 0 0 1 7 (-130975004229762) true).map Grid.toRows)
private def box27686_31_gram1233_right : Option (Grid 12) := box27686_31_gram1233_rightRows.map Grid.ofRows
private theorem box27686_31_gram1233_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1233_run0 0 0 1 7 (-130975004229762) true = box27686_31_gram1233_right := by decide +kernel

private def box27686_31_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1233_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_31_gram1234_run0 : Option (Grid 12) := box27686_31_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1234_run0_eq : (box27686_31_gram1233_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_31_gram1234_run0 := by decide +kernel

private theorem box27686_31_gram1234_run : box27686_31_gram1233_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_31_gram1234_run0 :=
  box27686_31_gram1234_run0_eq

def box27686_31_gram1234 : Tree 12 := .close 1 0x3271
private theorem box27686_31_gram1234_checked : box27686_31_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1233_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1234_run (by decide +kernel)

private def box27686_31_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1233_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a3a3414031a3218073a4714371a2717031))).map Grid.toRows)
private def box27686_31_gram1235_run0 : Option (Grid 12) := box27686_31_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1235_run0_eq : (box27686_31_gram1233_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a3a3414031a3218073a4714371a2717031)) = box27686_31_gram1235_run0 := by decide +kernel

private theorem box27686_31_gram1235_run : box27686_31_gram1233_right.bind (run row27686Orientation.signs 13 0x987387a19870974087a3a3414031a3218073a4714371a2717031) = box27686_31_gram1235_run0 :=
  box27686_31_gram1235_run0_eq

def box27686_31_gram1235 : Tree 12 := .close 13 0x987387a19870974087a3a3414031a3218073a4714371a2717031
private theorem box27686_31_gram1235_checked : box27686_31_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1233_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1235_run (by decide +kernel)

def box27686_31_gram1233 : Tree 12 := .split 8 0x437242a1a471a2512130321021303271 1 7 (-130975004229762) box27686_31_gram1234 box27686_31_gram1235
private theorem box27686_31_gram1233_checked : box27686_31_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1229_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1233_run box27686_31_gram1233_left_eq box27686_31_gram1233_right_eq box27686_31_gram1234_checked box27686_31_gram1235_checked

def box27686_31_gram1229 : Tree 12 := .split 0 0x0 3 7 (40401273349596) box27686_31_gram1230 box27686_31_gram1233
private theorem box27686_31_gram1229_checked : box27686_31_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1225_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1229_run box27686_31_gram1229_left_eq box27686_31_gram1229_right_eq box27686_31_gram1230_checked box27686_31_gram1233_checked

def box27686_31_gram1225 : Tree 12 := .split 2 0x97417031 1 10 (52835198318171) box27686_31_gram1226 box27686_31_gram1229
private theorem box27686_31_gram1225_checked : box27686_31_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1223_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1225_run box27686_31_gram1225_left_eq box27686_31_gram1225_right_eq box27686_31_gram1226_checked box27686_31_gram1229_checked

def box27686_31_gram1223 : Tree 12 := .split 1 0x9173 1 7 (-145295781845112) box27686_31_gram1224 box27686_31_gram1225
private theorem box27686_31_gram1223_checked : box27686_31_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1222_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1223_run box27686_31_gram1223_left_eq box27686_31_gram1223_right_eq box27686_31_gram1224_checked box27686_31_gram1225_checked

private def box27686_31_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1222_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_31_gram1236_run0 : Option (Grid 12) := box27686_31_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1236_run0_eq : (box27686_31_gram1222_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_31_gram1236_run0 := by decide +kernel

private theorem box27686_31_gram1236_run : box27686_31_gram1222_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_31_gram1236_run0 :=
  box27686_31_gram1236_run0_eq

def box27686_31_gram1236 : Tree 12 := .close 3 0x321021733271
private theorem box27686_31_gram1236_checked : box27686_31_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1222_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1236_run (by decide +kernel)

def box27686_31_gram1222 : Tree 12 := .split 0 0x0 3 7 (58565922186961) box27686_31_gram1223 box27686_31_gram1236
private theorem box27686_31_gram1222_checked : box27686_31_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1221_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1222_run box27686_31_gram1222_left_eq box27686_31_gram1222_right_eq box27686_31_gram1223_checked box27686_31_gram1236_checked

private theorem box27686_31_gram1237_run : box27686_31_gram1221_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1221_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1221_right

private def box27686_31_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1221_right 0 0 3 7 (58565922186961) false).map Grid.toRows)
private def box27686_31_gram1237_left : Option (Grid 12) := box27686_31_gram1237_leftRows.map Grid.ofRows
private theorem box27686_31_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1221_right 0 0 3 7 (58565922186961) false = box27686_31_gram1237_left := by decide +kernel

private def box27686_31_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1221_right 0 0 3 7 (58565922186961) true).map Grid.toRows)
private def box27686_31_gram1237_right : Option (Grid 12) := box27686_31_gram1237_rightRows.map Grid.ofRows
private theorem box27686_31_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1221_right 0 0 3 7 (58565922186961) true = box27686_31_gram1237_right := by decide +kernel

private def box27686_31_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1237_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_31_gram1238_run0 : Option (Grid 12) := box27686_31_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1238_run0_eq : (box27686_31_gram1237_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_31_gram1238_run0 := by decide +kernel

private theorem box27686_31_gram1238_run : box27686_31_gram1237_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_31_gram1238_run0 :=
  box27686_31_gram1238_run0_eq

private def box27686_31_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1238_run0 0 0 1 7 (-145295781845112) false).map Grid.toRows)
private def box27686_31_gram1238_left : Option (Grid 12) := box27686_31_gram1238_leftRows.map Grid.ofRows
private theorem box27686_31_gram1238_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1238_run0 0 0 1 7 (-145295781845112) false = box27686_31_gram1238_left := by decide +kernel

private def box27686_31_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1238_run0 0 0 1 7 (-145295781845112) true).map Grid.toRows)
private def box27686_31_gram1238_right : Option (Grid 12) := box27686_31_gram1238_rightRows.map Grid.ofRows
private theorem box27686_31_gram1238_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1238_run0 0 0 1 7 (-145295781845112) true = box27686_31_gram1238_right := by decide +kernel

private def box27686_31_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1238_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_31_gram1239_run0 : Option (Grid 12) := box27686_31_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1239_run0_eq : (box27686_31_gram1238_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_31_gram1239_run0 := by decide +kernel

private theorem box27686_31_gram1239_run : box27686_31_gram1238_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_31_gram1239_run0 :=
  box27686_31_gram1239_run0_eq

def box27686_31_gram1239 : Tree 12 := .close 1 0x3271
private theorem box27686_31_gram1239_checked : box27686_31_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1238_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1239_run (by decide +kernel)

private def box27686_31_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1238_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_31_gram1240_run0 : Option (Grid 12) := box27686_31_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1240_run0_eq : (box27686_31_gram1238_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_31_gram1240_run0 := by decide +kernel

private theorem box27686_31_gram1240_run : box27686_31_gram1238_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_31_gram1240_run0 :=
  box27686_31_gram1240_run0_eq

private def box27686_31_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1240_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram1240_left : Option (Grid 12) := box27686_31_gram1240_leftRows.map Grid.ofRows
private theorem box27686_31_gram1240_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1240_run0 0 0 1 10 (97653386698533) false = box27686_31_gram1240_left := by decide +kernel

private def box27686_31_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1240_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram1240_right : Option (Grid 12) := box27686_31_gram1240_rightRows.map Grid.ofRows
private theorem box27686_31_gram1240_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1240_run0 0 0 1 10 (97653386698533) true = box27686_31_gram1240_right := by decide +kernel

private def box27686_31_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1240_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_31_gram1241_run0 : Option (Grid 12) := box27686_31_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1241_run0_eq : (box27686_31_gram1240_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_31_gram1241_run0 := by decide +kernel

private theorem box27686_31_gram1241_run : box27686_31_gram1240_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_31_gram1241_run0 :=
  box27686_31_gram1241_run0_eq

private def box27686_31_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1241_run0 0 0 3 7 (40401273349596) false).map Grid.toRows)
private def box27686_31_gram1241_left : Option (Grid 12) := box27686_31_gram1241_leftRows.map Grid.ofRows
private theorem box27686_31_gram1241_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1241_run0 0 0 3 7 (40401273349596) false = box27686_31_gram1241_left := by decide +kernel

private def box27686_31_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1241_run0 0 0 3 7 (40401273349596) true).map Grid.toRows)
private def box27686_31_gram1241_right : Option (Grid 12) := box27686_31_gram1241_rightRows.map Grid.ofRows
private theorem box27686_31_gram1241_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1241_run0 0 0 3 7 (40401273349596) true = box27686_31_gram1241_right := by decide +kernel

private theorem box27686_31_gram1242_run : box27686_31_gram1241_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1241_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1241_left

private def box27686_31_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1241_left 0 0 1 7 (-131358136763336) false).map Grid.toRows)
private def box27686_31_gram1242_left : Option (Grid 12) := box27686_31_gram1242_leftRows.map Grid.ofRows
private theorem box27686_31_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1241_left 0 0 1 7 (-131358136763336) false = box27686_31_gram1242_left := by decide +kernel

private def box27686_31_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1241_left 0 0 1 7 (-131358136763336) true).map Grid.toRows)
private def box27686_31_gram1242_right : Option (Grid 12) := box27686_31_gram1242_rightRows.map Grid.ofRows
private theorem box27686_31_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1241_left 0 0 1 7 (-131358136763336) true = box27686_31_gram1242_right := by decide +kernel

private def box27686_31_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1242_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_31_gram1243_run0 : Option (Grid 12) := box27686_31_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1243_run0_eq : (box27686_31_gram1242_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a073a3414031a47143717031)) = box27686_31_gram1243_run0 := by decide +kernel

private theorem box27686_31_gram1243_run : box27686_31_gram1242_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a073a3414031a47143717031) = box27686_31_gram1243_run0 :=
  box27686_31_gram1243_run0_eq

def box27686_31_gram1243 : Tree 12 := .close 12 0x987387a19870974087a380a3a073a3414031a47143717031
private theorem box27686_31_gram1243_checked : box27686_31_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1242_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1243_run (by decide +kernel)

private def box27686_31_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1242_right.bind (run row27686Orientation.signs 15 0xa98398739870a940974087a3a073a051a941a34150414031a47143717031))).map Grid.toRows)
private def box27686_31_gram1244_run0 : Option (Grid 12) := box27686_31_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1244_run0_eq : (box27686_31_gram1242_right.bind (run row27686Orientation.signs 15 0xa98398739870a940974087a3a073a051a941a34150414031a47143717031)) = box27686_31_gram1244_run0 := by decide +kernel

private theorem box27686_31_gram1244_run : box27686_31_gram1242_right.bind (run row27686Orientation.signs 15 0xa98398739870a940974087a3a073a051a941a34150414031a47143717031) = box27686_31_gram1244_run0 :=
  box27686_31_gram1244_run0_eq

def box27686_31_gram1244 : Tree 12 := .close 15 0xa98398739870a940974087a3a073a051a941a34150414031a47143717031
private theorem box27686_31_gram1244_checked : box27686_31_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1242_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1244_run (by decide +kernel)

def box27686_31_gram1242 : Tree 12 := .split 0 0x0 1 7 (-131358136763336) box27686_31_gram1243 box27686_31_gram1244
private theorem box27686_31_gram1242_checked : box27686_31_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1241_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1242_run box27686_31_gram1242_left_eq box27686_31_gram1242_right_eq box27686_31_gram1243_checked box27686_31_gram1244_checked

private def box27686_31_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1241_right.bind (run row27686Orientation.signs 9 0x21303210a2737032a3212130321021303271))).map Grid.toRows)
private def box27686_31_gram1245_run0 : Option (Grid 12) := box27686_31_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1245_run0_eq : (box27686_31_gram1241_right.bind (run row27686Orientation.signs 9 0x21303210a2737032a3212130321021303271)) = box27686_31_gram1245_run0 := by decide +kernel

private theorem box27686_31_gram1245_run : box27686_31_gram1241_right.bind (run row27686Orientation.signs 9 0x21303210a2737032a3212130321021303271) = box27686_31_gram1245_run0 :=
  box27686_31_gram1245_run0_eq

private def box27686_31_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1245_run0 0 0 1 7 (-130975004229762) false).map Grid.toRows)
private def box27686_31_gram1245_left : Option (Grid 12) := box27686_31_gram1245_leftRows.map Grid.ofRows
private theorem box27686_31_gram1245_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1245_run0 0 0 1 7 (-130975004229762) false = box27686_31_gram1245_left := by decide +kernel

private def box27686_31_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1245_run0 0 0 1 7 (-130975004229762) true).map Grid.toRows)
private def box27686_31_gram1245_right : Option (Grid 12) := box27686_31_gram1245_rightRows.map Grid.ofRows
private theorem box27686_31_gram1245_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1245_run0 0 0 1 7 (-130975004229762) true = box27686_31_gram1245_right := by decide +kernel

private def box27686_31_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1245_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_31_gram1246_run0 : Option (Grid 12) := box27686_31_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1246_run0_eq : (box27686_31_gram1245_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_31_gram1246_run0 := by decide +kernel

private theorem box27686_31_gram1246_run : box27686_31_gram1245_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_31_gram1246_run0 :=
  box27686_31_gram1246_run0_eq

def box27686_31_gram1246 : Tree 12 := .close 1 0x3271
private theorem box27686_31_gram1246_checked : box27686_31_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1245_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1246_run (by decide +kernel)

private def box27686_31_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1245_right.bind (run row27686Orientation.signs 14 0x9783987387a19870974087a38073a3414031a321a4714371a2717031))).map Grid.toRows)
private def box27686_31_gram1247_run0 : Option (Grid 12) := box27686_31_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1247_run0_eq : (box27686_31_gram1245_right.bind (run row27686Orientation.signs 14 0x9783987387a19870974087a38073a3414031a321a4714371a2717031)) = box27686_31_gram1247_run0 := by decide +kernel

private theorem box27686_31_gram1247_run : box27686_31_gram1245_right.bind (run row27686Orientation.signs 14 0x9783987387a19870974087a38073a3414031a321a4714371a2717031) = box27686_31_gram1247_run0 :=
  box27686_31_gram1247_run0_eq

def box27686_31_gram1247 : Tree 12 := .close 14 0x9783987387a19870974087a38073a3414031a321a4714371a2717031
private theorem box27686_31_gram1247_checked : box27686_31_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1245_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1247_run (by decide +kernel)

def box27686_31_gram1245 : Tree 12 := .split 9 0x21303210a2737032a3212130321021303271 1 7 (-130975004229762) box27686_31_gram1246 box27686_31_gram1247
private theorem box27686_31_gram1245_checked : box27686_31_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1241_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1245_run box27686_31_gram1245_left_eq box27686_31_gram1245_right_eq box27686_31_gram1246_checked box27686_31_gram1247_checked

def box27686_31_gram1241 : Tree 12 := .split 3 0x435154a1a471 3 7 (40401273349596) box27686_31_gram1242 box27686_31_gram1245
private theorem box27686_31_gram1241_checked : box27686_31_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1240_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1241_run box27686_31_gram1241_left_eq box27686_31_gram1241_right_eq box27686_31_gram1242_checked box27686_31_gram1245_checked

private def box27686_31_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1240_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
private def box27686_31_gram1248_run0 : Option (Grid 12) := box27686_31_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1248_run0_eq : (box27686_31_gram1240_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_31_gram1248_run0 := by decide +kernel

private theorem box27686_31_gram1248_run : box27686_31_gram1240_right.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_31_gram1248_run0 :=
  box27686_31_gram1248_run0_eq

private def box27686_31_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1248_run0 0 0 3 7 (40401273349596) false).map Grid.toRows)
private def box27686_31_gram1248_left : Option (Grid 12) := box27686_31_gram1248_leftRows.map Grid.ofRows
private theorem box27686_31_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1248_run0 0 0 3 7 (40401273349596) false = box27686_31_gram1248_left := by decide +kernel

private def box27686_31_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1248_run0 0 0 3 7 (40401273349596) true).map Grid.toRows)
private def box27686_31_gram1248_right : Option (Grid 12) := box27686_31_gram1248_rightRows.map Grid.ofRows
private theorem box27686_31_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1248_run0 0 0 3 7 (40401273349596) true = box27686_31_gram1248_right := by decide +kernel

private def box27686_31_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1248_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031))).map Grid.toRows)
private def box27686_31_gram1249_run0 : Option (Grid 12) := box27686_31_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1249_run0_eq : (box27686_31_gram1248_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031)) = box27686_31_gram1249_run0 := by decide +kernel

private theorem box27686_31_gram1249_run : box27686_31_gram1248_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031) = box27686_31_gram1249_run0 :=
  box27686_31_gram1249_run0_eq

private def box27686_31_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1249_run0 0 0 1 7 (-131358136763336) false).map Grid.toRows)
private def box27686_31_gram1249_left : Option (Grid 12) := box27686_31_gram1249_leftRows.map Grid.ofRows
private theorem box27686_31_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1249_run0 0 0 1 7 (-131358136763336) false = box27686_31_gram1249_left := by decide +kernel

private def box27686_31_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1249_run0 0 0 1 7 (-131358136763336) true).map Grid.toRows)
private def box27686_31_gram1249_right : Option (Grid 12) := box27686_31_gram1249_rightRows.map Grid.ofRows
private theorem box27686_31_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1249_run0 0 0 1 7 (-131358136763336) true = box27686_31_gram1249_right := by decide +kernel

private def box27686_31_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1249_left.bind (run row27686Orientation.signs 27 0xa094a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031))).map Grid.toRows)
private def box27686_31_gram1250_run0 : Option (Grid 12) := box27686_31_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1250_run0_eq : (box27686_31_gram1249_left.bind (run row27686Orientation.signs 27 0xa094a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031)) = box27686_31_gram1250_run0 := by decide +kernel

private theorem box27686_31_gram1250_run : box27686_31_gram1249_left.bind (run row27686Orientation.signs 27 0xa094a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031) = box27686_31_gram1250_run0 :=
  box27686_31_gram1250_run0_eq

def box27686_31_gram1250 : Tree 12 := .close 27 0xa094a9839073a321987097402130321087a380a3a273a0739073a271a3414031a321974021303210a2732173a4714371a27132717031
private theorem box27686_31_gram1250_checked : box27686_31_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1249_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1250_run (by decide +kernel)

private def box27686_31_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1249_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a341a47143717031))).map Grid.toRows)
private def box27686_31_gram1251_run0 : Option (Grid 12) := box27686_31_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1251_run0_eq : (box27686_31_gram1249_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a341a47143717031)) = box27686_31_gram1251_run0 := by decide +kernel

private theorem box27686_31_gram1251_run : box27686_31_gram1249_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a341a47143717031) = box27686_31_gram1251_run0 :=
  box27686_31_gram1251_run0_eq

def box27686_31_gram1251 : Tree 12 := .close 11 0xa094a9839870974087a380a3a073a341a47143717031
private theorem box27686_31_gram1251_checked : box27686_31_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1249_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1251_run (by decide +kernel)

def box27686_31_gram1249 : Tree 12 := .split 6 0xa051a3414031507343717031 1 7 (-131358136763336) box27686_31_gram1250 box27686_31_gram1251
private theorem box27686_31_gram1249_checked : box27686_31_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1248_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1249_run box27686_31_gram1249_left_eq box27686_31_gram1249_right_eq box27686_31_gram1250_checked box27686_31_gram1251_checked

private def box27686_31_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1248_right.bind (run row27686Orientation.signs 10 0x21307032321021303210a0512130507332717031))).map Grid.toRows)
private def box27686_31_gram1252_run0 : Option (Grid 12) := box27686_31_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1252_run0_eq : (box27686_31_gram1248_right.bind (run row27686Orientation.signs 10 0x21307032321021303210a0512130507332717031)) = box27686_31_gram1252_run0 := by decide +kernel

private theorem box27686_31_gram1252_run : box27686_31_gram1248_right.bind (run row27686Orientation.signs 10 0x21307032321021303210a0512130507332717031) = box27686_31_gram1252_run0 :=
  box27686_31_gram1252_run0_eq

private def box27686_31_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1252_run0 0 0 1 7 (-130975004229762) false).map Grid.toRows)
private def box27686_31_gram1252_left : Option (Grid 12) := box27686_31_gram1252_leftRows.map Grid.ofRows
private theorem box27686_31_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1252_run0 0 0 1 7 (-130975004229762) false = box27686_31_gram1252_left := by decide +kernel

private def box27686_31_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1252_run0 0 0 1 7 (-130975004229762) true).map Grid.toRows)
private def box27686_31_gram1252_right : Option (Grid 12) := box27686_31_gram1252_rightRows.map Grid.ofRows
private theorem box27686_31_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1252_run0 0 0 1 7 (-130975004229762) true = box27686_31_gram1252_right := by decide +kernel

private def box27686_31_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1252_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_31_gram1253_run0 : Option (Grid 12) := box27686_31_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1253_run0_eq : (box27686_31_gram1252_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_31_gram1253_run0 := by decide +kernel

private theorem box27686_31_gram1253_run : box27686_31_gram1252_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_31_gram1253_run0 :=
  box27686_31_gram1253_run0_eq

def box27686_31_gram1253 : Tree 12 := .close 1 0x3271
private theorem box27686_31_gram1253_checked : box27686_31_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1252_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1253_run (by decide +kernel)

private def box27686_31_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1252_right.bind (run row27686Orientation.signs 32 0xa094a983a0839073a341a490974090a480a4a094a0848493a98398739073a32187a084a09840974084a787a387938493a273a0738073a3414031a32187909870974087a3a273907380734351a3414031a321974087a3a27354714351a3414031a321a27375a154a1a4714371a271a3417031))).map Grid.toRows)
private def box27686_31_gram1254_run0 : Option (Grid 12) := box27686_31_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1254_run0_eq : (box27686_31_gram1252_right.bind (run row27686Orientation.signs 32 0xa094a983a0839073a341a490974090a480a4a094a0848493a98398739073a32187a084a09840974084a787a387938493a273a0738073a3414031a32187909870974087a3a273907380734351a3414031a321974087a3a27354714351a3414031a321a27375a154a1a4714371a271a3417031)) = box27686_31_gram1254_run0 := by decide +kernel

private def box27686_31_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1254_run0.bind (run row27686Orientation.signs 25 0xa094a983a0839073a341a490974090a480a4a094a0848493a98398739073a32187a084a09840974084a787a387938493a273))).map Grid.toRows)
private def box27686_31_gram1254_run32 : Option (Grid 12) := box27686_31_gram1254_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1254_run32_eq : (box27686_31_gram1254_run0.bind (run row27686Orientation.signs 25 0xa094a983a0839073a341a490974090a480a4a094a0848493a98398739073a32187a084a09840974084a787a387938493a273)) = box27686_31_gram1254_run32 := by decide +kernel

private theorem box27686_31_gram1254_run : box27686_31_gram1252_right.bind (run row27686Orientation.signs 57 0xa094a983a0839073a341a490974090a480a4a094a0848493a98398739073a32187a084a09840974084a787a387938493a273a0738073a3414031a32187909870974087a3a273907380734351a3414031a321974087a3a27354714351a3414031a321a27375a154a1a4714371a271a3417031) = box27686_31_gram1254_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa094a983a0839073a341a490974090a480a4a094a0848493a98398739073a32187a084a09840974084a787a387938493a273a0738073a3414031a32187909870974087a3a273907380734351a3414031a321974087a3a27354714351a3414031a321a27375a154a1a4714371a271a3417031 box27686_31_gram1254_run0_eq (box27686_31_gram1254_run32_eq)

def box27686_31_gram1254 : Tree 12 := .close 57 0xa094a983a0839073a341a490974090a480a4a094a0848493a98398739073a32187a084a09840974084a787a387938493a273a0738073a3414031a32187909870974087a3a273907380734351a3414031a321974087a3a27354714351a3414031a321a27375a154a1a4714371a271a3417031
private theorem box27686_31_gram1254_checked : box27686_31_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1252_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1254_run (by decide +kernel)

def box27686_31_gram1252 : Tree 12 := .split 10 0x21307032321021303210a0512130507332717031 1 7 (-130975004229762) box27686_31_gram1253 box27686_31_gram1254
private theorem box27686_31_gram1252_checked : box27686_31_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1248_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1252_run box27686_31_gram1252_left_eq box27686_31_gram1252_right_eq box27686_31_gram1253_checked box27686_31_gram1254_checked

def box27686_31_gram1248 : Tree 12 := .split 4 0x435175a154a1a471 3 7 (40401273349596) box27686_31_gram1249 box27686_31_gram1252
private theorem box27686_31_gram1248_checked : box27686_31_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1240_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1248_run box27686_31_gram1248_left_eq box27686_31_gram1248_right_eq box27686_31_gram1249_checked box27686_31_gram1252_checked

def box27686_31_gram1240 : Tree 12 := .split 1 0x9741 1 10 (97653386698533) box27686_31_gram1241 box27686_31_gram1248
private theorem box27686_31_gram1240_checked : box27686_31_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1238_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1240_run box27686_31_gram1240_left_eq box27686_31_gram1240_right_eq box27686_31_gram1241_checked box27686_31_gram1248_checked

def box27686_31_gram1238 : Tree 12 := .split 1 0x9173 1 7 (-145295781845112) box27686_31_gram1239 box27686_31_gram1240
private theorem box27686_31_gram1238_checked : box27686_31_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1237_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1238_run box27686_31_gram1238_left_eq box27686_31_gram1238_right_eq box27686_31_gram1239_checked box27686_31_gram1240_checked

private def box27686_31_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1237_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_31_gram1255_run0 : Option (Grid 12) := box27686_31_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1255_run0_eq : (box27686_31_gram1237_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_31_gram1255_run0 := by decide +kernel

private theorem box27686_31_gram1255_run : box27686_31_gram1237_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_31_gram1255_run0 :=
  box27686_31_gram1255_run0_eq

def box27686_31_gram1255 : Tree 12 := .close 3 0x321021733271
private theorem box27686_31_gram1255_checked : box27686_31_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1237_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1255_run (by decide +kernel)

def box27686_31_gram1237 : Tree 12 := .split 0 0x0 3 7 (58565922186961) box27686_31_gram1238 box27686_31_gram1255
private theorem box27686_31_gram1237_checked : box27686_31_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1221_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1237_run box27686_31_gram1237_left_eq box27686_31_gram1237_right_eq box27686_31_gram1238_checked box27686_31_gram1255_checked

def box27686_31_gram1221 : Tree 12 := .split 10 0x3210213032102130321092302130321021a73271 1 10 (75244292508352) box27686_31_gram1222 box27686_31_gram1237
theorem box27686_31_gram1221_checked : box27686_31_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1220_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1221_run box27686_31_gram1221_left_eq box27686_31_gram1221_right_eq box27686_31_gram1222_checked box27686_31_gram1237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
