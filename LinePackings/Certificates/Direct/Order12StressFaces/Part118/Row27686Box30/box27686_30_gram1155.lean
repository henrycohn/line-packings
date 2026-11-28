module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1154_left.bind (run row27686Orientation.signs 7 0x3210923021303210213091743271))).map Grid.toRows)
private def box27686_30_gram1155_run0 : Option (Grid 12) := box27686_30_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1155_run0_eq : (box27686_30_gram1154_left.bind (run row27686Orientation.signs 7 0x3210923021303210213091743271)) = box27686_30_gram1155_run0 := by decide +kernel

private theorem box27686_30_gram1155_run : box27686_30_gram1154_left.bind (run row27686Orientation.signs 7 0x3210923021303210213091743271) = box27686_30_gram1155_run0 :=
  box27686_30_gram1155_run0_eq

private def box27686_30_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1155_run0 0 0 1 10 (74785813889194) false).map Grid.toRows)
private def box27686_30_gram1155_left : Option (Grid 12) := box27686_30_gram1155_leftRows.map Grid.ofRows
private theorem box27686_30_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1155_run0 0 0 1 10 (74785813889194) false = box27686_30_gram1155_left := by decide +kernel

private def box27686_30_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1155_run0 0 0 1 10 (74785813889194) true).map Grid.toRows)
private def box27686_30_gram1155_right : Option (Grid 12) := box27686_30_gram1155_rightRows.map Grid.ofRows
private theorem box27686_30_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1155_run0 0 0 1 10 (74785813889194) true = box27686_30_gram1155_right := by decide +kernel

private theorem box27686_30_gram1156_run : box27686_30_gram1155_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1155_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1155_left

private def box27686_30_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1155_left 0 0 3 7 (59573047351077) false).map Grid.toRows)
private def box27686_30_gram1156_left : Option (Grid 12) := box27686_30_gram1156_leftRows.map Grid.ofRows
private theorem box27686_30_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1155_left 0 0 3 7 (59573047351077) false = box27686_30_gram1156_left := by decide +kernel

private def box27686_30_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1155_left 0 0 3 7 (59573047351077) true).map Grid.toRows)
private def box27686_30_gram1156_right : Option (Grid 12) := box27686_30_gram1156_rightRows.map Grid.ofRows
private theorem box27686_30_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1155_left 0 0 3 7 (59573047351077) true = box27686_30_gram1156_right := by decide +kernel

private def box27686_30_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1156_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_30_gram1157_run0 : Option (Grid 12) := box27686_30_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1157_run0_eq : (box27686_30_gram1156_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_30_gram1157_run0 := by decide +kernel

private theorem box27686_30_gram1157_run : box27686_30_gram1156_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_30_gram1157_run0 :=
  box27686_30_gram1157_run0_eq

private def box27686_30_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1157_run0 0 0 1 7 (-145943821024290) false).map Grid.toRows)
private def box27686_30_gram1157_left : Option (Grid 12) := box27686_30_gram1157_leftRows.map Grid.ofRows
private theorem box27686_30_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1157_run0 0 0 1 7 (-145943821024290) false = box27686_30_gram1157_left := by decide +kernel

private def box27686_30_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1157_run0 0 0 1 7 (-145943821024290) true).map Grid.toRows)
private def box27686_30_gram1157_right : Option (Grid 12) := box27686_30_gram1157_rightRows.map Grid.ofRows
private theorem box27686_30_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1157_run0 0 0 1 7 (-145943821024290) true = box27686_30_gram1157_right := by decide +kernel

private def box27686_30_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1157_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram1158_run0 : Option (Grid 12) := box27686_30_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1158_run0_eq : (box27686_30_gram1157_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram1158_run0 := by decide +kernel

private theorem box27686_30_gram1158_run : box27686_30_gram1157_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram1158_run0 :=
  box27686_30_gram1158_run0_eq

def box27686_30_gram1158 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram1158_checked : box27686_30_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1157_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1158_run (by decide +kernel)

private def box27686_30_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1157_right.bind (run row27686Orientation.signs 2 0x97417031))).map Grid.toRows)
private def box27686_30_gram1159_run0 : Option (Grid 12) := box27686_30_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1159_run0_eq : (box27686_30_gram1157_right.bind (run row27686Orientation.signs 2 0x97417031)) = box27686_30_gram1159_run0 := by decide +kernel

private theorem box27686_30_gram1159_run : box27686_30_gram1157_right.bind (run row27686Orientation.signs 2 0x97417031) = box27686_30_gram1159_run0 :=
  box27686_30_gram1159_run0_eq

private def box27686_30_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1159_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram1159_left : Option (Grid 12) := box27686_30_gram1159_leftRows.map Grid.ofRows
private theorem box27686_30_gram1159_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1159_run0 0 0 1 10 (52331092921398) false = box27686_30_gram1159_left := by decide +kernel

private def box27686_30_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1159_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram1159_right : Option (Grid 12) := box27686_30_gram1159_rightRows.map Grid.ofRows
private theorem box27686_30_gram1159_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1159_run0 0 0 1 10 (52331092921398) true = box27686_30_gram1159_right := by decide +kernel

private def box27686_30_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1159_left.bind (run row27686Orientation.signs 10 0x637063757653547163206072765275a154a152a1))).map Grid.toRows)
private def box27686_30_gram1160_run0 : Option (Grid 12) := box27686_30_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1160_run0_eq : (box27686_30_gram1159_left.bind (run row27686Orientation.signs 10 0x637063757653547163206072765275a154a152a1)) = box27686_30_gram1160_run0 := by decide +kernel

private theorem box27686_30_gram1160_run : box27686_30_gram1159_left.bind (run row27686Orientation.signs 10 0x637063757653547163206072765275a154a152a1) = box27686_30_gram1160_run0 :=
  box27686_30_gram1160_run0_eq

private def box27686_30_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1160_run0 0 0 3 7 (40690801528752) false).map Grid.toRows)
private def box27686_30_gram1160_left : Option (Grid 12) := box27686_30_gram1160_leftRows.map Grid.ofRows
private theorem box27686_30_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1160_run0 0 0 3 7 (40690801528752) false = box27686_30_gram1160_left := by decide +kernel

private def box27686_30_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1160_run0 0 0 3 7 (40690801528752) true).map Grid.toRows)
private def box27686_30_gram1160_right : Option (Grid 12) := box27686_30_gram1160_rightRows.map Grid.ofRows
private theorem box27686_30_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1160_run0 0 0 3 7 (40690801528752) true = box27686_30_gram1160_right := by decide +kernel

private def box27686_30_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1160_left.bind (run row27686Orientation.signs 27 0x90839873807387a1974087a3a34170314031a4714371437664a571a575637653a4716451637061a5a675637561736073756376537031))).map Grid.toRows)
private def box27686_30_gram1161_run0 : Option (Grid 12) := box27686_30_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1161_run0_eq : (box27686_30_gram1160_left.bind (run row27686Orientation.signs 27 0x90839873807387a1974087a3a34170314031a4714371437664a571a575637653a4716451637061a5a675637561736073756376537031)) = box27686_30_gram1161_run0 := by decide +kernel

private theorem box27686_30_gram1161_run : box27686_30_gram1160_left.bind (run row27686Orientation.signs 27 0x90839873807387a1974087a3a34170314031a4714371437664a571a575637653a4716451637061a5a675637561736073756376537031) = box27686_30_gram1161_run0 :=
  box27686_30_gram1161_run0_eq

def box27686_30_gram1161 : Tree 12 := .close 27 0x90839873807387a1974087a3a34170314031a4714371437664a571a575637653a4716451637061a5a675637561736073756376537031
private theorem box27686_30_gram1161_checked : box27686_30_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1161_run (by decide +kernel)

private def box27686_30_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1160_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a25195418731923170314031852121303210437664a571a57563765386a152a1a471547163714371a271a6516451823021306320321061a5a67561732173607375633271))).map Grid.toRows)
private def box27686_30_gram1162_run0 : Option (Grid 12) := box27686_30_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1162_run0_eq : (box27686_30_gram1160_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a25195418731923170314031852121303210437664a571a57563765386a152a1a471547163714371a271a6516451823021306320321061a5a67561732173607375633271)) = box27686_30_gram1162_run0 := by decide +kernel

private def box27686_30_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1162_run0.bind (run row27686Orientation.signs 10 0x9074978387a2985282a152a1a2718261a2519541))).map Grid.toRows)
private def box27686_30_gram1162_run32 : Option (Grid 12) := box27686_30_gram1162_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1162_run32_eq : (box27686_30_gram1162_run0.bind (run row27686Orientation.signs 10 0x9074978387a2985282a152a1a2718261a2519541)) = box27686_30_gram1162_run32 := by decide +kernel

private theorem box27686_30_gram1162_run : box27686_30_gram1160_right.bind (run row27686Orientation.signs 42 0x9074978387a2985282a152a1a2718261a25195418731923170314031852121303210437664a571a57563765386a152a1a471547163714371a271a6516451823021306320321061a5a67561732173607375633271) = box27686_30_gram1162_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x9074978387a2985282a152a1a2718261a25195418731923170314031852121303210437664a571a57563765386a152a1a471547163714371a271a6516451823021306320321061a5a67561732173607375633271 box27686_30_gram1162_run0_eq (box27686_30_gram1162_run32_eq)

def box27686_30_gram1162 : Tree 12 := .close 42 0x9074978387a2985282a152a1a2718261a25195418731923170314031852121303210437664a571a57563765386a152a1a471547163714371a271a6516451823021306320321061a5a67561732173607375633271
private theorem box27686_30_gram1162_checked : box27686_30_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1162_run (by decide +kernel)

def box27686_30_gram1160 : Tree 12 := .split 10 0x637063757653547163206072765275a154a152a1 3 7 (40690801528752) box27686_30_gram1161 box27686_30_gram1162
private theorem box27686_30_gram1160_checked : box27686_30_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1159_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1160_run box27686_30_gram1160_left_eq box27686_30_gram1160_right_eq box27686_30_gram1161_checked box27686_30_gram1162_checked

private theorem box27686_30_gram1163_run : box27686_30_gram1159_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1159_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1159_right

private def box27686_30_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1159_right 0 0 3 7 (40690801528752) false).map Grid.toRows)
private def box27686_30_gram1163_left : Option (Grid 12) := box27686_30_gram1163_leftRows.map Grid.ofRows
private theorem box27686_30_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1159_right 0 0 3 7 (40690801528752) false = box27686_30_gram1163_left := by decide +kernel

private def box27686_30_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1159_right 0 0 3 7 (40690801528752) true).map Grid.toRows)
private def box27686_30_gram1163_right : Option (Grid 12) := box27686_30_gram1163_rightRows.map Grid.ofRows
private theorem box27686_30_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1159_right 0 0 3 7 (40690801528752) true = box27686_30_gram1163_right := by decide +kernel

private def box27686_30_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1163_left.bind (run row27686Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27686_30_gram1164_run0 : Option (Grid 12) := box27686_30_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1164_run0_eq : (box27686_30_gram1163_left.bind (run row27686Orientation.signs 2 0x43707031)) = box27686_30_gram1164_run0 := by decide +kernel

private theorem box27686_30_gram1164_run : box27686_30_gram1163_left.bind (run row27686Orientation.signs 2 0x43707031) = box27686_30_gram1164_run0 :=
  box27686_30_gram1164_run0_eq

private def box27686_30_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1164_run0 0 0 1 7 (-131720553221972) false).map Grid.toRows)
private def box27686_30_gram1164_left : Option (Grid 12) := box27686_30_gram1164_leftRows.map Grid.ofRows
private theorem box27686_30_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1164_run0 0 0 1 7 (-131720553221972) false = box27686_30_gram1164_left := by decide +kernel

private def box27686_30_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1164_run0 0 0 1 7 (-131720553221972) true).map Grid.toRows)
private def box27686_30_gram1164_right : Option (Grid 12) := box27686_30_gram1164_rightRows.map Grid.ofRows
private theorem box27686_30_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1164_run0 0 0 1 7 (-131720553221972) true = box27686_30_gram1164_right := by decide +kernel

private def box27686_30_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1164_left.bind (run row27686Orientation.signs 19 0xa094a983a073a3419870974087a380a3a07390734371a941a341403143709740a47143717031))).map Grid.toRows)
private def box27686_30_gram1165_run0 : Option (Grid 12) := box27686_30_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1165_run0_eq : (box27686_30_gram1164_left.bind (run row27686Orientation.signs 19 0xa094a983a073a3419870974087a380a3a07390734371a941a341403143709740a47143717031)) = box27686_30_gram1165_run0 := by decide +kernel

private theorem box27686_30_gram1165_run : box27686_30_gram1164_left.bind (run row27686Orientation.signs 19 0xa094a983a073a3419870974087a380a3a07390734371a941a341403143709740a47143717031) = box27686_30_gram1165_run0 :=
  box27686_30_gram1165_run0_eq

def box27686_30_gram1165 : Tree 12 := .close 19 0xa094a983a073a3419870974087a380a3a07390734371a941a341403143709740a47143717031
private theorem box27686_30_gram1165_checked : box27686_30_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1164_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1165_run (by decide +kernel)

private def box27686_30_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1164_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_30_gram1166_run0 : Option (Grid 12) := box27686_30_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1166_run0_eq : (box27686_30_gram1164_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371)) = box27686_30_gram1166_run0 := by decide +kernel

private theorem box27686_30_gram1166_run : box27686_30_gram1164_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371) = box27686_30_gram1166_run0 :=
  box27686_30_gram1166_run0_eq

def box27686_30_gram1166 : Tree 12 := .close 9 0x987387a19870974087a3a3414031a4714371
private theorem box27686_30_gram1166_checked : box27686_30_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1164_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1166_run (by decide +kernel)

def box27686_30_gram1164 : Tree 12 := .split 2 0x43707031 1 7 (-131720553221972) box27686_30_gram1165 box27686_30_gram1166
private theorem box27686_30_gram1164_checked : box27686_30_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1163_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1164_run box27686_30_gram1164_left_eq box27686_30_gram1164_right_eq box27686_30_gram1165_checked box27686_30_gram1166_checked

private def box27686_30_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1163_right.bind (run row27686Orientation.signs 11 0x437242a1a471a271a251213032102130321021733271))).map Grid.toRows)
private def box27686_30_gram1167_run0 : Option (Grid 12) := box27686_30_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1167_run0_eq : (box27686_30_gram1163_right.bind (run row27686Orientation.signs 11 0x437242a1a471a271a251213032102130321021733271)) = box27686_30_gram1167_run0 := by decide +kernel

private theorem box27686_30_gram1167_run : box27686_30_gram1163_right.bind (run row27686Orientation.signs 11 0x437242a1a471a271a251213032102130321021733271) = box27686_30_gram1167_run0 :=
  box27686_30_gram1167_run0_eq

private def box27686_30_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1167_run0 0 0 1 7 (-131214910104726) false).map Grid.toRows)
private def box27686_30_gram1167_left : Option (Grid 12) := box27686_30_gram1167_leftRows.map Grid.ofRows
private theorem box27686_30_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1167_run0 0 0 1 7 (-131214910104726) false = box27686_30_gram1167_left := by decide +kernel

private def box27686_30_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1167_run0 0 0 1 7 (-131214910104726) true).map Grid.toRows)
private def box27686_30_gram1167_right : Option (Grid 12) := box27686_30_gram1167_rightRows.map Grid.ofRows
private theorem box27686_30_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1167_run0 0 0 1 7 (-131214910104726) true = box27686_30_gram1167_right := by decide +kernel

private def box27686_30_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1167_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram1168_run0 : Option (Grid 12) := box27686_30_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1168_run0_eq : (box27686_30_gram1167_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram1168_run0 := by decide +kernel

private theorem box27686_30_gram1168_run : box27686_30_gram1167_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram1168_run0 :=
  box27686_30_gram1168_run0_eq

def box27686_30_gram1168 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram1168_checked : box27686_30_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1167_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1168_run (by decide +kernel)

private def box27686_30_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1167_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031a321a4714371a2717031))).map Grid.toRows)
private def box27686_30_gram1169_run0 : Option (Grid 12) := box27686_30_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1169_run0_eq : (box27686_30_gram1167_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031a321a4714371a2717031)) = box27686_30_gram1169_run0 := by decide +kernel

private theorem box27686_30_gram1169_run : box27686_30_gram1167_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a3414031a321a4714371a2717031) = box27686_30_gram1169_run0 :=
  box27686_30_gram1169_run0_eq

def box27686_30_gram1169 : Tree 12 := .close 12 0x987387a19871974087a3a3414031a321a4714371a2717031
private theorem box27686_30_gram1169_checked : box27686_30_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1167_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1169_run (by decide +kernel)

def box27686_30_gram1167 : Tree 12 := .split 11 0x437242a1a471a271a251213032102130321021733271 1 7 (-131214910104726) box27686_30_gram1168 box27686_30_gram1169
private theorem box27686_30_gram1167_checked : box27686_30_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1163_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1167_run box27686_30_gram1167_left_eq box27686_30_gram1167_right_eq box27686_30_gram1168_checked box27686_30_gram1169_checked

def box27686_30_gram1163 : Tree 12 := .split 0 0x0 3 7 (40690801528752) box27686_30_gram1164 box27686_30_gram1167
private theorem box27686_30_gram1163_checked : box27686_30_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1159_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1163_run box27686_30_gram1163_left_eq box27686_30_gram1163_right_eq box27686_30_gram1164_checked box27686_30_gram1167_checked

def box27686_30_gram1159 : Tree 12 := .split 2 0x97417031 1 10 (52331092921398) box27686_30_gram1160 box27686_30_gram1163
private theorem box27686_30_gram1159_checked : box27686_30_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1157_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1159_run box27686_30_gram1159_left_eq box27686_30_gram1159_right_eq box27686_30_gram1160_checked box27686_30_gram1163_checked

def box27686_30_gram1157 : Tree 12 := .split 1 0x9173 1 7 (-145943821024290) box27686_30_gram1158 box27686_30_gram1159
private theorem box27686_30_gram1157_checked : box27686_30_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1156_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1157_run box27686_30_gram1157_left_eq box27686_30_gram1157_right_eq box27686_30_gram1158_checked box27686_30_gram1159_checked

private def box27686_30_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1156_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_30_gram1170_run0 : Option (Grid 12) := box27686_30_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1170_run0_eq : (box27686_30_gram1156_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_30_gram1170_run0 := by decide +kernel

private theorem box27686_30_gram1170_run : box27686_30_gram1156_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_30_gram1170_run0 :=
  box27686_30_gram1170_run0_eq

def box27686_30_gram1170 : Tree 12 := .close 3 0x321021733271
private theorem box27686_30_gram1170_checked : box27686_30_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1156_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1170_run (by decide +kernel)

def box27686_30_gram1156 : Tree 12 := .split 0 0x0 3 7 (59573047351077) box27686_30_gram1157 box27686_30_gram1170
private theorem box27686_30_gram1156_checked : box27686_30_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1155_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1156_run box27686_30_gram1156_left_eq box27686_30_gram1156_right_eq box27686_30_gram1157_checked box27686_30_gram1170_checked

private theorem box27686_30_gram1171_run : box27686_30_gram1155_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1155_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1155_right

private def box27686_30_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1155_right 0 0 3 7 (59573047351077) false).map Grid.toRows)
private def box27686_30_gram1171_left : Option (Grid 12) := box27686_30_gram1171_leftRows.map Grid.ofRows
private theorem box27686_30_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1155_right 0 0 3 7 (59573047351077) false = box27686_30_gram1171_left := by decide +kernel

private def box27686_30_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1155_right 0 0 3 7 (59573047351077) true).map Grid.toRows)
private def box27686_30_gram1171_right : Option (Grid 12) := box27686_30_gram1171_rightRows.map Grid.ofRows
private theorem box27686_30_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1155_right 0 0 3 7 (59573047351077) true = box27686_30_gram1171_right := by decide +kernel

private theorem box27686_30_gram1172_run : box27686_30_gram1171_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1171_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1171_left

private def box27686_30_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1171_left 0 0 1 7 (-145943821024290) false).map Grid.toRows)
private def box27686_30_gram1172_left : Option (Grid 12) := box27686_30_gram1172_leftRows.map Grid.ofRows
private theorem box27686_30_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1171_left 0 0 1 7 (-145943821024290) false = box27686_30_gram1172_left := by decide +kernel

private def box27686_30_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1171_left 0 0 1 7 (-145943821024290) true).map Grid.toRows)
private def box27686_30_gram1172_right : Option (Grid 12) := box27686_30_gram1172_rightRows.map Grid.ofRows
private theorem box27686_30_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1171_left 0 0 1 7 (-145943821024290) true = box27686_30_gram1172_right := by decide +kernel

private def box27686_30_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1172_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram1173_run0 : Option (Grid 12) := box27686_30_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1173_run0_eq : (box27686_30_gram1172_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram1173_run0 := by decide +kernel

private theorem box27686_30_gram1173_run : box27686_30_gram1172_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram1173_run0 :=
  box27686_30_gram1173_run0_eq

def box27686_30_gram1173 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram1173_checked : box27686_30_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1172_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1173_run (by decide +kernel)

private def box27686_30_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1172_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_30_gram1174_run0 : Option (Grid 12) := box27686_30_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1174_run0_eq : (box27686_30_gram1172_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_30_gram1174_run0 := by decide +kernel

private theorem box27686_30_gram1174_run : box27686_30_gram1172_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_30_gram1174_run0 :=
  box27686_30_gram1174_run0_eq

private def box27686_30_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1174_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram1174_left : Option (Grid 12) := box27686_30_gram1174_leftRows.map Grid.ofRows
private theorem box27686_30_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1174_run0 0 0 1 10 (97240534856990) false = box27686_30_gram1174_left := by decide +kernel

private def box27686_30_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1174_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram1174_right : Option (Grid 12) := box27686_30_gram1174_rightRows.map Grid.ofRows
private theorem box27686_30_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1174_run0 0 0 1 10 (97240534856990) true = box27686_30_gram1174_right := by decide +kernel

private def box27686_30_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1174_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_30_gram1175_run0 : Option (Grid 12) := box27686_30_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1175_run0_eq : (box27686_30_gram1174_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_30_gram1175_run0 := by decide +kernel

private theorem box27686_30_gram1175_run : box27686_30_gram1174_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_30_gram1175_run0 :=
  box27686_30_gram1175_run0_eq

private def box27686_30_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1175_run0 0 0 3 7 (40690801528752) false).map Grid.toRows)
private def box27686_30_gram1175_left : Option (Grid 12) := box27686_30_gram1175_leftRows.map Grid.ofRows
private theorem box27686_30_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1175_run0 0 0 3 7 (40690801528752) false = box27686_30_gram1175_left := by decide +kernel

private def box27686_30_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1175_run0 0 0 3 7 (40690801528752) true).map Grid.toRows)
private def box27686_30_gram1175_right : Option (Grid 12) := box27686_30_gram1175_rightRows.map Grid.ofRows
private theorem box27686_30_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1175_run0 0 0 3 7 (40690801528752) true = box27686_30_gram1175_right := by decide +kernel

private theorem box27686_30_gram1176_run : box27686_30_gram1175_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1175_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1175_left

private def box27686_30_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1175_left 0 0 1 7 (-131720553221972) false).map Grid.toRows)
private def box27686_30_gram1176_left : Option (Grid 12) := box27686_30_gram1176_leftRows.map Grid.ofRows
private theorem box27686_30_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1175_left 0 0 1 7 (-131720553221972) false = box27686_30_gram1176_left := by decide +kernel

private def box27686_30_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1175_left 0 0 1 7 (-131720553221972) true).map Grid.toRows)
private def box27686_30_gram1176_right : Option (Grid 12) := box27686_30_gram1176_rightRows.map Grid.ofRows
private theorem box27686_30_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1175_left 0 0 1 7 (-131720553221972) true = box27686_30_gram1176_right := by decide +kernel

private def box27686_30_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1176_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_30_gram1177_run0 : Option (Grid 12) := box27686_30_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1177_run0_eq : (box27686_30_gram1176_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a073a3414031a47143717031)) = box27686_30_gram1177_run0 := by decide +kernel

private theorem box27686_30_gram1177_run : box27686_30_gram1176_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a073a3414031a47143717031) = box27686_30_gram1177_run0 :=
  box27686_30_gram1177_run0_eq

def box27686_30_gram1177 : Tree 12 := .close 12 0x987387a19870974087a380a3a073a3414031a47143717031
private theorem box27686_30_gram1177_checked : box27686_30_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1177_run (by decide +kernel)

private def box27686_30_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1176_right.bind (run row27686Orientation.signs 12 0x9783987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_30_gram1178_run0 : Option (Grid 12) := box27686_30_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1178_run0_eq : (box27686_30_gram1176_right.bind (run row27686Orientation.signs 12 0x9783987387a19870974087a380a3a073a341403143717031)) = box27686_30_gram1178_run0 := by decide +kernel

private theorem box27686_30_gram1178_run : box27686_30_gram1176_right.bind (run row27686Orientation.signs 12 0x9783987387a19870974087a380a3a073a341403143717031) = box27686_30_gram1178_run0 :=
  box27686_30_gram1178_run0_eq

def box27686_30_gram1178 : Tree 12 := .close 12 0x9783987387a19870974087a380a3a073a341403143717031
private theorem box27686_30_gram1178_checked : box27686_30_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1176_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1178_run (by decide +kernel)

def box27686_30_gram1176 : Tree 12 := .split 0 0x0 1 7 (-131720553221972) box27686_30_gram1177 box27686_30_gram1178
private theorem box27686_30_gram1176_checked : box27686_30_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1175_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1176_run box27686_30_gram1176_left_eq box27686_30_gram1176_right_eq box27686_30_gram1177_checked box27686_30_gram1178_checked

private def box27686_30_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1175_right.bind (run row27686Orientation.signs 9 0x21303210a2737032a3212130321021303271))).map Grid.toRows)
private def box27686_30_gram1179_run0 : Option (Grid 12) := box27686_30_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1179_run0_eq : (box27686_30_gram1175_right.bind (run row27686Orientation.signs 9 0x21303210a2737032a3212130321021303271)) = box27686_30_gram1179_run0 := by decide +kernel

private theorem box27686_30_gram1179_run : box27686_30_gram1175_right.bind (run row27686Orientation.signs 9 0x21303210a2737032a3212130321021303271) = box27686_30_gram1179_run0 :=
  box27686_30_gram1179_run0_eq

private def box27686_30_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1179_run0 0 0 1 7 (-131214910104726) false).map Grid.toRows)
private def box27686_30_gram1179_left : Option (Grid 12) := box27686_30_gram1179_leftRows.map Grid.ofRows
private theorem box27686_30_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1179_run0 0 0 1 7 (-131214910104726) false = box27686_30_gram1179_left := by decide +kernel

private def box27686_30_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1179_run0 0 0 1 7 (-131214910104726) true).map Grid.toRows)
private def box27686_30_gram1179_right : Option (Grid 12) := box27686_30_gram1179_rightRows.map Grid.ofRows
private theorem box27686_30_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1179_run0 0 0 1 7 (-131214910104726) true = box27686_30_gram1179_right := by decide +kernel

private def box27686_30_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1179_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram1180_run0 : Option (Grid 12) := box27686_30_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1180_run0_eq : (box27686_30_gram1179_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram1180_run0 := by decide +kernel

private theorem box27686_30_gram1180_run : box27686_30_gram1179_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram1180_run0 :=
  box27686_30_gram1180_run0_eq

def box27686_30_gram1180 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram1180_checked : box27686_30_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1179_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1180_run (by decide +kernel)

private def box27686_30_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1179_right.bind (run row27686Orientation.signs 15 0x9783987387a19870974087a3a3414031a3218073a4714371a27187317031))).map Grid.toRows)
private def box27686_30_gram1181_run0 : Option (Grid 12) := box27686_30_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1181_run0_eq : (box27686_30_gram1179_right.bind (run row27686Orientation.signs 15 0x9783987387a19870974087a3a3414031a3218073a4714371a27187317031)) = box27686_30_gram1181_run0 := by decide +kernel

private theorem box27686_30_gram1181_run : box27686_30_gram1179_right.bind (run row27686Orientation.signs 15 0x9783987387a19870974087a3a3414031a3218073a4714371a27187317031) = box27686_30_gram1181_run0 :=
  box27686_30_gram1181_run0_eq

def box27686_30_gram1181 : Tree 12 := .close 15 0x9783987387a19870974087a3a3414031a3218073a4714371a27187317031
private theorem box27686_30_gram1181_checked : box27686_30_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1179_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1181_run (by decide +kernel)

def box27686_30_gram1179 : Tree 12 := .split 9 0x21303210a2737032a3212130321021303271 1 7 (-131214910104726) box27686_30_gram1180 box27686_30_gram1181
private theorem box27686_30_gram1179_checked : box27686_30_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1175_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1179_run box27686_30_gram1179_left_eq box27686_30_gram1179_right_eq box27686_30_gram1180_checked box27686_30_gram1181_checked

def box27686_30_gram1175 : Tree 12 := .split 2 0x435154a1 3 7 (40690801528752) box27686_30_gram1176 box27686_30_gram1179
private theorem box27686_30_gram1175_checked : box27686_30_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1174_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1175_run box27686_30_gram1175_left_eq box27686_30_gram1175_right_eq box27686_30_gram1176_checked box27686_30_gram1179_checked

private def box27686_30_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1174_right.bind (run row27686Orientation.signs 4 0x435175a154a1a941))).map Grid.toRows)
private def box27686_30_gram1182_run0 : Option (Grid 12) := box27686_30_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1182_run0_eq : (box27686_30_gram1174_right.bind (run row27686Orientation.signs 4 0x435175a154a1a941)) = box27686_30_gram1182_run0 := by decide +kernel

private theorem box27686_30_gram1182_run : box27686_30_gram1174_right.bind (run row27686Orientation.signs 4 0x435175a154a1a941) = box27686_30_gram1182_run0 :=
  box27686_30_gram1182_run0_eq

private def box27686_30_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1182_run0 0 0 3 7 (40690801528752) false).map Grid.toRows)
private def box27686_30_gram1182_left : Option (Grid 12) := box27686_30_gram1182_leftRows.map Grid.ofRows
private theorem box27686_30_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1182_run0 0 0 3 7 (40690801528752) false = box27686_30_gram1182_left := by decide +kernel

private def box27686_30_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1182_run0 0 0 3 7 (40690801528752) true).map Grid.toRows)
private def box27686_30_gram1182_right : Option (Grid 12) := box27686_30_gram1182_rightRows.map Grid.ofRows
private theorem box27686_30_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1182_run0 0 0 3 7 (40690801528752) true = box27686_30_gram1182_right := by decide +kernel

private def box27686_30_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1182_left.bind (run row27686Orientation.signs 5 0xa0514031507343717031))).map Grid.toRows)
private def box27686_30_gram1183_run0 : Option (Grid 12) := box27686_30_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1183_run0_eq : (box27686_30_gram1182_left.bind (run row27686Orientation.signs 5 0xa0514031507343717031)) = box27686_30_gram1183_run0 := by decide +kernel

private theorem box27686_30_gram1183_run : box27686_30_gram1182_left.bind (run row27686Orientation.signs 5 0xa0514031507343717031) = box27686_30_gram1183_run0 :=
  box27686_30_gram1183_run0_eq

private def box27686_30_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1183_run0 0 0 1 7 (-131720553221972) false).map Grid.toRows)
private def box27686_30_gram1183_left : Option (Grid 12) := box27686_30_gram1183_leftRows.map Grid.ofRows
private theorem box27686_30_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1183_run0 0 0 1 7 (-131720553221972) false = box27686_30_gram1183_left := by decide +kernel

private def box27686_30_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1183_run0 0 0 1 7 (-131720553221972) true).map Grid.toRows)
private def box27686_30_gram1183_right : Option (Grid 12) := box27686_30_gram1183_rightRows.map Grid.ofRows
private theorem box27686_30_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1183_run0 0 0 1 7 (-131720553221972) true = box27686_30_gram1183_right := by decide +kernel

private def box27686_30_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1183_left.bind (run row27686Orientation.signs 25 0x40a9a9839073a3219870a94097402130321087a380a3a273a0739073a271a34140319740213032102173a471437132717031))).map Grid.toRows)
private def box27686_30_gram1184_run0 : Option (Grid 12) := box27686_30_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1184_run0_eq : (box27686_30_gram1183_left.bind (run row27686Orientation.signs 25 0x40a9a9839073a3219870a94097402130321087a380a3a273a0739073a271a34140319740213032102173a471437132717031)) = box27686_30_gram1184_run0 := by decide +kernel

private theorem box27686_30_gram1184_run : box27686_30_gram1183_left.bind (run row27686Orientation.signs 25 0x40a9a9839073a3219870a94097402130321087a380a3a273a0739073a271a34140319740213032102173a471437132717031) = box27686_30_gram1184_run0 :=
  box27686_30_gram1184_run0_eq

def box27686_30_gram1184 : Tree 12 := .close 25 0x40a9a9839073a3219870a94097402130321087a380a3a273a0739073a271a34140319740213032102173a471437132717031
private theorem box27686_30_gram1184_checked : box27686_30_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1184_run (by decide +kernel)

private def box27686_30_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1183_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371))).map Grid.toRows)
private def box27686_30_gram1185_run0 : Option (Grid 12) := box27686_30_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1185_run0_eq : (box27686_30_gram1183_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371)) = box27686_30_gram1185_run0 := by decide +kernel

private theorem box27686_30_gram1185_run : box27686_30_gram1183_right.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a073a3414031a4714371) = box27686_30_gram1185_run0 :=
  box27686_30_gram1185_run0_eq

def box27686_30_gram1185 : Tree 12 := .close 11 0xa094a9839870974087a380a3a073a3414031a4714371
private theorem box27686_30_gram1185_checked : box27686_30_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1183_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1185_run (by decide +kernel)

def box27686_30_gram1183 : Tree 12 := .split 5 0xa0514031507343717031 1 7 (-131720553221972) box27686_30_gram1184 box27686_30_gram1185
private theorem box27686_30_gram1183_checked : box27686_30_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1182_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1183_run box27686_30_gram1183_left_eq box27686_30_gram1183_right_eq box27686_30_gram1184_checked box27686_30_gram1185_checked

private def box27686_30_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1182_right.bind (run row27686Orientation.signs 21 0x703221303210a2734351a3412130321054a1a471437121303210a0512130321091732173507332717031))).map Grid.toRows)
private def box27686_30_gram1186_run0 : Option (Grid 12) := box27686_30_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1186_run0_eq : (box27686_30_gram1182_right.bind (run row27686Orientation.signs 21 0x703221303210a2734351a3412130321054a1a471437121303210a0512130321091732173507332717031)) = box27686_30_gram1186_run0 := by decide +kernel

private theorem box27686_30_gram1186_run : box27686_30_gram1182_right.bind (run row27686Orientation.signs 21 0x703221303210a2734351a3412130321054a1a471437121303210a0512130321091732173507332717031) = box27686_30_gram1186_run0 :=
  box27686_30_gram1186_run0_eq

private def box27686_30_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1186_run0 0 0 1 7 (-131214910104726) false).map Grid.toRows)
private def box27686_30_gram1186_left : Option (Grid 12) := box27686_30_gram1186_leftRows.map Grid.ofRows
private theorem box27686_30_gram1186_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1186_run0 0 0 1 7 (-131214910104726) false = box27686_30_gram1186_left := by decide +kernel

private def box27686_30_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1186_run0 0 0 1 7 (-131214910104726) true).map Grid.toRows)
private def box27686_30_gram1186_right : Option (Grid 12) := box27686_30_gram1186_rightRows.map Grid.ofRows
private theorem box27686_30_gram1186_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1186_run0 0 0 1 7 (-131214910104726) true = box27686_30_gram1186_right := by decide +kernel

private def box27686_30_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1186_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_30_gram1187_run0 : Option (Grid 12) := box27686_30_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1187_run0_eq : (box27686_30_gram1186_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_30_gram1187_run0 := by decide +kernel

private theorem box27686_30_gram1187_run : box27686_30_gram1186_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_30_gram1187_run0 :=
  box27686_30_gram1187_run0_eq

def box27686_30_gram1187 : Tree 12 := .close 1 0x3271
private theorem box27686_30_gram1187_checked : box27686_30_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1186_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1187_run (by decide +kernel)

private def box27686_30_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1186_right.bind (run row27686Orientation.signs 32 0x9084849380939073984384a19741403198a084a0a49084904390913040a990a4a0948193a9838073a3414031a32198a09870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a271a34187317031a321))).map Grid.toRows)
private def box27686_30_gram1188_run0 : Option (Grid 12) := box27686_30_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1188_run0_eq : (box27686_30_gram1186_right.bind (run row27686Orientation.signs 32 0x9084849380939073984384a19741403198a084a0a49084904390913040a990a4a0948193a9838073a3414031a32198a09870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a271a34187317031a321)) = box27686_30_gram1188_run0 := by decide +kernel

private def box27686_30_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1188_run0.bind (run row27686Orientation.signs 26 0x9084849380939073984384a19741403198a084a0a49084904390913040a990a4a0948193a9838073a3414031a32198a09870a940))).map Grid.toRows)
private def box27686_30_gram1188_run32 : Option (Grid 12) := box27686_30_gram1188_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1188_run32_eq : (box27686_30_gram1188_run0.bind (run row27686Orientation.signs 26 0x9084849380939073984384a19741403198a084a0a49084904390913040a990a4a0948193a9838073a3414031a32198a09870a940)) = box27686_30_gram1188_run32 := by decide +kernel

private theorem box27686_30_gram1188_run : box27686_30_gram1186_right.bind (run row27686Orientation.signs 58 0x9084849380939073984384a19741403198a084a0a49084904390913040a990a4a0948193a9838073a3414031a32198a09870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a271a34187317031a321) = box27686_30_gram1188_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x9084849380939073984384a19741403198a084a0a49084904390913040a990a4a0948193a9838073a3414031a32198a09870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a271a34187317031a321 box27686_30_gram1188_run0_eq (box27686_30_gram1188_run32_eq)

def box27686_30_gram1188 : Tree 12 := .close 58 0x9084849380939073984384a19741403198a084a0a49084904390913040a990a4a0948193a9838073a3414031a32198a09870a940974087a3a983a273a073907380734351a3414031a3219870974087a3a273807354714351a3414031a32187a3a27375a154a1a4714371a271a34187317031a321
private theorem box27686_30_gram1188_checked : box27686_30_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1186_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1188_run (by decide +kernel)

def box27686_30_gram1186 : Tree 12 := .split 21 0x703221303210a2734351a3412130321054a1a471437121303210a0512130321091732173507332717031 1 7 (-131214910104726) box27686_30_gram1187 box27686_30_gram1188
private theorem box27686_30_gram1186_checked : box27686_30_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1182_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1186_run box27686_30_gram1186_left_eq box27686_30_gram1186_right_eq box27686_30_gram1187_checked box27686_30_gram1188_checked

def box27686_30_gram1182 : Tree 12 := .split 4 0x435175a154a1a941 3 7 (40690801528752) box27686_30_gram1183 box27686_30_gram1186
private theorem box27686_30_gram1182_checked : box27686_30_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1174_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1182_run box27686_30_gram1182_left_eq box27686_30_gram1182_right_eq box27686_30_gram1183_checked box27686_30_gram1186_checked

def box27686_30_gram1174 : Tree 12 := .split 2 0xa4719741 1 10 (97240534856990) box27686_30_gram1175 box27686_30_gram1182
private theorem box27686_30_gram1174_checked : box27686_30_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1172_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1174_run box27686_30_gram1174_left_eq box27686_30_gram1174_right_eq box27686_30_gram1175_checked box27686_30_gram1182_checked

def box27686_30_gram1172 : Tree 12 := .split 0 0x0 1 7 (-145943821024290) box27686_30_gram1173 box27686_30_gram1174
private theorem box27686_30_gram1172_checked : box27686_30_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1171_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1172_run box27686_30_gram1172_left_eq box27686_30_gram1172_right_eq box27686_30_gram1173_checked box27686_30_gram1174_checked

private def box27686_30_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1171_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_30_gram1189_run0 : Option (Grid 12) := box27686_30_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1189_run0_eq : (box27686_30_gram1171_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_30_gram1189_run0 := by decide +kernel

private theorem box27686_30_gram1189_run : box27686_30_gram1171_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_30_gram1189_run0 :=
  box27686_30_gram1189_run0_eq

def box27686_30_gram1189 : Tree 12 := .close 3 0x321021733271
private theorem box27686_30_gram1189_checked : box27686_30_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1171_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1189_run (by decide +kernel)

def box27686_30_gram1171 : Tree 12 := .split 0 0x0 3 7 (59573047351077) box27686_30_gram1172 box27686_30_gram1189
private theorem box27686_30_gram1171_checked : box27686_30_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1155_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1171_run box27686_30_gram1171_left_eq box27686_30_gram1171_right_eq box27686_30_gram1172_checked box27686_30_gram1189_checked

def box27686_30_gram1155 : Tree 12 := .split 7 0x3210923021303210213091743271 1 10 (74785813889194) box27686_30_gram1156 box27686_30_gram1171
theorem box27686_30_gram1155_checked : box27686_30_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1154_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1155_run box27686_30_gram1155_left_eq box27686_30_gram1155_right_eq box27686_30_gram1156_checked box27686_30_gram1171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
