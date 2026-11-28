module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram976_left.bind (run row27686Orientation.signs 7 0x3210923021303210213091743271))).map Grid.toRows)
private def box27686_27_gram977_run0 : Option (Grid 12) := box27686_27_gram977_run0Rows.map Grid.ofRows
private theorem box27686_27_gram977_run0_eq : (box27686_27_gram976_left.bind (run row27686Orientation.signs 7 0x3210923021303210213091743271)) = box27686_27_gram977_run0 := by decide +kernel

private theorem box27686_27_gram977_run : box27686_27_gram976_left.bind (run row27686Orientation.signs 7 0x3210923021303210213091743271) = box27686_27_gram977_run0 :=
  box27686_27_gram977_run0_eq

private def box27686_27_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram977_run0 0 0 1 10 (73412560012546) false).map Grid.toRows)
private def box27686_27_gram977_left : Option (Grid 12) := box27686_27_gram977_leftRows.map Grid.ofRows
private theorem box27686_27_gram977_left_eq : splitChild? row27686Orientation.signs box27686_27_gram977_run0 0 0 1 10 (73412560012546) false = box27686_27_gram977_left := by decide +kernel

private def box27686_27_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram977_run0 0 0 1 10 (73412560012546) true).map Grid.toRows)
private def box27686_27_gram977_right : Option (Grid 12) := box27686_27_gram977_rightRows.map Grid.ofRows
private theorem box27686_27_gram977_right_eq : splitChild? row27686Orientation.signs box27686_27_gram977_run0 0 0 1 10 (73412560012546) true = box27686_27_gram977_right := by decide +kernel

private theorem box27686_27_gram978_run : box27686_27_gram977_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram977_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram977_left

private def box27686_27_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram977_left 0 0 3 7 (62790495011890) false).map Grid.toRows)
private def box27686_27_gram978_left : Option (Grid 12) := box27686_27_gram978_leftRows.map Grid.ofRows
private theorem box27686_27_gram978_left_eq : splitChild? row27686Orientation.signs box27686_27_gram977_left 0 0 3 7 (62790495011890) false = box27686_27_gram978_left := by decide +kernel

private def box27686_27_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram977_left 0 0 3 7 (62790495011890) true).map Grid.toRows)
private def box27686_27_gram978_right : Option (Grid 12) := box27686_27_gram978_rightRows.map Grid.ofRows
private theorem box27686_27_gram978_right_eq : splitChild? row27686Orientation.signs box27686_27_gram977_left 0 0 3 7 (62790495011890) true = box27686_27_gram978_right := by decide +kernel

private theorem box27686_27_gram979_run : box27686_27_gram978_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram978_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram978_left

private def box27686_27_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram978_left 0 0 1 7 (-147882486662410) false).map Grid.toRows)
private def box27686_27_gram979_left : Option (Grid 12) := box27686_27_gram979_leftRows.map Grid.ofRows
private theorem box27686_27_gram979_left_eq : splitChild? row27686Orientation.signs box27686_27_gram978_left 0 0 1 7 (-147882486662410) false = box27686_27_gram979_left := by decide +kernel

private def box27686_27_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram978_left 0 0 1 7 (-147882486662410) true).map Grid.toRows)
private def box27686_27_gram979_right : Option (Grid 12) := box27686_27_gram979_rightRows.map Grid.ofRows
private theorem box27686_27_gram979_right_eq : splitChild? row27686Orientation.signs box27686_27_gram978_left 0 0 1 7 (-147882486662410) true = box27686_27_gram979_right := by decide +kernel

private def box27686_27_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram979_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_27_gram980_run0 : Option (Grid 12) := box27686_27_gram980_run0Rows.map Grid.ofRows
private theorem box27686_27_gram980_run0_eq : (box27686_27_gram979_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_27_gram980_run0 := by decide +kernel

private theorem box27686_27_gram980_run : box27686_27_gram979_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_27_gram980_run0 :=
  box27686_27_gram980_run0_eq

def box27686_27_gram980 : Tree 12 := .close 1 0x3271
private theorem box27686_27_gram980_checked : box27686_27_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram979_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram980_run (by decide +kernel)

private def box27686_27_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram979_right.bind (run row27686Orientation.signs 2 0x97417031))).map Grid.toRows)
private def box27686_27_gram981_run0 : Option (Grid 12) := box27686_27_gram981_run0Rows.map Grid.ofRows
private theorem box27686_27_gram981_run0_eq : (box27686_27_gram979_right.bind (run row27686Orientation.signs 2 0x97417031)) = box27686_27_gram981_run0 := by decide +kernel

private theorem box27686_27_gram981_run : box27686_27_gram979_right.bind (run row27686Orientation.signs 2 0x97417031) = box27686_27_gram981_run0 :=
  box27686_27_gram981_run0_eq

private def box27686_27_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram981_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram981_left : Option (Grid 12) := box27686_27_gram981_leftRows.map Grid.ofRows
private theorem box27686_27_gram981_left_eq : splitChild? row27686Orientation.signs box27686_27_gram981_run0 0 0 1 10 (50821322375375) false = box27686_27_gram981_left := by decide +kernel

private def box27686_27_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram981_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram981_right : Option (Grid 12) := box27686_27_gram981_rightRows.map Grid.ofRows
private theorem box27686_27_gram981_right_eq : splitChild? row27686Orientation.signs box27686_27_gram981_run0 0 0 1 10 (50821322375375) true = box27686_27_gram981_right := by decide +kernel

private def box27686_27_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram981_left.bind (run row27686Orientation.signs 8 0x6375765363206072765275a154a152a1))).map Grid.toRows)
private def box27686_27_gram982_run0 : Option (Grid 12) := box27686_27_gram982_run0Rows.map Grid.ofRows
private theorem box27686_27_gram982_run0_eq : (box27686_27_gram981_left.bind (run row27686Orientation.signs 8 0x6375765363206072765275a154a152a1)) = box27686_27_gram982_run0 := by decide +kernel

private theorem box27686_27_gram982_run : box27686_27_gram981_left.bind (run row27686Orientation.signs 8 0x6375765363206072765275a154a152a1) = box27686_27_gram982_run0 :=
  box27686_27_gram982_run0_eq

private def box27686_27_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram982_run0 0 0 3 7 (41660663662863) false).map Grid.toRows)
private def box27686_27_gram982_left : Option (Grid 12) := box27686_27_gram982_leftRows.map Grid.ofRows
private theorem box27686_27_gram982_left_eq : splitChild? row27686Orientation.signs box27686_27_gram982_run0 0 0 3 7 (41660663662863) false = box27686_27_gram982_left := by decide +kernel

private def box27686_27_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram982_run0 0 0 3 7 (41660663662863) true).map Grid.toRows)
private def box27686_27_gram982_right : Option (Grid 12) := box27686_27_gram982_rightRows.map Grid.ofRows
private theorem box27686_27_gram982_right_eq : splitChild? row27686Orientation.signs box27686_27_gram982_run0 0 0 3 7 (41660663662863) true = box27686_27_gram982_right := by decide +kernel

private def box27686_27_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram982_left.bind (run row27686Orientation.signs 16 0x43766451637061a5a67563756173607375637653547163706375756376537031))).map Grid.toRows)
private def box27686_27_gram983_run0 : Option (Grid 12) := box27686_27_gram983_run0Rows.map Grid.ofRows
private theorem box27686_27_gram983_run0_eq : (box27686_27_gram982_left.bind (run row27686Orientation.signs 16 0x43766451637061a5a67563756173607375637653547163706375756376537031)) = box27686_27_gram983_run0 := by decide +kernel

private theorem box27686_27_gram983_run : box27686_27_gram982_left.bind (run row27686Orientation.signs 16 0x43766451637061a5a67563756173607375637653547163706375756376537031) = box27686_27_gram983_run0 :=
  box27686_27_gram983_run0_eq

private def box27686_27_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram983_run0 0 0 1 7 (-131634797901531) false).map Grid.toRows)
private def box27686_27_gram983_left : Option (Grid 12) := box27686_27_gram983_leftRows.map Grid.ofRows
private theorem box27686_27_gram983_left_eq : splitChild? row27686Orientation.signs box27686_27_gram983_run0 0 0 1 7 (-131634797901531) false = box27686_27_gram983_left := by decide +kernel

private def box27686_27_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram983_run0 0 0 1 7 (-131634797901531) true).map Grid.toRows)
private def box27686_27_gram983_right : Option (Grid 12) := box27686_27_gram983_rightRows.map Grid.ofRows
private theorem box27686_27_gram983_right_eq : splitChild? row27686Orientation.signs box27686_27_gram983_run0 0 0 1 7 (-131634797901531) true = box27686_27_gram983_right := by decide +kernel

private def box27686_27_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram983_left.bind (run row27686Orientation.signs 22 0x987387a2985282a152a1a2718261a25195419231974082302130321091736173217386a1a6713271a6517031))).map Grid.toRows)
private def box27686_27_gram984_run0 : Option (Grid 12) := box27686_27_gram984_run0Rows.map Grid.ofRows
private theorem box27686_27_gram984_run0_eq : (box27686_27_gram983_left.bind (run row27686Orientation.signs 22 0x987387a2985282a152a1a2718261a25195419231974082302130321091736173217386a1a6713271a6517031)) = box27686_27_gram984_run0 := by decide +kernel

private theorem box27686_27_gram984_run : box27686_27_gram983_left.bind (run row27686Orientation.signs 22 0x987387a2985282a152a1a2718261a25195419231974082302130321091736173217386a1a6713271a6517031) = box27686_27_gram984_run0 :=
  box27686_27_gram984_run0_eq

def box27686_27_gram984 : Tree 12 := .close 22 0x987387a2985282a152a1a2718261a25195419231974082302130321091736173217386a1a6713271a6517031
private theorem box27686_27_gram984_checked : box27686_27_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram983_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram984_run (by decide +kernel)

private def box27686_27_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram983_right.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_27_gram985_run0 : Option (Grid 12) := box27686_27_gram985_run0Rows.map Grid.ofRows
private theorem box27686_27_gram985_run0_eq : (box27686_27_gram983_right.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a3414031a47143717031)) = box27686_27_gram985_run0 := by decide +kernel

private theorem box27686_27_gram985_run : box27686_27_gram983_right.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a3414031a47143717031) = box27686_27_gram985_run0 :=
  box27686_27_gram985_run0_eq

def box27686_27_gram985 : Tree 12 := .close 10 0x987387a19870974087a3a3414031a47143717031
private theorem box27686_27_gram985_checked : box27686_27_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram983_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram985_run (by decide +kernel)

def box27686_27_gram983 : Tree 12 := .split 16 0x43766451637061a5a67563756173607375637653547163706375756376537031 1 7 (-131634797901531) box27686_27_gram984 box27686_27_gram985
private theorem box27686_27_gram983_checked : box27686_27_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram982_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram983_run box27686_27_gram983_left_eq box27686_27_gram983_right_eq box27686_27_gram984_checked box27686_27_gram985_checked

private def box27686_27_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram982_right.bind (run row27686Orientation.signs 32 0x817487938493819387a28472437298528732813282a152a142a1a4714371a2718261a25197419541923185212130321071a561a5a6756173756386a15471823021306320321061a5a675637591736173217360737563327170316370))).map Grid.toRows)
private def box27686_27_gram986_run0 : Option (Grid 12) := box27686_27_gram986_run0Rows.map Grid.ofRows
private theorem box27686_27_gram986_run0_eq : (box27686_27_gram982_right.bind (run row27686Orientation.signs 32 0x817487938493819387a28472437298528732813282a152a142a1a4714371a2718261a25197419541923185212130321071a561a5a6756173756386a15471823021306320321061a5a675637591736173217360737563327170316370)) = box27686_27_gram986_run0 := by decide +kernel

private def box27686_27_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram986_run0.bind (run row27686Orientation.signs 14 0x817487938493819387a28472437298528732813282a152a142a1a471))).map Grid.toRows)
private def box27686_27_gram986_run32 : Option (Grid 12) := box27686_27_gram986_run32Rows.map Grid.ofRows
private theorem box27686_27_gram986_run32_eq : (box27686_27_gram986_run0.bind (run row27686Orientation.signs 14 0x817487938493819387a28472437298528732813282a152a142a1a471)) = box27686_27_gram986_run32 := by decide +kernel

private theorem box27686_27_gram986_run : box27686_27_gram982_right.bind (run row27686Orientation.signs 46 0x817487938493819387a28472437298528732813282a152a142a1a4714371a2718261a25197419541923185212130321071a561a5a6756173756386a15471823021306320321061a5a675637591736173217360737563327170316370) = box27686_27_gram986_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x817487938493819387a28472437298528732813282a152a142a1a4714371a2718261a25197419541923185212130321071a561a5a6756173756386a15471823021306320321061a5a675637591736173217360737563327170316370 box27686_27_gram986_run0_eq (box27686_27_gram986_run32_eq)

def box27686_27_gram986 : Tree 12 := .close 46 0x817487938493819387a28472437298528732813282a152a142a1a4714371a2718261a25197419541923185212130321071a561a5a6756173756386a15471823021306320321061a5a675637591736173217360737563327170316370
private theorem box27686_27_gram986_checked : box27686_27_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram982_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram986_run (by decide +kernel)

def box27686_27_gram982 : Tree 12 := .split 8 0x6375765363206072765275a154a152a1 3 7 (41660663662863) box27686_27_gram983 box27686_27_gram986
private theorem box27686_27_gram982_checked : box27686_27_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram981_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram982_run box27686_27_gram982_left_eq box27686_27_gram982_right_eq box27686_27_gram983_checked box27686_27_gram986_checked

private theorem box27686_27_gram987_run : box27686_27_gram981_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram981_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram981_right

private def box27686_27_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram981_right 0 0 3 7 (41660663662863) false).map Grid.toRows)
private def box27686_27_gram987_left : Option (Grid 12) := box27686_27_gram987_leftRows.map Grid.ofRows
private theorem box27686_27_gram987_left_eq : splitChild? row27686Orientation.signs box27686_27_gram981_right 0 0 3 7 (41660663662863) false = box27686_27_gram987_left := by decide +kernel

private def box27686_27_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram981_right 0 0 3 7 (41660663662863) true).map Grid.toRows)
private def box27686_27_gram987_right : Option (Grid 12) := box27686_27_gram987_rightRows.map Grid.ofRows
private theorem box27686_27_gram987_right_eq : splitChild? row27686Orientation.signs box27686_27_gram981_right 0 0 3 7 (41660663662863) true = box27686_27_gram987_right := by decide +kernel

private def box27686_27_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram987_left.bind (run row27686Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27686_27_gram988_run0 : Option (Grid 12) := box27686_27_gram988_run0Rows.map Grid.ofRows
private theorem box27686_27_gram988_run0_eq : (box27686_27_gram987_left.bind (run row27686Orientation.signs 2 0x43707031)) = box27686_27_gram988_run0 := by decide +kernel

private theorem box27686_27_gram988_run : box27686_27_gram987_left.bind (run row27686Orientation.signs 2 0x43707031) = box27686_27_gram988_run0 :=
  box27686_27_gram988_run0_eq

private def box27686_27_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram988_run0 0 0 1 7 (-132802128524096) false).map Grid.toRows)
private def box27686_27_gram988_left : Option (Grid 12) := box27686_27_gram988_leftRows.map Grid.ofRows
private theorem box27686_27_gram988_left_eq : splitChild? row27686Orientation.signs box27686_27_gram988_run0 0 0 1 7 (-132802128524096) false = box27686_27_gram988_left := by decide +kernel

private def box27686_27_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram988_run0 0 0 1 7 (-132802128524096) true).map Grid.toRows)
private def box27686_27_gram988_right : Option (Grid 12) := box27686_27_gram988_rightRows.map Grid.ofRows
private theorem box27686_27_gram988_right_eq : splitChild? row27686Orientation.signs box27686_27_gram988_run0 0 0 1 7 (-132802128524096) true = box27686_27_gram988_right := by decide +kernel

private def box27686_27_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram988_left.bind (run row27686Orientation.signs 20 0x90a4a983a0739871a3414031974087a390734371a941a34140314370974091749173a47143717031))).map Grid.toRows)
private def box27686_27_gram989_run0 : Option (Grid 12) := box27686_27_gram989_run0Rows.map Grid.ofRows
private theorem box27686_27_gram989_run0_eq : (box27686_27_gram988_left.bind (run row27686Orientation.signs 20 0x90a4a983a0739871a3414031974087a390734371a941a34140314370974091749173a47143717031)) = box27686_27_gram989_run0 := by decide +kernel

private theorem box27686_27_gram989_run : box27686_27_gram988_left.bind (run row27686Orientation.signs 20 0x90a4a983a0739871a3414031974087a390734371a941a34140314370974091749173a47143717031) = box27686_27_gram989_run0 :=
  box27686_27_gram989_run0_eq

def box27686_27_gram989 : Tree 12 := .close 20 0x90a4a983a0739871a3414031974087a390734371a941a34140314370974091749173a47143717031
private theorem box27686_27_gram989_checked : box27686_27_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram988_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram989_run (by decide +kernel)

private def box27686_27_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram988_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_27_gram990_run0 : Option (Grid 12) := box27686_27_gram990_run0Rows.map Grid.ofRows
private theorem box27686_27_gram990_run0_eq : (box27686_27_gram988_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371)) = box27686_27_gram990_run0 := by decide +kernel

private theorem box27686_27_gram990_run : box27686_27_gram988_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371) = box27686_27_gram990_run0 :=
  box27686_27_gram990_run0_eq

def box27686_27_gram990 : Tree 12 := .close 9 0x987387a19870974087a3a3414031a4714371
private theorem box27686_27_gram990_checked : box27686_27_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram988_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram990_run (by decide +kernel)

def box27686_27_gram988 : Tree 12 := .split 2 0x43707031 1 7 (-132802128524096) box27686_27_gram989 box27686_27_gram990
private theorem box27686_27_gram988_checked : box27686_27_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram987_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram988_run box27686_27_gram988_left_eq box27686_27_gram988_right_eq box27686_27_gram989_checked box27686_27_gram990_checked

private def box27686_27_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram987_right.bind (run row27686Orientation.signs 8 0x2130321042a1a471a251213091733271))).map Grid.toRows)
private def box27686_27_gram991_run0 : Option (Grid 12) := box27686_27_gram991_run0Rows.map Grid.ofRows
private theorem box27686_27_gram991_run0_eq : (box27686_27_gram987_right.bind (run row27686Orientation.signs 8 0x2130321042a1a471a251213091733271)) = box27686_27_gram991_run0 := by decide +kernel

private theorem box27686_27_gram991_run : box27686_27_gram987_right.bind (run row27686Orientation.signs 8 0x2130321042a1a471a251213091733271) = box27686_27_gram991_run0 :=
  box27686_27_gram991_run0_eq

private def box27686_27_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram991_run0 0 0 1 7 (-131786544024802) false).map Grid.toRows)
private def box27686_27_gram991_left : Option (Grid 12) := box27686_27_gram991_leftRows.map Grid.ofRows
private theorem box27686_27_gram991_left_eq : splitChild? row27686Orientation.signs box27686_27_gram991_run0 0 0 1 7 (-131786544024802) false = box27686_27_gram991_left := by decide +kernel

private def box27686_27_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram991_run0 0 0 1 7 (-131786544024802) true).map Grid.toRows)
private def box27686_27_gram991_right : Option (Grid 12) := box27686_27_gram991_rightRows.map Grid.ofRows
private theorem box27686_27_gram991_right_eq : splitChild? row27686Orientation.signs box27686_27_gram991_run0 0 0 1 7 (-131786544024802) true = box27686_27_gram991_right := by decide +kernel

private def box27686_27_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram991_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_27_gram992_run0 : Option (Grid 12) := box27686_27_gram992_run0Rows.map Grid.ofRows
private theorem box27686_27_gram992_run0_eq : (box27686_27_gram991_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_27_gram992_run0 := by decide +kernel

private theorem box27686_27_gram992_run : box27686_27_gram991_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_27_gram992_run0 :=
  box27686_27_gram992_run0_eq

def box27686_27_gram992 : Tree 12 := .close 1 0x3271
private theorem box27686_27_gram992_checked : box27686_27_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram991_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram992_run (by decide +kernel)

private def box27686_27_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram991_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031))).map Grid.toRows)
private def box27686_27_gram993_run0 : Option (Grid 12) := box27686_27_gram993_run0Rows.map Grid.ofRows
private theorem box27686_27_gram993_run0_eq : (box27686_27_gram991_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031)) = box27686_27_gram993_run0 := by decide +kernel

private theorem box27686_27_gram993_run : box27686_27_gram991_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031) = box27686_27_gram993_run0 :=
  box27686_27_gram993_run0_eq

def box27686_27_gram993 : Tree 12 := .close 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031
private theorem box27686_27_gram993_checked : box27686_27_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram991_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram993_run (by decide +kernel)

def box27686_27_gram991 : Tree 12 := .split 8 0x2130321042a1a471a251213091733271 1 7 (-131786544024802) box27686_27_gram992 box27686_27_gram993
private theorem box27686_27_gram991_checked : box27686_27_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram987_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram991_run box27686_27_gram991_left_eq box27686_27_gram991_right_eq box27686_27_gram992_checked box27686_27_gram993_checked

def box27686_27_gram987 : Tree 12 := .split 0 0x0 3 7 (41660663662863) box27686_27_gram988 box27686_27_gram991
private theorem box27686_27_gram987_checked : box27686_27_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram981_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram987_run box27686_27_gram987_left_eq box27686_27_gram987_right_eq box27686_27_gram988_checked box27686_27_gram991_checked

def box27686_27_gram981 : Tree 12 := .split 2 0x97417031 1 10 (50821322375375) box27686_27_gram982 box27686_27_gram987
private theorem box27686_27_gram981_checked : box27686_27_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram979_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram981_run box27686_27_gram981_left_eq box27686_27_gram981_right_eq box27686_27_gram982_checked box27686_27_gram987_checked

def box27686_27_gram979 : Tree 12 := .split 0 0x0 1 7 (-147882486662410) box27686_27_gram980 box27686_27_gram981
private theorem box27686_27_gram979_checked : box27686_27_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram978_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram979_run box27686_27_gram979_left_eq box27686_27_gram979_right_eq box27686_27_gram980_checked box27686_27_gram981_checked

private def box27686_27_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram978_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_27_gram994_run0 : Option (Grid 12) := box27686_27_gram994_run0Rows.map Grid.ofRows
private theorem box27686_27_gram994_run0_eq : (box27686_27_gram978_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_27_gram994_run0 := by decide +kernel

private theorem box27686_27_gram994_run : box27686_27_gram978_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_27_gram994_run0 :=
  box27686_27_gram994_run0_eq

def box27686_27_gram994 : Tree 12 := .close 3 0x321021733271
private theorem box27686_27_gram994_checked : box27686_27_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram978_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram994_run (by decide +kernel)

def box27686_27_gram978 : Tree 12 := .split 0 0x0 3 7 (62790495011890) box27686_27_gram979 box27686_27_gram994
private theorem box27686_27_gram978_checked : box27686_27_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram977_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram978_run box27686_27_gram978_left_eq box27686_27_gram978_right_eq box27686_27_gram979_checked box27686_27_gram994_checked

private theorem box27686_27_gram995_run : box27686_27_gram977_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram977_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram977_right

private def box27686_27_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram977_right 0 0 3 7 (62790495011890) false).map Grid.toRows)
private def box27686_27_gram995_left : Option (Grid 12) := box27686_27_gram995_leftRows.map Grid.ofRows
private theorem box27686_27_gram995_left_eq : splitChild? row27686Orientation.signs box27686_27_gram977_right 0 0 3 7 (62790495011890) false = box27686_27_gram995_left := by decide +kernel

private def box27686_27_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram977_right 0 0 3 7 (62790495011890) true).map Grid.toRows)
private def box27686_27_gram995_right : Option (Grid 12) := box27686_27_gram995_rightRows.map Grid.ofRows
private theorem box27686_27_gram995_right_eq : splitChild? row27686Orientation.signs box27686_27_gram977_right 0 0 3 7 (62790495011890) true = box27686_27_gram995_right := by decide +kernel

private def box27686_27_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram995_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_27_gram996_run0 : Option (Grid 12) := box27686_27_gram996_run0Rows.map Grid.ofRows
private theorem box27686_27_gram996_run0_eq : (box27686_27_gram995_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_27_gram996_run0 := by decide +kernel

private theorem box27686_27_gram996_run : box27686_27_gram995_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_27_gram996_run0 :=
  box27686_27_gram996_run0_eq

private def box27686_27_gram996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram996_run0 0 0 1 7 (-147882486662410) false).map Grid.toRows)
private def box27686_27_gram996_left : Option (Grid 12) := box27686_27_gram996_leftRows.map Grid.ofRows
private theorem box27686_27_gram996_left_eq : splitChild? row27686Orientation.signs box27686_27_gram996_run0 0 0 1 7 (-147882486662410) false = box27686_27_gram996_left := by decide +kernel

private def box27686_27_gram996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram996_run0 0 0 1 7 (-147882486662410) true).map Grid.toRows)
private def box27686_27_gram996_right : Option (Grid 12) := box27686_27_gram996_rightRows.map Grid.ofRows
private theorem box27686_27_gram996_right_eq : splitChild? row27686Orientation.signs box27686_27_gram996_run0 0 0 1 7 (-147882486662410) true = box27686_27_gram996_right := by decide +kernel

private def box27686_27_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram996_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_27_gram997_run0 : Option (Grid 12) := box27686_27_gram997_run0Rows.map Grid.ofRows
private theorem box27686_27_gram997_run0_eq : (box27686_27_gram996_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_27_gram997_run0 := by decide +kernel

private theorem box27686_27_gram997_run : box27686_27_gram996_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_27_gram997_run0 :=
  box27686_27_gram997_run0_eq

def box27686_27_gram997 : Tree 12 := .close 1 0x3271
private theorem box27686_27_gram997_checked : box27686_27_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram996_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram997_run (by decide +kernel)

private def box27686_27_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram996_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_27_gram998_run0 : Option (Grid 12) := box27686_27_gram998_run0Rows.map Grid.ofRows
private theorem box27686_27_gram998_run0_eq : (box27686_27_gram996_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_27_gram998_run0 := by decide +kernel

private theorem box27686_27_gram998_run : box27686_27_gram996_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_27_gram998_run0 :=
  box27686_27_gram998_run0_eq

private def box27686_27_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram998_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram998_left : Option (Grid 12) := box27686_27_gram998_leftRows.map Grid.ofRows
private theorem box27686_27_gram998_left_eq : splitChild? row27686Orientation.signs box27686_27_gram998_run0 0 0 1 10 (96003797649717) false = box27686_27_gram998_left := by decide +kernel

private def box27686_27_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram998_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram998_right : Option (Grid 12) := box27686_27_gram998_rightRows.map Grid.ofRows
private theorem box27686_27_gram998_right_eq : splitChild? row27686Orientation.signs box27686_27_gram998_run0 0 0 1 10 (96003797649717) true = box27686_27_gram998_right := by decide +kernel

private def box27686_27_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram998_left.bind (run row27686Orientation.signs 5 0xa3414351504154a1a471))).map Grid.toRows)
private def box27686_27_gram999_run0 : Option (Grid 12) := box27686_27_gram999_run0Rows.map Grid.ofRows
private theorem box27686_27_gram999_run0_eq : (box27686_27_gram998_left.bind (run row27686Orientation.signs 5 0xa3414351504154a1a471)) = box27686_27_gram999_run0 := by decide +kernel

private theorem box27686_27_gram999_run : box27686_27_gram998_left.bind (run row27686Orientation.signs 5 0xa3414351504154a1a471) = box27686_27_gram999_run0 :=
  box27686_27_gram999_run0_eq

private def box27686_27_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram999_run0 0 0 3 7 (41660663662863) false).map Grid.toRows)
private def box27686_27_gram999_left : Option (Grid 12) := box27686_27_gram999_leftRows.map Grid.ofRows
private theorem box27686_27_gram999_left_eq : splitChild? row27686Orientation.signs box27686_27_gram999_run0 0 0 3 7 (41660663662863) false = box27686_27_gram999_left := by decide +kernel

private def box27686_27_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram999_run0 0 0 3 7 (41660663662863) true).map Grid.toRows)
private def box27686_27_gram999_right : Option (Grid 12) := box27686_27_gram999_rightRows.map Grid.ofRows
private theorem box27686_27_gram999_right_eq : splitChild? row27686Orientation.signs box27686_27_gram999_run0 0 0 3 7 (41660663662863) true = box27686_27_gram999_right := by decide +kernel

private theorem box27686_27_gram1000_run : box27686_27_gram999_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram999_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram999_left

private def box27686_27_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram999_left 0 0 1 7 (-132802128524096) false).map Grid.toRows)
private def box27686_27_gram1000_left : Option (Grid 12) := box27686_27_gram1000_leftRows.map Grid.ofRows
private theorem box27686_27_gram1000_left_eq : splitChild? row27686Orientation.signs box27686_27_gram999_left 0 0 1 7 (-132802128524096) false = box27686_27_gram1000_left := by decide +kernel

private def box27686_27_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram999_left 0 0 1 7 (-132802128524096) true).map Grid.toRows)
private def box27686_27_gram1000_right : Option (Grid 12) := box27686_27_gram1000_rightRows.map Grid.ofRows
private theorem box27686_27_gram1000_right_eq : splitChild? row27686Orientation.signs box27686_27_gram999_left 0 0 1 7 (-132802128524096) true = box27686_27_gram1000_right := by decide +kernel

private def box27686_27_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1000_left.bind (run row27686Orientation.signs 25 0xa9839873a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031))).map Grid.toRows)
private def box27686_27_gram1001_run0 : Option (Grid 12) := box27686_27_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1001_run0_eq : (box27686_27_gram1000_left.bind (run row27686Orientation.signs 25 0xa9839873a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031)) = box27686_27_gram1001_run0 := by decide +kernel

private theorem box27686_27_gram1001_run : box27686_27_gram1000_left.bind (run row27686Orientation.signs 25 0xa9839873a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031) = box27686_27_gram1001_run0 :=
  box27686_27_gram1001_run0_eq

def box27686_27_gram1001 : Tree 12 := .close 25 0xa9839873a3219870a9402130321087a380a3a273a0739073a271a051a941a341403197402130507375a1a471437132717031
private theorem box27686_27_gram1001_checked : box27686_27_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1000_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1001_run (by decide +kernel)

private def box27686_27_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1000_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a341a041403143717031))).map Grid.toRows)
private def box27686_27_gram1002_run0 : Option (Grid 12) := box27686_27_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1002_run0_eq : (box27686_27_gram1000_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a341a041403143717031)) = box27686_27_gram1002_run0 := by decide +kernel

private theorem box27686_27_gram1002_run : box27686_27_gram1000_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a341a041403143717031) = box27686_27_gram1002_run0 :=
  box27686_27_gram1002_run0_eq

def box27686_27_gram1002 : Tree 12 := .close 11 0x987387a19870974087a380a3a341a041403143717031
private theorem box27686_27_gram1002_checked : box27686_27_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1000_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1002_run (by decide +kernel)

def box27686_27_gram1000 : Tree 12 := .split 0 0x0 1 7 (-132802128524096) box27686_27_gram1001 box27686_27_gram1002
private theorem box27686_27_gram1000_checked : box27686_27_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram999_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1000_run box27686_27_gram1000_left_eq box27686_27_gram1000_right_eq box27686_27_gram1001_checked box27686_27_gram1002_checked

private def box27686_27_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram999_right.bind (run row27686Orientation.signs 32 0x87a1874184a08490847071a88793819398738073872198a0879098709740a983a07380738732703282a1a27198709740a27382738073713287a3a941a34170314031a32121303210a273a4714371a271a32121303210a2737132a271a3212130321021303210a05121303210a273917321733271))).map Grid.toRows)
private def box27686_27_gram1003_run0 : Option (Grid 12) := box27686_27_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1003_run0_eq : (box27686_27_gram999_right.bind (run row27686Orientation.signs 32 0x87a1874184a08490847071a88793819398738073872198a0879098709740a983a07380738732703282a1a27198709740a27382738073713287a3a941a34170314031a32121303210a273a4714371a271a32121303210a2737132a271a3212130321021303210a05121303210a273917321733271)) = box27686_27_gram1003_run0 := by decide +kernel

private def box27686_27_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1003_run0.bind (run row27686Orientation.signs 26 0x87a1874184a08490847071a88793819398738073872198a0879098709740a983a07380738732703282a1a27198709740a2738273))).map Grid.toRows)
private def box27686_27_gram1003_run32 : Option (Grid 12) := box27686_27_gram1003_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1003_run32_eq : (box27686_27_gram1003_run0.bind (run row27686Orientation.signs 26 0x87a1874184a08490847071a88793819398738073872198a0879098709740a983a07380738732703282a1a27198709740a2738273)) = box27686_27_gram1003_run32 := by decide +kernel

private theorem box27686_27_gram1003_run : box27686_27_gram999_right.bind (run row27686Orientation.signs 58 0x87a1874184a08490847071a88793819398738073872198a0879098709740a983a07380738732703282a1a27198709740a27382738073713287a3a941a34170314031a32121303210a273a4714371a271a32121303210a2737132a271a3212130321021303210a05121303210a273917321733271) = box27686_27_gram1003_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x87a1874184a08490847071a88793819398738073872198a0879098709740a983a07380738732703282a1a27198709740a27382738073713287a3a941a34170314031a32121303210a273a4714371a271a32121303210a2737132a271a3212130321021303210a05121303210a273917321733271 box27686_27_gram1003_run0_eq (box27686_27_gram1003_run32_eq)

def box27686_27_gram1003 : Tree 12 := .close 58 0x87a1874184a08490847071a88793819398738073872198a0879098709740a983a07380738732703282a1a27198709740a27382738073713287a3a941a34170314031a32121303210a273a4714371a271a32121303210a2737132a271a3212130321021303210a05121303210a273917321733271
private theorem box27686_27_gram1003_checked : box27686_27_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram999_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1003_run (by decide +kernel)

def box27686_27_gram999 : Tree 12 := .split 5 0xa3414351504154a1a471 3 7 (41660663662863) box27686_27_gram1000 box27686_27_gram1003
private theorem box27686_27_gram999_checked : box27686_27_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram998_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram999_run box27686_27_gram999_left_eq box27686_27_gram999_right_eq box27686_27_gram1000_checked box27686_27_gram1003_checked

private def box27686_27_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram998_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941))).map Grid.toRows)
private def box27686_27_gram1004_run0 : Option (Grid 12) := box27686_27_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1004_run0_eq : (box27686_27_gram998_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941)) = box27686_27_gram1004_run0 := by decide +kernel

private theorem box27686_27_gram1004_run : box27686_27_gram998_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941) = box27686_27_gram1004_run0 :=
  box27686_27_gram1004_run0_eq

private def box27686_27_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1004_run0 0 0 3 7 (41660663662863) false).map Grid.toRows)
private def box27686_27_gram1004_left : Option (Grid 12) := box27686_27_gram1004_leftRows.map Grid.ofRows
private theorem box27686_27_gram1004_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1004_run0 0 0 3 7 (41660663662863) false = box27686_27_gram1004_left := by decide +kernel

private def box27686_27_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1004_run0 0 0 3 7 (41660663662863) true).map Grid.toRows)
private def box27686_27_gram1004_right : Option (Grid 12) := box27686_27_gram1004_rightRows.map Grid.ofRows
private theorem box27686_27_gram1004_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1004_run0 0 0 3 7 (41660663662863) true = box27686_27_gram1004_right := by decide +kernel

private def box27686_27_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1004_left.bind (run row27686Orientation.signs 3 0xa05150737031))).map Grid.toRows)
private def box27686_27_gram1005_run0 : Option (Grid 12) := box27686_27_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1005_run0_eq : (box27686_27_gram1004_left.bind (run row27686Orientation.signs 3 0xa05150737031)) = box27686_27_gram1005_run0 := by decide +kernel

private theorem box27686_27_gram1005_run : box27686_27_gram1004_left.bind (run row27686Orientation.signs 3 0xa05150737031) = box27686_27_gram1005_run0 :=
  box27686_27_gram1005_run0_eq

private def box27686_27_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1005_run0 0 0 1 7 (-132802128524096) false).map Grid.toRows)
private def box27686_27_gram1005_left : Option (Grid 12) := box27686_27_gram1005_leftRows.map Grid.ofRows
private theorem box27686_27_gram1005_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1005_run0 0 0 1 7 (-132802128524096) false = box27686_27_gram1005_left := by decide +kernel

private def box27686_27_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1005_run0 0 0 1 7 (-132802128524096) true).map Grid.toRows)
private def box27686_27_gram1005_right : Option (Grid 12) := box27686_27_gram1005_rightRows.map Grid.ofRows
private theorem box27686_27_gram1005_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1005_run0 0 0 1 7 (-132802128524096) true = box27686_27_gram1005_right := by decide +kernel

private def box27686_27_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1005_left.bind (run row27686Orientation.signs 32 0xa983a341a490987087a380a3a9834031a3219870a94097402130321087a380a3a273a0739073a2714351a34140319740213032102173a4715471437132717031))).map Grid.toRows)
private def box27686_27_gram1006_run0 : Option (Grid 12) := box27686_27_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1006_run0_eq : (box27686_27_gram1005_left.bind (run row27686Orientation.signs 32 0xa983a341a490987087a380a3a9834031a3219870a94097402130321087a380a3a273a0739073a2714351a34140319740213032102173a4715471437132717031)) = box27686_27_gram1006_run0 := by decide +kernel

private theorem box27686_27_gram1006_run : box27686_27_gram1005_left.bind (run row27686Orientation.signs 32 0xa983a341a490987087a380a3a9834031a3219870a94097402130321087a380a3a273a0739073a2714351a34140319740213032102173a4715471437132717031) = box27686_27_gram1006_run0 :=
  box27686_27_gram1006_run0_eq

def box27686_27_gram1006 : Tree 12 := .close 32 0xa983a341a490987087a380a3a9834031a3219870a94097402130321087a380a3a273a0739073a2714351a34140319740213032102173a4715471437132717031
private theorem box27686_27_gram1006_checked : box27686_27_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1005_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1006_run (by decide +kernel)

private def box27686_27_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1005_right.bind (run row27686Orientation.signs 13 0xa094a9839870a94087a380a3a073a34140319740a47143717031))).map Grid.toRows)
private def box27686_27_gram1007_run0 : Option (Grid 12) := box27686_27_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1007_run0_eq : (box27686_27_gram1005_right.bind (run row27686Orientation.signs 13 0xa094a9839870a94087a380a3a073a34140319740a47143717031)) = box27686_27_gram1007_run0 := by decide +kernel

private theorem box27686_27_gram1007_run : box27686_27_gram1005_right.bind (run row27686Orientation.signs 13 0xa094a9839870a94087a380a3a073a34140319740a47143717031) = box27686_27_gram1007_run0 :=
  box27686_27_gram1007_run0_eq

def box27686_27_gram1007 : Tree 12 := .close 13 0xa094a9839870a94087a380a3a073a34140319740a47143717031
private theorem box27686_27_gram1007_checked : box27686_27_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1005_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1007_run (by decide +kernel)

def box27686_27_gram1005 : Tree 12 := .split 3 0xa05150737031 1 7 (-132802128524096) box27686_27_gram1006 box27686_27_gram1007
private theorem box27686_27_gram1005_checked : box27686_27_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1004_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1005_run box27686_27_gram1005_left_eq box27686_27_gram1005_right_eq box27686_27_gram1006_checked box27686_27_gram1007_checked

private def box27686_27_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1004_right.bind (run row27686Orientation.signs 17 0x87a3a32121303210a273703221303210a051a3412130321021735073437132717031))).map Grid.toRows)
private def box27686_27_gram1008_run0 : Option (Grid 12) := box27686_27_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1008_run0_eq : (box27686_27_gram1004_right.bind (run row27686Orientation.signs 17 0x87a3a32121303210a273703221303210a051a3412130321021735073437132717031)) = box27686_27_gram1008_run0 := by decide +kernel

private theorem box27686_27_gram1008_run : box27686_27_gram1004_right.bind (run row27686Orientation.signs 17 0x87a3a32121303210a273703221303210a051a3412130321021735073437132717031) = box27686_27_gram1008_run0 :=
  box27686_27_gram1008_run0_eq

private def box27686_27_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1008_run0 0 0 1 7 (-131786544024802) false).map Grid.toRows)
private def box27686_27_gram1008_left : Option (Grid 12) := box27686_27_gram1008_leftRows.map Grid.ofRows
private theorem box27686_27_gram1008_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1008_run0 0 0 1 7 (-131786544024802) false = box27686_27_gram1008_left := by decide +kernel

private def box27686_27_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1008_run0 0 0 1 7 (-131786544024802) true).map Grid.toRows)
private def box27686_27_gram1008_right : Option (Grid 12) := box27686_27_gram1008_rightRows.map Grid.ofRows
private theorem box27686_27_gram1008_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1008_run0 0 0 1 7 (-131786544024802) true = box27686_27_gram1008_right := by decide +kernel

private def box27686_27_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1008_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_27_gram1009_run0 : Option (Grid 12) := box27686_27_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1009_run0_eq : (box27686_27_gram1008_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_27_gram1009_run0 := by decide +kernel

private theorem box27686_27_gram1009_run : box27686_27_gram1008_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_27_gram1009_run0 :=
  box27686_27_gram1009_run0_eq

def box27686_27_gram1009 : Tree 12 := .close 1 0x3271
private theorem box27686_27_gram1009_checked : box27686_27_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1008_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1009_run (by decide +kernel)

private def box27686_27_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1008_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490a983a07380734351a3414031a3219870a940974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a27187317031))).map Grid.toRows)
private def box27686_27_gram1010_run0 : Option (Grid 12) := box27686_27_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1010_run0_eq : (box27686_27_gram1008_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490a983a07380734351a3414031a3219870a940974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a27187317031)) = box27686_27_gram1010_run0 := by decide +kernel

private def box27686_27_gram1010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1010_run0.bind (run row27686Orientation.signs 2 0xa094a983))).map Grid.toRows)
private def box27686_27_gram1010_run32 : Option (Grid 12) := box27686_27_gram1010_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1010_run32_eq : (box27686_27_gram1010_run0.bind (run row27686Orientation.signs 2 0xa094a983)) = box27686_27_gram1010_run32 := by decide +kernel

private theorem box27686_27_gram1010_run : box27686_27_gram1008_right.bind (run row27686Orientation.signs 34 0xa094a983a34198a0a490a983a07380734351a3414031a3219870a940974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a27187317031) = box27686_27_gram1010_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa094a983a34198a0a490a983a07380734351a3414031a3219870a940974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a27187317031 box27686_27_gram1010_run0_eq (box27686_27_gram1010_run32_eq)

def box27686_27_gram1010 : Tree 12 := .close 34 0xa094a983a34198a0a490a983a07380734351a3414031a3219870a940974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a27187317031
private theorem box27686_27_gram1010_checked : box27686_27_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1008_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1010_run (by decide +kernel)

def box27686_27_gram1008 : Tree 12 := .split 17 0x87a3a32121303210a273703221303210a051a3412130321021735073437132717031 1 7 (-131786544024802) box27686_27_gram1009 box27686_27_gram1010
private theorem box27686_27_gram1008_checked : box27686_27_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1004_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1008_run box27686_27_gram1008_left_eq box27686_27_gram1008_right_eq box27686_27_gram1009_checked box27686_27_gram1010_checked

def box27686_27_gram1004 : Tree 12 := .split 5 0x435175a154a1a471a941 3 7 (41660663662863) box27686_27_gram1005 box27686_27_gram1008
private theorem box27686_27_gram1004_checked : box27686_27_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram998_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1004_run box27686_27_gram1004_left_eq box27686_27_gram1004_right_eq box27686_27_gram1005_checked box27686_27_gram1008_checked

def box27686_27_gram998 : Tree 12 := .split 1 0x9741 1 10 (96003797649717) box27686_27_gram999 box27686_27_gram1004
private theorem box27686_27_gram998_checked : box27686_27_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram996_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram998_run box27686_27_gram998_left_eq box27686_27_gram998_right_eq box27686_27_gram999_checked box27686_27_gram1004_checked

def box27686_27_gram996 : Tree 12 := .split 1 0x9173 1 7 (-147882486662410) box27686_27_gram997 box27686_27_gram998
private theorem box27686_27_gram996_checked : box27686_27_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram995_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram996_run box27686_27_gram996_left_eq box27686_27_gram996_right_eq box27686_27_gram997_checked box27686_27_gram998_checked

private def box27686_27_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram995_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_27_gram1011_run0 : Option (Grid 12) := box27686_27_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1011_run0_eq : (box27686_27_gram995_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_27_gram1011_run0 := by decide +kernel

private theorem box27686_27_gram1011_run : box27686_27_gram995_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_27_gram1011_run0 :=
  box27686_27_gram1011_run0_eq

def box27686_27_gram1011 : Tree 12 := .close 3 0x321021733271
private theorem box27686_27_gram1011_checked : box27686_27_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram995_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1011_run (by decide +kernel)

def box27686_27_gram995 : Tree 12 := .split 0 0x0 3 7 (62790495011890) box27686_27_gram996 box27686_27_gram1011
private theorem box27686_27_gram995_checked : box27686_27_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram977_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram995_run box27686_27_gram995_left_eq box27686_27_gram995_right_eq box27686_27_gram996_checked box27686_27_gram1011_checked

def box27686_27_gram977 : Tree 12 := .split 7 0x3210923021303210213091743271 1 10 (73412560012546) box27686_27_gram978 box27686_27_gram995
theorem box27686_27_gram977_checked : box27686_27_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram976_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram977_run box27686_27_gram977_left_eq box27686_27_gram977_right_eq box27686_27_gram978_checked box27686_27_gram995_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
