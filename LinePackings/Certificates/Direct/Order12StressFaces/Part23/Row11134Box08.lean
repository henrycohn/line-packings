module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11134_8_start : Option (Grid 12) := box11134_8_startRows.map Grid.ofRows
private theorem box11134_8_start_eq : (some (angleStart row11134Pattern row11134Cuts (206743370393976, 207112806300908))) = box11134_8_start := by decide +kernel

private def box11134_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_start.bind (run row11134Orientation.signs 4 0xb39893b8b39893b8))).map Grid.toRows)
private def box11134_8_gram0_run0 : Option (Grid 12) := box11134_8_gram0_run0Rows.map Grid.ofRows
private theorem box11134_8_gram0_run0_eq : (box11134_8_start.bind (run row11134Orientation.signs 4 0xb39893b8b39893b8)) = box11134_8_gram0_run0 := by decide +kernel

private theorem box11134_8_gram0_run : box11134_8_start.bind (run row11134Orientation.signs 4 0xb39893b8b39893b8) = box11134_8_gram0_run0 :=
  box11134_8_gram0_run0_eq

private def box11134_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram0_run0 0 0 3 6 (112093875545580) false).map Grid.toRows)
private def box11134_8_gram0_left : Option (Grid 12) := box11134_8_gram0_leftRows.map Grid.ofRows
private theorem box11134_8_gram0_left_eq : splitChild? row11134Orientation.signs box11134_8_gram0_run0 0 0 3 6 (112093875545580) false = box11134_8_gram0_left := by decide +kernel

private def box11134_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram0_run0 0 0 3 6 (112093875545580) true).map Grid.toRows)
private def box11134_8_gram0_right : Option (Grid 12) := box11134_8_gram0_rightRows.map Grid.ofRows
private theorem box11134_8_gram0_right_eq : splitChild? row11134Orientation.signs box11134_8_gram0_run0 0 0 3 6 (112093875545580) true = box11134_8_gram0_right := by decide +kernel

private theorem box11134_8_gram1_run : box11134_8_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_8_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_8_gram0_left

private def box11134_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram0_left 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11134_8_gram1_left : Option (Grid 12) := box11134_8_gram1_leftRows.map Grid.ofRows
private theorem box11134_8_gram1_left_eq : splitChild? row11134Orientation.signs box11134_8_gram0_left 0 0 3 4 (102681399283098) false = box11134_8_gram1_left := by decide +kernel

private def box11134_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram0_left 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11134_8_gram1_right : Option (Grid 12) := box11134_8_gram1_rightRows.map Grid.ofRows
private theorem box11134_8_gram1_right_eq : splitChild? row11134Orientation.signs box11134_8_gram0_left 0 0 3 4 (102681399283098) true = box11134_8_gram1_right := by decide +kernel

private def box11134_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram1_left.bind (run row11134Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11134_8_gram2_run0 : Option (Grid 12) := box11134_8_gram2_run0Rows.map Grid.ofRows
private theorem box11134_8_gram2_run0_eq : (box11134_8_gram1_left.bind (run row11134Orientation.signs 2 0x32102140)) = box11134_8_gram2_run0 := by decide +kernel

private theorem box11134_8_gram2_run : box11134_8_gram1_left.bind (run row11134Orientation.signs 2 0x32102140) = box11134_8_gram2_run0 :=
  box11134_8_gram2_run0_eq

private def box11134_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram2_run0 0 0 3 6 (67162454971836) false).map Grid.toRows)
private def box11134_8_gram2_left : Option (Grid 12) := box11134_8_gram2_leftRows.map Grid.ofRows
private theorem box11134_8_gram2_left_eq : splitChild? row11134Orientation.signs box11134_8_gram2_run0 0 0 3 6 (67162454971836) false = box11134_8_gram2_left := by decide +kernel

private def box11134_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram2_run0 0 0 3 6 (67162454971836) true).map Grid.toRows)
private def box11134_8_gram2_right : Option (Grid 12) := box11134_8_gram2_rightRows.map Grid.ofRows
private theorem box11134_8_gram2_right_eq : splitChild? row11134Orientation.signs box11134_8_gram2_run0 0 0 3 6 (67162454971836) true = box11134_8_gram2_right := by decide +kernel

private def box11134_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram2_left.bind (run row11134Orientation.signs 13 0x603232613241603121306320439632b4b24393b8b39893646031))).map Grid.toRows)
private def box11134_8_gram3_run0 : Option (Grid 12) := box11134_8_gram3_run0Rows.map Grid.ofRows
private theorem box11134_8_gram3_run0_eq : (box11134_8_gram2_left.bind (run row11134Orientation.signs 13 0x603232613241603121306320439632b4b24393b8b39893646031)) = box11134_8_gram3_run0 := by decide +kernel

private theorem box11134_8_gram3_run : box11134_8_gram2_left.bind (run row11134Orientation.signs 13 0x603232613241603121306320439632b4b24393b8b39893646031) = box11134_8_gram3_run0 :=
  box11134_8_gram3_run0_eq

def box11134_8_gram3 : Tree 12 := .close 13 0x603232613241603121306320439632b4b24393b8b39893646031
private theorem box11134_8_gram3_checked : box11134_8_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_8_gram3_run (by decide +kernel)

private theorem box11134_8_gram4_run : box11134_8_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_8_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_8_gram2_right

private def box11134_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram2_right 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11134_8_gram4_left : Option (Grid 12) := box11134_8_gram4_leftRows.map Grid.ofRows
private theorem box11134_8_gram4_left_eq : splitChild? row11134Orientation.signs box11134_8_gram2_right 0 0 3 4 (62456216840595) false = box11134_8_gram4_left := by decide +kernel

private def box11134_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram2_right 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11134_8_gram4_right : Option (Grid 12) := box11134_8_gram4_rightRows.map Grid.ofRows
private theorem box11134_8_gram4_right_eq : splitChild? row11134Orientation.signs box11134_8_gram2_right 0 0 3 4 (62456216840595) true = box11134_8_gram4_right := by decide +kernel

private def box11134_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram4_left.bind (run row11134Orientation.signs 17 0x93b8b3989364b34243212130321032b42130b39832b4b243324093b8b39893644031))).map Grid.toRows)
private def box11134_8_gram5_run0 : Option (Grid 12) := box11134_8_gram5_run0Rows.map Grid.ofRows
private theorem box11134_8_gram5_run0_eq : (box11134_8_gram4_left.bind (run row11134Orientation.signs 17 0x93b8b3989364b34243212130321032b42130b39832b4b243324093b8b39893644031)) = box11134_8_gram5_run0 := by decide +kernel

private theorem box11134_8_gram5_run : box11134_8_gram4_left.bind (run row11134Orientation.signs 17 0x93b8b3989364b34243212130321032b42130b39832b4b243324093b8b39893644031) = box11134_8_gram5_run0 :=
  box11134_8_gram5_run0_eq

def box11134_8_gram5 : Tree 12 := .close 17 0x93b8b3989364b34243212130321032b42130b39832b4b243324093b8b39893644031
private theorem box11134_8_gram5_checked : box11134_8_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_8_gram5_run (by decide +kernel)

private def box11134_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram4_right.bind (run row11134Orientation.signs 6 0x9263924393b8b34232404031))).map Grid.toRows)
private def box11134_8_gram6_run0 : Option (Grid 12) := box11134_8_gram6_run0Rows.map Grid.ofRows
private theorem box11134_8_gram6_run0_eq : (box11134_8_gram4_right.bind (run row11134Orientation.signs 6 0x9263924393b8b34232404031)) = box11134_8_gram6_run0 := by decide +kernel

private theorem box11134_8_gram6_run : box11134_8_gram4_right.bind (run row11134Orientation.signs 6 0x9263924393b8b34232404031) = box11134_8_gram6_run0 :=
  box11134_8_gram6_run0_eq

def box11134_8_gram6 : Tree 12 := .close 6 0x9263924393b8b34232404031
private theorem box11134_8_gram6_checked : box11134_8_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_8_gram6_run (by decide +kernel)

def box11134_8_gram4 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11134_8_gram5 box11134_8_gram6
private theorem box11134_8_gram4_checked : box11134_8_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_8_gram4_run box11134_8_gram4_left_eq box11134_8_gram4_right_eq box11134_8_gram5_checked box11134_8_gram6_checked

def box11134_8_gram2 : Tree 12 := .split 2 0x32102140 3 6 (67162454971836) box11134_8_gram3 box11134_8_gram4
private theorem box11134_8_gram2_checked : box11134_8_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_8_gram2_run box11134_8_gram2_left_eq box11134_8_gram2_right_eq box11134_8_gram3_checked box11134_8_gram4_checked

private def box11134_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_8_gram7_run0 : Option (Grid 12) := box11134_8_gram7_run0Rows.map Grid.ofRows
private theorem box11134_8_gram7_run0_eq : (box11134_8_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_8_gram7_run0 := by decide +kernel

private theorem box11134_8_gram7_run : box11134_8_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_8_gram7_run0 :=
  box11134_8_gram7_run0_eq

def box11134_8_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_8_gram7_checked : box11134_8_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_8_gram7_run (by decide +kernel)

def box11134_8_gram1 : Tree 12 := .split 0 0x0 3 4 (102681399283098) box11134_8_gram2 box11134_8_gram7
private theorem box11134_8_gram1_checked : box11134_8_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_8_gram1_run box11134_8_gram1_left_eq box11134_8_gram1_right_eq box11134_8_gram2_checked box11134_8_gram7_checked

private def box11134_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram0_right.bind (run row11134Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11134_8_gram8_run0 : Option (Grid 12) := box11134_8_gram8_run0Rows.map Grid.ofRows
private theorem box11134_8_gram8_run0_eq : (box11134_8_gram0_right.bind (run row11134Orientation.signs 1 0x4361)) = box11134_8_gram8_run0 := by decide +kernel

private theorem box11134_8_gram8_run : box11134_8_gram0_right.bind (run row11134Orientation.signs 1 0x4361) = box11134_8_gram8_run0 :=
  box11134_8_gram8_run0_eq

private def box11134_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram8_run0 0 0 3 4 (75719124979035) false).map Grid.toRows)
private def box11134_8_gram8_left : Option (Grid 12) := box11134_8_gram8_leftRows.map Grid.ofRows
private theorem box11134_8_gram8_left_eq : splitChild? row11134Orientation.signs box11134_8_gram8_run0 0 0 3 4 (75719124979035) false = box11134_8_gram8_left := by decide +kernel

private def box11134_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram8_run0 0 0 3 4 (75719124979035) true).map Grid.toRows)
private def box11134_8_gram8_right : Option (Grid 12) := box11134_8_gram8_rightRows.map Grid.ofRows
private theorem box11134_8_gram8_right_eq : splitChild? row11134Orientation.signs box11134_8_gram8_run0 0 0 3 4 (75719124979035) true = box11134_8_gram8_right := by decide +kernel

private def box11134_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram8_left.bind (run row11134Orientation.signs 7 0x3210213032102130321063943264))).map Grid.toRows)
private def box11134_8_gram9_run0 : Option (Grid 12) := box11134_8_gram9_run0Rows.map Grid.ofRows
private theorem box11134_8_gram9_run0_eq : (box11134_8_gram8_left.bind (run row11134Orientation.signs 7 0x3210213032102130321063943264)) = box11134_8_gram9_run0 := by decide +kernel

private theorem box11134_8_gram9_run : box11134_8_gram8_left.bind (run row11134Orientation.signs 7 0x3210213032102130321063943264) = box11134_8_gram9_run0 :=
  box11134_8_gram9_run0_eq

private def box11134_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram9_run0 0 0 3 6 (141848625565306) false).map Grid.toRows)
private def box11134_8_gram9_left : Option (Grid 12) := box11134_8_gram9_leftRows.map Grid.ofRows
private theorem box11134_8_gram9_left_eq : splitChild? row11134Orientation.signs box11134_8_gram9_run0 0 0 3 6 (141848625565306) false = box11134_8_gram9_left := by decide +kernel

private def box11134_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram9_run0 0 0 3 6 (141848625565306) true).map Grid.toRows)
private def box11134_8_gram9_right : Option (Grid 12) := box11134_8_gram9_rightRows.map Grid.ofRows
private theorem box11134_8_gram9_right_eq : splitChild? row11134Orientation.signs box11134_8_gram9_run0 0 0 3 6 (141848625565306) true = box11134_8_gram9_right := by decide +kernel

private def box11134_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram9_left.bind (run row11134Orientation.signs 1 0x8163))).map Grid.toRows)
private def box11134_8_gram10_run0 : Option (Grid 12) := box11134_8_gram10_run0Rows.map Grid.ofRows
private theorem box11134_8_gram10_run0_eq : (box11134_8_gram9_left.bind (run row11134Orientation.signs 1 0x8163)) = box11134_8_gram10_run0 := by decide +kernel

private theorem box11134_8_gram10_run : box11134_8_gram9_left.bind (run row11134Orientation.signs 1 0x8163) = box11134_8_gram10_run0 :=
  box11134_8_gram10_run0_eq

private def box11134_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram10_run0 0 0 3 4 (48975079688563) false).map Grid.toRows)
private def box11134_8_gram10_left : Option (Grid 12) := box11134_8_gram10_leftRows.map Grid.ofRows
private theorem box11134_8_gram10_left_eq : splitChild? row11134Orientation.signs box11134_8_gram10_run0 0 0 3 4 (48975079688563) false = box11134_8_gram10_left := by decide +kernel

private def box11134_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_8_gram10_run0 0 0 3 4 (48975079688563) true).map Grid.toRows)
private def box11134_8_gram10_right : Option (Grid 12) := box11134_8_gram10_rightRows.map Grid.ofRows
private theorem box11134_8_gram10_right_eq : splitChild? row11134Orientation.signs box11134_8_gram10_run0 0 0 3 4 (48975079688563) true = box11134_8_gram10_right := by decide +kernel

private def box11134_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram10_left.bind (run row11134Orientation.signs 32 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b2439243b143b3422130321093b8b398a39732b4b3422130321093b8b39832b4b243b3422130321093b8b398b342213093b832b4b243b3423240b3989364b2434031))).map Grid.toRows)
private def box11134_8_gram11_run0 : Option (Grid 12) := box11134_8_gram11_run0Rows.map Grid.ofRows
private theorem box11134_8_gram11_run0_eq : (box11134_8_gram10_left.bind (run row11134Orientation.signs 32 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b2439243b143b3422130321093b8b398a39732b4b3422130321093b8b39832b4b243b3422130321093b8b398b342213093b832b4b243b3423240b3989364b2434031)) = box11134_8_gram11_run0 := by decide +kernel

private def box11134_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram11_run0.bind (run row11134Orientation.signs 32 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b243))).map Grid.toRows)
private def box11134_8_gram11_run32 : Option (Grid 12) := box11134_8_gram11_run32Rows.map Grid.ofRows
private theorem box11134_8_gram11_run32_eq : (box11134_8_gram11_run0.bind (run row11134Orientation.signs 32 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b243)) = box11134_8_gram11_run32 := by decide +kernel

private def box11134_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram11_run32.bind (run row11134Orientation.signs 32 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183))).map Grid.toRows)
private def box11134_8_gram11_run64 : Option (Grid 12) := box11134_8_gram11_run64Rows.map Grid.ofRows
private theorem box11134_8_gram11_run64_eq : (box11134_8_gram11_run32.bind (run row11134Orientation.signs 32 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183)) = box11134_8_gram11_run64 := by decide +kernel

private def box11134_8_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram11_run64.bind (run row11134Orientation.signs 12 0xb842843242b18261b2418621b42184212130321082b932a9))).map Grid.toRows)
private def box11134_8_gram11_run96 : Option (Grid 12) := box11134_8_gram11_run96Rows.map Grid.ofRows
private theorem box11134_8_gram11_run96_eq : (box11134_8_gram11_run64.bind (run row11134Orientation.signs 12 0xb842843242b18261b2418621b42184212130321082b932a9)) = box11134_8_gram11_run96 := by decide +kernel

private theorem box11134_8_gram11_run : box11134_8_gram10_left.bind (run row11134Orientation.signs 108 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b2439243b143b3422130321093b8b398a39732b4b3422130321093b8b39832b4b243b3422130321093b8b398b342213093b832b4b243b3423240b3989364b2434031) = box11134_8_gram11_run96 :=
  run_from_eq row11134Orientation.signs 32 76 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b2439243b143b3422130321093b8b398a39732b4b3422130321093b8b39832b4b243b3422130321093b8b398b342213093b832b4b243b3423240b3989364b2434031 box11134_8_gram11_run0_eq (run_from_eq row11134Orientation.signs 32 44 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b243 box11134_8_gram11_run32_eq (run_from_eq row11134Orientation.signs 32 12 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183 box11134_8_gram11_run64_eq (box11134_8_gram11_run96_eq)))

def box11134_8_gram11 : Tree 12 := .close 108 0xb842843242b18261b2418621b42184212130321082b932a993b8b398a39781b6a2b5b2a56194ba938493b183a943b243a243924391439162ba52b342b1428261b6212130321082b993b8b398a3974296a2b532b46194b183ba43a943b243a243924391439162ba52b342b1422130321093b8b398a397a2b532b4619491439162ba52b3422130321093b8b3984296a2b532b4ba43b643b2439243b143b3422130321093b8b398a39732b4b3422130321093b8b39832b4b243b3422130321093b8b398b342213093b832b4b243b3423240b3989364b2434031
private theorem box11134_8_gram11_checked : box11134_8_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11134_8_gram11_run (by decide +kernel)

private def box11134_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_8_gram12_run0 : Option (Grid 12) := box11134_8_gram12_run0Rows.map Grid.ofRows
private theorem box11134_8_gram12_run0_eq : (box11134_8_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_8_gram12_run0 := by decide +kernel

private theorem box11134_8_gram12_run : box11134_8_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_8_gram12_run0 :=
  box11134_8_gram12_run0_eq

def box11134_8_gram12 : Tree 12 := .close 3 0x432032644031
private theorem box11134_8_gram12_checked : box11134_8_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11134_8_gram12_run (by decide +kernel)

def box11134_8_gram10 : Tree 12 := .split 1 0x8163 3 4 (48975079688563) box11134_8_gram11 box11134_8_gram12
private theorem box11134_8_gram10_checked : box11134_8_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box11134_8_gram10_run box11134_8_gram10_left_eq box11134_8_gram10_right_eq box11134_8_gram11_checked box11134_8_gram12_checked

private def box11134_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram9_right.bind (run row11134Orientation.signs 32 0x21b4b483b1834263b34242b1b241b4218421432142302130321082b9b398936432648493b142b2419241823140314321823021303210b19893643264916381632163))).map Grid.toRows)
private def box11134_8_gram13_run0 : Option (Grid 12) := box11134_8_gram13_run0Rows.map Grid.ofRows
private theorem box11134_8_gram13_run0_eq : (box11134_8_gram9_right.bind (run row11134Orientation.signs 32 0x21b4b483b1834263b34242b1b241b4218421432142302130321082b9b398936432648493b142b2419241823140314321823021303210b19893643264916381632163)) = box11134_8_gram13_run0 := by decide +kernel

private def box11134_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram13_run0.bind (run row11134Orientation.signs 1 0x21b4))).map Grid.toRows)
private def box11134_8_gram13_run32 : Option (Grid 12) := box11134_8_gram13_run32Rows.map Grid.ofRows
private theorem box11134_8_gram13_run32_eq : (box11134_8_gram13_run0.bind (run row11134Orientation.signs 1 0x21b4)) = box11134_8_gram13_run32 := by decide +kernel

private theorem box11134_8_gram13_run : box11134_8_gram9_right.bind (run row11134Orientation.signs 33 0x21b4b483b1834263b34242b1b241b4218421432142302130321082b9b398936432648493b142b2419241823140314321823021303210b19893643264916381632163) = box11134_8_gram13_run32 :=
  run_from_eq row11134Orientation.signs 32 1 0x21b4b483b1834263b34242b1b241b4218421432142302130321082b9b398936432648493b142b2419241823140314321823021303210b19893643264916381632163 box11134_8_gram13_run0_eq (box11134_8_gram13_run32_eq)

def box11134_8_gram13 : Tree 12 := .close 33 0x21b4b483b1834263b34242b1b241b4218421432142302130321082b9b398936432648493b142b2419241823140314321823021303210b19893643264916381632163
private theorem box11134_8_gram13_checked : box11134_8_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_8_gram13_run (by decide +kernel)

def box11134_8_gram9 : Tree 12 := .split 7 0x3210213032102130321063943264 3 6 (141848625565306) box11134_8_gram10 box11134_8_gram13
private theorem box11134_8_gram9_checked : box11134_8_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11134_8_gram9_run box11134_8_gram9_left_eq box11134_8_gram9_right_eq box11134_8_gram10_checked box11134_8_gram13_checked

private def box11134_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_8_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_8_gram14_run0 : Option (Grid 12) := box11134_8_gram14_run0Rows.map Grid.ofRows
private theorem box11134_8_gram14_run0_eq : (box11134_8_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_8_gram14_run0 := by decide +kernel

private theorem box11134_8_gram14_run : box11134_8_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_8_gram14_run0 :=
  box11134_8_gram14_run0_eq

def box11134_8_gram14 : Tree 12 := .close 2 0x31203264
private theorem box11134_8_gram14_checked : box11134_8_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_8_gram14_run (by decide +kernel)

def box11134_8_gram8 : Tree 12 := .split 1 0x4361 3 4 (75719124979035) box11134_8_gram9 box11134_8_gram14
private theorem box11134_8_gram8_checked : box11134_8_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_8_gram8_run box11134_8_gram8_left_eq box11134_8_gram8_right_eq box11134_8_gram9_checked box11134_8_gram14_checked

def box11134_8_gram0 : Tree 12 := .split 4 0xb39893b8b39893b8 3 6 (112093875545580) box11134_8_gram1 box11134_8_gram8
private theorem box11134_8_gram0_checked : box11134_8_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_8_start = true :=
  Tree.checkToFrom_split_eq box11134_8_gram0_run box11134_8_gram0_left_eq box11134_8_gram0_right_eq box11134_8_gram1_checked box11134_8_gram8_checked

def box11134_8 : CoherenceTree 12 := .box box11134_8_gram0

theorem box11134_8_checked : box11134_8.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11134_8_gram0)
    box11134_8_start_eq box11134_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
