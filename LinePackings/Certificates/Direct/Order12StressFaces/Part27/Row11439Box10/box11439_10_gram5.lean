module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

/-! # Gram checks for row 11439 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram4_left.bind (run row11439Orientation.signs 1 0x4253))).map Grid.toRows)
private def box11439_10_gram5_run0 : Option (Grid 12) := box11439_10_gram5_run0Rows.map Grid.ofRows
private theorem box11439_10_gram5_run0_eq : (box11439_10_gram4_left.bind (run row11439Orientation.signs 1 0x4253)) = box11439_10_gram5_run0 := by decide +kernel

private theorem box11439_10_gram5_run : box11439_10_gram4_left.bind (run row11439Orientation.signs 1 0x4253) = box11439_10_gram5_run0 :=
  box11439_10_gram5_run0_eq

private def box11439_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram5_run0 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box11439_10_gram5_left : Option (Grid 12) := box11439_10_gram5_leftRows.map Grid.ofRows
private theorem box11439_10_gram5_left_eq : splitChild? row11439Orientation.signs box11439_10_gram5_run0 0 0 3 10 (-161990188302143) false = box11439_10_gram5_left := by decide +kernel

private def box11439_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram5_run0 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box11439_10_gram5_right : Option (Grid 12) := box11439_10_gram5_rightRows.map Grid.ofRows
private theorem box11439_10_gram5_right_eq : splitChild? row11439Orientation.signs box11439_10_gram5_run0 0 0 3 10 (-161990188302143) true = box11439_10_gram5_right := by decide +kernel

private def box11439_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram5_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_10_gram6_run0 : Option (Grid 12) := box11439_10_gram6_run0Rows.map Grid.ofRows
private theorem box11439_10_gram6_run0_eq : (box11439_10_gram5_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_10_gram6_run0 := by decide +kernel

private theorem box11439_10_gram6_run : box11439_10_gram5_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_10_gram6_run0 :=
  box11439_10_gram6_run0_eq

private def box11439_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram6_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram6_left : Option (Grid 12) := box11439_10_gram6_leftRows.map Grid.ofRows
private theorem box11439_10_gram6_left_eq : splitChild? row11439Orientation.signs box11439_10_gram6_run0 0 0 0 5 (68964585593736) false = box11439_10_gram6_left := by decide +kernel

private def box11439_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram6_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram6_right : Option (Grid 12) := box11439_10_gram6_rightRows.map Grid.ofRows
private theorem box11439_10_gram6_right_eq : splitChild? row11439Orientation.signs box11439_10_gram6_run0 0 0 0 5 (68964585593736) true = box11439_10_gram6_right := by decide +kernel

private def box11439_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram6_left.bind (run row11439Orientation.signs 13 0x8150213051203210a18381502130512032108230213032102150))).map Grid.toRows)
private def box11439_10_gram7_run0 : Option (Grid 12) := box11439_10_gram7_run0Rows.map Grid.ofRows
private theorem box11439_10_gram7_run0_eq : (box11439_10_gram6_left.bind (run row11439Orientation.signs 13 0x8150213051203210a18381502130512032108230213032102150)) = box11439_10_gram7_run0 := by decide +kernel

private theorem box11439_10_gram7_run : box11439_10_gram6_left.bind (run row11439Orientation.signs 13 0x8150213051203210a18381502130512032108230213032102150) = box11439_10_gram7_run0 :=
  box11439_10_gram7_run0_eq

private def box11439_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram7_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box11439_10_gram7_left : Option (Grid 12) := box11439_10_gram7_leftRows.map Grid.ofRows
private theorem box11439_10_gram7_left_eq : splitChild? row11439Orientation.signs box11439_10_gram7_run0 0 0 3 5 (-93197953583197) false = box11439_10_gram7_left := by decide +kernel

private def box11439_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram7_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box11439_10_gram7_right : Option (Grid 12) := box11439_10_gram7_rightRows.map Grid.ofRows
private theorem box11439_10_gram7_right_eq : splitChild? row11439Orientation.signs box11439_10_gram7_run0 0 0 3 5 (-93197953583197) true = box11439_10_gram7_right := by decide +kernel

private def box11439_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram7_left.bind (run row11439Orientation.signs 32 0x82a58532823185a021502130321053a85183a08380735073875385327032a071a751823121507130213051203210a783518350737053a152873285327032a2718231215081302130321072a5a78351837083a07380738753a15287327032a27182318150215085a351837083a7538753))).map Grid.toRows)
private def box11439_10_gram8_run0 : Option (Grid 12) := box11439_10_gram8_run0Rows.map Grid.ofRows
private theorem box11439_10_gram8_run0_eq : (box11439_10_gram7_left.bind (run row11439Orientation.signs 32 0x82a58532823185a021502130321053a85183a08380735073875385327032a071a751823121507130213051203210a783518350737053a152873285327032a2718231215081302130321072a5a78351837083a07380738753a15287327032a27182318150215085a351837083a7538753)) = box11439_10_gram8_run0 := by decide +kernel

private def box11439_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram8_run0.bind (run row11439Orientation.signs 24 0x82a58532823185a021502130321053a85183a08380735073875385327032a071a751823121507130213051203210a783))).map Grid.toRows)
private def box11439_10_gram8_run32 : Option (Grid 12) := box11439_10_gram8_run32Rows.map Grid.ofRows
private theorem box11439_10_gram8_run32_eq : (box11439_10_gram8_run0.bind (run row11439Orientation.signs 24 0x82a58532823185a021502130321053a85183a08380735073875385327032a071a751823121507130213051203210a783)) = box11439_10_gram8_run32 := by decide +kernel

private theorem box11439_10_gram8_run : box11439_10_gram7_left.bind (run row11439Orientation.signs 56 0x82a58532823185a021502130321053a85183a08380735073875385327032a071a751823121507130213051203210a783518350737053a152873285327032a2718231215081302130321072a5a78351837083a07380738753a15287327032a27182318150215085a351837083a7538753) = box11439_10_gram8_run32 :=
  run_from_eq row11439Orientation.signs 32 24 0x82a58532823185a021502130321053a85183a08380735073875385327032a071a751823121507130213051203210a783518350737053a152873285327032a2718231215081302130321072a5a78351837083a07380738753a15287327032a27182318150215085a351837083a7538753 box11439_10_gram8_run0_eq (box11439_10_gram8_run32_eq)

def box11439_10_gram8 : Tree 12 := .close 56 0x82a58532823185a021502130321053a85183a08380735073875385327032a071a751823121507130213051203210a783518350737053a152873285327032a2718231215081302130321072a5a78351837083a07380738753a15287327032a27182318150215085a351837083a7538753
private theorem box11439_10_gram8_checked : box11439_10_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram8_run (by decide +kernel)

private def box11439_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram7_right.bind (run row11439Orientation.signs 8 0x53a88532823121305320321021505130))).map Grid.toRows)
private def box11439_10_gram9_run0 : Option (Grid 12) := box11439_10_gram9_run0Rows.map Grid.ofRows
private theorem box11439_10_gram9_run0_eq : (box11439_10_gram7_right.bind (run row11439Orientation.signs 8 0x53a88532823121305320321021505130)) = box11439_10_gram9_run0 := by decide +kernel

private theorem box11439_10_gram9_run : box11439_10_gram7_right.bind (run row11439Orientation.signs 8 0x53a88532823121305320321021505130) = box11439_10_gram9_run0 :=
  box11439_10_gram9_run0_eq

def box11439_10_gram9 : Tree 12 := .close 8 0x53a88532823121305320321021505130
private theorem box11439_10_gram9_checked : box11439_10_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram9_run (by decide +kernel)

def box11439_10_gram7 : Tree 12 := .split 13 0x8150213051203210a18381502130512032108230213032102150 3 5 (-93197953583197) box11439_10_gram8 box11439_10_gram9
private theorem box11439_10_gram7_checked : box11439_10_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram7_run box11439_10_gram7_left_eq box11439_10_gram7_right_eq box11439_10_gram8_checked box11439_10_gram9_checked

private def box11439_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram6_right.bind (run row11439Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11439_10_gram10_run0 : Option (Grid 12) := box11439_10_gram10_run0Rows.map Grid.ofRows
private theorem box11439_10_gram10_run0_eq : (box11439_10_gram6_right.bind (run row11439Orientation.signs 1 0x5130)) = box11439_10_gram10_run0 := by decide +kernel

private theorem box11439_10_gram10_run : box11439_10_gram6_right.bind (run row11439Orientation.signs 1 0x5130) = box11439_10_gram10_run0 :=
  box11439_10_gram10_run0_eq

private def box11439_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram10_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box11439_10_gram10_left : Option (Grid 12) := box11439_10_gram10_leftRows.map Grid.ofRows
private theorem box11439_10_gram10_left_eq : splitChild? row11439Orientation.signs box11439_10_gram10_run0 0 0 3 5 (-93197953583197) false = box11439_10_gram10_left := by decide +kernel

private def box11439_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram10_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box11439_10_gram10_right : Option (Grid 12) := box11439_10_gram10_rightRows.map Grid.ofRows
private theorem box11439_10_gram10_right_eq : splitChild? row11439Orientation.signs box11439_10_gram10_run0 0 0 3 5 (-93197953583197) true = box11439_10_gram10_right := by decide +kernel

private def box11439_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram10_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_10_gram11_run0 : Option (Grid 12) := box11439_10_gram11_run0Rows.map Grid.ofRows
private theorem box11439_10_gram11_run0_eq : (box11439_10_gram10_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_10_gram11_run0 := by decide +kernel

private theorem box11439_10_gram11_run : box11439_10_gram10_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_10_gram11_run0 :=
  box11439_10_gram11_run0_eq

def box11439_10_gram11 : Tree 12 := .close 2 0x53a88530
private theorem box11439_10_gram11_checked : box11439_10_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram11_run (by decide +kernel)

private def box11439_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram10_right.bind (run row11439Orientation.signs 2 0x21303270))).map Grid.toRows)
private def box11439_10_gram12_run0 : Option (Grid 12) := box11439_10_gram12_run0Rows.map Grid.ofRows
private theorem box11439_10_gram12_run0_eq : (box11439_10_gram10_right.bind (run row11439Orientation.signs 2 0x21303270)) = box11439_10_gram12_run0 := by decide +kernel

private theorem box11439_10_gram12_run : box11439_10_gram10_right.bind (run row11439Orientation.signs 2 0x21303270) = box11439_10_gram12_run0 :=
  box11439_10_gram12_run0_eq

private def box11439_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram12_run0 0 0 3 10 (-184920933208459) false).map Grid.toRows)
private def box11439_10_gram12_left : Option (Grid 12) := box11439_10_gram12_leftRows.map Grid.ofRows
private theorem box11439_10_gram12_left_eq : splitChild? row11439Orientation.signs box11439_10_gram12_run0 0 0 3 10 (-184920933208459) false = box11439_10_gram12_left := by decide +kernel

private def box11439_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram12_run0 0 0 3 10 (-184920933208459) true).map Grid.toRows)
private def box11439_10_gram12_right : Option (Grid 12) := box11439_10_gram12_rightRows.map Grid.ofRows
private theorem box11439_10_gram12_right_eq : splitChild? row11439Orientation.signs box11439_10_gram12_run0 0 0 3 10 (-184920933208459) true = box11439_10_gram12_right := by decide +kernel

private def box11439_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram12_left.bind (run row11439Orientation.signs 13 0x215051838130a073607281505183708387538053815085a3a753))).map Grid.toRows)
private def box11439_10_gram13_run0 : Option (Grid 12) := box11439_10_gram13_run0Rows.map Grid.ofRows
private theorem box11439_10_gram13_run0_eq : (box11439_10_gram12_left.bind (run row11439Orientation.signs 13 0x215051838130a073607281505183708387538053815085a3a753)) = box11439_10_gram13_run0 := by decide +kernel

private theorem box11439_10_gram13_run : box11439_10_gram12_left.bind (run row11439Orientation.signs 13 0x215051838130a073607281505183708387538053815085a3a753) = box11439_10_gram13_run0 :=
  box11439_10_gram13_run0_eq

private def box11439_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram13_run0 0 0 0 5 (91244018958479) false).map Grid.toRows)
private def box11439_10_gram13_left : Option (Grid 12) := box11439_10_gram13_leftRows.map Grid.ofRows
private theorem box11439_10_gram13_left_eq : splitChild? row11439Orientation.signs box11439_10_gram13_run0 0 0 0 5 (91244018958479) false = box11439_10_gram13_left := by decide +kernel

private def box11439_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram13_run0 0 0 0 5 (91244018958479) true).map Grid.toRows)
private def box11439_10_gram13_right : Option (Grid 12) := box11439_10_gram13_rightRows.map Grid.ofRows
private theorem box11439_10_gram13_right_eq : splitChild? row11439Orientation.signs box11439_10_gram13_run0 0 0 0 5 (91244018958479) true = box11439_10_gram13_right := by decide +kernel

private def box11439_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram13_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a183865365326432703243214250815021305120321063a580736452653263a16571a271403143214021425071302130612051203210703260324031432140212130321063a5a1834350215021303210))).map Grid.toRows)
private def box11439_10_gram14_run0 : Option (Grid 12) := box11439_10_gram14_run0Rows.map Grid.ofRows
private theorem box11439_10_gram14_run0_eq : (box11439_10_gram13_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a183865365326432703243214250815021305120321063a580736452653263a16571a271403143214021425071302130612051203210703260324031432140212130321063a5a1834350215021303210)) = box11439_10_gram14_run0 := by decide +kernel

private def box11439_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram14_run0.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a1838653653264327032432142508150))).map Grid.toRows)
private def box11439_10_gram14_run32 : Option (Grid 12) := box11439_10_gram14_run32Rows.map Grid.ofRows
private theorem box11439_10_gram14_run32_eq : (box11439_10_gram14_run0.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a1838653653264327032432142508150)) = box11439_10_gram14_run32 := by decide +kernel

private def box11439_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram14_run32.bind (run row11439Orientation.signs 1 0x3182))).map Grid.toRows)
private def box11439_10_gram14_run64 : Option (Grid 12) := box11439_10_gram14_run64Rows.map Grid.ofRows
private theorem box11439_10_gram14_run64_eq : (box11439_10_gram14_run32.bind (run row11439Orientation.signs 1 0x3182)) = box11439_10_gram14_run64 := by decide +kernel

private theorem box11439_10_gram14_run : box11439_10_gram13_left.bind (run row11439Orientation.signs 65 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a183865365326432703243214250815021305120321063a580736452653263a16571a271403143214021425071302130612051203210703260324031432140212130321063a5a1834350215021303210) = box11439_10_gram14_run64 :=
  run_from_eq row11439Orientation.signs 32 33 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a183865365326432703243214250815021305120321063a580736452653263a16571a271403143214021425071302130612051203210703260324031432140212130321063a5a1834350215021303210 box11439_10_gram14_run0_eq (run_from_eq row11439Orientation.signs 32 1 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a1838653653264327032432142508150 box11439_10_gram14_run32_eq (box11439_10_gram14_run64_eq))

def box11439_10_gram14 : Tree 12 := .close 65 0x3182813282312130321082a6218386502130321060a882a6a08380738653658265326032a071823171302130321082a663a4a183865365326432703243214250815021305120321063a580736452653263a16571a271403143214021425071302130612051203210703260324031432140212130321063a5a1834350215021303210
private theorem box11439_10_gram14_checked : box11439_10_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram14_run (by decide +kernel)

private def box11439_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_10_gram15_run0 : Option (Grid 12) := box11439_10_gram15_run0Rows.map Grid.ofRows
private theorem box11439_10_gram15_run0_eq : (box11439_10_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_10_gram15_run0 := by decide +kernel

private theorem box11439_10_gram15_run : box11439_10_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_10_gram15_run0 :=
  box11439_10_gram15_run0_eq

def box11439_10_gram15 : Tree 12 := .close 2 0xa3858530
private theorem box11439_10_gram15_checked : box11439_10_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram15_run (by decide +kernel)

def box11439_10_gram13 : Tree 12 := .split 13 0x215051838130a073607281505183708387538053815085a3a753 0 5 (91244018958479) box11439_10_gram14 box11439_10_gram15
private theorem box11439_10_gram13_checked : box11439_10_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram13_run box11439_10_gram13_left_eq box11439_10_gram13_right_eq box11439_10_gram14_checked box11439_10_gram15_checked

private def box11439_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram12_right.bind (run row11439Orientation.signs 25 0x21506372607240a182302130321072a5a1835183a073a052a27121508130a18351837083508387538053815093a885a3a753))).map Grid.toRows)
private def box11439_10_gram16_run0 : Option (Grid 12) := box11439_10_gram16_run0Rows.map Grid.ofRows
private theorem box11439_10_gram16_run0_eq : (box11439_10_gram12_right.bind (run row11439Orientation.signs 25 0x21506372607240a182302130321072a5a1835183a073a052a27121508130a18351837083508387538053815093a885a3a753)) = box11439_10_gram16_run0 := by decide +kernel

private theorem box11439_10_gram16_run : box11439_10_gram12_right.bind (run row11439Orientation.signs 25 0x21506372607240a182302130321072a5a1835183a073a052a27121508130a18351837083508387538053815093a885a3a753) = box11439_10_gram16_run0 :=
  box11439_10_gram16_run0_eq

private def box11439_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram16_run0 0 0 0 5 (89596776899974) false).map Grid.toRows)
private def box11439_10_gram16_left : Option (Grid 12) := box11439_10_gram16_leftRows.map Grid.ofRows
private theorem box11439_10_gram16_left_eq : splitChild? row11439Orientation.signs box11439_10_gram16_run0 0 0 0 5 (89596776899974) false = box11439_10_gram16_left := by decide +kernel

private def box11439_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram16_run0 0 0 0 5 (89596776899974) true).map Grid.toRows)
private def box11439_10_gram16_right : Option (Grid 12) := box11439_10_gram16_rightRows.map Grid.ofRows
private theorem box11439_10_gram16_right_eq : splitChild? row11439Orientation.signs box11439_10_gram16_run0 0 0 0 5 (89596776899974) true = box11439_10_gram16_right := by decide +kernel

private def box11439_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram16_left.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532643263a140a1657143214021928042502130642061203210a475905474537432603263a140a18231432140212130612032106172a052a2714250215021303210))).map Grid.toRows)
private def box11439_10_gram17_run0 : Option (Grid 12) := box11439_10_gram17_run0Rows.map Grid.ofRows
private theorem box11439_10_gram17_run0_eq : (box11439_10_gram16_left.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532643263a140a1657143214021928042502130642061203210a475905474537432603263a140a18231432140212130612032106172a052a2714250215021303210)) = box11439_10_gram17_run0 := by decide +kernel

private def box11439_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram17_run0.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532))).map Grid.toRows)
private def box11439_10_gram17_run32 : Option (Grid 12) := box11439_10_gram17_run32Rows.map Grid.ofRows
private theorem box11439_10_gram17_run32_eq : (box11439_10_gram17_run0.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532)) = box11439_10_gram17_run32 := by decide +kernel

private def box11439_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram17_run32.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a05182314321402186504250213051203210))).map Grid.toRows)
private def box11439_10_gram17_run64 : Option (Grid 12) := box11439_10_gram17_run64Rows.map Grid.ofRows
private theorem box11439_10_gram17_run64_eq : (box11439_10_gram17_run32.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a05182314321402186504250213051203210)) = box11439_10_gram17_run64 := by decide +kernel

private def box11439_10_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram17_run64.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a251))).map Grid.toRows)
private def box11439_10_gram17_run96 : Option (Grid 12) := box11439_10_gram17_run96Rows.map Grid.ofRows
private theorem box11439_10_gram17_run96_eq : (box11439_10_gram17_run64.bind (run row11439Orientation.signs 32 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a251)) = box11439_10_gram17_run96 := by decide +kernel

private def box11439_10_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram17_run96.bind (run row11439Orientation.signs 2 0x64939382))).map Grid.toRows)
private def box11439_10_gram17_run128 : Option (Grid 12) := box11439_10_gram17_run128Rows.map Grid.ofRows
private theorem box11439_10_gram17_run128_eq : (box11439_10_gram17_run96.bind (run row11439Orientation.signs 2 0x64939382)) = box11439_10_gram17_run128 := by decide +kernel

private theorem box11439_10_gram17_run : box11439_10_gram16_left.bind (run row11439Orientation.signs 130 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532643263a140a1657143214021928042502130642061203210a475905474537432603263a140a18231432140212130612032106172a052a2714250215021303210) = box11439_10_gram17_run128 :=
  run_from_eq row11439Orientation.signs 32 98 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532643263a140a1657143214021928042502130642061203210a475905474537432603263a140a18231432140212130612032106172a052a2714250215021303210 box11439_10_gram17_run0_eq (run_from_eq row11439Orientation.signs 32 66 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532 box11439_10_gram17_run32_eq (run_from_eq row11439Orientation.signs 32 34 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a05182314321402186504250213051203210 box11439_10_gram17_run64_eq (run_from_eq row11439Orientation.signs 32 2 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a251 box11439_10_gram17_run96_eq (box11439_10_gram17_run128_eq))))

def box11439_10_gram17 : Tree 12 := .close 130 0x649393826382643263a142a1823143216150213063206120321092a682a6a975a475a7835183218396537453a94395439243658293826082a1529732873295326032a2518231432185a086504250213063205120321060a892b682a6b27663a4218392436582938265326432603276a140a1a0518231432140218650425021305120321063a860a892b682a6b276a47563a4a7838073865374539243a0436582a152873265326432703260328231432140218650425021305120321063a4a25382536532643263a140a1657143214021928042502130642061203210a475905474537432603263a140a18231432140212130612032106172a052a2714250215021303210
private theorem box11439_10_gram17_checked : box11439_10_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram17_run (by decide +kernel)

private def box11439_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram16_right.bind (run row11439Orientation.signs 5 0x80a5a0838053a0528530))).map Grid.toRows)
private def box11439_10_gram18_run0 : Option (Grid 12) := box11439_10_gram18_run0Rows.map Grid.ofRows
private theorem box11439_10_gram18_run0_eq : (box11439_10_gram16_right.bind (run row11439Orientation.signs 5 0x80a5a0838053a0528530)) = box11439_10_gram18_run0 := by decide +kernel

private theorem box11439_10_gram18_run : box11439_10_gram16_right.bind (run row11439Orientation.signs 5 0x80a5a0838053a0528530) = box11439_10_gram18_run0 :=
  box11439_10_gram18_run0_eq

def box11439_10_gram18 : Tree 12 := .close 5 0x80a5a0838053a0528530
private theorem box11439_10_gram18_checked : box11439_10_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram18_run (by decide +kernel)

def box11439_10_gram16 : Tree 12 := .split 25 0x21506372607240a182302130321072a5a1835183a073a052a27121508130a18351837083508387538053815093a885a3a753 0 5 (89596776899974) box11439_10_gram17 box11439_10_gram18
private theorem box11439_10_gram16_checked : box11439_10_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram16_run box11439_10_gram16_left_eq box11439_10_gram16_right_eq box11439_10_gram17_checked box11439_10_gram18_checked

def box11439_10_gram12 : Tree 12 := .split 2 0x21303270 3 10 (-184920933208459) box11439_10_gram13 box11439_10_gram16
private theorem box11439_10_gram12_checked : box11439_10_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram12_run box11439_10_gram12_left_eq box11439_10_gram12_right_eq box11439_10_gram13_checked box11439_10_gram16_checked

def box11439_10_gram10 : Tree 12 := .split 1 0x5130 3 5 (-93197953583197) box11439_10_gram11 box11439_10_gram12
private theorem box11439_10_gram10_checked : box11439_10_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram10_run box11439_10_gram10_left_eq box11439_10_gram10_right_eq box11439_10_gram11_checked box11439_10_gram12_checked

def box11439_10_gram6 : Tree 12 := .split 1 0x85a3 0 5 (68964585593736) box11439_10_gram7 box11439_10_gram10
private theorem box11439_10_gram6_checked : box11439_10_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram6_run box11439_10_gram6_left_eq box11439_10_gram6_right_eq box11439_10_gram7_checked box11439_10_gram10_checked

private def box11439_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram5_right.bind (run row11439Orientation.signs 6 0x213032707083875385a3a753))).map Grid.toRows)
private def box11439_10_gram19_run0 : Option (Grid 12) := box11439_10_gram19_run0Rows.map Grid.ofRows
private theorem box11439_10_gram19_run0_eq : (box11439_10_gram5_right.bind (run row11439Orientation.signs 6 0x213032707083875385a3a753)) = box11439_10_gram19_run0 := by decide +kernel

private theorem box11439_10_gram19_run : box11439_10_gram5_right.bind (run row11439Orientation.signs 6 0x213032707083875385a3a753) = box11439_10_gram19_run0 :=
  box11439_10_gram19_run0_eq

private def box11439_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram19_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram19_left : Option (Grid 12) := box11439_10_gram19_leftRows.map Grid.ofRows
private theorem box11439_10_gram19_left_eq : splitChild? row11439Orientation.signs box11439_10_gram19_run0 0 0 0 5 (68964585593736) false = box11439_10_gram19_left := by decide +kernel

private def box11439_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram19_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram19_right : Option (Grid 12) := box11439_10_gram19_rightRows.map Grid.ofRows
private theorem box11439_10_gram19_right_eq : splitChild? row11439Orientation.signs box11439_10_gram19_run0 0 0 0 5 (68964585593736) true = box11439_10_gram19_right := by decide +kernel

private def box11439_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram19_left.bind (run row11439Orientation.signs 32 0x21a5a18351a2a37272a1a271a751a721713021305120321072a521a570a551a27032a751a251a031a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a27121305120321021a5a152a271213051203210a154a1838150213051203210213032102150))).map Grid.toRows)
private def box11439_10_gram20_run0 : Option (Grid 12) := box11439_10_gram20_run0Rows.map Grid.ofRows
private theorem box11439_10_gram20_run0_eq : (box11439_10_gram19_left.bind (run row11439Orientation.signs 32 0x21a5a18351a2a37272a1a271a751a721713021305120321072a521a570a551a27032a751a251a031a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a27121305120321021a5a152a271213051203210a154a1838150213051203210213032102150)) = box11439_10_gram20_run0 := by decide +kernel

private def box11439_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram20_run0.bind (run row11439Orientation.signs 23 0x21a5a18351a2a37272a1a271a751a721713021305120321072a521a570a551a27032a751a251a031a72121305120))).map Grid.toRows)
private def box11439_10_gram20_run32 : Option (Grid 12) := box11439_10_gram20_run32Rows.map Grid.ofRows
private theorem box11439_10_gram20_run32_eq : (box11439_10_gram20_run0.bind (run row11439Orientation.signs 23 0x21a5a18351a2a37272a1a271a751a721713021305120321072a521a570a551a27032a751a251a031a72121305120)) = box11439_10_gram20_run32 := by decide +kernel

private theorem box11439_10_gram20_run : box11439_10_gram19_left.bind (run row11439Orientation.signs 55 0x21a5a18351a2a37272a1a271a751a721713021305120321072a521a570a551a27032a751a251a031a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a27121305120321021a5a152a271213051203210a154a1838150213051203210213032102150) = box11439_10_gram20_run32 :=
  run_from_eq row11439Orientation.signs 32 23 0x21a5a18351a2a37272a1a271a751a721713021305120321072a521a570a551a27032a751a251a031a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a27121305120321021a5a152a271213051203210a154a1838150213051203210213032102150 box11439_10_gram20_run0_eq (box11439_10_gram20_run32_eq)

def box11439_10_gram20 : Tree 12 := .close 55 0x21a5a18351a2a37272a1a271a751a721713021305120321072a521a570a551a27032a751a251a031a72121305120321072a521a5a152a751a251a72121305120321021a5a073a152a27121305120321021a5a152a271213051203210a154a1838150213051203210213032102150
private theorem box11439_10_gram20_checked : box11439_10_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram20_run (by decide +kernel)

private def box11439_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram19_right.bind (run row11439Orientation.signs 3 0x823032707053))).map Grid.toRows)
private def box11439_10_gram21_run0 : Option (Grid 12) := box11439_10_gram21_run0Rows.map Grid.ofRows
private theorem box11439_10_gram21_run0_eq : (box11439_10_gram19_right.bind (run row11439Orientation.signs 3 0x823032707053)) = box11439_10_gram21_run0 := by decide +kernel

private theorem box11439_10_gram21_run : box11439_10_gram19_right.bind (run row11439Orientation.signs 3 0x823032707053) = box11439_10_gram21_run0 :=
  box11439_10_gram21_run0_eq

private def box11439_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram21_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box11439_10_gram21_left : Option (Grid 12) := box11439_10_gram21_leftRows.map Grid.ofRows
private theorem box11439_10_gram21_left_eq : splitChild? row11439Orientation.signs box11439_10_gram21_run0 0 0 3 5 (-93197953583197) false = box11439_10_gram21_left := by decide +kernel

private def box11439_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram21_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box11439_10_gram21_right : Option (Grid 12) := box11439_10_gram21_rightRows.map Grid.ofRows
private theorem box11439_10_gram21_right_eq : splitChild? row11439Orientation.signs box11439_10_gram21_run0 0 0 3 5 (-93197953583197) true = box11439_10_gram21_right := by decide +kernel

private def box11439_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram21_left.bind (run row11439Orientation.signs 32 0x80a5a085a0835082a0528052a271827187a085a08230813021303210218782a570a580738753a043a052a2718150431085a3a183a0738073a75387537053405340314350815085305130))).map Grid.toRows)
private def box11439_10_gram22_run0 : Option (Grid 12) := box11439_10_gram22_run0Rows.map Grid.ofRows
private theorem box11439_10_gram22_run0_eq : (box11439_10_gram21_left.bind (run row11439Orientation.signs 32 0x80a5a085a0835082a0528052a271827187a085a08230813021303210218782a570a580738753a043a052a2718150431085a3a183a0738073a75387537053405340314350815085305130)) = box11439_10_gram22_run0 := by decide +kernel

private def box11439_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram22_run0.bind (run row11439Orientation.signs 5 0x80a5a085a0835082a052))).map Grid.toRows)
private def box11439_10_gram22_run32 : Option (Grid 12) := box11439_10_gram22_run32Rows.map Grid.ofRows
private theorem box11439_10_gram22_run32_eq : (box11439_10_gram22_run0.bind (run row11439Orientation.signs 5 0x80a5a085a0835082a052)) = box11439_10_gram22_run32 := by decide +kernel

private theorem box11439_10_gram22_run : box11439_10_gram21_left.bind (run row11439Orientation.signs 37 0x80a5a085a0835082a0528052a271827187a085a08230813021303210218782a570a580738753a043a052a2718150431085a3a183a0738073a75387537053405340314350815085305130) = box11439_10_gram22_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0x80a5a085a0835082a0528052a271827187a085a08230813021303210218782a570a580738753a043a052a2718150431085a3a183a0738073a75387537053405340314350815085305130 box11439_10_gram22_run0_eq (box11439_10_gram22_run32_eq)

def box11439_10_gram22 : Tree 12 := .close 37 0x80a5a085a0835082a0528052a271827187a085a08230813021303210218782a570a580738753a043a052a2718150431085a3a183a0738073a75387537053405340314350815085305130
private theorem box11439_10_gram22_checked : box11439_10_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram22_run (by decide +kernel)

private def box11439_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram21_right.bind (run row11439Orientation.signs 7 0x8170213070838073875385a37053))).map Grid.toRows)
private def box11439_10_gram23_run0 : Option (Grid 12) := box11439_10_gram23_run0Rows.map Grid.ofRows
private theorem box11439_10_gram23_run0_eq : (box11439_10_gram21_right.bind (run row11439Orientation.signs 7 0x8170213070838073875385a37053)) = box11439_10_gram23_run0 := by decide +kernel

private theorem box11439_10_gram23_run : box11439_10_gram21_right.bind (run row11439Orientation.signs 7 0x8170213070838073875385a37053) = box11439_10_gram23_run0 :=
  box11439_10_gram23_run0_eq

private def box11439_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram23_run0 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box11439_10_gram23_left : Option (Grid 12) := box11439_10_gram23_leftRows.map Grid.ofRows
private theorem box11439_10_gram23_left_eq : splitChild? row11439Orientation.signs box11439_10_gram23_run0 0 0 3 10 (-139059443395828) false = box11439_10_gram23_left := by decide +kernel

private def box11439_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram23_run0 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box11439_10_gram23_right : Option (Grid 12) := box11439_10_gram23_rightRows.map Grid.ofRows
private theorem box11439_10_gram23_right_eq : splitChild? row11439Orientation.signs box11439_10_gram23_run0 0 0 3 10 (-139059443395828) true = box11439_10_gram23_right := by decide +kernel

private def box11439_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram23_left.bind (run row11439Orientation.signs 20 0x213032102140213072a540a1a271a18351838130a073a052a27132708150a1835183805385a3a753))).map Grid.toRows)
private def box11439_10_gram24_run0 : Option (Grid 12) := box11439_10_gram24_run0Rows.map Grid.ofRows
private theorem box11439_10_gram24_run0_eq : (box11439_10_gram23_left.bind (run row11439Orientation.signs 20 0x213032102140213072a540a1a271a18351838130a073a052a27132708150a1835183805385a3a753)) = box11439_10_gram24_run0 := by decide +kernel

private theorem box11439_10_gram24_run : box11439_10_gram23_left.bind (run row11439Orientation.signs 20 0x213032102140213072a540a1a271a18351838130a073a052a27132708150a1835183805385a3a753) = box11439_10_gram24_run0 :=
  box11439_10_gram24_run0_eq

private def box11439_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram24_run0 0 0 0 5 (91244018958479) false).map Grid.toRows)
private def box11439_10_gram24_left : Option (Grid 12) := box11439_10_gram24_leftRows.map Grid.ofRows
private theorem box11439_10_gram24_left_eq : splitChild? row11439Orientation.signs box11439_10_gram24_run0 0 0 0 5 (91244018958479) false = box11439_10_gram24_left := by decide +kernel

private def box11439_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram24_run0 0 0 0 5 (91244018958479) true).map Grid.toRows)
private def box11439_10_gram24_right : Option (Grid 12) := box11439_10_gram24_rightRows.map Grid.ofRows
private theorem box11439_10_gram24_right_eq : splitChild? row11439Orientation.signs box11439_10_gram24_run0 0 0 0 5 (91244018958479) true = box11439_10_gram24_right := by decide +kernel

private def box11439_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram24_left.bind (run row11439Orientation.signs 31 0x42a121303210a47521a4743242a1a2414321a15021305120a7104210321072a5a47574537432703240a143212130a7103210a05270324250325021503210))).map Grid.toRows)
private def box11439_10_gram25_run0 : Option (Grid 12) := box11439_10_gram25_run0Rows.map Grid.ofRows
private theorem box11439_10_gram25_run0_eq : (box11439_10_gram24_left.bind (run row11439Orientation.signs 31 0x42a121303210a47521a4743242a1a2414321a15021305120a7104210321072a5a47574537432703240a143212130a7103210a05270324250325021503210)) = box11439_10_gram25_run0 := by decide +kernel

private theorem box11439_10_gram25_run : box11439_10_gram24_left.bind (run row11439Orientation.signs 31 0x42a121303210a47521a4743242a1a2414321a15021305120a7104210321072a5a47574537432703240a143212130a7103210a05270324250325021503210) = box11439_10_gram25_run0 :=
  box11439_10_gram25_run0_eq

def box11439_10_gram25 : Tree 12 := .close 31 0x42a121303210a47521a4743242a1a2414321a15021305120a7104210321072a5a47574537432703240a143212130a7103210a05270324250325021503210
private theorem box11439_10_gram25_checked : box11439_10_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram25_run (by decide +kernel)

private def box11439_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram24_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530))).map Grid.toRows)
private def box11439_10_gram26_run0 : Option (Grid 12) := box11439_10_gram26_run0Rows.map Grid.ofRows
private theorem box11439_10_gram26_run0_eq : (box11439_10_gram24_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530)) = box11439_10_gram26_run0 := by decide +kernel

private theorem box11439_10_gram26_run : box11439_10_gram24_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530) = box11439_10_gram26_run0 :=
  box11439_10_gram26_run0_eq

def box11439_10_gram26 : Tree 12 := .close 5 0xa085a0838053a0528530
private theorem box11439_10_gram26_checked : box11439_10_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram26_run (by decide +kernel)

def box11439_10_gram24 : Tree 12 := .split 20 0x213032102140213072a540a1a271a18351838130a073a052a27132708150a1835183805385a3a753 0 5 (91244018958479) box11439_10_gram25 box11439_10_gram26
private theorem box11439_10_gram24_checked : box11439_10_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram24_run box11439_10_gram24_left_eq box11439_10_gram24_right_eq box11439_10_gram25_checked box11439_10_gram26_checked

private def box11439_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram23_right.bind (run row11439Orientation.signs 14 0xa172a1525132a271a7217230a130213032a5a052a271a183a073a753))).map Grid.toRows)
private def box11439_10_gram27_run0 : Option (Grid 12) := box11439_10_gram27_run0Rows.map Grid.ofRows
private theorem box11439_10_gram27_run0_eq : (box11439_10_gram23_right.bind (run row11439Orientation.signs 14 0xa172a1525132a271a7217230a130213032a5a052a271a183a073a753)) = box11439_10_gram27_run0 := by decide +kernel

private theorem box11439_10_gram27_run : box11439_10_gram23_right.bind (run row11439Orientation.signs 14 0xa172a1525132a271a7217230a130213032a5a052a271a183a073a753) = box11439_10_gram27_run0 :=
  box11439_10_gram27_run0_eq

def box11439_10_gram27 : Tree 12 := .close 14 0xa172a1525132a271a7217230a130213032a5a052a271a183a073a753
private theorem box11439_10_gram27_checked : box11439_10_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram27_run (by decide +kernel)

def box11439_10_gram23 : Tree 12 := .split 7 0x8170213070838073875385a37053 3 10 (-139059443395828) box11439_10_gram24 box11439_10_gram27
private theorem box11439_10_gram23_checked : box11439_10_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram23_run box11439_10_gram23_left_eq box11439_10_gram23_right_eq box11439_10_gram24_checked box11439_10_gram27_checked

def box11439_10_gram21 : Tree 12 := .split 3 0x823032707053 3 5 (-93197953583197) box11439_10_gram22 box11439_10_gram23
private theorem box11439_10_gram21_checked : box11439_10_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram21_run box11439_10_gram21_left_eq box11439_10_gram21_right_eq box11439_10_gram22_checked box11439_10_gram23_checked

def box11439_10_gram19 : Tree 12 := .split 6 0x213032707083875385a3a753 0 5 (68964585593736) box11439_10_gram20 box11439_10_gram21
private theorem box11439_10_gram19_checked : box11439_10_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram19_run box11439_10_gram19_left_eq box11439_10_gram19_right_eq box11439_10_gram20_checked box11439_10_gram21_checked

def box11439_10_gram5 : Tree 12 := .split 1 0x4253 3 10 (-161990188302143) box11439_10_gram6 box11439_10_gram19
theorem box11439_10_gram5_checked : box11439_10_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram5_run box11439_10_gram5_left_eq box11439_10_gram5_right_eq box11439_10_gram6_checked box11439_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
