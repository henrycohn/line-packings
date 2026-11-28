module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram981_left.bind (run row27686Orientation.signs 10 0x8490918098308173807387a170818173807387a1))).map Grid.toRows)
private def box27686_7_gram982_run0 : Option (Grid 12) := box27686_7_gram982_run0Rows.map Grid.ofRows
private theorem box27686_7_gram982_run0_eq : (box27686_7_gram981_left.bind (run row27686Orientation.signs 10 0x8490918098308173807387a170818173807387a1)) = box27686_7_gram982_run0 := by decide +kernel

private theorem box27686_7_gram982_run : box27686_7_gram981_left.bind (run row27686Orientation.signs 10 0x8490918098308173807387a170818173807387a1) = box27686_7_gram982_run0 :=
  box27686_7_gram982_run0_eq

private def box27686_7_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram982_run0 0 0 1 7 (-35171649525197) false).map Grid.toRows)
private def box27686_7_gram982_left : Option (Grid 12) := box27686_7_gram982_leftRows.map Grid.ofRows
private theorem box27686_7_gram982_left_eq : splitChild? row27686Orientation.signs box27686_7_gram982_run0 0 0 1 7 (-35171649525197) false = box27686_7_gram982_left := by decide +kernel

private def box27686_7_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram982_run0 0 0 1 7 (-35171649525197) true).map Grid.toRows)
private def box27686_7_gram982_right : Option (Grid 12) := box27686_7_gram982_rightRows.map Grid.ofRows
private theorem box27686_7_gram982_right_eq : splitChild? row27686Orientation.signs box27686_7_gram982_run0 0 0 1 7 (-35171649525197) true = box27686_7_gram982_right := by decide +kernel

private def box27686_7_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram982_left.bind (run row27686Orientation.signs 23 0x409884a7a487809487a140818471874190318490984084a7918381738073914387a19871a4714371973187317031))).map Grid.toRows)
private def box27686_7_gram983_run0 : Option (Grid 12) := box27686_7_gram983_run0Rows.map Grid.ofRows
private theorem box27686_7_gram983_run0_eq : (box27686_7_gram982_left.bind (run row27686Orientation.signs 23 0x409884a7a487809487a140818471874190318490984084a7918381738073914387a19871a4714371973187317031)) = box27686_7_gram983_run0 := by decide +kernel

private theorem box27686_7_gram983_run : box27686_7_gram982_left.bind (run row27686Orientation.signs 23 0x409884a7a487809487a140818471874190318490984084a7918381738073914387a19871a4714371973187317031) = box27686_7_gram983_run0 :=
  box27686_7_gram983_run0_eq

def box27686_7_gram983 : Tree 12 := .close 23 0x409884a7a487809487a140818471874190318490984084a7918381738073914387a19871a4714371973187317031
private theorem box27686_7_gram983_checked : box27686_7_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram982_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram983_run (by decide +kernel)

private def box27686_7_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram982_right.bind (run row27686Orientation.signs 8 0x92309143a081a273a073a37143717031))).map Grid.toRows)
private def box27686_7_gram984_run0 : Option (Grid 12) := box27686_7_gram984_run0Rows.map Grid.ofRows
private theorem box27686_7_gram984_run0_eq : (box27686_7_gram982_right.bind (run row27686Orientation.signs 8 0x92309143a081a273a073a37143717031)) = box27686_7_gram984_run0 := by decide +kernel

private theorem box27686_7_gram984_run : box27686_7_gram982_right.bind (run row27686Orientation.signs 8 0x92309143a081a273a073a37143717031) = box27686_7_gram984_run0 :=
  box27686_7_gram984_run0_eq

private def box27686_7_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram984_run0 0 0 3 7 (120825418409217) false).map Grid.toRows)
private def box27686_7_gram984_left : Option (Grid 12) := box27686_7_gram984_leftRows.map Grid.ofRows
private theorem box27686_7_gram984_left_eq : splitChild? row27686Orientation.signs box27686_7_gram984_run0 0 0 3 7 (120825418409217) false = box27686_7_gram984_left := by decide +kernel

private def box27686_7_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram984_run0 0 0 3 7 (120825418409217) true).map Grid.toRows)
private def box27686_7_gram984_right : Option (Grid 12) := box27686_7_gram984_rightRows.map Grid.ofRows
private theorem box27686_7_gram984_right_eq : splitChild? row27686Orientation.signs box27686_7_gram984_run0 0 0 3 7 (120825418409217) true = box27686_7_gram984_right := by decide +kernel

private def box27686_7_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram984_left.bind (run row27686Orientation.signs 6 0x217332706320607270313270))).map Grid.toRows)
private def box27686_7_gram985_run0 : Option (Grid 12) := box27686_7_gram985_run0Rows.map Grid.ofRows
private theorem box27686_7_gram985_run0_eq : (box27686_7_gram984_left.bind (run row27686Orientation.signs 6 0x217332706320607270313270)) = box27686_7_gram985_run0 := by decide +kernel

private theorem box27686_7_gram985_run : box27686_7_gram984_left.bind (run row27686Orientation.signs 6 0x217332706320607270313270) = box27686_7_gram985_run0 :=
  box27686_7_gram985_run0_eq

private def box27686_7_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram985_run0 0 0 1 10 (76084880933173) false).map Grid.toRows)
private def box27686_7_gram985_left : Option (Grid 12) := box27686_7_gram985_leftRows.map Grid.ofRows
private theorem box27686_7_gram985_left_eq : splitChild? row27686Orientation.signs box27686_7_gram985_run0 0 0 1 10 (76084880933173) false = box27686_7_gram985_left := by decide +kernel

private def box27686_7_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram985_run0 0 0 1 10 (76084880933173) true).map Grid.toRows)
private def box27686_7_gram985_right : Option (Grid 12) := box27686_7_gram985_rightRows.map Grid.ofRows
private theorem box27686_7_gram985_right_eq : splitChild? row27686Orientation.signs box27686_7_gram985_run0 0 0 1 10 (76084880933173) true = box27686_7_gram985_right := by decide +kernel

private def box27686_7_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram985_left.bind (run row27686Orientation.signs 32 0x6072b19776536472b78192a063204297b1976072b781a27192a084904390b1832173765387a1a081408132706320b39861a5a685978384a17081a97198319031b193b783978391838173807387a185a19830a983857384738173807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_7_gram986_run0 : Option (Grid 12) := box27686_7_gram986_run0Rows.map Grid.ofRows
private theorem box27686_7_gram986_run0_eq : (box27686_7_gram985_left.bind (run row27686Orientation.signs 32 0x6072b19776536472b78192a063204297b1976072b781a27192a084904390b1832173765387a1a081408132706320b39861a5a685978384a17081a97198319031b193b783978391838173807387a185a19830a983857384738173807387a175a1a471a371a271)) = box27686_7_gram986_run0 := by decide +kernel

private def box27686_7_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram986_run0.bind (run row27686Orientation.signs 19 0x6072b19776536472b78192a063204297b1976072b781a27192a084904390b1832173765387a1))).map Grid.toRows)
private def box27686_7_gram986_run32 : Option (Grid 12) := box27686_7_gram986_run32Rows.map Grid.ofRows
private theorem box27686_7_gram986_run32_eq : (box27686_7_gram986_run0.bind (run row27686Orientation.signs 19 0x6072b19776536472b78192a063204297b1976072b781a27192a084904390b1832173765387a1)) = box27686_7_gram986_run32 := by decide +kernel

private theorem box27686_7_gram986_run : box27686_7_gram985_left.bind (run row27686Orientation.signs 51 0x6072b19776536472b78192a063204297b1976072b781a27192a084904390b1832173765387a1a081408132706320b39861a5a685978384a17081a97198319031b193b783978391838173807387a185a19830a983857384738173807387a175a1a471a371a271) = box27686_7_gram986_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x6072b19776536472b78192a063204297b1976072b781a27192a084904390b1832173765387a1a081408132706320b39861a5a685978384a17081a97198319031b193b783978391838173807387a185a19830a983857384738173807387a175a1a471a371a271 box27686_7_gram986_run0_eq (box27686_7_gram986_run32_eq)

private def box27686_7_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram986_run32 0 0 1 7 (-26269004812579) false).map Grid.toRows)
private def box27686_7_gram986_left : Option (Grid 12) := box27686_7_gram986_leftRows.map Grid.ofRows
private theorem box27686_7_gram986_left_eq : splitChild? row27686Orientation.signs box27686_7_gram986_run32 0 0 1 7 (-26269004812579) false = box27686_7_gram986_left := by decide +kernel

private def box27686_7_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram986_run32 0 0 1 7 (-26269004812579) true).map Grid.toRows)
private def box27686_7_gram986_right : Option (Grid 12) := box27686_7_gram986_rightRows.map Grid.ofRows
private theorem box27686_7_gram986_right_eq : splitChild? row27686Orientation.signs box27686_7_gram986_run32 0 0 1 7 (-26269004812579) true = box27686_7_gram986_right := by decide +kernel

private def box27686_7_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram986_left.bind (run row27686Orientation.signs 21 0x819491749783817387a198718471974187418490984091748174978391838173807387a184a1a4718731))).map Grid.toRows)
private def box27686_7_gram987_run0 : Option (Grid 12) := box27686_7_gram987_run0Rows.map Grid.ofRows
private theorem box27686_7_gram987_run0_eq : (box27686_7_gram986_left.bind (run row27686Orientation.signs 21 0x819491749783817387a198718471974187418490984091748174978391838173807387a184a1a4718731)) = box27686_7_gram987_run0 := by decide +kernel

private theorem box27686_7_gram987_run : box27686_7_gram986_left.bind (run row27686Orientation.signs 21 0x819491749783817387a198718471974187418490984091748174978391838173807387a184a1a4718731) = box27686_7_gram987_run0 :=
  box27686_7_gram987_run0_eq

def box27686_7_gram987 : Tree 12 := .close 21 0x819491749783817387a198718471974187418490984091748174978391838173807387a184a1a4718731
private theorem box27686_7_gram987_checked : box27686_7_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram986_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram987_run (by decide +kernel)

private def box27686_7_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram986_right.bind (run row27686Orientation.signs 32 0x52a882b652868265856252a1b281a27182712180864086b996b8b297b19782b652736453b79296726072b781408185715471537192a086406320b297b197a98397838273a073807376536453607287a175a184a1b781a971a4715471a371637153714371a2717651973170316320))).map Grid.toRows)
private def box27686_7_gram988_run0 : Option (Grid 12) := box27686_7_gram988_run0Rows.map Grid.ofRows
private theorem box27686_7_gram988_run0_eq : (box27686_7_gram986_right.bind (run row27686Orientation.signs 32 0x52a882b652868265856252a1b281a27182712180864086b996b8b297b19782b652736453b79296726072b781408185715471537192a086406320b297b197a98397838273a073807376536453607287a175a184a1b781a971a4715471a371637153714371a2717651973170316320)) = box27686_7_gram988_run0 := by decide +kernel

private def box27686_7_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram988_run0.bind (run row27686Orientation.signs 23 0x52a882b652868265856252a1b281a27182712180864086b996b8b297b19782b652736453b79296726072b7814081))).map Grid.toRows)
private def box27686_7_gram988_run32 : Option (Grid 12) := box27686_7_gram988_run32Rows.map Grid.ofRows
private theorem box27686_7_gram988_run32_eq : (box27686_7_gram988_run0.bind (run row27686Orientation.signs 23 0x52a882b652868265856252a1b281a27182712180864086b996b8b297b19782b652736453b79296726072b7814081)) = box27686_7_gram988_run32 := by decide +kernel

private theorem box27686_7_gram988_run : box27686_7_gram986_right.bind (run row27686Orientation.signs 55 0x52a882b652868265856252a1b281a27182712180864086b996b8b297b19782b652736453b79296726072b781408185715471537192a086406320b297b197a98397838273a073807376536453607287a175a184a1b781a971a4715471a371637153714371a2717651973170316320) = box27686_7_gram988_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52a882b652868265856252a1b281a27182712180864086b996b8b297b19782b652736453b79296726072b781408185715471537192a086406320b297b197a98397838273a073807376536453607287a175a184a1b781a971a4715471a371637153714371a2717651973170316320 box27686_7_gram988_run0_eq (box27686_7_gram988_run32_eq)

def box27686_7_gram988 : Tree 12 := .close 55 0x52a882b652868265856252a1b281a27182712180864086b996b8b297b19782b652736453b79296726072b781408185715471537192a086406320b297b197a98397838273a073807376536453607287a175a184a1b781a971a4715471a371637153714371a2717651973170316320
private theorem box27686_7_gram988_checked : box27686_7_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram986_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram988_run (by decide +kernel)

def box27686_7_gram986 : Tree 12 := .split 51 0x6072b19776536472b78192a063204297b1976072b781a27192a084904390b1832173765387a1a081408132706320b39861a5a685978384a17081a97198319031b193b783978391838173807387a185a19830a983857384738173807387a175a1a471a371a271 1 7 (-26269004812579) box27686_7_gram987 box27686_7_gram988
private theorem box27686_7_gram986_checked : box27686_7_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram985_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram986_run box27686_7_gram986_left_eq box27686_7_gram986_right_eq box27686_7_gram987_checked box27686_7_gram988_checked

private def box27686_7_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram985_right.bind (run row27686Orientation.signs 15 0x405184909830847350a1a0815471405181738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_7_gram989_run0 : Option (Grid 12) := box27686_7_gram989_run0Rows.map Grid.ofRows
private theorem box27686_7_gram989_run0_eq : (box27686_7_gram985_right.bind (run row27686Orientation.signs 15 0x405184909830847350a1a0815471405181738073507387a175a154a1a471)) = box27686_7_gram989_run0 := by decide +kernel

private theorem box27686_7_gram989_run : box27686_7_gram985_right.bind (run row27686Orientation.signs 15 0x405184909830847350a1a0815471405181738073507387a175a154a1a471) = box27686_7_gram989_run0 :=
  box27686_7_gram989_run0_eq

private def box27686_7_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram989_run0 0 0 1 7 (-26269004812579) false).map Grid.toRows)
private def box27686_7_gram989_left : Option (Grid 12) := box27686_7_gram989_leftRows.map Grid.ofRows
private theorem box27686_7_gram989_left_eq : splitChild? row27686Orientation.signs box27686_7_gram989_run0 0 0 1 7 (-26269004812579) false = box27686_7_gram989_left := by decide +kernel

private def box27686_7_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram989_run0 0 0 1 7 (-26269004812579) true).map Grid.toRows)
private def box27686_7_gram989_right : Option (Grid 12) := box27686_7_gram989_rightRows.map Grid.ofRows
private theorem box27686_7_gram989_right_eq : splitChild? row27686Orientation.signs box27686_7_gram989_run0 0 0 1 7 (-26269004812579) true = box27686_7_gram989_right := by decide +kernel

private def box27686_7_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram989_left.bind (run row27686Orientation.signs 32 0x40636453647263726072637142a07680864086b960a996b861a5a685a97497838073645398439672647287a142a14081857184715471537143719741854192a021a08490a9809840864043a764a5a685a9749783918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a271765187317031))).map Grid.toRows)
private def box27686_7_gram990_run0 : Option (Grid 12) := box27686_7_gram990_run0Rows.map Grid.ofRows
private theorem box27686_7_gram990_run0_eq : (box27686_7_gram989_left.bind (run row27686Orientation.signs 32 0x40636453647263726072637142a07680864086b960a996b861a5a685a97497838073645398439672647287a142a14081857184715471537143719741854192a021a08490a9809840864043a764a5a685a9749783918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a271765187317031)) = box27686_7_gram990_run0 := by decide +kernel

private def box27686_7_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram990_run0.bind (run row27686Orientation.signs 32 0x40636453647263726072637142a07680864086b960a996b861a5a685a97497838073645398439672647287a142a14081857184715471537143719741854192a0))).map Grid.toRows)
private def box27686_7_gram990_run32 : Option (Grid 12) := box27686_7_gram990_run32Rows.map Grid.ofRows
private theorem box27686_7_gram990_run32_eq : (box27686_7_gram990_run0.bind (run row27686Orientation.signs 32 0x40636453647263726072637142a07680864086b960a996b861a5a685a97497838073645398439672647287a142a14081857184715471537143719741854192a0)) = box27686_7_gram990_run32 := by decide +kernel

private theorem box27686_7_gram990_run : box27686_7_gram989_left.bind (run row27686Orientation.signs 64 0x40636453647263726072637142a07680864086b960a996b861a5a685a97497838073645398439672647287a142a14081857184715471537143719741854192a021a08490a9809840864043a764a5a685a9749783918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a271765187317031) = box27686_7_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x40636453647263726072637142a07680864086b960a996b861a5a685a97497838073645398439672647287a142a14081857184715471537143719741854192a021a08490a9809840864043a764a5a685a9749783918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a271765187317031 box27686_7_gram990_run0_eq (box27686_7_gram990_run32_eq)

def box27686_7_gram990 : Tree 12 := .close 64 0x40636453647263726072637142a07680864086b960a996b861a5a685a97497838073645398439672647287a142a14081857184715471537143719741854192a021a08490a9809840864043a764a5a685a9749783918385738173a07380736453607287a175a184a154a18571a4715471a371637153714371a271765187317031
private theorem box27686_7_gram990_checked : box27686_7_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram990_run (by decide +kernel)

private def box27686_7_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram989_right.bind (run row27686Orientation.signs 32 0x96b8a271954192a0864021a7978364726072a971a2714051983176536453914350a14390984063204273817321738073a072607287a184a154715371a27176514051973150313270a9838173a07375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_7_gram991_run0 : Option (Grid 12) := box27686_7_gram991_run0Rows.map Grid.ofRows
private theorem box27686_7_gram991_run0_eq : (box27686_7_gram989_right.bind (run row27686Orientation.signs 32 0x96b8a271954192a0864021a7978364726072a971a2714051983176536453914350a14390984063204273817321738073a072607287a184a154715371a27176514051973150313270a9838173a07375a1a4715471a3716371537143717031)) = box27686_7_gram991_run0 := by decide +kernel

private def box27686_7_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram991_run0.bind (run row27686Orientation.signs 15 0x96b8a271954192a0864021a7978364726072a971a2714051983176536453))).map Grid.toRows)
private def box27686_7_gram991_run32 : Option (Grid 12) := box27686_7_gram991_run32Rows.map Grid.ofRows
private theorem box27686_7_gram991_run32_eq : (box27686_7_gram991_run0.bind (run row27686Orientation.signs 15 0x96b8a271954192a0864021a7978364726072a971a2714051983176536453)) = box27686_7_gram991_run32 := by decide +kernel

private theorem box27686_7_gram991_run : box27686_7_gram989_right.bind (run row27686Orientation.signs 47 0x96b8a271954192a0864021a7978364726072a971a2714051983176536453914350a14390984063204273817321738073a072607287a184a154715371a27176514051973150313270a9838173a07375a1a4715471a3716371537143717031) = box27686_7_gram991_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b8a271954192a0864021a7978364726072a971a2714051983176536453914350a14390984063204273817321738073a072607287a184a154715371a27176514051973150313270a9838173a07375a1a4715471a3716371537143717031 box27686_7_gram991_run0_eq (box27686_7_gram991_run32_eq)

private def box27686_7_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram991_run32 0 0 3 7 (114793974955144) false).map Grid.toRows)
private def box27686_7_gram991_left : Option (Grid 12) := box27686_7_gram991_leftRows.map Grid.ofRows
private theorem box27686_7_gram991_left_eq : splitChild? row27686Orientation.signs box27686_7_gram991_run32 0 0 3 7 (114793974955144) false = box27686_7_gram991_left := by decide +kernel

private def box27686_7_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram991_run32 0 0 3 7 (114793974955144) true).map Grid.toRows)
private def box27686_7_gram991_right : Option (Grid 12) := box27686_7_gram991_rightRows.map Grid.ofRows
private theorem box27686_7_gram991_right_eq : splitChild? row27686Orientation.signs box27686_7_gram991_run32 0 0 3 7 (114793974955144) true = box27686_7_gram991_right := by decide +kernel

private def box27686_7_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram991_left.bind (run row27686Orientation.signs 32 0x40636453647263726072763263717680637086b960a996b861a5a685a9749783857342738073975376929672607287a185719541983192a03270864032a7a974a983978391838173a0738073975376536453a0726072a37153717031))).map Grid.toRows)
private def box27686_7_gram992_run0 : Option (Grid 12) := box27686_7_gram992_run0Rows.map Grid.ofRows
private theorem box27686_7_gram992_run0_eq : (box27686_7_gram991_left.bind (run row27686Orientation.signs 32 0x40636453647263726072763263717680637086b960a996b861a5a685a9749783857342738073975376929672607287a185719541983192a03270864032a7a974a983978391838173a0738073975376536453a0726072a37153717031)) = box27686_7_gram992_run0 := by decide +kernel

private def box27686_7_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram992_run0.bind (run row27686Orientation.signs 14 0x40636453647263726072763263717680637086b960a996b861a5a685))).map Grid.toRows)
private def box27686_7_gram992_run32 : Option (Grid 12) := box27686_7_gram992_run32Rows.map Grid.ofRows
private theorem box27686_7_gram992_run32_eq : (box27686_7_gram992_run0.bind (run row27686Orientation.signs 14 0x40636453647263726072763263717680637086b960a996b861a5a685)) = box27686_7_gram992_run32 := by decide +kernel

private theorem box27686_7_gram992_run : box27686_7_gram991_left.bind (run row27686Orientation.signs 46 0x40636453647263726072763263717680637086b960a996b861a5a685a9749783857342738073975376929672607287a185719541983192a03270864032a7a974a983978391838173a0738073975376536453a0726072a37153717031) = box27686_7_gram992_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x40636453647263726072763263717680637086b960a996b861a5a685a9749783857342738073975376929672607287a185719541983192a03270864032a7a974a983978391838173a0738073975376536453a0726072a37153717031 box27686_7_gram992_run0_eq (box27686_7_gram992_run32_eq)

def box27686_7_gram992 : Tree 12 := .close 46 0x40636453647263726072763263717680637086b960a996b861a5a685a9749783857342738073975376929672607287a185719541983192a03270864032a7a974a983978391838173a0738073975376536453a0726072a37153717031
private theorem box27686_7_gram992_checked : box27686_7_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram991_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram992_run (by decide +kernel)

private def box27686_7_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram991_right.bind (run row27686Orientation.signs 30 0x86b996b898b6867585737692967287a1857198319731923192a0213086b932a7a98391838173a07390439672a072a971a37153714371973170313270))).map Grid.toRows)
private def box27686_7_gram993_run0 : Option (Grid 12) := box27686_7_gram993_run0Rows.map Grid.ofRows
private theorem box27686_7_gram993_run0_eq : (box27686_7_gram991_right.bind (run row27686Orientation.signs 30 0x86b996b898b6867585737692967287a1857198319731923192a0213086b932a7a98391838173a07390439672a072a971a37153714371973170313270)) = box27686_7_gram993_run0 := by decide +kernel

private theorem box27686_7_gram993_run : box27686_7_gram991_right.bind (run row27686Orientation.signs 30 0x86b996b898b6867585737692967287a1857198319731923192a0213086b932a7a98391838173a07390439672a072a971a37153714371973170313270) = box27686_7_gram993_run0 :=
  box27686_7_gram993_run0_eq

def box27686_7_gram993 : Tree 12 := .close 30 0x86b996b898b6867585737692967287a1857198319731923192a0213086b932a7a98391838173a07390439672a072a971a37153714371973170313270
private theorem box27686_7_gram993_checked : box27686_7_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram991_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram993_run (by decide +kernel)

def box27686_7_gram991 : Tree 12 := .split 47 0x96b8a271954192a0864021a7978364726072a971a2714051983176536453914350a14390984063204273817321738073a072607287a184a154715371a27176514051973150313270a9838173a07375a1a4715471a3716371537143717031 3 7 (114793974955144) box27686_7_gram992 box27686_7_gram993
private theorem box27686_7_gram991_checked : box27686_7_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram989_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram991_run box27686_7_gram991_left_eq box27686_7_gram991_right_eq box27686_7_gram992_checked box27686_7_gram993_checked

def box27686_7_gram989 : Tree 12 := .split 15 0x405184909830847350a1a0815471405181738073507387a175a154a1a471 1 7 (-26269004812579) box27686_7_gram990 box27686_7_gram991
private theorem box27686_7_gram989_checked : box27686_7_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram985_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram989_run box27686_7_gram989_left_eq box27686_7_gram989_right_eq box27686_7_gram990_checked box27686_7_gram991_checked

def box27686_7_gram985 : Tree 12 := .split 6 0x217332706320607270313270 1 10 (76084880933173) box27686_7_gram986 box27686_7_gram989
private theorem box27686_7_gram985_checked : box27686_7_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram984_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram985_run box27686_7_gram985_left_eq box27686_7_gram985_right_eq box27686_7_gram986_checked box27686_7_gram989_checked

private def box27686_7_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram984_right.bind (run row27686Orientation.signs 32 0xb781b197b781b197b78192a06320a98021803270b1838273a0817081a971a27198319731903121803270b398b1979783918382738173807387a170819831b0a882a7a983b78391838173807398716371973187317031))).map Grid.toRows)
private def box27686_7_gram994_run0 : Option (Grid 12) := box27686_7_gram994_run0Rows.map Grid.ofRows
private theorem box27686_7_gram994_run0_eq : (box27686_7_gram984_right.bind (run row27686Orientation.signs 32 0xb781b197b781b197b78192a06320a98021803270b1838273a0817081a971a27198319731903121803270b398b1979783918382738173807387a170819831b0a882a7a983b78391838173807398716371973187317031)) = box27686_7_gram994_run0 := by decide +kernel

private def box27686_7_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram994_run0.bind (run row27686Orientation.signs 11 0xb781b197b781b197b78192a06320a98021803270b183))).map Grid.toRows)
private def box27686_7_gram994_run32 : Option (Grid 12) := box27686_7_gram994_run32Rows.map Grid.ofRows
private theorem box27686_7_gram994_run32_eq : (box27686_7_gram994_run0.bind (run row27686Orientation.signs 11 0xb781b197b781b197b78192a06320a98021803270b183)) = box27686_7_gram994_run32 := by decide +kernel

private theorem box27686_7_gram994_run : box27686_7_gram984_right.bind (run row27686Orientation.signs 43 0xb781b197b781b197b78192a06320a98021803270b1838273a0817081a971a27198319731903121803270b398b1979783918382738173807387a170819831b0a882a7a983b78391838173807398716371973187317031) = box27686_7_gram994_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb781b197b781b197b78192a06320a98021803270b1838273a0817081a971a27198319731903121803270b398b1979783918382738173807387a170819831b0a882a7a983b78391838173807398716371973187317031 box27686_7_gram994_run0_eq (box27686_7_gram994_run32_eq)

private def box27686_7_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram994_run32 0 0 1 10 (76084880933173) false).map Grid.toRows)
private def box27686_7_gram994_left : Option (Grid 12) := box27686_7_gram994_leftRows.map Grid.ofRows
private theorem box27686_7_gram994_left_eq : splitChild? row27686Orientation.signs box27686_7_gram994_run32 0 0 1 10 (76084880933173) false = box27686_7_gram994_left := by decide +kernel

private def box27686_7_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram994_run32 0 0 1 10 (76084880933173) true).map Grid.toRows)
private def box27686_7_gram994_right : Option (Grid 12) := box27686_7_gram994_rightRows.map Grid.ofRows
private theorem box27686_7_gram994_right_eq : splitChild? row27686Orientation.signs box27686_7_gram994_run32 0 0 1 10 (76084880933173) true = box27686_7_gram994_right := by decide +kernel

private def box27686_7_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram994_left.bind (run row27686Orientation.signs 16 0x90b8b072b781b2818271983180312180b297b1979783918371838173807387a1))).map Grid.toRows)
private def box27686_7_gram995_run0 : Option (Grid 12) := box27686_7_gram995_run0Rows.map Grid.ofRows
private theorem box27686_7_gram995_run0_eq : (box27686_7_gram994_left.bind (run row27686Orientation.signs 16 0x90b8b072b781b2818271983180312180b297b1979783918371838173807387a1)) = box27686_7_gram995_run0 := by decide +kernel

private theorem box27686_7_gram995_run : box27686_7_gram994_left.bind (run row27686Orientation.signs 16 0x90b8b072b781b2818271983180312180b297b1979783918371838173807387a1) = box27686_7_gram995_run0 :=
  box27686_7_gram995_run0_eq

def box27686_7_gram995 : Tree 12 := .close 16 0x90b8b072b781b2818271983180312180b297b1979783918371838173807387a1
private theorem box27686_7_gram995_checked : box27686_7_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram995_run (by decide +kernel)

private def box27686_7_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram994_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1b781a08170814081a9715371a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490))).map Grid.toRows)
private def box27686_7_gram996_run0 : Option (Grid 12) := box27686_7_gram996_run0Rows.map Grid.ofRows
private theorem box27686_7_gram996_run0_eq : (box27686_7_gram994_right.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1b781a08170814081a9715371a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490)) = box27686_7_gram996_run0 := by decide +kernel

private def box27686_7_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram996_run0.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1))).map Grid.toRows)
private def box27686_7_gram996_run32 : Option (Grid 12) := box27686_7_gram996_run32Rows.map Grid.ofRows
private theorem box27686_7_gram996_run32_eq : (box27686_7_gram996_run0.bind (run row27686Orientation.signs 32 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1)) = box27686_7_gram996_run32 := by decide +kernel

private def box27686_7_gram996_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram996_run32.bind (run row27686Orientation.signs 5 0x60b8b098609896b798b6))).map Grid.toRows)
private def box27686_7_gram996_run64 : Option (Grid 12) := box27686_7_gram996_run64Rows.map Grid.ofRows
private theorem box27686_7_gram996_run64_eq : (box27686_7_gram996_run32.bind (run row27686Orientation.signs 5 0x60b8b098609896b798b6)) = box27686_7_gram996_run64 := by decide +kernel

private theorem box27686_7_gram996_run : box27686_7_gram994_right.bind (run row27686Orientation.signs 69 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1b781a08170814081a9715371a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490) = box27686_7_gram996_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1b781a08170814081a9715371a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490 box27686_7_gram996_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1 box27686_7_gram996_run32_eq (box27686_7_gram996_run64_eq))

def box27686_7_gram996 : Tree 12 := .close 69 0x60b8b098609896b798b697b686738073b792769296726372b0726072b781b281637182719831973192a0a9803270864086b976b9b1979783918381736453b79276929672607287a184a1b781a08170814081a9715371a271765198319731903192a0a980213043a732a7b297b197978391838173807387a175a184a154a1a081a971a471a371a2718490
private theorem box27686_7_gram996_checked : box27686_7_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram996_run (by decide +kernel)

def box27686_7_gram994 : Tree 12 := .split 43 0xb781b197b781b197b78192a06320a98021803270b1838273a0817081a971a27198319731903121803270b398b1979783918382738173807387a170819831b0a882a7a983b78391838173807398716371973187317031 1 10 (76084880933173) box27686_7_gram995 box27686_7_gram996
private theorem box27686_7_gram994_checked : box27686_7_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram984_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram994_run box27686_7_gram994_left_eq box27686_7_gram994_right_eq box27686_7_gram995_checked box27686_7_gram996_checked

def box27686_7_gram984 : Tree 12 := .split 8 0x92309143a081a273a073a37143717031 3 7 (120825418409217) box27686_7_gram985 box27686_7_gram994
private theorem box27686_7_gram984_checked : box27686_7_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram982_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram984_run box27686_7_gram984_left_eq box27686_7_gram984_right_eq box27686_7_gram985_checked box27686_7_gram994_checked

def box27686_7_gram982 : Tree 12 := .split 10 0x8490918098308173807387a170818173807387a1 1 7 (-35171649525197) box27686_7_gram983 box27686_7_gram984
theorem box27686_7_gram982_checked : box27686_7_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram981_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram982_run box27686_7_gram982_left_eq box27686_7_gram982_right_eq box27686_7_gram983_checked box27686_7_gram984_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
