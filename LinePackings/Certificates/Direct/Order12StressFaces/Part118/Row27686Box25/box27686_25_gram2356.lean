module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram2356_run : box27686_25_gram2292_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2292_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2292_right

private def box27686_25_gram2356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2292_right 0 0 1 7 (-79219120830613) false).map Grid.toRows)
private def box27686_25_gram2356_left : Option (Grid 12) := box27686_25_gram2356_leftRows.map Grid.ofRows
private theorem box27686_25_gram2356_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2292_right 0 0 1 7 (-79219120830613) false = box27686_25_gram2356_left := by decide +kernel

private def box27686_25_gram2356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2292_right 0 0 1 7 (-79219120830613) true).map Grid.toRows)
private def box27686_25_gram2356_right : Option (Grid 12) := box27686_25_gram2356_rightRows.map Grid.ofRows
private theorem box27686_25_gram2356_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2292_right 0 0 1 7 (-79219120830613) true = box27686_25_gram2356_right := by decide +kernel

private def box27686_25_gram2357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2356_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_25_gram2357_run0 : Option (Grid 12) := box27686_25_gram2357_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2357_run0_eq : (box27686_25_gram2356_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_25_gram2357_run0 := by decide +kernel

private theorem box27686_25_gram2357_run : box27686_25_gram2356_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_25_gram2357_run0 :=
  box27686_25_gram2357_run0_eq

def box27686_25_gram2357 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_25_gram2357_checked : box27686_25_gram2357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2356_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2357_run (by decide +kernel)

private theorem box27686_25_gram2358_run : box27686_25_gram2356_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2356_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2356_right

private def box27686_25_gram2358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2356_right 0 0 3 7 (161364014870394) false).map Grid.toRows)
private def box27686_25_gram2358_left : Option (Grid 12) := box27686_25_gram2358_leftRows.map Grid.ofRows
private theorem box27686_25_gram2358_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2356_right 0 0 3 7 (161364014870394) false = box27686_25_gram2358_left := by decide +kernel

private def box27686_25_gram2358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2356_right 0 0 3 7 (161364014870394) true).map Grid.toRows)
private def box27686_25_gram2358_right : Option (Grid 12) := box27686_25_gram2358_rightRows.map Grid.ofRows
private theorem box27686_25_gram2358_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2356_right 0 0 3 7 (161364014870394) true = box27686_25_gram2358_right := by decide +kernel

private theorem box27686_25_gram2359_run : box27686_25_gram2358_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2358_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2358_left

private def box27686_25_gram2359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2358_left 0 0 1 10 (163226658534249) false).map Grid.toRows)
private def box27686_25_gram2359_left : Option (Grid 12) := box27686_25_gram2359_leftRows.map Grid.ofRows
private theorem box27686_25_gram2359_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2358_left 0 0 1 10 (163226658534249) false = box27686_25_gram2359_left := by decide +kernel

private def box27686_25_gram2359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2358_left 0 0 1 10 (163226658534249) true).map Grid.toRows)
private def box27686_25_gram2359_right : Option (Grid 12) := box27686_25_gram2359_rightRows.map Grid.ofRows
private theorem box27686_25_gram2359_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2358_left 0 0 1 10 (163226658534249) true = box27686_25_gram2359_right := by decide +kernel

private theorem box27686_25_gram2360_run : box27686_25_gram2359_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2359_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2359_left

private def box27686_25_gram2360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2359_left 0 0 1 7 (-53177052590846) false).map Grid.toRows)
private def box27686_25_gram2360_left : Option (Grid 12) := box27686_25_gram2360_leftRows.map Grid.ofRows
private theorem box27686_25_gram2360_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2359_left 0 0 1 7 (-53177052590846) false = box27686_25_gram2360_left := by decide +kernel

private def box27686_25_gram2360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2359_left 0 0 1 7 (-53177052590846) true).map Grid.toRows)
private def box27686_25_gram2360_right : Option (Grid 12) := box27686_25_gram2360_rightRows.map Grid.ofRows
private theorem box27686_25_gram2360_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2359_left 0 0 1 7 (-53177052590846) true = box27686_25_gram2360_right := by decide +kernel

private def box27686_25_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2360_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_25_gram2361_run0 : Option (Grid 12) := box27686_25_gram2361_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2361_run0_eq : (box27686_25_gram2360_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_25_gram2361_run0 := by decide +kernel

private theorem box27686_25_gram2361_run : box27686_25_gram2360_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_25_gram2361_run0 :=
  box27686_25_gram2361_run0_eq

def box27686_25_gram2361 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_25_gram2361_checked : box27686_25_gram2361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2360_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2361_run (by decide +kernel)

private def box27686_25_gram2362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2360_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_25_gram2362_run0 : Option (Grid 12) := box27686_25_gram2362_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2362_run0_eq : (box27686_25_gram2360_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_25_gram2362_run0 := by decide +kernel

private theorem box27686_25_gram2362_run : box27686_25_gram2360_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_25_gram2362_run0 :=
  box27686_25_gram2362_run0_eq

private def box27686_25_gram2362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2362_run0 0 0 3 7 (137750747341271) false).map Grid.toRows)
private def box27686_25_gram2362_left : Option (Grid 12) := box27686_25_gram2362_leftRows.map Grid.ofRows
private theorem box27686_25_gram2362_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2362_run0 0 0 3 7 (137750747341271) false = box27686_25_gram2362_left := by decide +kernel

private def box27686_25_gram2362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2362_run0 0 0 3 7 (137750747341271) true).map Grid.toRows)
private def box27686_25_gram2362_right : Option (Grid 12) := box27686_25_gram2362_rightRows.map Grid.ofRows
private theorem box27686_25_gram2362_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2362_run0 0 0 3 7 (137750747341271) true = box27686_25_gram2362_right := by decide +kernel

private def box27686_25_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2362_left.bind (run row27686Orientation.signs 7 0x321021303210213032a7a273a371))).map Grid.toRows)
private def box27686_25_gram2363_run0 : Option (Grid 12) := box27686_25_gram2363_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2363_run0_eq : (box27686_25_gram2362_left.bind (run row27686Orientation.signs 7 0x321021303210213032a7a273a371)) = box27686_25_gram2363_run0 := by decide +kernel

private theorem box27686_25_gram2363_run : box27686_25_gram2362_left.bind (run row27686Orientation.signs 7 0x321021303210213032a7a273a371) = box27686_25_gram2363_run0 :=
  box27686_25_gram2363_run0_eq

private def box27686_25_gram2363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2363_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram2363_left : Option (Grid 12) := box27686_25_gram2363_leftRows.map Grid.ofRows
private theorem box27686_25_gram2363_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2363_run0 0 0 1 10 (140544712837054) false = box27686_25_gram2363_left := by decide +kernel

private def box27686_25_gram2363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2363_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram2363_right : Option (Grid 12) := box27686_25_gram2363_rightRows.map Grid.ofRows
private theorem box27686_25_gram2363_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2363_run0 0 0 1 10 (140544712837054) true = box27686_25_gram2363_right := by decide +kernel

private theorem box27686_25_gram2364_run : box27686_25_gram2363_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2363_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2363_left

private def box27686_25_gram2364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2363_left 0 0 1 7 (-40156018470962) false).map Grid.toRows)
private def box27686_25_gram2364_left : Option (Grid 12) := box27686_25_gram2364_leftRows.map Grid.ofRows
private theorem box27686_25_gram2364_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2363_left 0 0 1 7 (-40156018470962) false = box27686_25_gram2364_left := by decide +kernel

private def box27686_25_gram2364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2363_left 0 0 1 7 (-40156018470962) true).map Grid.toRows)
private def box27686_25_gram2364_right : Option (Grid 12) := box27686_25_gram2364_rightRows.map Grid.ofRows
private theorem box27686_25_gram2364_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2363_left 0 0 1 7 (-40156018470962) true = box27686_25_gram2364_right := by decide +kernel

private def box27686_25_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2364_left.bind (run row27686Orientation.signs 3 0x5471504375a1))).map Grid.toRows)
private def box27686_25_gram2365_run0 : Option (Grid 12) := box27686_25_gram2365_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2365_run0_eq : (box27686_25_gram2364_left.bind (run row27686Orientation.signs 3 0x5471504375a1)) = box27686_25_gram2365_run0 := by decide +kernel

private theorem box27686_25_gram2365_run : box27686_25_gram2364_left.bind (run row27686Orientation.signs 3 0x5471504375a1) = box27686_25_gram2365_run0 :=
  box27686_25_gram2365_run0_eq

private def box27686_25_gram2365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2365_run0 0 0 3 7 (125944113576710) false).map Grid.toRows)
private def box27686_25_gram2365_left : Option (Grid 12) := box27686_25_gram2365_leftRows.map Grid.ofRows
private theorem box27686_25_gram2365_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2365_run0 0 0 3 7 (125944113576710) false = box27686_25_gram2365_left := by decide +kernel

private def box27686_25_gram2365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2365_run0 0 0 3 7 (125944113576710) true).map Grid.toRows)
private def box27686_25_gram2365_right : Option (Grid 12) := box27686_25_gram2365_rightRows.map Grid.ofRows
private theorem box27686_25_gram2365_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2365_run0 0 0 3 7 (125944113576710) true = box27686_25_gram2365_right := by decide +kernel

private def box27686_25_gram2366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2365_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a6212130321061a5a6212130321061a5a62161a5a6216152a27152715231213032104051973150318230213032a780739143a371537143717031))).map Grid.toRows)
private def box27686_25_gram2366_run0 : Option (Grid 12) := box27686_25_gram2366_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2366_run0_eq : (box27686_25_gram2365_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a6212130321061a5a6212130321061a5a62161a5a6216152a27152715231213032104051973150318230213032a780739143a371537143717031)) = box27686_25_gram2366_run0 := by decide +kernel

private def box27686_25_gram2366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2366_run0.bind (run row27686Orientation.signs 4 0x61a5a671762161a5))).map Grid.toRows)
private def box27686_25_gram2366_run32 : Option (Grid 12) := box27686_25_gram2366_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2366_run32_eq : (box27686_25_gram2366_run0.bind (run row27686Orientation.signs 4 0x61a5a671762161a5)) = box27686_25_gram2366_run32 := by decide +kernel

private theorem box27686_25_gram2366_run : box27686_25_gram2365_left.bind (run row27686Orientation.signs 36 0x61a5a671762161a5a671762161a5a6212130321061a5a6212130321061a5a62161a5a6216152a27152715231213032104051973150318230213032a780739143a371537143717031) = box27686_25_gram2366_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a671762161a5a671762161a5a6212130321061a5a6212130321061a5a62161a5a6216152a27152715231213032104051973150318230213032a780739143a371537143717031 box27686_25_gram2366_run0_eq (box27686_25_gram2366_run32_eq)

private def box27686_25_gram2366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2366_run32 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2366_left : Option (Grid 12) := box27686_25_gram2366_leftRows.map Grid.ofRows
private theorem box27686_25_gram2366_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2366_run32 0 0 1 10 (129203739988456) false = box27686_25_gram2366_left := by decide +kernel

private def box27686_25_gram2366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2366_run32 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2366_right : Option (Grid 12) := box27686_25_gram2366_rightRows.map Grid.ofRows
private theorem box27686_25_gram2366_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2366_run32 0 0 1 10 (129203739988456) true = box27686_25_gram2366_right := by decide +kernel

private def box27686_25_gram2367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2366_left.bind (run row27686Orientation.signs 26 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a0517621))).map Grid.toRows)
private def box27686_25_gram2367_run0 : Option (Grid 12) := box27686_25_gram2367_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2367_run0_eq : (box27686_25_gram2366_left.bind (run row27686Orientation.signs 26 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a0517621)) = box27686_25_gram2367_run0 := by decide +kernel

private theorem box27686_25_gram2367_run : box27686_25_gram2366_left.bind (run row27686Orientation.signs 26 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a0517621) = box27686_25_gram2367_run0 :=
  box27686_25_gram2367_run0_eq

def box27686_25_gram2367 : Tree 12 := .close 26 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a0517621
private theorem box27686_25_gram2367_checked : box27686_25_gram2367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2366_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2367_run (by decide +kernel)

private def box27686_25_gram2368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2366_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_25_gram2368_run0 : Option (Grid 12) := box27686_25_gram2368_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2368_run0_eq : (box27686_25_gram2366_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_25_gram2368_run0 := by decide +kernel

private theorem box27686_25_gram2368_run : box27686_25_gram2366_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_25_gram2368_run0 :=
  box27686_25_gram2368_run0_eq

def box27686_25_gram2368 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_25_gram2368_checked : box27686_25_gram2368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2366_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2368_run (by decide +kernel)

def box27686_25_gram2366 : Tree 12 := .split 36 0x61a5a671762161a5a671762161a5a6212130321061a5a6212130321061a5a62161a5a6216152a27152715231213032104051973150318230213032a780739143a371537143717031 1 10 (129203739988456) box27686_25_gram2367 box27686_25_gram2368
private theorem box27686_25_gram2366_checked : box27686_25_gram2366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2365_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2366_run box27686_25_gram2366_left_eq box27686_25_gram2366_right_eq box27686_25_gram2367_checked box27686_25_gram2368_checked

private def box27686_25_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2365_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_25_gram2369_run0 : Option (Grid 12) := box27686_25_gram2369_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2369_run0_eq : (box27686_25_gram2365_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_25_gram2369_run0 := by decide +kernel

private theorem box27686_25_gram2369_run : box27686_25_gram2365_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_25_gram2369_run0 :=
  box27686_25_gram2369_run0_eq

def box27686_25_gram2369 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_25_gram2369_checked : box27686_25_gram2369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2365_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2369_run (by decide +kernel)

def box27686_25_gram2365 : Tree 12 := .split 3 0x5471504375a1 3 7 (125944113576710) box27686_25_gram2366 box27686_25_gram2369
private theorem box27686_25_gram2365_checked : box27686_25_gram2365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2364_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2365_run box27686_25_gram2365_left_eq box27686_25_gram2365_right_eq box27686_25_gram2366_checked box27686_25_gram2369_checked

private def box27686_25_gram2370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2364_right.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_25_gram2370_run0 : Option (Grid 12) := box27686_25_gram2370_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2370_run0_eq : (box27686_25_gram2364_right.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_25_gram2370_run0 := by decide +kernel

private theorem box27686_25_gram2370_run : box27686_25_gram2364_right.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371) = box27686_25_gram2370_run0 :=
  box27686_25_gram2370_run0_eq

def box27686_25_gram2370 : Tree 12 := .close 12 0x321032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_25_gram2370_checked : box27686_25_gram2370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2364_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2370_run (by decide +kernel)

def box27686_25_gram2364 : Tree 12 := .split 0 0x0 1 7 (-40156018470962) box27686_25_gram2365 box27686_25_gram2370
private theorem box27686_25_gram2364_checked : box27686_25_gram2364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2363_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2364_run box27686_25_gram2364_left_eq box27686_25_gram2364_right_eq box27686_25_gram2365_checked box27686_25_gram2370_checked

private def box27686_25_gram2371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2363_right.bind (run row27686Orientation.signs 27 0xa372a2515231a3212130321032a721a7a271a3212130321032a7a271a35153212130321032a75271a3515341213032a775a154a1a351))).map Grid.toRows)
private def box27686_25_gram2371_run0 : Option (Grid 12) := box27686_25_gram2371_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2371_run0_eq : (box27686_25_gram2363_right.bind (run row27686Orientation.signs 27 0xa372a2515231a3212130321032a721a7a271a3212130321032a7a271a35153212130321032a75271a3515341213032a775a154a1a351)) = box27686_25_gram2371_run0 := by decide +kernel

private theorem box27686_25_gram2371_run : box27686_25_gram2363_right.bind (run row27686Orientation.signs 27 0xa372a2515231a3212130321032a721a7a271a3212130321032a7a271a35153212130321032a75271a3515341213032a775a154a1a351) = box27686_25_gram2371_run0 :=
  box27686_25_gram2371_run0_eq

def box27686_25_gram2371 : Tree 12 := .close 27 0xa372a2515231a3212130321032a721a7a271a3212130321032a7a271a35153212130321032a75271a3515341213032a775a154a1a351
private theorem box27686_25_gram2371_checked : box27686_25_gram2371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2363_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2371_run (by decide +kernel)

def box27686_25_gram2363 : Tree 12 := .split 7 0x321021303210213032a7a273a371 1 10 (140544712837054) box27686_25_gram2364 box27686_25_gram2371
private theorem box27686_25_gram2363_checked : box27686_25_gram2363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2362_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2363_run box27686_25_gram2363_left_eq box27686_25_gram2363_right_eq box27686_25_gram2364_checked box27686_25_gram2371_checked

private def box27686_25_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2362_right.bind (run row27686Orientation.signs 4 0x71a5753171a57531))).map Grid.toRows)
private def box27686_25_gram2372_run0 : Option (Grid 12) := box27686_25_gram2372_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2372_run0_eq : (box27686_25_gram2362_right.bind (run row27686Orientation.signs 4 0x71a5753171a57531)) = box27686_25_gram2372_run0 := by decide +kernel

private theorem box27686_25_gram2372_run : box27686_25_gram2362_right.bind (run row27686Orientation.signs 4 0x71a5753171a57531) = box27686_25_gram2372_run0 :=
  box27686_25_gram2372_run0_eq

def box27686_25_gram2372 : Tree 12 := .close 4 0x71a5753171a57531
private theorem box27686_25_gram2372_checked : box27686_25_gram2372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2362_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2372_run (by decide +kernel)

def box27686_25_gram2362 : Tree 12 := .split 1 0x4371 3 7 (137750747341271) box27686_25_gram2363 box27686_25_gram2372
private theorem box27686_25_gram2362_checked : box27686_25_gram2362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2360_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2362_run box27686_25_gram2362_left_eq box27686_25_gram2362_right_eq box27686_25_gram2363_checked box27686_25_gram2372_checked

def box27686_25_gram2360 : Tree 12 := .split 0 0x0 1 7 (-53177052590846) box27686_25_gram2361 box27686_25_gram2362
private theorem box27686_25_gram2360_checked : box27686_25_gram2360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2359_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2360_run box27686_25_gram2360_left_eq box27686_25_gram2360_right_eq box27686_25_gram2361_checked box27686_25_gram2362_checked

private def box27686_25_gram2373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2359_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_25_gram2373_run0 : Option (Grid 12) := box27686_25_gram2373_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2373_run0_eq : (box27686_25_gram2359_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_25_gram2373_run0 := by decide +kernel

private theorem box27686_25_gram2373_run : box27686_25_gram2359_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_25_gram2373_run0 :=
  box27686_25_gram2373_run0_eq

def box27686_25_gram2373 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_25_gram2373_checked : box27686_25_gram2373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2359_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2373_run (by decide +kernel)

def box27686_25_gram2359 : Tree 12 := .split 0 0x0 1 10 (163226658534249) box27686_25_gram2360 box27686_25_gram2373
private theorem box27686_25_gram2359_checked : box27686_25_gram2359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2358_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2359_run box27686_25_gram2359_left_eq box27686_25_gram2359_right_eq box27686_25_gram2360_checked box27686_25_gram2373_checked

private def box27686_25_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2358_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_25_gram2374_run0 : Option (Grid 12) := box27686_25_gram2374_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2374_run0_eq : (box27686_25_gram2358_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_25_gram2374_run0 := by decide +kernel

private theorem box27686_25_gram2374_run : box27686_25_gram2358_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_25_gram2374_run0 :=
  box27686_25_gram2374_run0_eq

def box27686_25_gram2374 : Tree 12 := .close 1 0x7043
private theorem box27686_25_gram2374_checked : box27686_25_gram2374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2358_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2374_run (by decide +kernel)

def box27686_25_gram2358 : Tree 12 := .split 0 0x0 3 7 (161364014870394) box27686_25_gram2359 box27686_25_gram2374
private theorem box27686_25_gram2358_checked : box27686_25_gram2358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2356_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2358_run box27686_25_gram2358_left_eq box27686_25_gram2358_right_eq box27686_25_gram2359_checked box27686_25_gram2374_checked

def box27686_25_gram2356 : Tree 12 := .split 0 0x0 1 7 (-79219120830613) box27686_25_gram2357 box27686_25_gram2358
theorem box27686_25_gram2356_checked : box27686_25_gram2356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2292_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2356_run box27686_25_gram2356_left_eq box27686_25_gram2356_right_eq box27686_25_gram2357_checked box27686_25_gram2358_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
