module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram470_run : box27686_1_gram454_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram454_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram454_right

private def box27686_1_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram454_right 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram470_left : Option (Grid 12) := box27686_1_gram470_leftRows.map Grid.ofRows
private theorem box27686_1_gram470_left_eq : splitChild? row27686Orientation.signs box27686_1_gram454_right 0 0 3 7 (94865629216979) false = box27686_1_gram470_left := by decide +kernel

private def box27686_1_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram454_right 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram470_right : Option (Grid 12) := box27686_1_gram470_rightRows.map Grid.ofRows
private theorem box27686_1_gram470_right_eq : splitChild? row27686Orientation.signs box27686_1_gram454_right 0 0 3 7 (94865629216979) true = box27686_1_gram470_right := by decide +kernel

private def box27686_1_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram470_left.bind (run row27686Orientation.signs 3 0x327092307031))).map Grid.toRows)
private def box27686_1_gram471_run0 : Option (Grid 12) := box27686_1_gram471_run0Rows.map Grid.ofRows
private theorem box27686_1_gram471_run0_eq : (box27686_1_gram470_left.bind (run row27686Orientation.signs 3 0x327092307031)) = box27686_1_gram471_run0 := by decide +kernel

private theorem box27686_1_gram471_run : box27686_1_gram470_left.bind (run row27686Orientation.signs 3 0x327092307031) = box27686_1_gram471_run0 :=
  box27686_1_gram471_run0_eq

private def box27686_1_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram471_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram471_left : Option (Grid 12) := box27686_1_gram471_leftRows.map Grid.ofRows
private theorem box27686_1_gram471_left_eq : splitChild? row27686Orientation.signs box27686_1_gram471_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram471_left := by decide +kernel

private def box27686_1_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram471_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram471_right : Option (Grid 12) := box27686_1_gram471_rightRows.map Grid.ofRows
private theorem box27686_1_gram471_right_eq : splitChild? row27686Orientation.signs box27686_1_gram471_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram471_right := by decide +kernel

private def box27686_1_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram471_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a1847184909840917481939783527391738073984387a184a1403184a0917484938193a9839783a27391435371437198a0a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031))).map Grid.toRows)
private def box27686_1_gram472_run0 : Option (Grid 12) := box27686_1_gram472_run0Rows.map Grid.ofRows
private theorem box27686_1_gram472_run0_eq : (box27686_1_gram471_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a1847184909840917481939783527391738073984387a184a1403184a0917484938193a9839783a27391435371437198a0a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031)) = box27686_1_gram472_run0 := by decide +kernel

private def box27686_1_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram472_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a18471849098409174819397835273))).map Grid.toRows)
private def box27686_1_gram472_run32 : Option (Grid 12) := box27686_1_gram472_run32Rows.map Grid.ofRows
private theorem box27686_1_gram472_run32_eq : (box27686_1_gram472_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a18471849098409174819397835273)) = box27686_1_gram472_run32 := by decide +kernel

private def box27686_1_gram472_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram472_run32.bind (run row27686Orientation.signs 17 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197))).map Grid.toRows)
private def box27686_1_gram472_run64 : Option (Grid 12) := box27686_1_gram472_run64Rows.map Grid.ofRows
private theorem box27686_1_gram472_run64_eq : (box27686_1_gram472_run32.bind (run row27686Orientation.signs 17 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197)) = box27686_1_gram472_run64 := by decide +kernel

private theorem box27686_1_gram472_run : box27686_1_gram471_left.bind (run row27686Orientation.signs 81 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a1847184909840917481939783527391738073984387a184a1403184a0917484938193a9839783a27391435371437198a0a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031) = box27686_1_gram472_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a1847184909840917481939783527391738073984387a184a1403184a0917484938193a9839783a27391435371437198a0a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031 box27686_1_gram472_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a18471849098409174819397835273 box27686_1_gram472_run32_eq (box27686_1_gram472_run64_eq))

def box27686_1_gram472 : Tree 12 := .close 81 0x52b6b253b562b398b597b29752b6978387a1b78195719731873192a0b597b297b197917481939783b183917387a1b781957187419731903192a084909840b398b794b194b184a9749174819397839173807387a1847184909840917481939783527391738073984387a184a1403184a0917484938193a9839783a27391435371437198a0a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031
private theorem box27686_1_gram472_checked : box27686_1_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram471_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram472_run (by decide +kernel)

private def box27686_1_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram471_right.bind (run row27686Orientation.signs 11 0x21303210607221303210537121303210217375a17031))).map Grid.toRows)
private def box27686_1_gram473_run0 : Option (Grid 12) := box27686_1_gram473_run0Rows.map Grid.ofRows
private theorem box27686_1_gram473_run0_eq : (box27686_1_gram471_right.bind (run row27686Orientation.signs 11 0x21303210607221303210537121303210217375a17031)) = box27686_1_gram473_run0 := by decide +kernel

private theorem box27686_1_gram473_run : box27686_1_gram471_right.bind (run row27686Orientation.signs 11 0x21303210607221303210537121303210217375a17031) = box27686_1_gram473_run0 :=
  box27686_1_gram473_run0_eq

private def box27686_1_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram473_run0 0 0 1 10 (97275425418955) false).map Grid.toRows)
private def box27686_1_gram473_left : Option (Grid 12) := box27686_1_gram473_leftRows.map Grid.ofRows
private theorem box27686_1_gram473_left_eq : splitChild? row27686Orientation.signs box27686_1_gram473_run0 0 0 1 10 (97275425418955) false = box27686_1_gram473_left := by decide +kernel

private def box27686_1_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram473_run0 0 0 1 10 (97275425418955) true).map Grid.toRows)
private def box27686_1_gram473_right : Option (Grid 12) := box27686_1_gram473_rightRows.map Grid.ofRows
private theorem box27686_1_gram473_right_eq : splitChild? row27686Orientation.signs box27686_1_gram473_run0 0 0 1 10 (97275425418955) true = box27686_1_gram473_right := by decide +kernel

private def box27686_1_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram473_left.bind (run row27686Orientation.signs 32 0x63212130321063a86187218661a5a685867561758265a67186718571762161a5857382738173a6537653635287a1632052738173607287a15371765175a1a371))).map Grid.toRows)
private def box27686_1_gram474_run0 : Option (Grid 12) := box27686_1_gram474_run0Rows.map Grid.ofRows
private theorem box27686_1_gram474_run0_eq : (box27686_1_gram473_left.bind (run row27686Orientation.signs 32 0x63212130321063a86187218661a5a685867561758265a67186718571762161a5857382738173a6537653635287a1632052738173607287a15371765175a1a371)) = box27686_1_gram474_run0 := by decide +kernel

private theorem box27686_1_gram474_run : box27686_1_gram473_left.bind (run row27686Orientation.signs 32 0x63212130321063a86187218661a5a685867561758265a67186718571762161a5857382738173a6537653635287a1632052738173607287a15371765175a1a371) = box27686_1_gram474_run0 :=
  box27686_1_gram474_run0_eq

def box27686_1_gram474 : Tree 12 := .close 32 0x63212130321063a86187218661a5a685867561758265a67186718571762161a5857382738173a6537653635287a1632052738173607287a15371765175a1a371
private theorem box27686_1_gram474_checked : box27686_1_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram473_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram474_run (by decide +kernel)

private def box27686_1_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram473_right.bind (run row27686Orientation.signs 32 0x82612130821032102186867561758265857382738173807387a18671854176218490984061a581738073a6537653635287a1632052738173607287a184a153714031849084a743a781738073765387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_1_gram475_run0 : Option (Grid 12) := box27686_1_gram475_run0Rows.map Grid.ofRows
private theorem box27686_1_gram475_run0_eq : (box27686_1_gram473_right.bind (run row27686Orientation.signs 32 0x82612130821032102186867561758265857382738173807387a18671854176218490984061a581738073a6537653635287a1632052738173607287a184a153714031849084a743a781738073765387a175a154a1a471a3716320)) = box27686_1_gram475_run0 := by decide +kernel

private def box27686_1_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram475_run0.bind (run row27686Orientation.signs 13 0x82612130821032102186867561758265857382738173807387a1))).map Grid.toRows)
private def box27686_1_gram475_run32 : Option (Grid 12) := box27686_1_gram475_run32Rows.map Grid.ofRows
private theorem box27686_1_gram475_run32_eq : (box27686_1_gram475_run0.bind (run row27686Orientation.signs 13 0x82612130821032102186867561758265857382738173807387a1)) = box27686_1_gram475_run32 := by decide +kernel

private theorem box27686_1_gram475_run : box27686_1_gram473_right.bind (run row27686Orientation.signs 45 0x82612130821032102186867561758265857382738173807387a18671854176218490984061a581738073a6537653635287a1632052738173607287a184a153714031849084a743a781738073765387a175a154a1a471a3716320) = box27686_1_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x82612130821032102186867561758265857382738173807387a18671854176218490984061a581738073a6537653635287a1632052738173607287a184a153714031849084a743a781738073765387a175a154a1a471a3716320 box27686_1_gram475_run0_eq (box27686_1_gram475_run32_eq)

def box27686_1_gram475 : Tree 12 := .close 45 0x82612130821032102186867561758265857382738173807387a18671854176218490984061a581738073a6537653635287a1632052738173607287a184a153714031849084a743a781738073765387a175a154a1a471a3716320
private theorem box27686_1_gram475_checked : box27686_1_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram473_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram475_run (by decide +kernel)

def box27686_1_gram473 : Tree 12 := .split 11 0x21303210607221303210537121303210217375a17031 1 10 (97275425418955) box27686_1_gram474 box27686_1_gram475
private theorem box27686_1_gram473_checked : box27686_1_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram471_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram473_run box27686_1_gram473_left_eq box27686_1_gram473_right_eq box27686_1_gram474_checked box27686_1_gram475_checked

def box27686_1_gram471 : Tree 12 := .split 3 0x327092307031 1 7 (-26020829667961) box27686_1_gram472 box27686_1_gram473
private theorem box27686_1_gram471_checked : box27686_1_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram470_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram471_run box27686_1_gram471_left_eq box27686_1_gram471_right_eq box27686_1_gram472_checked box27686_1_gram473_checked

private def box27686_1_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram470_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_1_gram476_run0 : Option (Grid 12) := box27686_1_gram476_run0Rows.map Grid.ofRows
private theorem box27686_1_gram476_run0_eq : (box27686_1_gram470_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_1_gram476_run0 := by decide +kernel

private theorem box27686_1_gram476_run : box27686_1_gram470_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_1_gram476_run0 :=
  box27686_1_gram476_run0_eq

private def box27686_1_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram476_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram476_left : Option (Grid 12) := box27686_1_gram476_leftRows.map Grid.ofRows
private theorem box27686_1_gram476_left_eq : splitChild? row27686Orientation.signs box27686_1_gram476_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram476_left := by decide +kernel

private def box27686_1_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram476_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram476_right : Option (Grid 12) := box27686_1_gram476_rightRows.map Grid.ofRows
private theorem box27686_1_gram476_right_eq : splitChild? row27686Orientation.signs box27686_1_gram476_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram476_right := by decide +kernel

private def box27686_1_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram476_left.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471873184a091748193978387a1a2714031917481939783a27321739843914384a15471437184a084903270983084a743a7a0738073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_1_gram477_run0 : Option (Grid 12) := box27686_1_gram477_run0Rows.map Grid.ofRows
private theorem box27686_1_gram477_run0_eq : (box27686_1_gram476_left.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471873184a091748193978387a1a2714031917481939783a27321739843914384a15471437184a084903270983084a743a7a0738073a07287a175a1a471a3717031)) = box27686_1_gram477_run0 := by decide +kernel

private def box27686_1_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram477_run0.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471))).map Grid.toRows)
private def box27686_1_gram477_run32 : Option (Grid 12) := box27686_1_gram477_run32Rows.map Grid.ofRows
private theorem box27686_1_gram477_run32_eq : (box27686_1_gram477_run0.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471)) = box27686_1_gram477_run32 := by decide +kernel

private def box27686_1_gram477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram477_run32.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a1648140818471973187319031))).map Grid.toRows)
private def box27686_1_gram477_run64 : Option (Grid 12) := box27686_1_gram477_run64Rows.map Grid.ofRows
private theorem box27686_1_gram477_run64_eq : (box27686_1_gram477_run32.bind (run row27686Orientation.signs 32 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a1648140818471973187319031)) = box27686_1_gram477_run64 := by decide +kernel

private def box27686_1_gram477_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram477_run64.bind (run row27686Orientation.signs 3 0x7062768086b9))).map Grid.toRows)
private def box27686_1_gram477_run96 : Option (Grid 12) := box27686_1_gram477_run96Rows.map Grid.ofRows
private theorem box27686_1_gram477_run96_eq : (box27686_1_gram477_run64.bind (run row27686Orientation.signs 3 0x7062768086b9)) = box27686_1_gram477_run96 := by decide +kernel

private theorem box27686_1_gram477_run : box27686_1_gram476_left.bind (run row27686Orientation.signs 99 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471873184a091748193978387a1a2714031917481939783a27321739843914384a15471437184a084903270983084a743a7a0738073a07287a175a1a471a3717031) = box27686_1_gram477_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471873184a091748193978387a1a2714031917481939783a27321739843914384a15471437184a084903270983084a743a7a0738073a07287a175a1a471a3717031 box27686_1_gram477_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471 box27686_1_gram477_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a1648140818471973187319031 box27686_1_gram477_run64_eq (box27686_1_gram477_run96_eq)))

def box27686_1_gram477 : Tree 12 := .close 99 0x7062768086b960a996b8a685a9749783807396726072857187418541903192a08490a9809840864086b9917381738073769296726472607287a164814081847197318731903192a042a08490a98098409174819397839183817380737692967287a14081847187419731903192a08490a9809840a97491748193978391738173807387a18471873184a091748193978387a1a2714031917481939783a27321739843914384a15471437184a084903270983084a743a7a0738073a07287a175a1a471a3717031
private theorem box27686_1_gram477_checked : box27686_1_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram477_run (by decide +kernel)

private def box27686_1_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram476_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_1_gram478_run0 : Option (Grid 12) := box27686_1_gram478_run0Rows.map Grid.ofRows
private theorem box27686_1_gram478_run0_eq : (box27686_1_gram476_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_1_gram478_run0 := by decide +kernel

private theorem box27686_1_gram478_run : box27686_1_gram476_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_1_gram478_run0 :=
  box27686_1_gram478_run0_eq

private def box27686_1_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram478_run0 0 0 1 10 (97275425418955) false).map Grid.toRows)
private def box27686_1_gram478_left : Option (Grid 12) := box27686_1_gram478_leftRows.map Grid.ofRows
private theorem box27686_1_gram478_left_eq : splitChild? row27686Orientation.signs box27686_1_gram478_run0 0 0 1 10 (97275425418955) false = box27686_1_gram478_left := by decide +kernel

private def box27686_1_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram478_run0 0 0 1 10 (97275425418955) true).map Grid.toRows)
private def box27686_1_gram478_right : Option (Grid 12) := box27686_1_gram478_rightRows.map Grid.ofRows
private theorem box27686_1_gram478_right_eq : splitChild? row27686Orientation.signs box27686_1_gram478_run0 0 0 1 10 (97275425418955) true = box27686_1_gram478_right := by decide +kernel

private def box27686_1_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram478_left.bind (run row27686Orientation.signs 6 0x765184a787a175a154a1a471))).map Grid.toRows)
private def box27686_1_gram479_run0 : Option (Grid 12) := box27686_1_gram479_run0Rows.map Grid.ofRows
private theorem box27686_1_gram479_run0_eq : (box27686_1_gram478_left.bind (run row27686Orientation.signs 6 0x765184a787a175a154a1a471)) = box27686_1_gram479_run0 := by decide +kernel

private theorem box27686_1_gram479_run : box27686_1_gram478_left.bind (run row27686Orientation.signs 6 0x765184a787a175a154a1a471) = box27686_1_gram479_run0 :=
  box27686_1_gram479_run0_eq

private def box27686_1_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram479_run0 0 0 3 7 (100937389763005) false).map Grid.toRows)
private def box27686_1_gram479_left : Option (Grid 12) := box27686_1_gram479_leftRows.map Grid.ofRows
private theorem box27686_1_gram479_left_eq : splitChild? row27686Orientation.signs box27686_1_gram479_run0 0 0 3 7 (100937389763005) false = box27686_1_gram479_left := by decide +kernel

private def box27686_1_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram479_run0 0 0 3 7 (100937389763005) true).map Grid.toRows)
private def box27686_1_gram479_right : Option (Grid 12) := box27686_1_gram479_rightRows.map Grid.ofRows
private theorem box27686_1_gram479_right_eq : splitChild? row27686Orientation.signs box27686_1_gram479_run0 0 0 3 7 (100937389763005) true = box27686_1_gram479_right := by decide +kernel

private def box27686_1_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram479_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a140515031849032709840632043a752738173807350736072a371537170313270))).map Grid.toRows)
private def box27686_1_gram480_run0 : Option (Grid 12) := box27686_1_gram480_run0Rows.map Grid.ofRows
private theorem box27686_1_gram480_run0_eq : (box27686_1_gram479_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a140515031849032709840632043a752738173807350736072a371537170313270)) = box27686_1_gram480_run0 := by decide +kernel

private def box27686_1_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram480_run0.bind (run row27686Orientation.signs 6 0x98b6967586759783857387a1))).map Grid.toRows)
private def box27686_1_gram480_run32 : Option (Grid 12) := box27686_1_gram480_run32Rows.map Grid.ofRows
private theorem box27686_1_gram480_run32_eq : (box27686_1_gram480_run0.bind (run row27686Orientation.signs 6 0x98b6967586759783857387a1)) = box27686_1_gram480_run32 := by decide +kernel

private theorem box27686_1_gram480_run : box27686_1_gram479_left.bind (run row27686Orientation.signs 38 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a140515031849032709840632043a752738173807350736072a371537170313270) = box27686_1_gram480_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a140515031849032709840632043a752738173807350736072a371537170313270 box27686_1_gram480_run0_eq (box27686_1_gram480_run32_eq)

def box27686_1_gram480 : Tree 12 := .close 38 0x98b6967586759783857387a195417621984096b886a561a58573817321738073a65376539143635287a184a140515031849032709840632043a752738173807350736072a371537170313270
private theorem box27686_1_gram480_checked : box27686_1_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram480_run (by decide +kernel)

private def box27686_1_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram479_right.bind (run row27686Orientation.signs 32 0x98b696758675978387a17621984096b821a786a561a58573817380739753a6537653635287a1a271954184a0849098406320a2735273817321734051503184a0327032a7a073807350739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_1_gram481_run0 : Option (Grid 12) := box27686_1_gram481_run0Rows.map Grid.ofRows
private theorem box27686_1_gram481_run0_eq : (box27686_1_gram479_right.bind (run row27686Orientation.signs 32 0x98b696758675978387a17621984096b821a786a561a58573817380739753a6537653635287a1a271954184a0849098406320a2735273817321734051503184a0327032a7a073807350739143a0726072a371537143717031)) = box27686_1_gram481_run0 := by decide +kernel

private def box27686_1_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram481_run0.bind (run row27686Orientation.signs 12 0x98b696758675978387a17621984096b821a786a561a58573))).map Grid.toRows)
private def box27686_1_gram481_run32 : Option (Grid 12) := box27686_1_gram481_run32Rows.map Grid.ofRows
private theorem box27686_1_gram481_run32_eq : (box27686_1_gram481_run0.bind (run row27686Orientation.signs 12 0x98b696758675978387a17621984096b821a786a561a58573)) = box27686_1_gram481_run32 := by decide +kernel

private theorem box27686_1_gram481_run : box27686_1_gram479_right.bind (run row27686Orientation.signs 44 0x98b696758675978387a17621984096b821a786a561a58573817380739753a6537653635287a1a271954184a0849098406320a2735273817321734051503184a0327032a7a073807350739143a0726072a371537143717031) = box27686_1_gram481_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696758675978387a17621984096b821a786a561a58573817380739753a6537653635287a1a271954184a0849098406320a2735273817321734051503184a0327032a7a073807350739143a0726072a371537143717031 box27686_1_gram481_run0_eq (box27686_1_gram481_run32_eq)

def box27686_1_gram481 : Tree 12 := .close 44 0x98b696758675978387a17621984096b821a786a561a58573817380739753a6537653635287a1a271954184a0849098406320a2735273817321734051503184a0327032a7a073807350739143a0726072a371537143717031
private theorem box27686_1_gram481_checked : box27686_1_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram479_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram481_run (by decide +kernel)

def box27686_1_gram479 : Tree 12 := .split 6 0x765184a787a175a154a1a471 3 7 (100937389763005) box27686_1_gram480 box27686_1_gram481
private theorem box27686_1_gram479_checked : box27686_1_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram478_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram479_run box27686_1_gram479_left_eq box27686_1_gram479_right_eq box27686_1_gram480_checked box27686_1_gram481_checked

private def box27686_1_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram478_right.bind (run row27686Orientation.signs 32 0x21a72173a271405132a021a7a27121a72173807387a1a27132a021a78173a07287a1a2718173217387a132a021a7a2718173217332a0a07287a1a27181732173954132a09143a07284a743a732a7a273a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_1_gram482_run0 : Option (Grid 12) := box27686_1_gram482_run0Rows.map Grid.ofRows
private theorem box27686_1_gram482_run0_eq : (box27686_1_gram478_right.bind (run row27686Orientation.signs 32 0x21a72173a271405132a021a7a27121a72173807387a1a27132a021a78173a07287a1a2718173217387a132a021a7a2718173217332a0a07287a1a27181732173954132a09143a07284a743a732a7a273a073507387a175a154a1a471a371)) = box27686_1_gram482_run0 := by decide +kernel

private def box27686_1_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram482_run0.bind (run row27686Orientation.signs 15 0x21a72173a271405132a021a7a27121a72173807387a1a27132a021a78173))).map Grid.toRows)
private def box27686_1_gram482_run32 : Option (Grid 12) := box27686_1_gram482_run32Rows.map Grid.ofRows
private theorem box27686_1_gram482_run32_eq : (box27686_1_gram482_run0.bind (run row27686Orientation.signs 15 0x21a72173a271405132a021a7a27121a72173807387a1a27132a021a78173)) = box27686_1_gram482_run32 := by decide +kernel

private theorem box27686_1_gram482_run : box27686_1_gram478_right.bind (run row27686Orientation.signs 47 0x21a72173a271405132a021a7a27121a72173807387a1a27132a021a78173a07287a1a2718173217387a132a021a7a2718173217332a0a07287a1a27181732173954132a09143a07284a743a732a7a273a073507387a175a154a1a471a371) = box27686_1_gram482_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x21a72173a271405132a021a7a27121a72173807387a1a27132a021a78173a07287a1a2718173217387a132a021a7a2718173217332a0a07287a1a27181732173954132a09143a07284a743a732a7a273a073507387a175a154a1a471a371 box27686_1_gram482_run0_eq (box27686_1_gram482_run32_eq)

private def box27686_1_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram482_run32 0 0 3 7 (100937389763005) false).map Grid.toRows)
private def box27686_1_gram482_left : Option (Grid 12) := box27686_1_gram482_leftRows.map Grid.ofRows
private theorem box27686_1_gram482_left_eq : splitChild? row27686Orientation.signs box27686_1_gram482_run32 0 0 3 7 (100937389763005) false = box27686_1_gram482_left := by decide +kernel

private def box27686_1_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram482_run32 0 0 3 7 (100937389763005) true).map Grid.toRows)
private def box27686_1_gram482_right : Option (Grid 12) := box27686_1_gram482_rightRows.map Grid.ofRows
private theorem box27686_1_gram482_right_eq : splitChild? row27686Orientation.signs box27686_1_gram482_run32 0 0 3 7 (100937389763005) true = box27686_1_gram482_right := by decide +kernel

private def box27686_1_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram482_left.bind (run row27686Orientation.signs 32 0x61826172768182718261862176212130321086b996b821a786a561a5857382738173a6539672635287a152a1a27198a092a032a021306320321032a721a7a974a9839783a273527381732173a07380739753a0726072a3715371a271703132709840))).map Grid.toRows)
private def box27686_1_gram483_run0 : Option (Grid 12) := box27686_1_gram483_run0Rows.map Grid.ofRows
private theorem box27686_1_gram483_run0_eq : (box27686_1_gram482_left.bind (run row27686Orientation.signs 32 0x61826172768182718261862176212130321086b996b821a786a561a5857382738173a6539672635287a152a1a27198a092a032a021306320321032a721a7a974a9839783a273527381732173a07380739753a0726072a3715371a271703132709840)) = box27686_1_gram483_run0 := by decide +kernel

private def box27686_1_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram483_run0.bind (run row27686Orientation.signs 17 0x61826172768182718261862176212130321086b996b821a786a561a5857382738173))).map Grid.toRows)
private def box27686_1_gram483_run32 : Option (Grid 12) := box27686_1_gram483_run32Rows.map Grid.ofRows
private theorem box27686_1_gram483_run32_eq : (box27686_1_gram483_run0.bind (run row27686Orientation.signs 17 0x61826172768182718261862176212130321086b996b821a786a561a5857382738173)) = box27686_1_gram483_run32 := by decide +kernel

private theorem box27686_1_gram483_run : box27686_1_gram482_left.bind (run row27686Orientation.signs 49 0x61826172768182718261862176212130321086b996b821a786a561a5857382738173a6539672635287a152a1a27198a092a032a021306320321032a721a7a974a9839783a273527381732173a07380739753a0726072a3715371a271703132709840) = box27686_1_gram483_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61826172768182718261862176212130321086b996b821a786a561a5857382738173a6539672635287a152a1a27198a092a032a021306320321032a721a7a974a9839783a273527381732173a07380739753a0726072a3715371a271703132709840 box27686_1_gram483_run0_eq (box27686_1_gram483_run32_eq)

def box27686_1_gram483 : Tree 12 := .close 49 0x61826172768182718261862176212130321086b996b821a786a561a5857382738173a6539672635287a152a1a27198a092a032a021306320321032a721a7a974a9839783a273527381732173a07380739753a0726072a3715371a271703132709840
private theorem box27686_1_gram483_checked : box27686_1_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram483_run (by decide +kernel)

private def box27686_1_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram482_right.bind (run row27686Orientation.signs 11 0x312021a7a2712130321032a721a7a2732173a3713270))).map Grid.toRows)
private def box27686_1_gram484_run0 : Option (Grid 12) := box27686_1_gram484_run0Rows.map Grid.ofRows
private theorem box27686_1_gram484_run0_eq : (box27686_1_gram482_right.bind (run row27686Orientation.signs 11 0x312021a7a2712130321032a721a7a2732173a3713270)) = box27686_1_gram484_run0 := by decide +kernel

private theorem box27686_1_gram484_run : box27686_1_gram482_right.bind (run row27686Orientation.signs 11 0x312021a7a2712130321032a721a7a2732173a3713270) = box27686_1_gram484_run0 :=
  box27686_1_gram484_run0_eq

def box27686_1_gram484 : Tree 12 := .close 11 0x312021a7a2712130321032a721a7a2732173a3713270
private theorem box27686_1_gram484_checked : box27686_1_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram482_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram484_run (by decide +kernel)

def box27686_1_gram482 : Tree 12 := .split 47 0x21a72173a271405132a021a7a27121a72173807387a1a27132a021a78173a07287a1a2718173217387a132a021a7a2718173217332a0a07287a1a27181732173954132a09143a07284a743a732a7a273a073507387a175a154a1a471a371 3 7 (100937389763005) box27686_1_gram483 box27686_1_gram484
private theorem box27686_1_gram482_checked : box27686_1_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram478_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram482_run box27686_1_gram482_left_eq box27686_1_gram482_right_eq box27686_1_gram483_checked box27686_1_gram484_checked

def box27686_1_gram478 : Tree 12 := .split 2 0x54717031 1 10 (97275425418955) box27686_1_gram479 box27686_1_gram482
private theorem box27686_1_gram478_checked : box27686_1_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram478_run box27686_1_gram478_left_eq box27686_1_gram478_right_eq box27686_1_gram479_checked box27686_1_gram482_checked

def box27686_1_gram476 : Tree 12 := .split 1 0x9230 1 7 (-26020829667961) box27686_1_gram477 box27686_1_gram478
private theorem box27686_1_gram476_checked : box27686_1_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram476_run box27686_1_gram476_left_eq box27686_1_gram476_right_eq box27686_1_gram477_checked box27686_1_gram478_checked

def box27686_1_gram470 : Tree 12 := .split 0 0x0 3 7 (94865629216979) box27686_1_gram471 box27686_1_gram476
theorem box27686_1_gram470_checked : box27686_1_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram454_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram470_run box27686_1_gram470_left_eq box27686_1_gram470_right_eq box27686_1_gram471_checked box27686_1_gram476_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
