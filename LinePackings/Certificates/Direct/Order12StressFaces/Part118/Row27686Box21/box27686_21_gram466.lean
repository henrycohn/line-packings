module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram440_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_21_gram466_run0 : Option (Grid 12) := box27686_21_gram466_run0Rows.map Grid.ofRows
private theorem box27686_21_gram466_run0_eq : (box27686_21_gram440_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_21_gram466_run0 := by decide +kernel

private theorem box27686_21_gram466_run : box27686_21_gram440_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_21_gram466_run0 :=
  box27686_21_gram466_run0_eq

private def box27686_21_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram466_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram466_left : Option (Grid 12) := box27686_21_gram466_leftRows.map Grid.ofRows
private theorem box27686_21_gram466_left_eq : splitChild? row27686Orientation.signs box27686_21_gram466_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram466_left := by decide +kernel

private def box27686_21_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram466_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram466_right : Option (Grid 12) := box27686_21_gram466_rightRows.map Grid.ofRows
private theorem box27686_21_gram466_right_eq : splitChild? row27686Orientation.signs box27686_21_gram466_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram466_right := by decide +kernel

private def box27686_21_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram466_left.bind (run row27686Orientation.signs 31 0x21303210217332102130632032102173985395436052503121303210857384735273217354715371a03140312130321087a375a32173a371537143713270))).map Grid.toRows)
private def box27686_21_gram467_run0 : Option (Grid 12) := box27686_21_gram467_run0Rows.map Grid.ofRows
private theorem box27686_21_gram467_run0_eq : (box27686_21_gram466_left.bind (run row27686Orientation.signs 31 0x21303210217332102130632032102173985395436052503121303210857384735273217354715371a03140312130321087a375a32173a371537143713270)) = box27686_21_gram467_run0 := by decide +kernel

private theorem box27686_21_gram467_run : box27686_21_gram466_left.bind (run row27686Orientation.signs 31 0x21303210217332102130632032102173985395436052503121303210857384735273217354715371a03140312130321087a375a32173a371537143713270) = box27686_21_gram467_run0 :=
  box27686_21_gram467_run0_eq

private def box27686_21_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram467_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram467_left : Option (Grid 12) := box27686_21_gram467_leftRows.map Grid.ofRows
private theorem box27686_21_gram467_left_eq : splitChild? row27686Orientation.signs box27686_21_gram467_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram467_left := by decide +kernel

private def box27686_21_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram467_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram467_right : Option (Grid 12) := box27686_21_gram467_rightRows.map Grid.ofRows
private theorem box27686_21_gram467_right_eq : splitChild? row27686Orientation.signs box27686_21_gram467_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram467_right := by decide +kernel

private def box27686_21_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram467_left.bind (run row27686Orientation.signs 32 0xa653635260523210527321732130321021732130321098732173973197409140213032102173974150314031984091402130321087a375a380a384932173a073807391438471a37153714371703121303210))).map Grid.toRows)
private def box27686_21_gram468_run0 : Option (Grid 12) := box27686_21_gram468_run0Rows.map Grid.ofRows
private theorem box27686_21_gram468_run0_eq : (box27686_21_gram467_left.bind (run row27686Orientation.signs 32 0xa653635260523210527321732130321021732130321098732173973197409140213032102173974150314031984091402130321087a375a380a384932173a073807391438471a37153714371703121303210)) = box27686_21_gram468_run0 := by decide +kernel

private def box27686_21_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram468_run0.bind (run row27686Orientation.signs 9 0xa65363526052321052732173213032102173))).map Grid.toRows)
private def box27686_21_gram468_run32 : Option (Grid 12) := box27686_21_gram468_run32Rows.map Grid.ofRows
private theorem box27686_21_gram468_run32_eq : (box27686_21_gram468_run0.bind (run row27686Orientation.signs 9 0xa65363526052321052732173213032102173)) = box27686_21_gram468_run32 := by decide +kernel

private theorem box27686_21_gram468_run : box27686_21_gram467_left.bind (run row27686Orientation.signs 41 0xa653635260523210527321732130321021732130321098732173973197409140213032102173974150314031984091402130321087a375a380a384932173a073807391438471a37153714371703121303210) = box27686_21_gram468_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa653635260523210527321732130321021732130321098732173973197409140213032102173974150314031984091402130321087a375a380a384932173a073807391438471a37153714371703121303210 box27686_21_gram468_run0_eq (box27686_21_gram468_run32_eq)

private def box27686_21_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram468_run32 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram468_left : Option (Grid 12) := box27686_21_gram468_leftRows.map Grid.ofRows
private theorem box27686_21_gram468_left_eq : splitChild? row27686Orientation.signs box27686_21_gram468_run32 0 0 1 10 (150695091889019) false = box27686_21_gram468_left := by decide +kernel

private def box27686_21_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram468_run32 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram468_right : Option (Grid 12) := box27686_21_gram468_rightRows.map Grid.ofRows
private theorem box27686_21_gram468_right_eq : splitChild? row27686Orientation.signs box27686_21_gram468_run32 0 0 1 10 (150695091889019) true = box27686_21_gram468_right := by decide +kernel

private def box27686_21_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram468_left.bind (run row27686Orientation.signs 24 0x86b9862132a0a9402130961061a590a3a2738273a65363526052527332a0a94090a3a2735041a940a04187a175a1a471))).map Grid.toRows)
private def box27686_21_gram469_run0 : Option (Grid 12) := box27686_21_gram469_run0Rows.map Grid.ofRows
private theorem box27686_21_gram469_run0_eq : (box27686_21_gram468_left.bind (run row27686Orientation.signs 24 0x86b9862132a0a9402130961061a590a3a2738273a65363526052527332a0a94090a3a2735041a940a04187a175a1a471)) = box27686_21_gram469_run0 := by decide +kernel

private theorem box27686_21_gram469_run : box27686_21_gram468_left.bind (run row27686Orientation.signs 24 0x86b9862132a0a9402130961061a590a3a2738273a65363526052527332a0a94090a3a2735041a940a04187a175a1a471) = box27686_21_gram469_run0 :=
  box27686_21_gram469_run0_eq

private def box27686_21_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram469_run0 0 0 3 7 (-23524602819151) false).map Grid.toRows)
private def box27686_21_gram469_left : Option (Grid 12) := box27686_21_gram469_leftRows.map Grid.ofRows
private theorem box27686_21_gram469_left_eq : splitChild? row27686Orientation.signs box27686_21_gram469_run0 0 0 3 7 (-23524602819151) false = box27686_21_gram469_left := by decide +kernel

private def box27686_21_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram469_run0 0 0 3 7 (-23524602819151) true).map Grid.toRows)
private def box27686_21_gram469_right : Option (Grid 12) := box27686_21_gram469_rightRows.map Grid.ofRows
private theorem box27686_21_gram469_right_eq : splitChild? row27686Orientation.signs box27686_21_gram469_run0 0 0 3 7 (-23524602819151) true = box27686_21_gram469_right := by decide +kernel

private def box27686_21_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram469_left.bind (run row27686Orientation.signs 32 0x95629652961096b861a592a390a398739573a27352739173a653956263525371a0414031862132a0a940974021309610321086b996b887a375a392a390a39873a27352732173a0739143a371537143717031))).map Grid.toRows)
private def box27686_21_gram470_run0 : Option (Grid 12) := box27686_21_gram470_run0Rows.map Grid.ofRows
private theorem box27686_21_gram470_run0_eq : (box27686_21_gram469_left.bind (run row27686Orientation.signs 32 0x95629652961096b861a592a390a398739573a27352739173a653956263525371a0414031862132a0a940974021309610321086b996b887a375a392a390a39873a27352732173a0739143a371537143717031)) = box27686_21_gram470_run0 := by decide +kernel

private def box27686_21_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram470_run0.bind (run row27686Orientation.signs 9 0x95629652961096b861a592a390a398739573))).map Grid.toRows)
private def box27686_21_gram470_run32 : Option (Grid 12) := box27686_21_gram470_run32Rows.map Grid.ofRows
private theorem box27686_21_gram470_run32_eq : (box27686_21_gram470_run0.bind (run row27686Orientation.signs 9 0x95629652961096b861a592a390a398739573)) = box27686_21_gram470_run32 := by decide +kernel

private theorem box27686_21_gram470_run : box27686_21_gram469_left.bind (run row27686Orientation.signs 41 0x95629652961096b861a592a390a398739573a27352739173a653956263525371a0414031862132a0a940974021309610321086b996b887a375a392a390a39873a27352732173a0739143a371537143717031) = box27686_21_gram470_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x95629652961096b861a592a390a398739573a27352739173a653956263525371a0414031862132a0a940974021309610321086b996b887a375a392a390a39873a27352732173a0739143a371537143717031 box27686_21_gram470_run0_eq (box27686_21_gram470_run32_eq)

def box27686_21_gram470 : Tree 12 := .close 41 0x95629652961096b861a592a390a398739573a27352739173a653956263525371a0414031862132a0a940974021309610321086b996b887a375a392a390a39873a27352732173a0739143a371537143717031
private theorem box27686_21_gram470_checked : box27686_21_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram470_run (by decide +kernel)

private def box27686_21_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram469_right.bind (run row27686Orientation.signs 32 0x967397537692637297629562769163719261973132a061909140961096b861a592a390a39873a27352732173a653635260527632862132a0a940974086b996b887a390a39873a2738273527381732173a073a3717031))).map Grid.toRows)
private def box27686_21_gram471_run0 : Option (Grid 12) := box27686_21_gram471_run0Rows.map Grid.ofRows
private theorem box27686_21_gram471_run0_eq : (box27686_21_gram469_right.bind (run row27686Orientation.signs 32 0x967397537692637297629562769163719261973132a061909140961096b861a592a390a39873a27352732173a653635260527632862132a0a940974086b996b887a390a39873a2738273527381732173a073a3717031)) = box27686_21_gram471_run0 := by decide +kernel

private def box27686_21_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram471_run0.bind (run row27686Orientation.signs 11 0x967397537692637297629562769163719261973132a0))).map Grid.toRows)
private def box27686_21_gram471_run32 : Option (Grid 12) := box27686_21_gram471_run32Rows.map Grid.ofRows
private theorem box27686_21_gram471_run32_eq : (box27686_21_gram471_run0.bind (run row27686Orientation.signs 11 0x967397537692637297629562769163719261973132a0)) = box27686_21_gram471_run32 := by decide +kernel

private theorem box27686_21_gram471_run : box27686_21_gram469_right.bind (run row27686Orientation.signs 43 0x967397537692637297629562769163719261973132a061909140961096b861a592a390a39873a27352732173a653635260527632862132a0a940974086b996b887a390a39873a2738273527381732173a073a3717031) = box27686_21_gram471_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x967397537692637297629562769163719261973132a061909140961096b861a592a390a39873a27352732173a653635260527632862132a0a940974086b996b887a390a39873a2738273527381732173a073a3717031 box27686_21_gram471_run0_eq (box27686_21_gram471_run32_eq)

def box27686_21_gram471 : Tree 12 := .close 43 0x967397537692637297629562769163719261973132a061909140961096b861a592a390a39873a27352732173a653635260527632862132a0a940974086b996b887a390a39873a2738273527381732173a073a3717031
private theorem box27686_21_gram471_checked : box27686_21_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram469_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram471_run (by decide +kernel)

def box27686_21_gram469 : Tree 12 := .split 24 0x86b9862132a0a9402130961061a590a3a2738273a65363526052527332a0a94090a3a2735041a940a04187a175a1a471 3 7 (-23524602819151) box27686_21_gram470 box27686_21_gram471
private theorem box27686_21_gram469_checked : box27686_21_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram468_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram469_run box27686_21_gram469_left_eq box27686_21_gram469_right_eq box27686_21_gram470_checked box27686_21_gram471_checked

private def box27686_21_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram468_right.bind (run row27686Orientation.signs 21 0x529696a5a675a693957395626352632192a032a0a940961061a590a3a983a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_21_gram472_run0 : Option (Grid 12) := box27686_21_gram472_run0Rows.map Grid.ofRows
private theorem box27686_21_gram472_run0_eq : (box27686_21_gram468_right.bind (run row27686Orientation.signs 21 0x529696a5a675a693957395626352632192a032a0a940961061a590a3a983a273527375a1a471a371a031)) = box27686_21_gram472_run0 := by decide +kernel

private theorem box27686_21_gram472_run : box27686_21_gram468_right.bind (run row27686Orientation.signs 21 0x529696a5a675a693957395626352632192a032a0a940961061a590a3a983a273527375a1a471a371a031) = box27686_21_gram472_run0 :=
  box27686_21_gram472_run0_eq

def box27686_21_gram472 : Tree 12 := .close 21 0x529696a5a675a693957395626352632192a032a0a940961061a590a3a983a273527375a1a471a371a031
private theorem box27686_21_gram472_checked : box27686_21_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram468_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram472_run (by decide +kernel)

def box27686_21_gram468 : Tree 12 := .split 41 0xa653635260523210527321732130321021732130321098732173973197409140213032102173974150314031984091402130321087a375a380a384932173a073807391438471a37153714371703121303210 1 10 (150695091889019) box27686_21_gram469 box27686_21_gram472
private theorem box27686_21_gram468_checked : box27686_21_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram467_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram468_run box27686_21_gram468_left_eq box27686_21_gram468_right_eq box27686_21_gram469_checked box27686_21_gram472_checked

private def box27686_21_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram467_right.bind (run row27686Orientation.signs 32 0x70627691609197419731762191402130961061a590a3a6936352a9409610321061a590a352732173a65363526052a471a031503140316321a9402130321075a352a3a2735273a1732173a0739143a471a3715371437170313210))).map Grid.toRows)
private def box27686_21_gram473_run0 : Option (Grid 12) := box27686_21_gram473_run0Rows.map Grid.ofRows
private theorem box27686_21_gram473_run0_eq : (box27686_21_gram467_right.bind (run row27686Orientation.signs 32 0x70627691609197419731762191402130961061a590a3a6936352a9409610321061a590a352732173a65363526052a471a031503140316321a9402130321075a352a3a2735273a1732173a0739143a471a3715371437170313210)) = box27686_21_gram473_run0 := by decide +kernel

private def box27686_21_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram473_run0.bind (run row27686Orientation.signs 13 0x70627691609197419731762191402130961061a590a3a6936352))).map Grid.toRows)
private def box27686_21_gram473_run32 : Option (Grid 12) := box27686_21_gram473_run32Rows.map Grid.ofRows
private theorem box27686_21_gram473_run32_eq : (box27686_21_gram473_run0.bind (run row27686Orientation.signs 13 0x70627691609197419731762191402130961061a590a3a6936352)) = box27686_21_gram473_run32 := by decide +kernel

private theorem box27686_21_gram473_run : box27686_21_gram467_right.bind (run row27686Orientation.signs 45 0x70627691609197419731762191402130961061a590a3a6936352a9409610321061a590a352732173a65363526052a471a031503140316321a9402130321075a352a3a2735273a1732173a0739143a471a3715371437170313210) = box27686_21_gram473_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x70627691609197419731762191402130961061a590a3a6936352a9409610321061a590a352732173a65363526052a471a031503140316321a9402130321075a352a3a2735273a1732173a0739143a471a3715371437170313210 box27686_21_gram473_run0_eq (box27686_21_gram473_run32_eq)

def box27686_21_gram473 : Tree 12 := .close 45 0x70627691609197419731762191402130961061a590a3a6936352a9409610321061a590a352732173a65363526052a471a031503140316321a9402130321075a352a3a2735273a1732173a0739143a471a3715371437170313210
private theorem box27686_21_gram473_checked : box27686_21_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram467_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram473_run (by decide +kernel)

def box27686_21_gram467 : Tree 12 := .split 31 0x21303210217332102130632032102173985395436052503121303210857384735273217354715371a03140312130321087a375a32173a371537143713270 1 7 (-82107188418115) box27686_21_gram468 box27686_21_gram473
private theorem box27686_21_gram467_checked : box27686_21_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram466_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram467_run box27686_21_gram467_left_eq box27686_21_gram467_right_eq box27686_21_gram468_checked box27686_21_gram473_checked

private def box27686_21_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram466_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_21_gram474_run0 : Option (Grid 12) := box27686_21_gram474_run0Rows.map Grid.ofRows
private theorem box27686_21_gram474_run0_eq : (box27686_21_gram466_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_21_gram474_run0 := by decide +kernel

private theorem box27686_21_gram474_run : box27686_21_gram466_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_21_gram474_run0 :=
  box27686_21_gram474_run0_eq

private def box27686_21_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram474_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram474_left : Option (Grid 12) := box27686_21_gram474_leftRows.map Grid.ofRows
private theorem box27686_21_gram474_left_eq : splitChild? row27686Orientation.signs box27686_21_gram474_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram474_left := by decide +kernel

private def box27686_21_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram474_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram474_right : Option (Grid 12) := box27686_21_gram474_rightRows.map Grid.ofRows
private theorem box27686_21_gram474_right_eq : splitChild? row27686Orientation.signs box27686_21_gram474_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram474_right := by decide +kernel

private def box27686_21_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram474_left.bind (run row27686Orientation.signs 20 0x63206052847150314031327087a384935273a07398539543914375a15471a3715371437170313210))).map Grid.toRows)
private def box27686_21_gram475_run0 : Option (Grid 12) := box27686_21_gram475_run0Rows.map Grid.ofRows
private theorem box27686_21_gram475_run0_eq : (box27686_21_gram474_left.bind (run row27686Orientation.signs 20 0x63206052847150314031327087a384935273a07398539543914375a15471a3715371437170313210)) = box27686_21_gram475_run0 := by decide +kernel

private theorem box27686_21_gram475_run : box27686_21_gram474_left.bind (run row27686Orientation.signs 20 0x63206052847150314031327087a384935273a07398539543914375a15471a3715371437170313210) = box27686_21_gram475_run0 :=
  box27686_21_gram475_run0_eq

private def box27686_21_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram475_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram475_left : Option (Grid 12) := box27686_21_gram475_leftRows.map Grid.ofRows
private theorem box27686_21_gram475_left_eq : splitChild? row27686Orientation.signs box27686_21_gram475_run0 0 0 1 10 (150695091889019) false = box27686_21_gram475_left := by decide +kernel

private def box27686_21_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram475_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram475_right : Option (Grid 12) := box27686_21_gram475_rightRows.map Grid.ofRows
private theorem box27686_21_gram475_right_eq : splitChild? row27686Orientation.signs box27686_21_gram475_run0 0 0 1 10 (150695091889019) true = box27686_21_gram475_right := by decide +kernel

private def box27686_21_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram475_left.bind (run row27686Orientation.signs 14 0xa94090a3a0515041a940984090a380a35471a041a94087a175a1a471))).map Grid.toRows)
private def box27686_21_gram476_run0 : Option (Grid 12) := box27686_21_gram476_run0Rows.map Grid.ofRows
private theorem box27686_21_gram476_run0_eq : (box27686_21_gram475_left.bind (run row27686Orientation.signs 14 0xa94090a3a0515041a940984090a380a35471a041a94087a175a1a471)) = box27686_21_gram476_run0 := by decide +kernel

private theorem box27686_21_gram476_run : box27686_21_gram475_left.bind (run row27686Orientation.signs 14 0xa94090a3a0515041a940984090a380a35471a041a94087a175a1a471) = box27686_21_gram476_run0 :=
  box27686_21_gram476_run0_eq

private def box27686_21_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram476_run0 0 0 3 7 (-11659152514847) false).map Grid.toRows)
private def box27686_21_gram476_left : Option (Grid 12) := box27686_21_gram476_leftRows.map Grid.ofRows
private theorem box27686_21_gram476_left_eq : splitChild? row27686Orientation.signs box27686_21_gram476_run0 0 0 3 7 (-11659152514847) false = box27686_21_gram476_left := by decide +kernel

private def box27686_21_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram476_run0 0 0 3 7 (-11659152514847) true).map Grid.toRows)
private def box27686_21_gram476_right : Option (Grid 12) := box27686_21_gram476_rightRows.map Grid.ofRows
private theorem box27686_21_gram476_right_eq : splitChild? row27686Orientation.signs box27686_21_gram476_run0 0 0 3 7 (-11659152514847) true = box27686_21_gram476_right := by decide +kernel

private def box27686_21_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram476_left.bind (run row27686Orientation.signs 32 0xa965a693a9539562961096b861a5a67592a3a653635260528621a940321086b998739573a273827352738173217397409610321061a590a32173a6536352605263715371a051503140313270a940984097a387a375a390a384935273a07350739143a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram477_run0 : Option (Grid 12) := box27686_21_gram477_run0Rows.map Grid.ofRows
private theorem box27686_21_gram477_run0_eq : (box27686_21_gram476_left.bind (run row27686Orientation.signs 32 0xa965a693a9539562961096b861a5a67592a3a653635260528621a940321086b998739573a273827352738173217397409610321061a590a32173a6536352605263715371a051503140313270a940984097a387a375a390a384935273a07350739143a3715371437170313270)) = box27686_21_gram477_run0 := by decide +kernel

private def box27686_21_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram477_run0.bind (run row27686Orientation.signs 22 0xa965a693a9539562961096b861a5a67592a3a653635260528621a940321086b998739573a273827352738173))).map Grid.toRows)
private def box27686_21_gram477_run32 : Option (Grid 12) := box27686_21_gram477_run32Rows.map Grid.ofRows
private theorem box27686_21_gram477_run32_eq : (box27686_21_gram477_run0.bind (run row27686Orientation.signs 22 0xa965a693a9539562961096b861a5a67592a3a653635260528621a940321086b998739573a273827352738173)) = box27686_21_gram477_run32 := by decide +kernel

private theorem box27686_21_gram477_run : box27686_21_gram476_left.bind (run row27686Orientation.signs 54 0xa965a693a9539562961096b861a5a67592a3a653635260528621a940321086b998739573a273827352738173217397409610321061a590a32173a6536352605263715371a051503140313270a940984097a387a375a390a384935273a07350739143a3715371437170313270) = box27686_21_gram477_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa965a693a9539562961096b861a5a67592a3a653635260528621a940321086b998739573a273827352738173217397409610321061a590a32173a6536352605263715371a051503140313270a940984097a387a375a390a384935273a07350739143a3715371437170313270 box27686_21_gram477_run0_eq (box27686_21_gram477_run32_eq)

def box27686_21_gram477 : Tree 12 := .close 54 0xa965a693a9539562961096b861a5a67592a3a653635260528621a940321086b998739573a273827352738173217397409610321061a590a32173a6536352605263715371a051503140313270a940984097a387a375a390a384935273a07350739143a3715371437170313270
private theorem box27686_21_gram477_checked : box27686_21_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram477_run (by decide +kernel)

private def box27686_21_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram476_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939562635296b8961086b996b861a56371a6218621a940961086b961a5605282a15031a621961061a592a390a398739573a2738273527381732173a6536352605287a15371a0513270a9409840974097a387a375a390a352738173a07380735073a371537170313270))).map Grid.toRows)
private def box27686_21_gram478_run0 : Option (Grid 12) := box27686_21_gram478_run0Rows.map Grid.ofRows
private theorem box27686_21_gram478_run0_eq : (box27686_21_gram476_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939562635296b8961086b996b861a56371a6218621a940961086b961a5605282a15031a621961061a592a390a398739573a2738273527381732173a6536352605287a15371a0513270a9409840974097a387a375a390a352738173a07380735073a371537170313270)) = box27686_21_gram478_run0 := by decide +kernel

private def box27686_21_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram478_run0.bind (run row27686Orientation.signs 24 0x529696a592a3a6939562635296b8961086b996b861a56371a6218621a940961086b961a5605282a15031a621961061a5))).map Grid.toRows)
private def box27686_21_gram478_run32 : Option (Grid 12) := box27686_21_gram478_run32Rows.map Grid.ofRows
private theorem box27686_21_gram478_run32_eq : (box27686_21_gram478_run0.bind (run row27686Orientation.signs 24 0x529696a592a3a6939562635296b8961086b996b861a56371a6218621a940961086b961a5605282a15031a621961061a5)) = box27686_21_gram478_run32 := by decide +kernel

private theorem box27686_21_gram478_run : box27686_21_gram476_right.bind (run row27686Orientation.signs 56 0x529696a592a3a6939562635296b8961086b996b861a56371a6218621a940961086b961a5605282a15031a621961061a592a390a398739573a2738273527381732173a6536352605287a15371a0513270a9409840974097a387a375a390a352738173a07380735073a371537170313270) = box27686_21_gram478_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x529696a592a3a6939562635296b8961086b996b861a56371a6218621a940961086b961a5605282a15031a621961061a592a390a398739573a2738273527381732173a6536352605287a15371a0513270a9409840974097a387a375a390a352738173a07380735073a371537170313270 box27686_21_gram478_run0_eq (box27686_21_gram478_run32_eq)

def box27686_21_gram478 : Tree 12 := .close 56 0x529696a592a3a6939562635296b8961086b996b861a56371a6218621a940961086b961a5605282a15031a621961061a592a390a398739573a2738273527381732173a6536352605287a15371a0513270a9409840974097a387a375a390a352738173a07380735073a371537170313270
private theorem box27686_21_gram478_checked : box27686_21_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram478_run (by decide +kernel)

def box27686_21_gram476 : Tree 12 := .split 14 0xa94090a3a0515041a940984090a380a35471a041a94087a175a1a471 3 7 (-11659152514847) box27686_21_gram477 box27686_21_gram478
private theorem box27686_21_gram476_checked : box27686_21_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram475_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram476_run box27686_21_gram476_left_eq box27686_21_gram476_right_eq box27686_21_gram477_checked box27686_21_gram478_checked

private def box27686_21_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram475_right.bind (run row27686Orientation.signs 32 0x529696a59574a693a953975395629652635296a0a67592a390a35273a653956260527632547192a032a0a940954090a350a3a27352736352a03132a0a940a273527375a154a1a471a371a031))).map Grid.toRows)
private def box27686_21_gram479_run0 : Option (Grid 12) := box27686_21_gram479_run0Rows.map Grid.ofRows
private theorem box27686_21_gram479_run0_eq : (box27686_21_gram475_right.bind (run row27686Orientation.signs 32 0x529696a59574a693a953975395629652635296a0a67592a390a35273a653956260527632547192a032a0a940954090a350a3a27352736352a03132a0a940a273527375a154a1a471a371a031)) = box27686_21_gram479_run0 := by decide +kernel

private def box27686_21_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram479_run0.bind (run row27686Orientation.signs 6 0x529696a59574a693a9539753))).map Grid.toRows)
private def box27686_21_gram479_run32 : Option (Grid 12) := box27686_21_gram479_run32Rows.map Grid.ofRows
private theorem box27686_21_gram479_run32_eq : (box27686_21_gram479_run0.bind (run row27686Orientation.signs 6 0x529696a59574a693a9539753)) = box27686_21_gram479_run32 := by decide +kernel

private theorem box27686_21_gram479_run : box27686_21_gram475_right.bind (run row27686Orientation.signs 38 0x529696a59574a693a953975395629652635296a0a67592a390a35273a653956260527632547192a032a0a940954090a350a3a27352736352a03132a0a940a273527375a154a1a471a371a031) = box27686_21_gram479_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x529696a59574a693a953975395629652635296a0a67592a390a35273a653956260527632547192a032a0a940954090a350a3a27352736352a03132a0a940a273527375a154a1a471a371a031 box27686_21_gram479_run0_eq (box27686_21_gram479_run32_eq)

def box27686_21_gram479 : Tree 12 := .close 38 0x529696a59574a693a953975395629652635296a0a67592a390a35273a653956260527632547192a032a0a940954090a350a3a27352736352a03132a0a940a273527375a154a1a471a371a031
private theorem box27686_21_gram479_checked : box27686_21_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram475_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram479_run (by decide +kernel)

def box27686_21_gram475 : Tree 12 := .split 20 0x63206052847150314031327087a384935273a07398539543914375a15471a3715371437170313210 1 10 (150695091889019) box27686_21_gram476 box27686_21_gram479
private theorem box27686_21_gram475_checked : box27686_21_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram474_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram475_run box27686_21_gram475_left_eq box27686_21_gram475_right_eq box27686_21_gram476_checked box27686_21_gram479_checked

private def box27686_21_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram474_right.bind (run row27686Orientation.signs 32 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130321090a380a32173a47184715471a03150314031a94021306320321087a375a38493a1732173a073507398539543914387a1a4715471a3715371437170312130))).map Grid.toRows)
private def box27686_21_gram480_run0 : Option (Grid 12) := box27686_21_gram480_run0Rows.map Grid.ofRows
private theorem box27686_21_gram480_run0_eq : (box27686_21_gram474_right.bind (run row27686Orientation.signs 32 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130321090a380a32173a47184715471a03150314031a94021306320321087a375a38493a1732173a073507398539543914387a1a4715471a3715371437170312130)) = box27686_21_gram480_run0 := by decide +kernel

private def box27686_21_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram480_run0.bind (run row27686Orientation.signs 32 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130))).map Grid.toRows)
private def box27686_21_gram480_run32 : Option (Grid 12) := box27686_21_gram480_run32Rows.map Grid.ofRows
private theorem box27686_21_gram480_run32_eq : (box27686_21_gram480_run0.bind (run row27686Orientation.signs 32 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130)) = box27686_21_gram480_run32 := by decide +kernel

private def box27686_21_gram480_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram480_run32.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_21_gram480_run64 : Option (Grid 12) := box27686_21_gram480_run64Rows.map Grid.ofRows
private theorem box27686_21_gram480_run64_eq : (box27686_21_gram480_run32.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_21_gram480_run64 := by decide +kernel

private theorem box27686_21_gram480_run : box27686_21_gram474_right.bind (run row27686Orientation.signs 65 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130321090a380a32173a47184715471a03150314031a94021306320321087a375a38493a1732173a073507398539543914387a1a4715471a3715371437170312130) = box27686_21_gram480_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130321090a380a32173a47184715471a03150314031a94021306320321087a375a38493a1732173a073507398539543914387a1a4715471a3715371437170312130 box27686_21_gram480_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130 box27686_21_gram480_run32_eq (box27686_21_gram480_run64_eq))

private def box27686_21_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram480_run64 0 0 1 10 (150326308691281) false).map Grid.toRows)
private def box27686_21_gram480_left : Option (Grid 12) := box27686_21_gram480_leftRows.map Grid.ofRows
private theorem box27686_21_gram480_left_eq : splitChild? row27686Orientation.signs box27686_21_gram480_run64 0 0 1 10 (150326308691281) false = box27686_21_gram480_left := by decide +kernel

private def box27686_21_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram480_run64 0 0 1 10 (150326308691281) true).map Grid.toRows)
private def box27686_21_gram480_right : Option (Grid 12) := box27686_21_gram480_rightRows.map Grid.ofRows
private theorem box27686_21_gram480_right_eq : splitChild? row27686Orientation.signs box27686_21_gram480_run64 0 0 1 10 (150326308691281) true = box27686_21_gram480_right := by decide +kernel

private def box27686_21_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram480_left.bind (run row27686Orientation.signs 32 0x90616190916060a996b898b661a5917490a3a693a95397539562a621862163219840961086b961a592a390a3a693849363526052a940984090a380a3849382735273807387a175a1a4716371a03198409610))).map Grid.toRows)
private def box27686_21_gram481_run0 : Option (Grid 12) := box27686_21_gram481_run0Rows.map Grid.ofRows
private theorem box27686_21_gram481_run0_eq : (box27686_21_gram480_left.bind (run row27686Orientation.signs 32 0x90616190916060a996b898b661a5917490a3a693a95397539562a621862163219840961086b961a592a390a3a693849363526052a940984090a380a3849382735273807387a175a1a4716371a03198409610)) = box27686_21_gram481_run0 := by decide +kernel

private def box27686_21_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram481_run0.bind (run row27686Orientation.signs 9 0x90616190916060a996b898b661a5917490a3))).map Grid.toRows)
private def box27686_21_gram481_run32 : Option (Grid 12) := box27686_21_gram481_run32Rows.map Grid.ofRows
private theorem box27686_21_gram481_run32_eq : (box27686_21_gram481_run0.bind (run row27686Orientation.signs 9 0x90616190916060a996b898b661a5917490a3)) = box27686_21_gram481_run32 := by decide +kernel

private theorem box27686_21_gram481_run : box27686_21_gram480_left.bind (run row27686Orientation.signs 41 0x90616190916060a996b898b661a5917490a3a693a95397539562a621862163219840961086b961a592a390a3a693849363526052a940984090a380a3849382735273807387a175a1a4716371a03198409610) = box27686_21_gram481_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x90616190916060a996b898b661a5917490a3a693a95397539562a621862163219840961086b961a592a390a3a693849363526052a940984090a380a3849382735273807387a175a1a4716371a03198409610 box27686_21_gram481_run0_eq (box27686_21_gram481_run32_eq)

def box27686_21_gram481 : Tree 12 := .close 41 0x90616190916060a996b898b661a5917490a3a693a95397539562a621862163219840961086b961a592a390a3a693849363526052a940984090a380a3849382735273807387a175a1a4716371a03198409610
private theorem box27686_21_gram481_checked : box27686_21_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram480_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram481_run (by decide +kernel)

private def box27686_21_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram480_right.bind (run row27686Orientation.signs 24 0x957475a39753956296525471537192a0a940954075a352a371a390a350a3a2735273956275a1a471a371a03196103210))).map Grid.toRows)
private def box27686_21_gram482_run0 : Option (Grid 12) := box27686_21_gram482_run0Rows.map Grid.ofRows
private theorem box27686_21_gram482_run0_eq : (box27686_21_gram480_right.bind (run row27686Orientation.signs 24 0x957475a39753956296525471537192a0a940954075a352a371a390a350a3a2735273956275a1a471a371a03196103210)) = box27686_21_gram482_run0 := by decide +kernel

private theorem box27686_21_gram482_run : box27686_21_gram480_right.bind (run row27686Orientation.signs 24 0x957475a39753956296525471537192a0a940954075a352a371a390a350a3a2735273956275a1a471a371a03196103210) = box27686_21_gram482_run0 :=
  box27686_21_gram482_run0_eq

def box27686_21_gram482 : Tree 12 := .close 24 0x957475a39753956296525471537192a0a940954075a352a371a390a350a3a2735273956275a1a471a371a03196103210
private theorem box27686_21_gram482_checked : box27686_21_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram480_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram482_run (by decide +kernel)

def box27686_21_gram480 : Tree 12 := .split 65 0x61a592a38493a27352732173a65363526052321052732173a94098402130321090a32173a9402130321090a32173213032102173a9402130321090a32173a9402130321090a380a32173a47184715471a03150314031a94021306320321087a375a38493a1732173a073507398539543914387a1a4715471a3715371437170312130 1 10 (150326308691281) box27686_21_gram481 box27686_21_gram482
private theorem box27686_21_gram480_checked : box27686_21_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram480_run box27686_21_gram480_left_eq box27686_21_gram480_right_eq box27686_21_gram481_checked box27686_21_gram482_checked

def box27686_21_gram474 : Tree 12 := .split 1 0x2173 1 7 (-82107188418115) box27686_21_gram475 box27686_21_gram480
private theorem box27686_21_gram474_checked : box27686_21_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram466_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram474_run box27686_21_gram474_left_eq box27686_21_gram474_right_eq box27686_21_gram475_checked box27686_21_gram480_checked

def box27686_21_gram466 : Tree 12 := .split 1 0x75a1 3 7 (-17591877666999) box27686_21_gram467 box27686_21_gram474
theorem box27686_21_gram466_checked : box27686_21_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram440_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram466_run box27686_21_gram466_left_eq box27686_21_gram466_right_eq box27686_21_gram467_checked box27686_21_gram474_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
