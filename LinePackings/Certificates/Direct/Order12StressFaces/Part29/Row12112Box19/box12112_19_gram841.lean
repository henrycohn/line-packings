module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_19_gram841_run : box12112_19_gram840_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram840_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram840_left

private def box12112_19_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram840_left 0 0 2 3 (77778195911086) false).map Grid.toRows)
private def box12112_19_gram841_left : Option (Grid 12) := box12112_19_gram841_leftRows.map Grid.ofRows
private theorem box12112_19_gram841_left_eq : splitChild? row12112Orientation.signs box12112_19_gram840_left 0 0 2 3 (77778195911086) false = box12112_19_gram841_left := by decide +kernel

private def box12112_19_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram840_left 0 0 2 3 (77778195911086) true).map Grid.toRows)
private def box12112_19_gram841_right : Option (Grid 12) := box12112_19_gram841_rightRows.map Grid.ofRows
private theorem box12112_19_gram841_right_eq : splitChild? row12112Orientation.signs box12112_19_gram840_left 0 0 2 3 (77778195911086) true = box12112_19_gram841_right := by decide +kernel

private theorem box12112_19_gram842_run : box12112_19_gram841_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram841_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram841_left

private def box12112_19_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram841_left 0 0 3 6 (159904417691896) false).map Grid.toRows)
private def box12112_19_gram842_left : Option (Grid 12) := box12112_19_gram842_leftRows.map Grid.ofRows
private theorem box12112_19_gram842_left_eq : splitChild? row12112Orientation.signs box12112_19_gram841_left 0 0 3 6 (159904417691896) false = box12112_19_gram842_left := by decide +kernel

private def box12112_19_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram841_left 0 0 3 6 (159904417691896) true).map Grid.toRows)
private def box12112_19_gram842_right : Option (Grid 12) := box12112_19_gram842_rightRows.map Grid.ofRows
private theorem box12112_19_gram842_right_eq : splitChild? row12112Orientation.signs box12112_19_gram841_left 0 0 3 6 (159904417691896) true = box12112_19_gram842_right := by decide +kernel

private def box12112_19_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram842_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130))).map Grid.toRows)
private def box12112_19_gram843_run0 : Option (Grid 12) := box12112_19_gram843_run0Rows.map Grid.ofRows
private theorem box12112_19_gram843_run0_eq : (box12112_19_gram842_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130)) = box12112_19_gram843_run0 := by decide +kernel

private def box12112_19_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram843_run0.bind (run row12112Orientation.signs 23 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_19_gram843_run32 : Option (Grid 12) := box12112_19_gram843_run32Rows.map Grid.ofRows
private theorem box12112_19_gram843_run32_eq : (box12112_19_gram843_run0.bind (run row12112Orientation.signs 23 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873)) = box12112_19_gram843_run32 := by decide +kernel

private theorem box12112_19_gram843_run : box12112_19_gram842_left.bind (run row12112Orientation.signs 55 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130) = box12112_19_gram843_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130 box12112_19_gram843_run0_eq (box12112_19_gram843_run32_eq)

private def box12112_19_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram843_run32 0 0 2 8 (-161577011761073) false).map Grid.toRows)
private def box12112_19_gram843_left : Option (Grid 12) := box12112_19_gram843_leftRows.map Grid.ofRows
private theorem box12112_19_gram843_left_eq : splitChild? row12112Orientation.signs box12112_19_gram843_run32 0 0 2 8 (-161577011761073) false = box12112_19_gram843_left := by decide +kernel

private def box12112_19_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram843_run32 0 0 2 8 (-161577011761073) true).map Grid.toRows)
private def box12112_19_gram843_right : Option (Grid 12) := box12112_19_gram843_rightRows.map Grid.ofRows
private theorem box12112_19_gram843_right_eq : splitChild? row12112Orientation.signs box12112_19_gram843_run32 0 0 2 8 (-161577011761073) true = box12112_19_gram843_right := by decide +kernel

private def box12112_19_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram843_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623285))).map Grid.toRows)
private def box12112_19_gram844_run0 : Option (Grid 12) := box12112_19_gram844_run0Rows.map Grid.ofRows
private theorem box12112_19_gram844_run0_eq : (box12112_19_gram843_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623285)) = box12112_19_gram844_run0 := by decide +kernel

private theorem box12112_19_gram844_run : box12112_19_gram843_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623285) = box12112_19_gram844_run0 :=
  box12112_19_gram844_run0_eq

def box12112_19_gram844 : Tree 12 := .close 6 0x803232b6b387b873b3623285
private theorem box12112_19_gram844_checked : box12112_19_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram844_run (by decide +kernel)

private def box12112_19_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram843_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_19_gram845_run0 : Option (Grid 12) := box12112_19_gram845_run0Rows.map Grid.ofRows
private theorem box12112_19_gram845_run0_eq : (box12112_19_gram843_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_19_gram845_run0 := by decide +kernel

private def box12112_19_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram845_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_19_gram845_run32 : Option (Grid 12) := box12112_19_gram845_run32Rows.map Grid.ofRows
private theorem box12112_19_gram845_run32_eq : (box12112_19_gram845_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_19_gram845_run32 := by decide +kernel

private theorem box12112_19_gram845_run : box12112_19_gram843_right.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_19_gram845_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_19_gram845_run0_eq (box12112_19_gram845_run32_eq)

private def box12112_19_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram845_run32 0 0 3 6 (136115505433924) false).map Grid.toRows)
private def box12112_19_gram845_left : Option (Grid 12) := box12112_19_gram845_leftRows.map Grid.ofRows
private theorem box12112_19_gram845_left_eq : splitChild? row12112Orientation.signs box12112_19_gram845_run32 0 0 3 6 (136115505433924) false = box12112_19_gram845_left := by decide +kernel

private def box12112_19_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram845_run32 0 0 3 6 (136115505433924) true).map Grid.toRows)
private def box12112_19_gram845_right : Option (Grid 12) := box12112_19_gram845_rightRows.map Grid.ofRows
private theorem box12112_19_gram845_right_eq : splitChild? row12112Orientation.signs box12112_19_gram845_run32 0 0 3 6 (136115505433924) true = box12112_19_gram845_right := by decide +kernel

private def box12112_19_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram845_left.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673b2638163b063b362613221305120b38732b676b3b873b2635063b3626032b38732b6b873b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_19_gram846_run0 : Option (Grid 12) := box12112_19_gram846_run0Rows.map Grid.ofRows
private theorem box12112_19_gram846_run0_eq : (box12112_19_gram845_left.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673b2638163b063b362613221305120b38732b676b3b873b2635063b3626032b38732b6b873b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362)) = box12112_19_gram846_run0 := by decide +kernel

private def box12112_19_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram846_run0.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673))).map Grid.toRows)
private def box12112_19_gram846_run32 : Option (Grid 12) := box12112_19_gram846_run32Rows.map Grid.ofRows
private theorem box12112_19_gram846_run32_eq : (box12112_19_gram846_run0.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673)) = box12112_19_gram846_run32 := by decide +kernel

private def box12112_19_gram846_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram846_run32.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563))).map Grid.toRows)
private def box12112_19_gram846_run64 : Option (Grid 12) := box12112_19_gram846_run64Rows.map Grid.ofRows
private theorem box12112_19_gram846_run64_eq : (box12112_19_gram846_run32.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563)) = box12112_19_gram846_run64 := by decide +kernel

private def box12112_19_gram846_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram846_run64.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172))).map Grid.toRows)
private def box12112_19_gram846_run96 : Option (Grid 12) := box12112_19_gram846_run96Rows.map Grid.ofRows
private theorem box12112_19_gram846_run96_eq : (box12112_19_gram846_run64.bind (run row12112Orientation.signs 32 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172)) = box12112_19_gram846_run96 := by decide +kernel

private def box12112_19_gram846_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram846_run96.bind (run row12112Orientation.signs 18 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031))).map Grid.toRows)
private def box12112_19_gram846_run128 : Option (Grid 12) := box12112_19_gram846_run128Rows.map Grid.ofRows
private theorem box12112_19_gram846_run128_eq : (box12112_19_gram846_run96.bind (run row12112Orientation.signs 18 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031)) = box12112_19_gram846_run128 := by decide +kernel

private theorem box12112_19_gram846_run : box12112_19_gram845_left.bind (run row12112Orientation.signs 146 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673b2638163b063b362613221305120b38732b676b3b873b2635063b3626032b38732b6b873b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362) = box12112_19_gram846_run128 :=
  run_from_eq row12112Orientation.signs 32 114 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673b2638163b063b362613221305120b38732b676b3b873b2635063b3626032b38732b6b873b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362 box12112_19_gram846_run0_eq (run_from_eq row12112Orientation.signs 32 82 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673 box12112_19_gram846_run32_eq (run_from_eq row12112Orientation.signs 32 50 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563 box12112_19_gram846_run64_eq (run_from_eq row12112Orientation.signs 32 18 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172 box12112_19_gram846_run96_eq (box12112_19_gram846_run128_eq))))

private def box12112_19_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram846_run128 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram846_left : Option (Grid 12) := box12112_19_gram846_leftRows.map Grid.ofRows
private theorem box12112_19_gram846_left_eq : splitChild? row12112Orientation.signs box12112_19_gram846_run128 0 0 2 8 (-138624396537689) false = box12112_19_gram846_left := by decide +kernel

private def box12112_19_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram846_run128 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram846_right : Option (Grid 12) := box12112_19_gram846_rightRows.map Grid.ofRows
private theorem box12112_19_gram846_right_eq : splitChild? row12112Orientation.signs box12112_19_gram846_run128 0 0 2 8 (-138624396537689) true = box12112_19_gram846_right := by decide +kernel

private def box12112_19_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram846_left.bind (run row12112Orientation.signs 26 0xb273b263b372b362b271213032b67285b1a4a19471837563b26376b2b3729172b362a15281526532b43281325132432121304210))).map Grid.toRows)
private def box12112_19_gram847_run0 : Option (Grid 12) := box12112_19_gram847_run0Rows.map Grid.ofRows
private theorem box12112_19_gram847_run0_eq : (box12112_19_gram846_left.bind (run row12112Orientation.signs 26 0xb273b263b372b362b271213032b67285b1a4a19471837563b26376b2b3729172b362a15281526532b43281325132432121304210)) = box12112_19_gram847_run0 := by decide +kernel

private theorem box12112_19_gram847_run : box12112_19_gram846_left.bind (run row12112Orientation.signs 26 0xb273b263b372b362b271213032b67285b1a4a19471837563b26376b2b3729172b362a15281526532b43281325132432121304210) = box12112_19_gram847_run0 :=
  box12112_19_gram847_run0_eq

def box12112_19_gram847 : Tree 12 := .close 26 0xb273b263b372b362b271213032b67285b1a4a19471837563b26376b2b3729172b362a15281526532b43281325132432121304210
private theorem box12112_19_gram847_checked : box12112_19_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram846_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram847_run (by decide +kernel)

private def box12112_19_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram846_right.bind (run row12112Orientation.signs 15 0xb362b2717285b1a4a194718391728172a1528152b4325132432121304210))).map Grid.toRows)
private def box12112_19_gram848_run0 : Option (Grid 12) := box12112_19_gram848_run0Rows.map Grid.ofRows
private theorem box12112_19_gram848_run0_eq : (box12112_19_gram846_right.bind (run row12112Orientation.signs 15 0xb362b2717285b1a4a194718391728172a1528152b4325132432121304210)) = box12112_19_gram848_run0 := by decide +kernel

private theorem box12112_19_gram848_run : box12112_19_gram846_right.bind (run row12112Orientation.signs 15 0xb362b2717285b1a4a194718391728172a1528152b4325132432121304210) = box12112_19_gram848_run0 :=
  box12112_19_gram848_run0_eq

def box12112_19_gram848 : Tree 12 := .close 15 0xb362b2717285b1a4a194718391728172a1528152b4325132432121304210
private theorem box12112_19_gram848_checked : box12112_19_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram846_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram848_run (by decide +kernel)

def box12112_19_gram846 : Tree 12 := .split 146 0x53b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b532653243914031213053b8a2b893b632b6a8b5728572b3b583b8737563b263b3729172b362b53265324391b980213053b893b632b6728576b372b3b873b5637563b263b3729172b362906265326032b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b3629062653260329271213053b832b6728576b3b873b5637563b263b3626532b38732b676b372b3b873b263b362b38732b65186b8738673b2638163b063b362613221305120b38732b676b3b873b2635063b3626032b38732b6b873b2637263b3626532b38732b6b873b263b362b38732b6b873b263b362 2 8 (-138624396537689) box12112_19_gram847 box12112_19_gram848
private theorem box12112_19_gram846_checked : box12112_19_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram845_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram846_run box12112_19_gram846_left_eq box12112_19_gram846_right_eq box12112_19_gram847_checked box12112_19_gram848_checked

private def box12112_19_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram845_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_19_gram849_run0 : Option (Grid 12) := box12112_19_gram849_run0Rows.map Grid.ofRows
private theorem box12112_19_gram849_run0_eq : (box12112_19_gram845_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_19_gram849_run0 := by decide +kernel

private theorem box12112_19_gram849_run : box12112_19_gram845_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_19_gram849_run0 :=
  box12112_19_gram849_run0_eq

def box12112_19_gram849 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_19_gram849_checked : box12112_19_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram845_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram849_run (by decide +kernel)

def box12112_19_gram845 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (136115505433924) box12112_19_gram846 box12112_19_gram849
private theorem box12112_19_gram845_checked : box12112_19_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram843_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram845_run box12112_19_gram845_left_eq box12112_19_gram845_right_eq box12112_19_gram846_checked box12112_19_gram849_checked

def box12112_19_gram843 : Tree 12 := .split 55 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130 2 8 (-161577011761073) box12112_19_gram844 box12112_19_gram845
private theorem box12112_19_gram843_checked : box12112_19_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram842_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram843_run box12112_19_gram843_left_eq box12112_19_gram843_right_eq box12112_19_gram844_checked box12112_19_gram845_checked

private def box12112_19_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram842_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_19_gram850_run0 : Option (Grid 12) := box12112_19_gram850_run0Rows.map Grid.ofRows
private theorem box12112_19_gram850_run0_eq : (box12112_19_gram842_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_19_gram850_run0 := by decide +kernel

private theorem box12112_19_gram850_run : box12112_19_gram842_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_19_gram850_run0 :=
  box12112_19_gram850_run0_eq

def box12112_19_gram850 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_19_gram850_checked : box12112_19_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram842_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram850_run (by decide +kernel)

def box12112_19_gram842 : Tree 12 := .split 0 0x0 3 6 (159904417691896) box12112_19_gram843 box12112_19_gram850
private theorem box12112_19_gram842_checked : box12112_19_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram841_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram842_run box12112_19_gram842_left_eq box12112_19_gram842_right_eq box12112_19_gram843_checked box12112_19_gram850_checked

private def box12112_19_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram841_right.bind (run row12112Orientation.signs 18 0x927182317621321065828632813261322130612032102130321072834253823172302130))).map Grid.toRows)
private def box12112_19_gram851_run0 : Option (Grid 12) := box12112_19_gram851_run0Rows.map Grid.ofRows
private theorem box12112_19_gram851_run0_eq : (box12112_19_gram841_right.bind (run row12112Orientation.signs 18 0x927182317621321065828632813261322130612032102130321072834253823172302130)) = box12112_19_gram851_run0 := by decide +kernel

private theorem box12112_19_gram851_run : box12112_19_gram841_right.bind (run row12112Orientation.signs 18 0x927182317621321065828632813261322130612032102130321072834253823172302130) = box12112_19_gram851_run0 :=
  box12112_19_gram851_run0_eq

private def box12112_19_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram851_run0 0 0 3 6 (159904417691896) false).map Grid.toRows)
private def box12112_19_gram851_left : Option (Grid 12) := box12112_19_gram851_leftRows.map Grid.ofRows
private theorem box12112_19_gram851_left_eq : splitChild? row12112Orientation.signs box12112_19_gram851_run0 0 0 3 6 (159904417691896) false = box12112_19_gram851_left := by decide +kernel

private def box12112_19_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram851_run0 0 0 3 6 (159904417691896) true).map Grid.toRows)
private def box12112_19_gram851_right : Option (Grid 12) := box12112_19_gram851_rightRows.map Grid.ofRows
private theorem box12112_19_gram851_right_eq : splitChild? row12112Orientation.signs box12112_19_gram851_run0 0 0 3 6 (159904417691896) true = box12112_19_gram851_right := by decide +kernel

private def box12112_19_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram851_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b120b387b873b0639582b3629271b263916261326032))).map Grid.toRows)
private def box12112_19_gram852_run0 : Option (Grid 12) := box12112_19_gram852_run0Rows.map Grid.ofRows
private theorem box12112_19_gram852_run0_eq : (box12112_19_gram851_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b120b387b873b0639582b3629271b263916261326032)) = box12112_19_gram852_run0 := by decide +kernel

private def box12112_19_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram852_run0.bind (run row12112Orientation.signs 6 0xb387b873b263b362b387b873))).map Grid.toRows)
private def box12112_19_gram852_run32 : Option (Grid 12) := box12112_19_gram852_run32Rows.map Grid.ofRows
private theorem box12112_19_gram852_run32_eq : (box12112_19_gram852_run0.bind (run row12112Orientation.signs 6 0xb387b873b263b362b387b873)) = box12112_19_gram852_run32 := by decide +kernel

private theorem box12112_19_gram852_run : box12112_19_gram851_left.bind (run row12112Orientation.signs 38 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b120b387b873b0639582b3629271b263916261326032) = box12112_19_gram852_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b120b387b873b0639582b3629271b263916261326032 box12112_19_gram852_run0_eq (box12112_19_gram852_run32_eq)

private def box12112_19_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram852_run32 0 0 3 6 (136115505433924) false).map Grid.toRows)
private def box12112_19_gram852_left : Option (Grid 12) := box12112_19_gram852_leftRows.map Grid.ofRows
private theorem box12112_19_gram852_left_eq : splitChild? row12112Orientation.signs box12112_19_gram852_run32 0 0 3 6 (136115505433924) false = box12112_19_gram852_left := by decide +kernel

private def box12112_19_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram852_run32 0 0 3 6 (136115505433924) true).map Grid.toRows)
private def box12112_19_gram852_right : Option (Grid 12) := box12112_19_gram852_rightRows.map Grid.ofRows
private theorem box12112_19_gram852_right_eq : splitChild? row12112Orientation.signs box12112_19_gram852_run32 0 0 3 6 (136115505433924) true = box12112_19_gram852_right := by decide +kernel

private def box12112_19_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram852_left.bind (run row12112Orientation.signs 9 0x752172635132518676838673516265326132))).map Grid.toRows)
private def box12112_19_gram853_run0 : Option (Grid 12) := box12112_19_gram853_run0Rows.map Grid.ofRows
private theorem box12112_19_gram853_run0_eq : (box12112_19_gram852_left.bind (run row12112Orientation.signs 9 0x752172635132518676838673516265326132)) = box12112_19_gram853_run0 := by decide +kernel

private theorem box12112_19_gram853_run : box12112_19_gram852_left.bind (run row12112Orientation.signs 9 0x752172635132518676838673516265326132) = box12112_19_gram853_run0 :=
  box12112_19_gram853_run0_eq

private def box12112_19_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram853_run0 0 0 2 8 (-133759200926419) false).map Grid.toRows)
private def box12112_19_gram853_left : Option (Grid 12) := box12112_19_gram853_leftRows.map Grid.ofRows
private theorem box12112_19_gram853_left_eq : splitChild? row12112Orientation.signs box12112_19_gram853_run0 0 0 2 8 (-133759200926419) false = box12112_19_gram853_left := by decide +kernel

private def box12112_19_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram853_run0 0 0 2 8 (-133759200926419) true).map Grid.toRows)
private def box12112_19_gram853_right : Option (Grid 12) := box12112_19_gram853_rightRows.map Grid.ofRows
private theorem box12112_19_gram853_right_eq : splitChild? row12112Orientation.signs box12112_19_gram853_run0 0 0 2 8 (-133759200926419) true = box12112_19_gram853_right := by decide +kernel

private def box12112_19_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram853_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram854_run0 : Option (Grid 12) := box12112_19_gram854_run0Rows.map Grid.ofRows
private theorem box12112_19_gram854_run0_eq : (box12112_19_gram853_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram854_run0 := by decide +kernel

private theorem box12112_19_gram854_run : box12112_19_gram853_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram854_run0 :=
  box12112_19_gram854_run0_eq

def box12112_19_gram854 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram854_checked : box12112_19_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram853_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram854_run (by decide +kernel)

private def box12112_19_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram853_right.bind (run row12112Orientation.signs 4 0xb263b3627285b263))).map Grid.toRows)
private def box12112_19_gram855_run0 : Option (Grid 12) := box12112_19_gram855_run0Rows.map Grid.ofRows
private theorem box12112_19_gram855_run0_eq : (box12112_19_gram853_right.bind (run row12112Orientation.signs 4 0xb263b3627285b263)) = box12112_19_gram855_run0 := by decide +kernel

private theorem box12112_19_gram855_run : box12112_19_gram853_right.bind (run row12112Orientation.signs 4 0xb263b3627285b263) = box12112_19_gram855_run0 :=
  box12112_19_gram855_run0_eq

private def box12112_19_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram855_run0 0 0 2 3 (91298023250393) false).map Grid.toRows)
private def box12112_19_gram855_left : Option (Grid 12) := box12112_19_gram855_leftRows.map Grid.ofRows
private theorem box12112_19_gram855_left_eq : splitChild? row12112Orientation.signs box12112_19_gram855_run0 0 0 2 3 (91298023250393) false = box12112_19_gram855_left := by decide +kernel

private def box12112_19_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram855_run0 0 0 2 3 (91298023250393) true).map Grid.toRows)
private def box12112_19_gram855_right : Option (Grid 12) := box12112_19_gram855_rightRows.map Grid.ofRows
private theorem box12112_19_gram855_right_eq : splitChild? row12112Orientation.signs box12112_19_gram855_run0 0 0 2 3 (91298023250393) true = box12112_19_gram855_right := by decide +kernel

private def box12112_19_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram855_left.bind (run row12112Orientation.signs 32 0xb1a4b172a152b432432142304210a2b8a8b5b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b36293629162613251322130))).map Grid.toRows)
private def box12112_19_gram856_run0 : Option (Grid 12) := box12112_19_gram856_run0Rows.map Grid.ofRows
private theorem box12112_19_gram856_run0_eq : (box12112_19_gram855_left.bind (run row12112Orientation.signs 32 0xb1a4b172a152b432432142304210a2b8a8b5b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b36293629162613251322130)) = box12112_19_gram856_run0 := by decide +kernel

private def box12112_19_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram856_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_19_gram856_run32 : Option (Grid 12) := box12112_19_gram856_run32Rows.map Grid.ofRows
private theorem box12112_19_gram856_run32_eq : (box12112_19_gram856_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_19_gram856_run32 := by decide +kernel

private theorem box12112_19_gram856_run : box12112_19_gram855_left.bind (run row12112Orientation.signs 33 0xb1a4b172a152b432432142304210a2b8a8b5b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b36293629162613251322130) = box12112_19_gram856_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4b172a152b432432142304210a2b8a8b5b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b36293629162613251322130 box12112_19_gram856_run0_eq (box12112_19_gram856_run32_eq)

def box12112_19_gram856 : Tree 12 := .close 33 0xb1a4b172a152b432432142304210a2b8a8b5b873b563b263b372b3624031432172b3b263b372b362439165214210a194b2637263b372b36293629162613251322130
private theorem box12112_19_gram856_checked : box12112_19_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram855_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram856_run (by decide +kernel)

private def box12112_19_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram855_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram857_run0 : Option (Grid 12) := box12112_19_gram857_run0Rows.map Grid.ofRows
private theorem box12112_19_gram857_run0_eq : (box12112_19_gram855_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram857_run0 := by decide +kernel

private theorem box12112_19_gram857_run : box12112_19_gram855_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram857_run0 :=
  box12112_19_gram857_run0_eq

def box12112_19_gram857 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram857_checked : box12112_19_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram855_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram857_run (by decide +kernel)

def box12112_19_gram855 : Tree 12 := .split 4 0xb263b3627285b263 2 3 (91298023250393) box12112_19_gram856 box12112_19_gram857
private theorem box12112_19_gram855_checked : box12112_19_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram853_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram855_run box12112_19_gram855_left_eq box12112_19_gram855_right_eq box12112_19_gram856_checked box12112_19_gram857_checked

def box12112_19_gram853 : Tree 12 := .split 9 0x752172635132518676838673516265326132 2 8 (-133759200926419) box12112_19_gram854 box12112_19_gram855
private theorem box12112_19_gram853_checked : box12112_19_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram852_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram853_run box12112_19_gram853_left_eq box12112_19_gram853_right_eq box12112_19_gram854_checked box12112_19_gram855_checked

private def box12112_19_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram852_right.bind (run row12112Orientation.signs 32 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b87386737563b362726182317621b3877285759376839583b873b2638163b362936265326132))).map Grid.toRows)
private def box12112_19_gram858_run0 : Option (Grid 12) := box12112_19_gram858_run0Rows.map Grid.ofRows
private theorem box12112_19_gram858_run0_eq : (box12112_19_gram852_right.bind (run row12112Orientation.signs 32 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b87386737563b362726182317621b3877285759376839583b873b2638163b362936265326132)) = box12112_19_gram858_run0 := by decide +kernel

private def box12112_19_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram858_run0.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_19_gram858_run32 : Option (Grid 12) := box12112_19_gram858_run32Rows.map Grid.ofRows
private theorem box12112_19_gram858_run32_eq : (box12112_19_gram858_run0.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_19_gram858_run32 := by decide +kernel

private theorem box12112_19_gram858_run : box12112_19_gram852_right.bind (run row12112Orientation.signs 34 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b87386737563b362726182317621b3877285759376839583b873b2638163b362936265326132) = box12112_19_gram858_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b87386737563b362726182317621b3877285759376839583b873b2638163b362936265326132 box12112_19_gram858_run0_eq (box12112_19_gram858_run32_eq)

def box12112_19_gram858 : Tree 12 := .close 34 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b87386737563b362726182317621b3877285759376839583b873b2638163b362936265326132
private theorem box12112_19_gram858_checked : box12112_19_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram852_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram858_run (by decide +kernel)

def box12112_19_gram852 : Tree 12 := .split 38 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b120b387b873b0639582b3629271b263916261326032 3 6 (136115505433924) box12112_19_gram853 box12112_19_gram858
private theorem box12112_19_gram852_checked : box12112_19_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram851_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram852_run box12112_19_gram852_left_eq box12112_19_gram852_right_eq box12112_19_gram853_checked box12112_19_gram858_checked

private def box12112_19_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram851_right.bind (run row12112Orientation.signs 4 0x8265658365828632))).map Grid.toRows)
private def box12112_19_gram859_run0 : Option (Grid 12) := box12112_19_gram859_run0Rows.map Grid.ofRows
private theorem box12112_19_gram859_run0_eq : (box12112_19_gram851_right.bind (run row12112Orientation.signs 4 0x8265658365828632)) = box12112_19_gram859_run0 := by decide +kernel

private theorem box12112_19_gram859_run : box12112_19_gram851_right.bind (run row12112Orientation.signs 4 0x8265658365828632) = box12112_19_gram859_run0 :=
  box12112_19_gram859_run0_eq

def box12112_19_gram859 : Tree 12 := .close 4 0x8265658365828632
private theorem box12112_19_gram859_checked : box12112_19_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram851_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram859_run (by decide +kernel)

def box12112_19_gram851 : Tree 12 := .split 18 0x927182317621321065828632813261322130612032102130321072834253823172302130 3 6 (159904417691896) box12112_19_gram852 box12112_19_gram859
private theorem box12112_19_gram851_checked : box12112_19_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram841_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram851_run box12112_19_gram851_left_eq box12112_19_gram851_right_eq box12112_19_gram852_checked box12112_19_gram859_checked

def box12112_19_gram841 : Tree 12 := .split 0 0x0 2 3 (77778195911086) box12112_19_gram842 box12112_19_gram851
theorem box12112_19_gram841_checked : box12112_19_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram840_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram841_run box12112_19_gram841_left_eq box12112_19_gram841_right_eq box12112_19_gram842_checked box12112_19_gram851_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
