module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram239_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_0_gram285_run0 : Option (Grid 12) := box12112_0_gram285_run0Rows.map Grid.ofRows
private theorem box12112_0_gram285_run0_eq : (box12112_0_gram239_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_0_gram285_run0 := by decide +kernel

private theorem box12112_0_gram285_run : box12112_0_gram239_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_0_gram285_run0 :=
  box12112_0_gram285_run0_eq

private def box12112_0_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram285_run0 0 0 2 8 (-156381920337463) false).map Grid.toRows)
private def box12112_0_gram285_left : Option (Grid 12) := box12112_0_gram285_leftRows.map Grid.ofRows
private theorem box12112_0_gram285_left_eq : splitChild? row12112Orientation.signs box12112_0_gram285_run0 0 0 2 8 (-156381920337463) false = box12112_0_gram285_left := by decide +kernel

private def box12112_0_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram285_run0 0 0 2 8 (-156381920337463) true).map Grid.toRows)
private def box12112_0_gram285_right : Option (Grid 12) := box12112_0_gram285_rightRows.map Grid.ofRows
private theorem box12112_0_gram285_right_eq : splitChild? row12112Orientation.signs box12112_0_gram285_run0 0 0 2 8 (-156381920337463) true = box12112_0_gram285_right := by decide +kernel

private def box12112_0_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram285_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_0_gram286_run0 : Option (Grid 12) := box12112_0_gram286_run0Rows.map Grid.ofRows
private theorem box12112_0_gram286_run0_eq : (box12112_0_gram285_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_0_gram286_run0 := by decide +kernel

private theorem box12112_0_gram286_run : box12112_0_gram285_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_0_gram286_run0 :=
  box12112_0_gram286_run0_eq

private def box12112_0_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram286_run0 0 0 2 3 (45428816781313) false).map Grid.toRows)
private def box12112_0_gram286_left : Option (Grid 12) := box12112_0_gram286_leftRows.map Grid.ofRows
private theorem box12112_0_gram286_left_eq : splitChild? row12112Orientation.signs box12112_0_gram286_run0 0 0 2 3 (45428816781313) false = box12112_0_gram286_left := by decide +kernel

private def box12112_0_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram286_run0 0 0 2 3 (45428816781313) true).map Grid.toRows)
private def box12112_0_gram286_right : Option (Grid 12) := box12112_0_gram286_rightRows.map Grid.ofRows
private theorem box12112_0_gram286_right_eq : splitChild? row12112Orientation.signs box12112_0_gram286_run0 0 0 2 3 (45428816781313) true = box12112_0_gram286_right := by decide +kernel

private def box12112_0_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram286_left.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b387b873b173b263b362b387b873b263b387b873b3627283b2632130))).map Grid.toRows)
private def box12112_0_gram287_run0 : Option (Grid 12) := box12112_0_gram287_run0Rows.map Grid.ofRows
private theorem box12112_0_gram287_run0_eq : (box12112_0_gram286_left.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b387b873b173b263b362b387b873b263b387b873b3627283b2632130)) = box12112_0_gram287_run0 := by decide +kernel

private theorem box12112_0_gram287_run : box12112_0_gram286_left.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b387b873b173b263b362b387b873b263b387b873b3627283b2632130) = box12112_0_gram287_run0 :=
  box12112_0_gram287_run0_eq

private def box12112_0_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram287_run0 0 0 3 6 (82405307794004) false).map Grid.toRows)
private def box12112_0_gram287_left : Option (Grid 12) := box12112_0_gram287_leftRows.map Grid.ofRows
private theorem box12112_0_gram287_left_eq : splitChild? row12112Orientation.signs box12112_0_gram287_run0 0 0 3 6 (82405307794004) false = box12112_0_gram287_left := by decide +kernel

private def box12112_0_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram287_run0 0 0 3 6 (82405307794004) true).map Grid.toRows)
private def box12112_0_gram287_right : Option (Grid 12) := box12112_0_gram287_rightRows.map Grid.ofRows
private theorem box12112_0_gram287_right_eq : splitChild? row12112Orientation.signs box12112_0_gram287_run0 0 0 3 6 (82405307794004) true = box12112_0_gram287_right := by decide +kernel

private def box12112_0_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram287_left.bind (run row12112Orientation.signs 5 0x7563b263768365326132))).map Grid.toRows)
private def box12112_0_gram288_run0 : Option (Grid 12) := box12112_0_gram288_run0Rows.map Grid.ofRows
private theorem box12112_0_gram288_run0_eq : (box12112_0_gram287_left.bind (run row12112Orientation.signs 5 0x7563b263768365326132)) = box12112_0_gram288_run0 := by decide +kernel

private theorem box12112_0_gram288_run : box12112_0_gram287_left.bind (run row12112Orientation.signs 5 0x7563b263768365326132) = box12112_0_gram288_run0 :=
  box12112_0_gram288_run0_eq

private def box12112_0_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram288_run0 0 0 2 8 (-180177260714722) false).map Grid.toRows)
private def box12112_0_gram288_left : Option (Grid 12) := box12112_0_gram288_leftRows.map Grid.ofRows
private theorem box12112_0_gram288_left_eq : splitChild? row12112Orientation.signs box12112_0_gram288_run0 0 0 2 8 (-180177260714722) false = box12112_0_gram288_left := by decide +kernel

private def box12112_0_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram288_run0 0 0 2 8 (-180177260714722) true).map Grid.toRows)
private def box12112_0_gram288_right : Option (Grid 12) := box12112_0_gram288_rightRows.map Grid.ofRows
private theorem box12112_0_gram288_right_eq : splitChild? row12112Orientation.signs box12112_0_gram288_run0 0 0 2 8 (-180177260714722) true = box12112_0_gram288_right := by decide +kernel

private def box12112_0_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram288_left.bind (run row12112Orientation.signs 32 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386728532857563b263865376b2b3726532538672857563b263865376b2b38753867283b873b36286528632))).map Grid.toRows)
private def box12112_0_gram289_run0 : Option (Grid 12) := box12112_0_gram289_run0Rows.map Grid.ofRows
private theorem box12112_0_gram289_run0_eq : (box12112_0_gram288_left.bind (run row12112Orientation.signs 32 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386728532857563b263865376b2b3726532538672857563b263865376b2b38753867283b873b36286528632)) = box12112_0_gram289_run0 := by decide +kernel

private def box12112_0_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram289_run0.bind (run row12112Orientation.signs 32 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386))).map Grid.toRows)
private def box12112_0_gram289_run32 : Option (Grid 12) := box12112_0_gram289_run32Rows.map Grid.ofRows
private theorem box12112_0_gram289_run32_eq : (box12112_0_gram289_run0.bind (run row12112Orientation.signs 32 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386)) = box12112_0_gram289_run32 := by decide +kernel

private def box12112_0_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram289_run32.bind (run row12112Orientation.signs 16 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283))).map Grid.toRows)
private def box12112_0_gram289_run64 : Option (Grid 12) := box12112_0_gram289_run64Rows.map Grid.ofRows
private theorem box12112_0_gram289_run64_eq : (box12112_0_gram289_run32.bind (run row12112Orientation.signs 16 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283)) = box12112_0_gram289_run64 := by decide +kernel

private theorem box12112_0_gram289_run : box12112_0_gram288_left.bind (run row12112Orientation.signs 80 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386728532857563b263865376b2b3726532538672857563b263865376b2b38753867283b873b36286528632) = box12112_0_gram289_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386728532857563b263865376b2b3726532538672857563b263865376b2b38753867283b873b36286528632 box12112_0_gram289_run0_eq (run_from_eq row12112Orientation.signs 32 16 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386 box12112_0_gram289_run32_eq (box12112_0_gram289_run64_eq))

private def box12112_0_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram289_run64 0 0 2 3 (28188263028712) false).map Grid.toRows)
private def box12112_0_gram289_left : Option (Grid 12) := box12112_0_gram289_leftRows.map Grid.ofRows
private theorem box12112_0_gram289_left_eq : splitChild? row12112Orientation.signs box12112_0_gram289_run64 0 0 2 3 (28188263028712) false = box12112_0_gram289_left := by decide +kernel

private def box12112_0_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram289_run64 0 0 2 3 (28188263028712) true).map Grid.toRows)
private def box12112_0_gram289_right : Option (Grid 12) := box12112_0_gram289_rightRows.map Grid.ofRows
private theorem box12112_0_gram289_right_eq : splitChild? row12112Orientation.signs box12112_0_gram289_run64 0 0 2 3 (28188263028712) true = box12112_0_gram289_right := by decide +kernel

private def box12112_0_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram289_left.bind (run row12112Orientation.signs 32 0xb1a5a165a194a6b3b583b873a653b3729172b362a352b532b132a132713251325120a3b853b8a2b892b6b9869286a8b5a285728582b372b3b983b583b873b5637563b2635063865376b2b372b362653260322130))).map Grid.toRows)
private def box12112_0_gram290_run0 : Option (Grid 12) := box12112_0_gram290_run0Rows.map Grid.ofRows
private theorem box12112_0_gram290_run0_eq : (box12112_0_gram289_left.bind (run row12112Orientation.signs 32 0xb1a5a165a194a6b3b583b873a653b3729172b362a352b532b132a132713251325120a3b853b8a2b892b6b9869286a8b5a285728582b372b3b983b583b873b5637563b2635063865376b2b372b362653260322130)) = box12112_0_gram290_run0 := by decide +kernel

private def box12112_0_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram290_run0.bind (run row12112Orientation.signs 10 0xb1a5a165a194a6b3b583b873a653b3729172b362))).map Grid.toRows)
private def box12112_0_gram290_run32 : Option (Grid 12) := box12112_0_gram290_run32Rows.map Grid.ofRows
private theorem box12112_0_gram290_run32_eq : (box12112_0_gram290_run0.bind (run row12112Orientation.signs 10 0xb1a5a165a194a6b3b583b873a653b3729172b362)) = box12112_0_gram290_run32 := by decide +kernel

private theorem box12112_0_gram290_run : box12112_0_gram289_left.bind (run row12112Orientation.signs 42 0xb1a5a165a194a6b3b583b873a653b3729172b362a352b532b132a132713251325120a3b853b8a2b892b6b9869286a8b5a285728582b372b3b983b583b873b5637563b2635063865376b2b372b362653260322130) = box12112_0_gram290_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a5a165a194a6b3b583b873a653b3729172b362a352b532b132a132713251325120a3b853b8a2b892b6b9869286a8b5a285728582b372b3b983b583b873b5637563b2635063865376b2b372b362653260322130 box12112_0_gram290_run0_eq (box12112_0_gram290_run32_eq)

def box12112_0_gram290 : Tree 12 := .close 42 0xb1a5a165a194a6b3b583b873a653b3729172b362a352b532b132a132713251325120a3b853b8a2b892b6b9869286a8b5a285728582b372b3b983b583b873b5637563b2635063865376b2b372b362653260322130
private theorem box12112_0_gram290_checked : box12112_0_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram290_run (by decide +kernel)

private def box12112_0_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram289_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_0_gram291_run0 : Option (Grid 12) := box12112_0_gram291_run0Rows.map Grid.ofRows
private theorem box12112_0_gram291_run0_eq : (box12112_0_gram289_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_0_gram291_run0 := by decide +kernel

private theorem box12112_0_gram291_run : box12112_0_gram289_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_0_gram291_run0 :=
  box12112_0_gram291_run0_eq

def box12112_0_gram291 : Tree 12 := .close 1 0x8032
private theorem box12112_0_gram291_checked : box12112_0_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram289_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram291_run (by decide +kernel)

def box12112_0_gram289 : Tree 12 := .split 80 0xa3b753867285936572837563b26376b2b372b36265325386a8b5728532857283b5637563b263865376b2b372b3626532958653867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b362653253867285328572837563b263865376b2b372b36265325386728532857563b263865376b2b3726532538672857563b263865376b2b38753867283b873b36286528632 2 3 (28188263028712) box12112_0_gram290 box12112_0_gram291
private theorem box12112_0_gram289_checked : box12112_0_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram289_run box12112_0_gram289_left_eq box12112_0_gram289_right_eq box12112_0_gram290_checked box12112_0_gram291_checked

private def box12112_0_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram288_right.bind (run row12112Orientation.signs 32 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721a2b8728572b3b8737563b263b372b362a8b5a285728576b3b873b563b263b372b36275b8a8b57285b873b5637563b26376b2b372b362b263b3727285b263b362))).map Grid.toRows)
private def box12112_0_gram292_run0 : Option (Grid 12) := box12112_0_gram292_run0Rows.map Grid.ofRows
private theorem box12112_0_gram292_run0_eq : (box12112_0_gram288_right.bind (run row12112Orientation.signs 32 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721a2b8728572b3b8737563b263b372b362a8b5a285728576b3b873b563b263b372b36275b8a8b57285b873b5637563b26376b2b372b362b263b3727285b263b362)) = box12112_0_gram292_run0 := by decide +kernel

private def box12112_0_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram292_run0.bind (run row12112Orientation.signs 32 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721))).map Grid.toRows)
private def box12112_0_gram292_run32 : Option (Grid 12) := box12112_0_gram292_run32Rows.map Grid.ofRows
private theorem box12112_0_gram292_run32_eq : (box12112_0_gram292_run0.bind (run row12112Orientation.signs 32 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721)) = box12112_0_gram292_run32 := by decide +kernel

private def box12112_0_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram292_run32.bind (run row12112Orientation.signs 14 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b8))).map Grid.toRows)
private def box12112_0_gram292_run64 : Option (Grid 12) := box12112_0_gram292_run64Rows.map Grid.ofRows
private theorem box12112_0_gram292_run64_eq : (box12112_0_gram292_run32.bind (run row12112Orientation.signs 14 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b8)) = box12112_0_gram292_run64 := by decide +kernel

private theorem box12112_0_gram292_run : box12112_0_gram288_right.bind (run row12112Orientation.signs 78 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721a2b8728572b3b8737563b263b372b362a8b5a285728576b3b873b563b263b372b36275b8a8b57285b873b5637563b26376b2b372b362b263b3727285b263b362) = box12112_0_gram292_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721a2b8728572b3b8737563b263b372b362a8b5a285728576b3b873b563b263b372b36275b8a8b57285b873b5637563b26376b2b372b362b263b3727285b263b362 box12112_0_gram292_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721 box12112_0_gram292_run32_eq (box12112_0_gram292_run64_eq))

def box12112_0_gram292 : Tree 12 := .close 78 0x3251213051ba32b6b1a5a194b3729172b532a132713251322130a3b853b8a2b832b6a285728572b3b873b5637563b26376b2a3b2b372b362a852a352a2b8a3b7a285728572b3b8737563b263516376b251b2b372b362a852b132a721a2b8728572b3b8737563b263b372b362a8b5a285728576b3b873b563b263b372b36275b8a8b57285b873b5637563b26376b2b372b362b263b3727285b263b362
private theorem box12112_0_gram292_checked : box12112_0_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram292_run (by decide +kernel)

def box12112_0_gram288 : Tree 12 := .split 5 0x7563b263768365326132 2 8 (-180177260714722) box12112_0_gram289 box12112_0_gram292
private theorem box12112_0_gram288_checked : box12112_0_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram288_run box12112_0_gram288_left_eq box12112_0_gram288_right_eq box12112_0_gram289_checked box12112_0_gram292_checked

private def box12112_0_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram287_right.bind (run row12112Orientation.signs 32 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b362b387a8b5b873b563b263b3626532))).map Grid.toRows)
private def box12112_0_gram293_run0 : Option (Grid 12) := box12112_0_gram293_run0Rows.map Grid.ofRows
private theorem box12112_0_gram293_run0_eq : (box12112_0_gram287_right.bind (run row12112Orientation.signs 32 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b362b387a8b5b873b563b263b3626532)) = box12112_0_gram293_run0 := by decide +kernel

private def box12112_0_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram293_run0.bind (run row12112Orientation.signs 32 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583))).map Grid.toRows)
private def box12112_0_gram293_run32 : Option (Grid 12) := box12112_0_gram293_run32Rows.map Grid.ofRows
private theorem box12112_0_gram293_run32_eq : (box12112_0_gram293_run0.bind (run row12112Orientation.signs 32 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583)) = box12112_0_gram293_run32 := by decide +kernel

private def box12112_0_gram293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram293_run32.bind (run row12112Orientation.signs 15 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532))).map Grid.toRows)
private def box12112_0_gram293_run64 : Option (Grid 12) := box12112_0_gram293_run64Rows.map Grid.ofRows
private theorem box12112_0_gram293_run64_eq : (box12112_0_gram293_run32.bind (run row12112Orientation.signs 15 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532)) = box12112_0_gram293_run64 := by decide +kernel

private theorem box12112_0_gram293_run : box12112_0_gram287_right.bind (run row12112Orientation.signs 79 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b362b387a8b5b873b563b263b3626532) = box12112_0_gram293_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b362b387a8b5b873b563b263b3626532 box12112_0_gram293_run0_eq (run_from_eq row12112Orientation.signs 32 15 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583 box12112_0_gram293_run32_eq (box12112_0_gram293_run64_eq))

def box12112_0_gram293 : Tree 12 := .close 79 0x532151ba21bab1a5a165b583b873b563b263a263a253b372b362a3526532b13261325132a3212130a6b853b8a2b832b6a8b5728551a4b583b873b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b3626532a3b853b8a3b7b387a28576b3b873b563b263b3626532a7b853b8b387b873b563b263b362b387a8b5b873b563b263b3626532
private theorem box12112_0_gram293_checked : box12112_0_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram293_run (by decide +kernel)

def box12112_0_gram287 : Tree 12 := .split 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b387b873b173b263b362b387b873b263b387b873b3627283b2632130 3 6 (82405307794004) box12112_0_gram288 box12112_0_gram293
private theorem box12112_0_gram287_checked : box12112_0_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram286_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram287_run box12112_0_gram287_left_eq box12112_0_gram287_right_eq box12112_0_gram288_checked box12112_0_gram293_checked

private def box12112_0_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram286_right.bind (run row12112Orientation.signs 32 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a94182317521a2857285a194b263a172917281328231b387a28572857183b873b37281525132823175215120b3877283b2635063b832653281325132603282312130))).map Grid.toRows)
private def box12112_0_gram294_run0 : Option (Grid 12) := box12112_0_gram294_run0Rows.map Grid.ofRows
private theorem box12112_0_gram294_run0_eq : (box12112_0_gram286_right.bind (run row12112Orientation.signs 32 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a94182317521a2857285a194b263a172917281328231b387a28572857183b873b37281525132823175215120b3877283b2635063b832653281325132603282312130)) = box12112_0_gram294_run0 := by decide +kernel

private def box12112_0_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram294_run0.bind (run row12112Orientation.signs 32 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a941))).map Grid.toRows)
private def box12112_0_gram294_run32 : Option (Grid 12) := box12112_0_gram294_run32Rows.map Grid.ofRows
private theorem box12112_0_gram294_run32_eq : (box12112_0_gram294_run0.bind (run row12112Orientation.signs 32 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a941)) = box12112_0_gram294_run32 := by decide +kernel

private def box12112_0_gram294_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram294_run32.bind (run row12112Orientation.signs 12 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263))).map Grid.toRows)
private def box12112_0_gram294_run64 : Option (Grid 12) := box12112_0_gram294_run64Rows.map Grid.ofRows
private theorem box12112_0_gram294_run64_eq : (box12112_0_gram294_run32.bind (run row12112Orientation.signs 12 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263)) = box12112_0_gram294_run64 := by decide +kernel

private theorem box12112_0_gram294_run : box12112_0_gram286_right.bind (run row12112Orientation.signs 76 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a94182317521a2857285a194b263a172917281328231b387a28572857183b873b37281525132823175215120b3877283b2635063b832653281325132603282312130) = box12112_0_gram294_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a94182317521a2857285a194b263a172917281328231b387a28572857183b873b37281525132823175215120b3877283b2635063b832653281325132603282312130 box12112_0_gram294_run0_eq (run_from_eq row12112Orientation.signs 32 12 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a941 box12112_0_gram294_run32_eq (box12112_0_gram294_run64_eq))

def box12112_0_gram294 : Tree 12 := .close 76 0x83b7b3a5b563b372b321a321a3b6b1a57285a194b563b263a653a253b372b172a1729172a251a32175baa6b7a3b7a3877285a194b173b563b26376b2b372a17291727632a251a941a72175217285a194b263b372a172a94182317521a2857285a194b263a172917281328231b387a28572857183b873b37281525132823175215120b3877283b2635063b832653281325132603282312130
private theorem box12112_0_gram294_checked : box12112_0_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram286_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram294_run (by decide +kernel)

def box12112_0_gram286 : Tree 12 := .split 1 0x8652 2 3 (45428816781313) box12112_0_gram287 box12112_0_gram294
private theorem box12112_0_gram286_checked : box12112_0_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram285_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram286_run box12112_0_gram286_left_eq box12112_0_gram286_right_eq box12112_0_gram287_checked box12112_0_gram294_checked

private theorem box12112_0_gram295_run : box12112_0_gram285_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram285_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram285_right

private def box12112_0_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram285_right 0 0 2 3 (45428816781313) false).map Grid.toRows)
private def box12112_0_gram295_left : Option (Grid 12) := box12112_0_gram295_leftRows.map Grid.ofRows
private theorem box12112_0_gram295_left_eq : splitChild? row12112Orientation.signs box12112_0_gram285_right 0 0 2 3 (45428816781313) false = box12112_0_gram295_left := by decide +kernel

private def box12112_0_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram285_right 0 0 2 3 (45428816781313) true).map Grid.toRows)
private def box12112_0_gram295_right : Option (Grid 12) := box12112_0_gram295_rightRows.map Grid.ofRows
private theorem box12112_0_gram295_right_eq : splitChild? row12112Orientation.signs box12112_0_gram285_right 0 0 2 3 (45428816781313) true = box12112_0_gram295_right := by decide +kernel

private def box12112_0_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram295_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130))).map Grid.toRows)
private def box12112_0_gram296_run0 : Option (Grid 12) := box12112_0_gram296_run0Rows.map Grid.ofRows
private theorem box12112_0_gram296_run0_eq : (box12112_0_gram295_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130)) = box12112_0_gram296_run0 := by decide +kernel

private theorem box12112_0_gram296_run : box12112_0_gram295_left.bind (run row12112Orientation.signs 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130) = box12112_0_gram296_run0 :=
  box12112_0_gram296_run0_eq

private def box12112_0_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram296_run0 0 0 3 6 (82405307794004) false).map Grid.toRows)
private def box12112_0_gram296_left : Option (Grid 12) := box12112_0_gram296_leftRows.map Grid.ofRows
private theorem box12112_0_gram296_left_eq : splitChild? row12112Orientation.signs box12112_0_gram296_run0 0 0 3 6 (82405307794004) false = box12112_0_gram296_left := by decide +kernel

private def box12112_0_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram296_run0 0 0 3 6 (82405307794004) true).map Grid.toRows)
private def box12112_0_gram296_right : Option (Grid 12) := box12112_0_gram296_rightRows.map Grid.ofRows
private theorem box12112_0_gram296_right_eq : splitChild? row12112Orientation.signs box12112_0_gram296_run0 0 0 3 6 (82405307794004) true = box12112_0_gram296_right := by decide +kernel

private def box12112_0_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram296_left.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132213053b8a2b832b6a8b5a285728582b3b583b8737563b26376b2b372b362a852a2b8a8b5a285728582b372b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b87285b873b5637563b2637263b372b362728576837563b2637263516265326132))).map Grid.toRows)
private def box12112_0_gram297_run0 : Option (Grid 12) := box12112_0_gram297_run0Rows.map Grid.ofRows
private theorem box12112_0_gram297_run0_eq : (box12112_0_gram296_left.bind (run row12112Orientation.signs 32 0x217371b2b1a2a152b1325132213053b8a2b832b6a8b5a285728582b3b583b8737563b26376b2b372b362a852a2b8a8b5a285728582b372b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b87285b873b5637563b2637263b372b362728576837563b2637263516265326132)) = box12112_0_gram297_run0 := by decide +kernel

private def box12112_0_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram297_run0.bind (run row12112Orientation.signs 27 0x217371b2b1a2a152b1325132213053b8a2b832b6a8b5a285728582b3b583b8737563b26376b2b372b362a852a2b8a8b5a285728582b3))).map Grid.toRows)
private def box12112_0_gram297_run32 : Option (Grid 12) := box12112_0_gram297_run32Rows.map Grid.ofRows
private theorem box12112_0_gram297_run32_eq : (box12112_0_gram297_run0.bind (run row12112Orientation.signs 27 0x217371b2b1a2a152b1325132213053b8a2b832b6a8b5a285728582b3b583b8737563b26376b2b372b362a852a2b8a8b5a285728582b3)) = box12112_0_gram297_run32 := by decide +kernel

private theorem box12112_0_gram297_run : box12112_0_gram296_left.bind (run row12112Orientation.signs 59 0x217371b2b1a2a152b1325132213053b8a2b832b6a8b5a285728582b3b583b8737563b26376b2b372b362a852a2b8a8b5a285728582b372b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b87285b873b5637563b2637263b372b362728576837563b2637263516265326132) = box12112_0_gram297_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x217371b2b1a2a152b1325132213053b8a2b832b6a8b5a285728582b3b583b8737563b26376b2b372b362a852a2b8a8b5a285728582b372b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b87285b873b5637563b2637263b372b362728576837563b2637263516265326132 box12112_0_gram297_run0_eq (box12112_0_gram297_run32_eq)

def box12112_0_gram297 : Tree 12 := .close 59 0x217371b2b1a2a152b1325132213053b8a2b832b6a8b5a285728582b3b583b8737563b26376b2b372b362a852a2b8a8b5a285728582b372b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b87285b873b5637563b2637263b372b362728576837563b2637263516265326132
private theorem box12112_0_gram297_checked : box12112_0_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram296_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram297_run (by decide +kernel)

private def box12112_0_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram296_right.bind (run row12112Orientation.signs 9 0x32b6b2737263b372b36272857563b2636532))).map Grid.toRows)
private def box12112_0_gram298_run0 : Option (Grid 12) := box12112_0_gram298_run0Rows.map Grid.ofRows
private theorem box12112_0_gram298_run0_eq : (box12112_0_gram296_right.bind (run row12112Orientation.signs 9 0x32b6b2737263b372b36272857563b2636532)) = box12112_0_gram298_run0 := by decide +kernel

private theorem box12112_0_gram298_run : box12112_0_gram296_right.bind (run row12112Orientation.signs 9 0x32b6b2737263b372b36272857563b2636532) = box12112_0_gram298_run0 :=
  box12112_0_gram298_run0_eq

def box12112_0_gram298 : Tree 12 := .close 9 0x32b6b2737263b372b36272857563b2636532
private theorem box12112_0_gram298_checked : box12112_0_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram296_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram298_run (by decide +kernel)

def box12112_0_gram296 : Tree 12 := .split 15 0xb387b873b362b387b873b263b362b387b873b263b387b873b362b2632130 3 6 (82405307794004) box12112_0_gram297 box12112_0_gram298
private theorem box12112_0_gram296_checked : box12112_0_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram296_run box12112_0_gram296_left_eq box12112_0_gram296_right_eq box12112_0_gram297_checked box12112_0_gram298_checked

private def box12112_0_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram295_right.bind (run row12112Orientation.signs 10 0x9271917251325120728572835063653260322130))).map Grid.toRows)
private def box12112_0_gram299_run0 : Option (Grid 12) := box12112_0_gram299_run0Rows.map Grid.ofRows
private theorem box12112_0_gram299_run0_eq : (box12112_0_gram295_right.bind (run row12112Orientation.signs 10 0x9271917251325120728572835063653260322130)) = box12112_0_gram299_run0 := by decide +kernel

private theorem box12112_0_gram299_run : box12112_0_gram295_right.bind (run row12112Orientation.signs 10 0x9271917251325120728572835063653260322130) = box12112_0_gram299_run0 :=
  box12112_0_gram299_run0_eq

private def box12112_0_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram299_run0 0 0 3 6 (82405307794004) false).map Grid.toRows)
private def box12112_0_gram299_left : Option (Grid 12) := box12112_0_gram299_leftRows.map Grid.ofRows
private theorem box12112_0_gram299_left_eq : splitChild? row12112Orientation.signs box12112_0_gram299_run0 0 0 3 6 (82405307794004) false = box12112_0_gram299_left := by decide +kernel

private def box12112_0_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram299_run0 0 0 3 6 (82405307794004) true).map Grid.toRows)
private def box12112_0_gram299_right : Option (Grid 12) := box12112_0_gram299_rightRows.map Grid.ofRows
private theorem box12112_0_gram299_right_eq : splitChild? row12112Orientation.signs box12112_0_gram299_run0 0 0 3 6 (82405307794004) true = box12112_0_gram299_right := by decide +kernel

private def box12112_0_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram299_left.bind (run row12112Orientation.signs 5 0x75637263768365326132))).map Grid.toRows)
private def box12112_0_gram300_run0 : Option (Grid 12) := box12112_0_gram300_run0Rows.map Grid.ofRows
private theorem box12112_0_gram300_run0_eq : (box12112_0_gram299_left.bind (run row12112Orientation.signs 5 0x75637263768365326132)) = box12112_0_gram300_run0 := by decide +kernel

private theorem box12112_0_gram300_run : box12112_0_gram299_left.bind (run row12112Orientation.signs 5 0x75637263768365326132) = box12112_0_gram300_run0 :=
  box12112_0_gram300_run0_eq

private def box12112_0_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram300_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram300_left : Option (Grid 12) := box12112_0_gram300_leftRows.map Grid.ofRows
private theorem box12112_0_gram300_left_eq : splitChild? row12112Orientation.signs box12112_0_gram300_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram300_left := by decide +kernel

private def box12112_0_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram300_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram300_right : Option (Grid 12) := box12112_0_gram300_rightRows.map Grid.ofRows
private theorem box12112_0_gram300_right_eq : splitChild? row12112Orientation.signs box12112_0_gram300_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram300_right := by decide +kernel

private def box12112_0_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram300_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b165b26372857283))).map Grid.toRows)
private def box12112_0_gram301_run0 : Option (Grid 12) := box12112_0_gram301_run0Rows.map Grid.ofRows
private theorem box12112_0_gram301_run0_eq : (box12112_0_gram300_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b165b26372857283)) = box12112_0_gram301_run0 := by decide +kernel

private theorem box12112_0_gram301_run : box12112_0_gram300_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b165b26372857283) = box12112_0_gram301_run0 :=
  box12112_0_gram301_run0_eq

private def box12112_0_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram301_run0 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram301_left : Option (Grid 12) := box12112_0_gram301_leftRows.map Grid.ofRows
private theorem box12112_0_gram301_left_eq : splitChild? row12112Orientation.signs box12112_0_gram301_run0 0 0 2 3 (61338286135015) false = box12112_0_gram301_left := by decide +kernel

private def box12112_0_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram301_run0 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram301_right : Option (Grid 12) := box12112_0_gram301_rightRows.map Grid.ofRows
private theorem box12112_0_gram301_right_eq : splitChild? row12112Orientation.signs box12112_0_gram301_run0 0 0 2 3 (61338286135015) true = box12112_0_gram301_right := by decide +kernel

private def box12112_0_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram301_left.bind (run row12112Orientation.signs 19 0xb362b271b1a57285a19472837183b563b263b372b36291628152753265328132613251322130))).map Grid.toRows)
private def box12112_0_gram302_run0 : Option (Grid 12) := box12112_0_gram302_run0Rows.map Grid.ofRows
private theorem box12112_0_gram302_run0_eq : (box12112_0_gram301_left.bind (run row12112Orientation.signs 19 0xb362b271b1a57285a19472837183b563b263b372b36291628152753265328132613251322130)) = box12112_0_gram302_run0 := by decide +kernel

private theorem box12112_0_gram302_run : box12112_0_gram301_left.bind (run row12112Orientation.signs 19 0xb362b271b1a57285a19472837183b563b263b372b36291628152753265328132613251322130) = box12112_0_gram302_run0 :=
  box12112_0_gram302_run0_eq

def box12112_0_gram302 : Tree 12 := .close 19 0xb362b271b1a57285a19472837183b563b263b372b36291628152753265328132613251322130
private theorem box12112_0_gram302_checked : box12112_0_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram302_run (by decide +kernel)

private def box12112_0_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram301_right.bind (run row12112Orientation.signs 17 0xb362b271b1a57285a19472837183b5637563b3729162815265328132613251322130))).map Grid.toRows)
private def box12112_0_gram303_run0 : Option (Grid 12) := box12112_0_gram303_run0Rows.map Grid.ofRows
private theorem box12112_0_gram303_run0_eq : (box12112_0_gram301_right.bind (run row12112Orientation.signs 17 0xb362b271b1a57285a19472837183b5637563b3729162815265328132613251322130)) = box12112_0_gram303_run0 := by decide +kernel

private theorem box12112_0_gram303_run : box12112_0_gram301_right.bind (run row12112Orientation.signs 17 0xb362b271b1a57285a19472837183b5637563b3729162815265328132613251322130) = box12112_0_gram303_run0 :=
  box12112_0_gram303_run0_eq

def box12112_0_gram303 : Tree 12 := .close 17 0xb362b271b1a57285a19472837183b5637563b3729162815265328132613251322130
private theorem box12112_0_gram303_checked : box12112_0_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram303_run (by decide +kernel)

def box12112_0_gram301 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b165b26372857283 2 3 (61338286135015) box12112_0_gram302 box12112_0_gram303
private theorem box12112_0_gram301_checked : box12112_0_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram300_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram301_run box12112_0_gram301_left_eq box12112_0_gram301_right_eq box12112_0_gram302_checked box12112_0_gram303_checked

private def box12112_0_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram300_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285))).map Grid.toRows)
private def box12112_0_gram304_run0 : Option (Grid 12) := box12112_0_gram304_run0Rows.map Grid.ofRows
private theorem box12112_0_gram304_run0_eq : (box12112_0_gram300_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285)) = box12112_0_gram304_run0 := by decide +kernel

private theorem box12112_0_gram304_run : box12112_0_gram300_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285) = box12112_0_gram304_run0 :=
  box12112_0_gram304_run0_eq

private def box12112_0_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram304_run0 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram304_left : Option (Grid 12) := box12112_0_gram304_leftRows.map Grid.ofRows
private theorem box12112_0_gram304_left_eq : splitChild? row12112Orientation.signs box12112_0_gram304_run0 0 0 2 3 (61338286135015) false = box12112_0_gram304_left := by decide +kernel

private def box12112_0_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram304_run0 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram304_right : Option (Grid 12) := box12112_0_gram304_rightRows.map Grid.ofRows
private theorem box12112_0_gram304_right_eq : splitChild? row12112Orientation.signs box12112_0_gram304_run0 0 0 2 3 (61338286135015) true = box12112_0_gram304_right := by decide +kernel

private def box12112_0_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram304_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b263b37291626532613251322130))).map Grid.toRows)
private def box12112_0_gram305_run0 : Option (Grid 12) := box12112_0_gram305_run0Rows.map Grid.ofRows
private theorem box12112_0_gram305_run0_eq : (box12112_0_gram304_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b263b37291626532613251322130)) = box12112_0_gram305_run0 := by decide +kernel

private theorem box12112_0_gram305_run : box12112_0_gram304_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b263b37291626532613251322130) = box12112_0_gram305_run0 :=
  box12112_0_gram305_run0_eq

def box12112_0_gram305 : Tree 12 := .close 12 0x21b7b1a5a1947283b563b263b37291626532613251322130
private theorem box12112_0_gram305_checked : box12112_0_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram305_run (by decide +kernel)

private def box12112_0_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram304_right.bind (run row12112Orientation.signs 24 0x21b7b1a571838173b563b26371b2b372b321b1a57285a1947283b5637563b263b3729162815265328132613251322130))).map Grid.toRows)
private def box12112_0_gram306_run0 : Option (Grid 12) := box12112_0_gram306_run0Rows.map Grid.ofRows
private theorem box12112_0_gram306_run0_eq : (box12112_0_gram304_right.bind (run row12112Orientation.signs 24 0x21b7b1a571838173b563b26371b2b372b321b1a57285a1947283b5637563b263b3729162815265328132613251322130)) = box12112_0_gram306_run0 := by decide +kernel

private theorem box12112_0_gram306_run : box12112_0_gram304_right.bind (run row12112Orientation.signs 24 0x21b7b1a571838173b563b26371b2b372b321b1a57285a1947283b5637563b263b3729162815265328132613251322130) = box12112_0_gram306_run0 :=
  box12112_0_gram306_run0_eq

def box12112_0_gram306 : Tree 12 := .close 24 0x21b7b1a571838173b563b26371b2b372b321b1a57285a1947283b5637563b263b3729162815265328132613251322130
private theorem box12112_0_gram306_checked : box12112_0_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram306_run (by decide +kernel)

def box12112_0_gram304 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b2637285 2 3 (61338286135015) box12112_0_gram305 box12112_0_gram306
private theorem box12112_0_gram304_checked : box12112_0_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram300_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram304_run box12112_0_gram304_left_eq box12112_0_gram304_right_eq box12112_0_gram305_checked box12112_0_gram306_checked

def box12112_0_gram300 : Tree 12 := .split 5 0x75637263768365326132 2 8 (-132586579960204) box12112_0_gram301 box12112_0_gram304
private theorem box12112_0_gram300_checked : box12112_0_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram299_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram300_run box12112_0_gram300_left_eq box12112_0_gram300_right_eq box12112_0_gram301_checked box12112_0_gram304_checked

private def box12112_0_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram299_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b063a1947683916265326132))).map Grid.toRows)
private def box12112_0_gram307_run0 : Option (Grid 12) := box12112_0_gram307_run0Rows.map Grid.ofRows
private theorem box12112_0_gram307_run0_eq : (box12112_0_gram299_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b063a1947683916265326132)) = box12112_0_gram307_run0 := by decide +kernel

private theorem box12112_0_gram307_run : box12112_0_gram299_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b063a1947683916265326132) = box12112_0_gram307_run0 :=
  box12112_0_gram307_run0_eq

private def box12112_0_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram307_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram307_left : Option (Grid 12) := box12112_0_gram307_leftRows.map Grid.ofRows
private theorem box12112_0_gram307_left_eq : splitChild? row12112Orientation.signs box12112_0_gram307_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram307_left := by decide +kernel

private def box12112_0_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram307_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram307_right : Option (Grid 12) := box12112_0_gram307_rightRows.map Grid.ofRows
private theorem box12112_0_gram307_right_eq : splitChild? row12112Orientation.signs box12112_0_gram307_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram307_right := by decide +kernel

private def box12112_0_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram307_left.bind (run row12112Orientation.signs 32 0xa2b1a25151bab1a5a194b563b263b372b1729172a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b263b372b36275b87285b873b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b36272857283b263b372b362))).map Grid.toRows)
private def box12112_0_gram308_run0 : Option (Grid 12) := box12112_0_gram308_run0Rows.map Grid.ofRows
private theorem box12112_0_gram308_run0_eq : (box12112_0_gram307_left.bind (run row12112Orientation.signs 32 0xa2b1a25151bab1a5a194b563b263b372b1729172a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b263b372b36275b87285b873b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b36272857283b263b372b362)) = box12112_0_gram308_run0 := by decide +kernel

private def box12112_0_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram308_run0.bind (run row12112Orientation.signs 19 0xa2b1a25151bab1a5a194b563b263b372b1729172a941728572b37563b2637263b372b362a152))).map Grid.toRows)
private def box12112_0_gram308_run32 : Option (Grid 12) := box12112_0_gram308_run32Rows.map Grid.ofRows
private theorem box12112_0_gram308_run32_eq : (box12112_0_gram308_run0.bind (run row12112Orientation.signs 19 0xa2b1a25151bab1a5a194b563b263b372b1729172a941728572b37563b2637263b372b362a152)) = box12112_0_gram308_run32 := by decide +kernel

private theorem box12112_0_gram308_run : box12112_0_gram307_left.bind (run row12112Orientation.signs 51 0xa2b1a25151bab1a5a194b563b263b372b1729172a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b263b372b36275b87285b873b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b36272857283b263b372b362) = box12112_0_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa2b1a25151bab1a5a194b563b263b372b1729172a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b263b372b36275b87285b873b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b36272857283b263b372b362 box12112_0_gram308_run0_eq (box12112_0_gram308_run32_eq)

def box12112_0_gram308 : Tree 12 := .close 51 0xa2b1a25151bab1a5a194b563b263b372b1729172a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b263b372b36275b87285b873b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b36272857283b263b372b362
private theorem box12112_0_gram308_checked : box12112_0_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram308_run (by decide +kernel)

private def box12112_0_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram307_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b263b37291727132a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b876b3b873b563b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_0_gram309_run0 : Option (Grid 12) := box12112_0_gram309_run0Rows.map Grid.ofRows
private theorem box12112_0_gram309_run0_eq : (box12112_0_gram307_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b263b37291727132a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b876b3b873b563b263b372b3627285b263b372b362)) = box12112_0_gram309_run0 := by decide +kernel

private def box12112_0_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram309_run0.bind (run row12112Orientation.signs 4 0x21b7b1a5a194b263))).map Grid.toRows)
private def box12112_0_gram309_run32 : Option (Grid 12) := box12112_0_gram309_run32Rows.map Grid.ofRows
private theorem box12112_0_gram309_run32_eq : (box12112_0_gram309_run0.bind (run row12112Orientation.signs 4 0x21b7b1a5a194b263)) = box12112_0_gram309_run32 := by decide +kernel

private theorem box12112_0_gram309_run : box12112_0_gram307_right.bind (run row12112Orientation.signs 36 0x21b7b1a5a194b263b37291727132a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b876b3b873b563b263b372b3627285b263b372b362) = box12112_0_gram309_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x21b7b1a5a194b263b37291727132a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b876b3b873b563b263b372b3627285b263b372b362 box12112_0_gram309_run0_eq (box12112_0_gram309_run32_eq)

def box12112_0_gram309 : Tree 12 := .close 36 0x21b7b1a5a194b263b37291727132a941728572b37563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b876b3b873b563b263b372b3627285b263b372b362
private theorem box12112_0_gram309_checked : box12112_0_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram307_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram309_run (by decide +kernel)

def box12112_0_gram307 : Tree 12 := .split 22 0xb263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b063a1947683916265326132 2 8 (-132586579960204) box12112_0_gram308 box12112_0_gram309
private theorem box12112_0_gram307_checked : box12112_0_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram307_run box12112_0_gram307_left_eq box12112_0_gram307_right_eq box12112_0_gram308_checked box12112_0_gram309_checked

def box12112_0_gram299 : Tree 12 := .split 10 0x9271917251325120728572835063653260322130 3 6 (82405307794004) box12112_0_gram300 box12112_0_gram307
private theorem box12112_0_gram299_checked : box12112_0_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram299_run box12112_0_gram299_left_eq box12112_0_gram299_right_eq box12112_0_gram300_checked box12112_0_gram307_checked

def box12112_0_gram295 : Tree 12 := .split 0 0x0 2 3 (45428816781313) box12112_0_gram296 box12112_0_gram299
private theorem box12112_0_gram295_checked : box12112_0_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram295_run box12112_0_gram295_left_eq box12112_0_gram295_right_eq box12112_0_gram296_checked box12112_0_gram299_checked

def box12112_0_gram285 : Tree 12 := .split 1 0x6130 2 8 (-156381920337463) box12112_0_gram286 box12112_0_gram295
theorem box12112_0_gram285_checked : box12112_0_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram285_run box12112_0_gram285_left_eq box12112_0_gram285_right_eq box12112_0_gram286_checked box12112_0_gram295_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
