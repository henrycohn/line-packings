module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram353_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_11_gram405_run0 : Option (Grid 11) := box36653_11_gram405_run0Rows.map Grid.ofRows
private theorem box36653_11_gram405_run0_eq : (box36653_11_gram353_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram405_run0 := by decide +kernel

private theorem box36653_11_gram405_run : box36653_11_gram353_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_11_gram405_run0 :=
  box36653_11_gram405_run0_eq

private def box36653_11_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram405_run0 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram405_left : Option (Grid 11) := box36653_11_gram405_leftRows.map Grid.ofRows
private theorem box36653_11_gram405_left_eq : splitChild? row36653Orientation.signs box36653_11_gram405_run0 0 0 0 5 (174423483979417) false = box36653_11_gram405_left := by decide +kernel

private def box36653_11_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram405_run0 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram405_right : Option (Grid 11) := box36653_11_gram405_rightRows.map Grid.ofRows
private theorem box36653_11_gram405_right_eq : splitChild? row36653Orientation.signs box36653_11_gram405_run0 0 0 0 5 (174423483979417) true = box36653_11_gram405_right := by decide +kernel

private def box36653_11_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram405_left.bind (run row36653Orientation.signs 8 0x405154805310425140515480318081502150))).map Grid.toRows)
private def box36653_11_gram406_run0 : Option (Grid 11) := box36653_11_gram406_run0Rows.map Grid.ofRows
private theorem box36653_11_gram406_run0_eq : (box36653_11_gram405_left.bind (run row36653Orientation.signs 8 0x405154805310425140515480318081502150)) = box36653_11_gram406_run0 := by decide +kernel

private def box36653_11_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram406_run0.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_11_gram406_run8 : Option (Grid 11) := box36653_11_gram406_run8Rows.map Grid.ofRows
private theorem box36653_11_gram406_run8_eq : (box36653_11_gram406_run0.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram406_run8 := by decide +kernel

private theorem box36653_11_gram406_run : box36653_11_gram405_left.bind (run row36653Orientation.signs 9 0x405154805310425140515480318081502150) = box36653_11_gram406_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x405154805310425140515480318081502150 box36653_11_gram406_run0_eq (box36653_11_gram406_run8_eq)

private def box36653_11_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram406_run8 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram406_left : Option (Grid 11) := box36653_11_gram406_leftRows.map Grid.ofRows
private theorem box36653_11_gram406_left_eq : splitChild? row36653Orientation.signs box36653_11_gram406_run8 0 0 0 8 (74612961007904) false = box36653_11_gram406_left := by decide +kernel

private def box36653_11_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram406_run8 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram406_right : Option (Grid 11) := box36653_11_gram406_rightRows.map Grid.ofRows
private theorem box36653_11_gram406_right_eq : splitChild? row36653Orientation.signs box36653_11_gram406_run8 0 0 0 8 (74612961007904) true = box36653_11_gram406_right := by decide +kernel

private def box36653_11_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram406_left.bind (run row36653Orientation.signs 8 0x542042634051438032405420421042866453658240515480538043808250))).map Grid.toRows)
private def box36653_11_gram407_run0 : Option (Grid 11) := box36653_11_gram407_run0Rows.map Grid.ofRows
private theorem box36653_11_gram407_run0_eq : (box36653_11_gram406_left.bind (run row36653Orientation.signs 8 0x542042634051438032405420421042866453658240515480538043808250)) = box36653_11_gram407_run0 := by decide +kernel

private def box36653_11_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram407_run0.bind (run row36653Orientation.signs 7 0x5420426340514380324054204210))).map Grid.toRows)
private def box36653_11_gram407_run8 : Option (Grid 11) := box36653_11_gram407_run8Rows.map Grid.ofRows
private theorem box36653_11_gram407_run8_eq : (box36653_11_gram407_run0.bind (run row36653Orientation.signs 7 0x5420426340514380324054204210)) = box36653_11_gram407_run8 := by decide +kernel

private theorem box36653_11_gram407_run : box36653_11_gram406_left.bind (run row36653Orientation.signs 15 0x542042634051438032405420421042866453658240515480538043808250) = box36653_11_gram407_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x542042634051438032405420421042866453658240515480538043808250 box36653_11_gram407_run0_eq (box36653_11_gram407_run8_eq)

def box36653_11_gram407 : Tree 11 := .close 15 0x542042634051438032405420421042866453658240515480538043808250
private theorem box36653_11_gram407_checked : box36653_11_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram406_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram407_run (by decide +kernel)

private def box36653_11_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram406_right.bind (run row36653Orientation.signs 8 0x50424051425054204263643232404286648343808250))).map Grid.toRows)
private def box36653_11_gram408_run0 : Option (Grid 11) := box36653_11_gram408_run0Rows.map Grid.ofRows
private theorem box36653_11_gram408_run0_eq : (box36653_11_gram406_right.bind (run row36653Orientation.signs 8 0x50424051425054204263643232404286648343808250)) = box36653_11_gram408_run0 := by decide +kernel

private def box36653_11_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram408_run0.bind (run row36653Orientation.signs 3 0x504240514250))).map Grid.toRows)
private def box36653_11_gram408_run8 : Option (Grid 11) := box36653_11_gram408_run8Rows.map Grid.ofRows
private theorem box36653_11_gram408_run8_eq : (box36653_11_gram408_run0.bind (run row36653Orientation.signs 3 0x504240514250)) = box36653_11_gram408_run8 := by decide +kernel

private theorem box36653_11_gram408_run : box36653_11_gram406_right.bind (run row36653Orientation.signs 11 0x50424051425054204263643232404286648343808250) = box36653_11_gram408_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x50424051425054204263643232404286648343808250 box36653_11_gram408_run0_eq (box36653_11_gram408_run8_eq)

def box36653_11_gram408 : Tree 11 := .close 11 0x50424051425054204263643232404286648343808250
private theorem box36653_11_gram408_checked : box36653_11_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram406_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram408_run (by decide +kernel)

def box36653_11_gram406 : Tree 11 := .split 9 0x405154805310425140515480318081502150 0 8 (74612961007904) box36653_11_gram407 box36653_11_gram408
private theorem box36653_11_gram406_checked : box36653_11_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram405_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram406_run box36653_11_gram406_left_eq box36653_11_gram406_right_eq box36653_11_gram407_checked box36653_11_gram408_checked

private def box36653_11_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram405_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram409_run0 : Option (Grid 11) := box36653_11_gram409_run0Rows.map Grid.ofRows
private theorem box36653_11_gram409_run0_eq : (box36653_11_gram405_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram409_run0 := by decide +kernel

private theorem box36653_11_gram409_run : box36653_11_gram405_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram409_run0 :=
  box36653_11_gram409_run0_eq

private def box36653_11_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram409_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram409_left : Option (Grid 11) := box36653_11_gram409_leftRows.map Grid.ofRows
private theorem box36653_11_gram409_left_eq : splitChild? row36653Orientation.signs box36653_11_gram409_run0 0 0 0 8 (74612961007904) false = box36653_11_gram409_left := by decide +kernel

private def box36653_11_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram409_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram409_right : Option (Grid 11) := box36653_11_gram409_rightRows.map Grid.ofRows
private theorem box36653_11_gram409_right_eq : splitChild? row36653Orientation.signs box36653_11_gram409_run0 0 0 0 8 (74612961007904) true = box36653_11_gram409_right := by decide +kernel

private def box36653_11_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram409_left.bind (run row36653Orientation.signs 8 0x6084605265326432405150414321324054204263654364324380324042104286645340515480438053106582405154805380318082508150))).map Grid.toRows)
private def box36653_11_gram410_run0 : Option (Grid 11) := box36653_11_gram410_run0Rows.map Grid.ofRows
private theorem box36653_11_gram410_run0_eq : (box36653_11_gram409_left.bind (run row36653Orientation.signs 8 0x6084605265326432405150414321324054204263654364324380324042104286645340515480438053106582405154805380318082508150)) = box36653_11_gram410_run0 := by decide +kernel

private def box36653_11_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram410_run0.bind (run row36653Orientation.signs 8 0x60846052653264324051504143213240542042636543643243803240421042866453405154804380))).map Grid.toRows)
private def box36653_11_gram410_run8 : Option (Grid 11) := box36653_11_gram410_run8Rows.map Grid.ofRows
private theorem box36653_11_gram410_run8_eq : (box36653_11_gram410_run0.bind (run row36653Orientation.signs 8 0x60846052653264324051504143213240542042636543643243803240421042866453405154804380)) = box36653_11_gram410_run8 := by decide +kernel

private def box36653_11_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram410_run8.bind (run row36653Orientation.signs 8 0x608460526532643240515041432132405420426365436432))).map Grid.toRows)
private def box36653_11_gram410_run16 : Option (Grid 11) := box36653_11_gram410_run16Rows.map Grid.ofRows
private theorem box36653_11_gram410_run16_eq : (box36653_11_gram410_run8.bind (run row36653Orientation.signs 8 0x608460526532643240515041432132405420426365436432)) = box36653_11_gram410_run16 := by decide +kernel

private def box36653_11_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram410_run16.bind (run row36653Orientation.signs 4 0x6084605265326432))).map Grid.toRows)
private def box36653_11_gram410_run24 : Option (Grid 11) := box36653_11_gram410_run24Rows.map Grid.ofRows
private theorem box36653_11_gram410_run24_eq : (box36653_11_gram410_run16.bind (run row36653Orientation.signs 4 0x6084605265326432)) = box36653_11_gram410_run24 := by decide +kernel

private theorem box36653_11_gram410_run : box36653_11_gram409_left.bind (run row36653Orientation.signs 28 0x6084605265326432405150414321324054204263654364324380324042104286645340515480438053106582405154805380318082508150) = box36653_11_gram410_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6084605265326432405150414321324054204263654364324380324042104286645340515480438053106582405154805380318082508150 box36653_11_gram410_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x60846052653264324051504143213240542042636543643243803240421042866453405154804380 box36653_11_gram410_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x608460526532643240515041432132405420426365436432 box36653_11_gram410_run16_eq (box36653_11_gram410_run24_eq)))

def box36653_11_gram410 : Tree 11 := .close 28 0x6084605265326432405150414321324054204263654364324380324042104286645340515480438053106582405154805380318082508150
private theorem box36653_11_gram410_checked : box36653_11_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram409_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram410_run (by decide +kernel)

private def box36653_11_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram409_right.bind (run row36653Orientation.signs 5 0x43805310408131808150))).map Grid.toRows)
private def box36653_11_gram411_run0 : Option (Grid 11) := box36653_11_gram411_run0Rows.map Grid.ofRows
private theorem box36653_11_gram411_run0_eq : (box36653_11_gram409_right.bind (run row36653Orientation.signs 5 0x43805310408131808150)) = box36653_11_gram411_run0 := by decide +kernel

private theorem box36653_11_gram411_run : box36653_11_gram409_right.bind (run row36653Orientation.signs 5 0x43805310408131808150) = box36653_11_gram411_run0 :=
  box36653_11_gram411_run0_eq

private def box36653_11_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram411_run0 0 0 5 8 (-24707699522149) false).map Grid.toRows)
private def box36653_11_gram411_left : Option (Grid 11) := box36653_11_gram411_leftRows.map Grid.ofRows
private theorem box36653_11_gram411_left_eq : splitChild? row36653Orientation.signs box36653_11_gram411_run0 0 0 5 8 (-24707699522149) false = box36653_11_gram411_left := by decide +kernel

private def box36653_11_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram411_run0 0 0 5 8 (-24707699522149) true).map Grid.toRows)
private def box36653_11_gram411_right : Option (Grid 11) := box36653_11_gram411_rightRows.map Grid.ofRows
private theorem box36653_11_gram411_right_eq : splitChild? row36653Orientation.signs box36653_11_gram411_run0 0 0 5 8 (-24707699522149) true = box36653_11_gram411_right := by decide +kernel

private theorem box36653_11_gram412_run : box36653_11_gram411_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram411_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram411_left

private def box36653_11_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram411_left 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram412_left : Option (Grid 11) := box36653_11_gram412_leftRows.map Grid.ofRows
private theorem box36653_11_gram412_left_eq : splitChild? row36653Orientation.signs box36653_11_gram411_left 0 0 0 5 (186899799350856) false = box36653_11_gram412_left := by decide +kernel

private def box36653_11_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram411_left 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram412_right : Option (Grid 11) := box36653_11_gram412_rightRows.map Grid.ofRows
private theorem box36653_11_gram412_right_eq : splitChild? row36653Orientation.signs box36653_11_gram411_left 0 0 0 5 (186899799350856) true = box36653_11_gram412_right := by decide +kernel

private def box36653_11_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram412_left.bind (run row36653Orientation.signs 8 0x632132406120428661846453604360523142405143803240542053104210321042864385645365824051548053803180825081502150))).map Grid.toRows)
private def box36653_11_gram413_run0 : Option (Grid 11) := box36653_11_gram413_run0Rows.map Grid.ofRows
private theorem box36653_11_gram413_run0_eq : (box36653_11_gram412_left.bind (run row36653Orientation.signs 8 0x632132406120428661846453604360523142405143803240542053104210321042864385645365824051548053803180825081502150)) = box36653_11_gram413_run0 := by decide +kernel

private def box36653_11_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram413_run0.bind (run row36653Orientation.signs 8 0x6321324061204286618464536043605231424051438032405420531042103210428643856453))).map Grid.toRows)
private def box36653_11_gram413_run8 : Option (Grid 11) := box36653_11_gram413_run8Rows.map Grid.ofRows
private theorem box36653_11_gram413_run8_eq : (box36653_11_gram413_run0.bind (run row36653Orientation.signs 8 0x6321324061204286618464536043605231424051438032405420531042103210428643856453)) = box36653_11_gram413_run8 := by decide +kernel

private def box36653_11_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram413_run8.bind (run row36653Orientation.signs 8 0x63213240612042866184645360436052314240514380))).map Grid.toRows)
private def box36653_11_gram413_run16 : Option (Grid 11) := box36653_11_gram413_run16Rows.map Grid.ofRows
private theorem box36653_11_gram413_run16_eq : (box36653_11_gram413_run8.bind (run row36653Orientation.signs 8 0x63213240612042866184645360436052314240514380)) = box36653_11_gram413_run16 := by decide +kernel

private def box36653_11_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram413_run16.bind (run row36653Orientation.signs 3 0x632132406120))).map Grid.toRows)
private def box36653_11_gram413_run24 : Option (Grid 11) := box36653_11_gram413_run24Rows.map Grid.ofRows
private theorem box36653_11_gram413_run24_eq : (box36653_11_gram413_run16.bind (run row36653Orientation.signs 3 0x632132406120)) = box36653_11_gram413_run24 := by decide +kernel

private theorem box36653_11_gram413_run : box36653_11_gram412_left.bind (run row36653Orientation.signs 27 0x632132406120428661846453604360523142405143803240542053104210321042864385645365824051548053803180825081502150) = box36653_11_gram413_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x632132406120428661846453604360523142405143803240542053104210321042864385645365824051548053803180825081502150 box36653_11_gram413_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x6321324061204286618464536043605231424051438032405420531042103210428643856453 box36653_11_gram413_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x63213240612042866184645360436052314240514380 box36653_11_gram413_run16_eq (box36653_11_gram413_run24_eq)))

def box36653_11_gram413 : Tree 11 := .close 27 0x632132406120428661846453604360523142405143803240542053104210321042864385645365824051548053803180825081502150
private theorem box36653_11_gram413_checked : box36653_11_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram412_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram413_run (by decide +kernel)

private def box36653_11_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram412_right.bind (run row36653Orientation.signs 8 0x61846453438061206582408142515380825081502150))).map Grid.toRows)
private def box36653_11_gram414_run0 : Option (Grid 11) := box36653_11_gram414_run0Rows.map Grid.ofRows
private theorem box36653_11_gram414_run0_eq : (box36653_11_gram412_right.bind (run row36653Orientation.signs 8 0x61846453438061206582408142515380825081502150)) = box36653_11_gram414_run0 := by decide +kernel

private def box36653_11_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram414_run0.bind (run row36653Orientation.signs 3 0x618464534380))).map Grid.toRows)
private def box36653_11_gram414_run8 : Option (Grid 11) := box36653_11_gram414_run8Rows.map Grid.ofRows
private theorem box36653_11_gram414_run8_eq : (box36653_11_gram414_run0.bind (run row36653Orientation.signs 3 0x618464534380)) = box36653_11_gram414_run8 := by decide +kernel

private theorem box36653_11_gram414_run : box36653_11_gram412_right.bind (run row36653Orientation.signs 11 0x61846453438061206582408142515380825081502150) = box36653_11_gram414_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846453438061206582408142515380825081502150 box36653_11_gram414_run0_eq (box36653_11_gram414_run8_eq)

private def box36653_11_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram414_run8 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram414_left : Option (Grid 11) := box36653_11_gram414_leftRows.map Grid.ofRows
private theorem box36653_11_gram414_left_eq : splitChild? row36653Orientation.signs box36653_11_gram414_run8 0 0 0 8 (87089276379343) false = box36653_11_gram414_left := by decide +kernel

private def box36653_11_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram414_run8 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram414_right : Option (Grid 11) := box36653_11_gram414_rightRows.map Grid.ofRows
private theorem box36653_11_gram414_right_eq : splitChild? row36653Orientation.signs box36653_11_gram414_run8 0 0 0 8 (87089276379343) true = box36653_11_gram414_right := by decide +kernel

private def box36653_11_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram414_left.bind (run row36653Orientation.signs 8 0x326132414231432143803210428661846453658240515480318082508150))).map Grid.toRows)
private def box36653_11_gram415_run0 : Option (Grid 11) := box36653_11_gram415_run0Rows.map Grid.ofRows
private theorem box36653_11_gram415_run0_eq : (box36653_11_gram414_left.bind (run row36653Orientation.signs 8 0x326132414231432143803210428661846453658240515480318082508150)) = box36653_11_gram415_run0 := by decide +kernel

private def box36653_11_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram415_run0.bind (run row36653Orientation.signs 7 0x3261324142314321438032104286))).map Grid.toRows)
private def box36653_11_gram415_run8 : Option (Grid 11) := box36653_11_gram415_run8Rows.map Grid.ofRows
private theorem box36653_11_gram415_run8_eq : (box36653_11_gram415_run0.bind (run row36653Orientation.signs 7 0x3261324142314321438032104286)) = box36653_11_gram415_run8 := by decide +kernel

private theorem box36653_11_gram415_run : box36653_11_gram414_left.bind (run row36653Orientation.signs 15 0x326132414231432143803210428661846453658240515480318082508150) = box36653_11_gram415_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x326132414231432143803210428661846453658240515480318082508150 box36653_11_gram415_run0_eq (box36653_11_gram415_run8_eq)

def box36653_11_gram415 : Tree 11 := .close 15 0x326132414231432143803210428661846453658240515480318082508150
private theorem box36653_11_gram415_checked : box36653_11_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram414_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram415_run (by decide +kernel)

private def box36653_11_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram414_right.bind (run row36653Orientation.signs 8 0x43213240428664534081326142314380318082508150))).map Grid.toRows)
private def box36653_11_gram416_run0 : Option (Grid 11) := box36653_11_gram416_run0Rows.map Grid.ofRows
private theorem box36653_11_gram416_run0_eq : (box36653_11_gram414_right.bind (run row36653Orientation.signs 8 0x43213240428664534081326142314380318082508150)) = box36653_11_gram416_run0 := by decide +kernel

private def box36653_11_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram416_run0.bind (run row36653Orientation.signs 3 0x432132404286))).map Grid.toRows)
private def box36653_11_gram416_run8 : Option (Grid 11) := box36653_11_gram416_run8Rows.map Grid.ofRows
private theorem box36653_11_gram416_run8_eq : (box36653_11_gram416_run0.bind (run row36653Orientation.signs 3 0x432132404286)) = box36653_11_gram416_run8 := by decide +kernel

private theorem box36653_11_gram416_run : box36653_11_gram414_right.bind (run row36653Orientation.signs 11 0x43213240428664534081326142314380318082508150) = box36653_11_gram416_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x43213240428664534081326142314380318082508150 box36653_11_gram416_run0_eq (box36653_11_gram416_run8_eq)

def box36653_11_gram416 : Tree 11 := .close 11 0x43213240428664534081326142314380318082508150
private theorem box36653_11_gram416_checked : box36653_11_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram414_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram416_run (by decide +kernel)

def box36653_11_gram414 : Tree 11 := .split 11 0x61846453438061206582408142515380825081502150 0 8 (87089276379343) box36653_11_gram415 box36653_11_gram416
private theorem box36653_11_gram414_checked : box36653_11_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram412_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram414_run box36653_11_gram414_left_eq box36653_11_gram414_right_eq box36653_11_gram415_checked box36653_11_gram416_checked

def box36653_11_gram412 : Tree 11 := .split 0 0x0 0 5 (186899799350856) box36653_11_gram413 box36653_11_gram414
private theorem box36653_11_gram412_checked : box36653_11_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram411_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram412_run box36653_11_gram412_left_eq box36653_11_gram412_right_eq box36653_11_gram413_checked box36653_11_gram414_checked

private def box36653_11_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram411_right.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a18561846453658240515480538082508150))).map Grid.toRows)
private def box36653_11_gram417_run0 : Option (Grid 11) := box36653_11_gram417_run0Rows.map Grid.ofRows
private theorem box36653_11_gram417_run0_eq : (box36653_11_gram411_right.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a18561846453658240515480538082508150)) = box36653_11_gram417_run0 := by decide +kernel

private def box36653_11_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram417_run0.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a185))).map Grid.toRows)
private def box36653_11_gram417_run8 : Option (Grid 11) := box36653_11_gram417_run8Rows.map Grid.ofRows
private theorem box36653_11_gram417_run8_eq : (box36653_11_gram417_run0.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a185)) = box36653_11_gram417_run8 := by decide +kernel

private def box36653_11_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram417_run8.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a461844263216360436152605265326432))).map Grid.toRows)
private def box36653_11_gram417_run16 : Option (Grid 11) := box36653_11_gram417_run16Rows.map Grid.ofRows
private theorem box36653_11_gram417_run16_eq : (box36653_11_gram417_run8.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a461844263216360436152605265326432)) = box36653_11_gram417_run16 := by decide +kernel

private def box36653_11_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram417_run16.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a4))).map Grid.toRows)
private def box36653_11_gram417_run24 : Option (Grid 11) := box36653_11_gram417_run24Rows.map Grid.ofRows
private theorem box36653_11_gram417_run24_eq : (box36653_11_gram417_run16.bind (run row36653Orientation.signs 8 0x643232614251432132405420612021a4)) = box36653_11_gram417_run24 := by decide +kernel

private theorem box36653_11_gram417_run : box36653_11_gram411_right.bind (run row36653Orientation.signs 32 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a18561846453658240515480538082508150) = box36653_11_gram417_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a18561846453658240515480538082508150 box36653_11_gram417_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a185 box36653_11_gram417_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x643232614251432132405420612021a461844263216360436152605265326432 box36653_11_gram417_run16_eq (box36653_11_gram417_run24_eq)))

def box36653_11_gram417 : Tree 11 := .close 32 0x643232614251432132405420612021a461844263216360436152605265326432438032404210428682a54385a285a18561846453658240515480538082508150
private theorem box36653_11_gram417_checked : box36653_11_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram411_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram417_run (by decide +kernel)

def box36653_11_gram411 : Tree 11 := .split 5 0x43805310408131808150 5 8 (-24707699522149) box36653_11_gram412 box36653_11_gram417
private theorem box36653_11_gram411_checked : box36653_11_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram409_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram411_run box36653_11_gram411_left_eq box36653_11_gram411_right_eq box36653_11_gram412_checked box36653_11_gram417_checked

def box36653_11_gram409 : Tree 11 := .split 1 0x2150 0 8 (74612961007904) box36653_11_gram410 box36653_11_gram411
private theorem box36653_11_gram409_checked : box36653_11_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram405_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram409_run box36653_11_gram409_left_eq box36653_11_gram409_right_eq box36653_11_gram410_checked box36653_11_gram411_checked

def box36653_11_gram405 : Tree 11 := .split 1 0x4051 0 5 (174423483979417) box36653_11_gram406 box36653_11_gram409
theorem box36653_11_gram405_checked : box36653_11_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram353_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram405_run box36653_11_gram405_left_eq box36653_11_gram405_right_eq box36653_11_gram406_checked box36653_11_gram409_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
