module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box09.Bounds

/-! # Gram checks for row 5498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram0_right.bind (run row5498Orientation.signs 8 0x3210213060323261213032102130321072633261213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_9_gram76_run0 : Option (Grid 12) := box5498_9_gram76_run0Rows.map Grid.ofRows
private theorem box5498_9_gram76_run0_eq : (box5498_9_gram0_right.bind (run row5498Orientation.signs 8 0x3210213060323261213032102130321072633261213032103261213032103261213032104285326121303210)) = box5498_9_gram76_run0 := by decide +kernel

private def box5498_9_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram76_run0.bind (run row5498Orientation.signs 8 0x32102130603232612130321021303210726332612130321032612130))).map Grid.toRows)
private def box5498_9_gram76_run8 : Option (Grid 12) := box5498_9_gram76_run8Rows.map Grid.ofRows
private theorem box5498_9_gram76_run8_eq : (box5498_9_gram76_run0.bind (run row5498Orientation.signs 8 0x32102130603232612130321021303210726332612130321032612130)) = box5498_9_gram76_run8 := by decide +kernel

private def box5498_9_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram76_run8.bind (run row5498Orientation.signs 6 0x321021306032326121303210))).map Grid.toRows)
private def box5498_9_gram76_run16 : Option (Grid 12) := box5498_9_gram76_run16Rows.map Grid.ofRows
private theorem box5498_9_gram76_run16_eq : (box5498_9_gram76_run8.bind (run row5498Orientation.signs 6 0x321021306032326121303210)) = box5498_9_gram76_run16 := by decide +kernel

private theorem box5498_9_gram76_run : box5498_9_gram0_right.bind (run row5498Orientation.signs 22 0x3210213060323261213032102130321072633261213032103261213032103261213032104285326121303210) = box5498_9_gram76_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x3210213060323261213032102130321072633261213032103261213032103261213032104285326121303210 box5498_9_gram76_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x32102130603232612130321021303210726332612130321032612130 box5498_9_gram76_run8_eq (box5498_9_gram76_run16_eq))

private def box5498_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram76_run16 0 0 3 8 (114872357371953) false).map Grid.toRows)
private def box5498_9_gram76_left : Option (Grid 12) := box5498_9_gram76_leftRows.map Grid.ofRows
private theorem box5498_9_gram76_left_eq : splitChild? row5498Orientation.signs box5498_9_gram76_run16 0 0 3 8 (114872357371953) false = box5498_9_gram76_left := by decide +kernel

private def box5498_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram76_run16 0 0 3 8 (114872357371953) true).map Grid.toRows)
private def box5498_9_gram76_right : Option (Grid 12) := box5498_9_gram76_rightRows.map Grid.ofRows
private theorem box5498_9_gram76_right_eq : splitChild? row5498Orientation.signs box5498_9_gram76_run16 0 0 3 8 (114872357371953) true = box5498_9_gram76_right := by decide +kernel

private def box5498_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram76_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_9_gram77_run0 : Option (Grid 12) := box5498_9_gram77_run0Rows.map Grid.ofRows
private theorem box5498_9_gram77_run0_eq : (box5498_9_gram76_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_9_gram77_run0 := by decide +kernel

private theorem box5498_9_gram77_run : box5498_9_gram76_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_9_gram77_run0 :=
  box5498_9_gram77_run0_eq

private def box5498_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram77_run0 0 0 2 8 (-69358615698396) false).map Grid.toRows)
private def box5498_9_gram77_left : Option (Grid 12) := box5498_9_gram77_leftRows.map Grid.ofRows
private theorem box5498_9_gram77_left_eq : splitChild? row5498Orientation.signs box5498_9_gram77_run0 0 0 2 8 (-69358615698396) false = box5498_9_gram77_left := by decide +kernel

private def box5498_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram77_run0 0 0 2 8 (-69358615698396) true).map Grid.toRows)
private def box5498_9_gram77_right : Option (Grid 12) := box5498_9_gram77_rightRows.map Grid.ofRows
private theorem box5498_9_gram77_right_eq : splitChild? row5498Orientation.signs box5498_9_gram77_run0 0 0 2 8 (-69358615698396) true = box5498_9_gram77_right := by decide +kernel

private def box5498_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram77_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_9_gram78_run0 : Option (Grid 12) := box5498_9_gram78_run0Rows.map Grid.ofRows
private theorem box5498_9_gram78_run0_eq : (box5498_9_gram77_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_9_gram78_run0 := by decide +kernel

private theorem box5498_9_gram78_run : box5498_9_gram77_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_9_gram78_run0 :=
  box5498_9_gram78_run0_eq

private def box5498_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram78_run0 0 0 3 8 (69094882116933) false).map Grid.toRows)
private def box5498_9_gram78_left : Option (Grid 12) := box5498_9_gram78_leftRows.map Grid.ofRows
private theorem box5498_9_gram78_left_eq : splitChild? row5498Orientation.signs box5498_9_gram78_run0 0 0 3 8 (69094882116933) false = box5498_9_gram78_left := by decide +kernel

private def box5498_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram78_run0 0 0 3 8 (69094882116933) true).map Grid.toRows)
private def box5498_9_gram78_right : Option (Grid 12) := box5498_9_gram78_rightRows.map Grid.ofRows
private theorem box5498_9_gram78_right_eq : splitChild? row5498Orientation.signs box5498_9_gram78_run0 0 0 3 8 (69094882116933) true = box5498_9_gram78_right := by decide +kernel

private def box5498_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram78_left.bind (run row5498Orientation.signs 8 0x317271323261723132802130728575a4748371838062813232614321328021304287867280628632438172313280728575a47483718380738132))).map Grid.toRows)
private def box5498_9_gram79_run0 : Option (Grid 12) := box5498_9_gram79_run0Rows.map Grid.ofRows
private theorem box5498_9_gram79_run0_eq : (box5498_9_gram78_left.bind (run row5498Orientation.signs 8 0x317271323261723132802130728575a4748371838062813232614321328021304287867280628632438172313280728575a47483718380738132)) = box5498_9_gram79_run0 := by decide +kernel

private def box5498_9_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram79_run0.bind (run row5498Orientation.signs 8 0x317271323261723132802130728575a47483718380628132326143213280213042878672806286324381))).map Grid.toRows)
private def box5498_9_gram79_run8 : Option (Grid 12) := box5498_9_gram79_run8Rows.map Grid.ofRows
private theorem box5498_9_gram79_run8_eq : (box5498_9_gram79_run0.bind (run row5498Orientation.signs 8 0x317271323261723132802130728575a47483718380628132326143213280213042878672806286324381)) = box5498_9_gram79_run8 := by decide +kernel

private def box5498_9_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram79_run8.bind (run row5498Orientation.signs 8 0x317271323261723132802130728575a474837183806281323261))).map Grid.toRows)
private def box5498_9_gram79_run16 : Option (Grid 12) := box5498_9_gram79_run16Rows.map Grid.ofRows
private theorem box5498_9_gram79_run16_eq : (box5498_9_gram79_run8.bind (run row5498Orientation.signs 8 0x317271323261723132802130728575a474837183806281323261)) = box5498_9_gram79_run16 := by decide +kernel

private def box5498_9_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram79_run16.bind (run row5498Orientation.signs 5 0x31727132326172313280))).map Grid.toRows)
private def box5498_9_gram79_run24 : Option (Grid 12) := box5498_9_gram79_run24Rows.map Grid.ofRows
private theorem box5498_9_gram79_run24_eq : (box5498_9_gram79_run16.bind (run row5498Orientation.signs 5 0x31727132326172313280)) = box5498_9_gram79_run24 := by decide +kernel

private theorem box5498_9_gram79_run : box5498_9_gram78_left.bind (run row5498Orientation.signs 29 0x317271323261723132802130728575a4748371838062813232614321328021304287867280628632438172313280728575a47483718380738132) = box5498_9_gram79_run24 :=
  run_from_eq row5498Orientation.signs 8 21 0x317271323261723132802130728575a4748371838062813232614321328021304287867280628632438172313280728575a47483718380738132 box5498_9_gram79_run0_eq (run_from_eq row5498Orientation.signs 8 13 0x317271323261723132802130728575a47483718380628132326143213280213042878672806286324381 box5498_9_gram79_run8_eq (run_from_eq row5498Orientation.signs 8 5 0x317271323261723132802130728575a474837183806281323261 box5498_9_gram79_run16_eq (box5498_9_gram79_run24_eq)))

def box5498_9_gram79 : Tree 12 := .close 29 0x317271323261723132802130728575a4748371838062813232614321328021304287867280628632438172313280728575a47483718380738132
private theorem box5498_9_gram79_checked : box5498_9_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box5498_9_gram79_run (by decide +kernel)

private theorem box5498_9_gram80_run : box5498_9_gram78_right.bind (run row5498Orientation.signs 0 0x0) = box5498_9_gram78_right :=
  run_from_zero row5498Orientation.signs 0 box5498_9_gram78_right

private def box5498_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram78_right 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5498_9_gram80_left : Option (Grid 12) := box5498_9_gram80_leftRows.map Grid.ofRows
private theorem box5498_9_gram80_left_eq : splitChild? row5498Orientation.signs box5498_9_gram78_right 0 0 2 3 (83508573200288) false = box5498_9_gram80_left := by decide +kernel

private def box5498_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram78_right 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5498_9_gram80_right : Option (Grid 12) := box5498_9_gram80_rightRows.map Grid.ofRows
private theorem box5498_9_gram80_right_eq : splitChild? row5498Orientation.signs box5498_9_gram78_right 0 0 2 3 (83508573200288) true = box5498_9_gram80_right := by decide +kernel

private def box5498_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram80_left.bind (run row5498Orientation.signs 7 0x6032328182318321216381322130))).map Grid.toRows)
private def box5498_9_gram81_run0 : Option (Grid 12) := box5498_9_gram81_run0Rows.map Grid.ofRows
private theorem box5498_9_gram81_run0_eq : (box5498_9_gram80_left.bind (run row5498Orientation.signs 7 0x6032328182318321216381322130)) = box5498_9_gram81_run0 := by decide +kernel

private theorem box5498_9_gram81_run : box5498_9_gram80_left.bind (run row5498Orientation.signs 7 0x6032328182318321216381322130) = box5498_9_gram81_run0 :=
  box5498_9_gram81_run0_eq

def box5498_9_gram81 : Tree 12 := .close 7 0x6032328182318321216381322130
private theorem box5498_9_gram81_checked : box5498_9_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram80_left = true :=
  Tree.checkToFrom_close_eq box5498_9_gram81_run (by decide +kernel)

private def box5498_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram80_right.bind (run row5498Orientation.signs 4 0x8321321081322130))).map Grid.toRows)
private def box5498_9_gram82_run0 : Option (Grid 12) := box5498_9_gram82_run0Rows.map Grid.ofRows
private theorem box5498_9_gram82_run0_eq : (box5498_9_gram80_right.bind (run row5498Orientation.signs 4 0x8321321081322130)) = box5498_9_gram82_run0 := by decide +kernel

private theorem box5498_9_gram82_run : box5498_9_gram80_right.bind (run row5498Orientation.signs 4 0x8321321081322130) = box5498_9_gram82_run0 :=
  box5498_9_gram82_run0_eq

def box5498_9_gram82 : Tree 12 := .close 4 0x8321321081322130
private theorem box5498_9_gram82_checked : box5498_9_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram80_right = true :=
  Tree.checkToFrom_close_eq box5498_9_gram82_run (by decide +kernel)

def box5498_9_gram80 : Tree 12 := .split 0 0x0 2 3 (83508573200288) box5498_9_gram81 box5498_9_gram82
private theorem box5498_9_gram80_checked : box5498_9_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram78_right = true :=
  Tree.checkToFrom_split_eq box5498_9_gram80_run box5498_9_gram80_left_eq box5498_9_gram80_right_eq box5498_9_gram81_checked box5498_9_gram82_checked

def box5498_9_gram78 : Tree 12 := .split 1 0x8062 3 8 (69094882116933) box5498_9_gram79 box5498_9_gram80
private theorem box5498_9_gram78_checked : box5498_9_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box5498_9_gram78_run box5498_9_gram78_left_eq box5498_9_gram78_right_eq box5498_9_gram79_checked box5498_9_gram80_checked

private def box5498_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram77_right.bind (run row5498Orientation.signs 8 0x8320807383213280837080525062658281328621))).map Grid.toRows)
private def box5498_9_gram83_run0 : Option (Grid 12) := box5498_9_gram83_run0Rows.map Grid.ofRows
private theorem box5498_9_gram83_run0_eq : (box5498_9_gram77_right.bind (run row5498Orientation.signs 8 0x8320807383213280837080525062658281328621)) = box5498_9_gram83_run0 := by decide +kernel

private def box5498_9_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram83_run0.bind (run row5498Orientation.signs 2 0x83208073))).map Grid.toRows)
private def box5498_9_gram83_run8 : Option (Grid 12) := box5498_9_gram83_run8Rows.map Grid.ofRows
private theorem box5498_9_gram83_run8_eq : (box5498_9_gram83_run0.bind (run row5498Orientation.signs 2 0x83208073)) = box5498_9_gram83_run8 := by decide +kernel

private theorem box5498_9_gram83_run : box5498_9_gram77_right.bind (run row5498Orientation.signs 10 0x8320807383213280837080525062658281328621) = box5498_9_gram83_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x8320807383213280837080525062658281328621 box5498_9_gram83_run0_eq (box5498_9_gram83_run8_eq)

def box5498_9_gram83 : Tree 12 := .close 10 0x8320807383213280837080525062658281328621
private theorem box5498_9_gram83_checked : box5498_9_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram77_right = true :=
  Tree.checkToFrom_close_eq box5498_9_gram83_run (by decide +kernel)

def box5498_9_gram77 : Tree 12 := .split 1 0x8073 2 8 (-69358615698396) box5498_9_gram78 box5498_9_gram83
private theorem box5498_9_gram77_checked : box5498_9_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram76_left = true :=
  Tree.checkToFrom_split_eq box5498_9_gram77_run box5498_9_gram77_left_eq box5498_9_gram77_right_eq box5498_9_gram78_checked box5498_9_gram83_checked

private def box5498_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram76_right.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_9_gram84_run0 : Option (Grid 12) := box5498_9_gram84_run0Rows.map Grid.ofRows
private theorem box5498_9_gram84_run0_eq : (box5498_9_gram76_right.bind (run row5498Orientation.signs 1 0x8173)) = box5498_9_gram84_run0 := by decide +kernel

private theorem box5498_9_gram84_run : box5498_9_gram76_right.bind (run row5498Orientation.signs 1 0x8173) = box5498_9_gram84_run0 :=
  box5498_9_gram84_run0_eq

private def box5498_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram84_run0 0 0 2 8 (-69358615698396) false).map Grid.toRows)
private def box5498_9_gram84_left : Option (Grid 12) := box5498_9_gram84_leftRows.map Grid.ofRows
private theorem box5498_9_gram84_left_eq : splitChild? row5498Orientation.signs box5498_9_gram84_run0 0 0 2 8 (-69358615698396) false = box5498_9_gram84_left := by decide +kernel

private def box5498_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram84_run0 0 0 2 8 (-69358615698396) true).map Grid.toRows)
private def box5498_9_gram84_right : Option (Grid 12) := box5498_9_gram84_rightRows.map Grid.ofRows
private theorem box5498_9_gram84_right_eq : splitChild? row5498Orientation.signs box5498_9_gram84_run0 0 0 2 8 (-69358615698396) true = box5498_9_gram84_right := by decide +kernel

private def box5498_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram84_left.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_9_gram85_run0 : Option (Grid 12) := box5498_9_gram85_run0Rows.map Grid.ofRows
private theorem box5498_9_gram85_run0_eq : (box5498_9_gram84_left.bind (run row5498Orientation.signs 1 0x7285)) = box5498_9_gram85_run0 := by decide +kernel

private theorem box5498_9_gram85_run : box5498_9_gram84_left.bind (run row5498Orientation.signs 1 0x7285) = box5498_9_gram85_run0 :=
  box5498_9_gram85_run0_eq

private def box5498_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram85_run0 0 0 3 8 (160649832626973) false).map Grid.toRows)
private def box5498_9_gram85_left : Option (Grid 12) := box5498_9_gram85_leftRows.map Grid.ofRows
private theorem box5498_9_gram85_left_eq : splitChild? row5498Orientation.signs box5498_9_gram85_run0 0 0 3 8 (160649832626973) false = box5498_9_gram85_left := by decide +kernel

private def box5498_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram85_run0 0 0 3 8 (160649832626973) true).map Grid.toRows)
private def box5498_9_gram85_right : Option (Grid 12) := box5498_9_gram85_rightRows.map Grid.ofRows
private theorem box5498_9_gram85_right_eq : splitChild? row5498Orientation.signs box5498_9_gram85_run0 0 0 3 8 (160649832626973) true = box5498_9_gram85_right := by decide +kernel

private theorem box5498_9_gram86_run : box5498_9_gram85_left.bind (run row5498Orientation.signs 0 0x0) = box5498_9_gram85_left :=
  run_from_zero row5498Orientation.signs 0 box5498_9_gram85_left

private def box5498_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram85_left 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5498_9_gram86_left : Option (Grid 12) := box5498_9_gram86_leftRows.map Grid.ofRows
private theorem box5498_9_gram86_left_eq : splitChild? row5498Orientation.signs box5498_9_gram85_left 0 0 2 3 (83508573200288) false = box5498_9_gram86_left := by decide +kernel

private def box5498_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_9_gram85_left 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5498_9_gram86_right : Option (Grid 12) := box5498_9_gram86_rightRows.map Grid.ofRows
private theorem box5498_9_gram86_right_eq : splitChild? row5498Orientation.signs box5498_9_gram85_left 0 0 2 3 (83508573200288) true = box5498_9_gram86_right := by decide +kernel

private def box5498_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram86_left.bind (run row5498Orientation.signs 7 0x8321213032878162863272312130))).map Grid.toRows)
private def box5498_9_gram87_run0 : Option (Grid 12) := box5498_9_gram87_run0Rows.map Grid.ofRows
private theorem box5498_9_gram87_run0_eq : (box5498_9_gram86_left.bind (run row5498Orientation.signs 7 0x8321213032878162863272312130)) = box5498_9_gram87_run0 := by decide +kernel

private theorem box5498_9_gram87_run : box5498_9_gram86_left.bind (run row5498Orientation.signs 7 0x8321213032878162863272312130) = box5498_9_gram87_run0 :=
  box5498_9_gram87_run0_eq

def box5498_9_gram87 : Tree 12 := .close 7 0x8321213032878162863272312130
private theorem box5498_9_gram87_checked : box5498_9_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box5498_9_gram87_run (by decide +kernel)

private def box5498_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram86_right.bind (run row5498Orientation.signs 8 0x318283628162863282318621832121303210816286322130))).map Grid.toRows)
private def box5498_9_gram88_run0 : Option (Grid 12) := box5498_9_gram88_run0Rows.map Grid.ofRows
private theorem box5498_9_gram88_run0_eq : (box5498_9_gram86_right.bind (run row5498Orientation.signs 8 0x318283628162863282318621832121303210816286322130)) = box5498_9_gram88_run0 := by decide +kernel

private def box5498_9_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram88_run0.bind (run row5498Orientation.signs 4 0x3182836281628632))).map Grid.toRows)
private def box5498_9_gram88_run8 : Option (Grid 12) := box5498_9_gram88_run8Rows.map Grid.ofRows
private theorem box5498_9_gram88_run8_eq : (box5498_9_gram88_run0.bind (run row5498Orientation.signs 4 0x3182836281628632)) = box5498_9_gram88_run8 := by decide +kernel

private theorem box5498_9_gram88_run : box5498_9_gram86_right.bind (run row5498Orientation.signs 12 0x318283628162863282318621832121303210816286322130) = box5498_9_gram88_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x318283628162863282318621832121303210816286322130 box5498_9_gram88_run0_eq (box5498_9_gram88_run8_eq)

def box5498_9_gram88 : Tree 12 := .close 12 0x318283628162863282318621832121303210816286322130
private theorem box5498_9_gram88_checked : box5498_9_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram86_right = true :=
  Tree.checkToFrom_close_eq box5498_9_gram88_run (by decide +kernel)

def box5498_9_gram86 : Tree 12 := .split 0 0x0 2 3 (83508573200288) box5498_9_gram87 box5498_9_gram88
private theorem box5498_9_gram86_checked : box5498_9_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram85_left = true :=
  Tree.checkToFrom_split_eq box5498_9_gram86_run box5498_9_gram86_left_eq box5498_9_gram86_right_eq box5498_9_gram87_checked box5498_9_gram88_checked

private def box5498_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram85_right.bind (run row5498Orientation.signs 8 0x542042b85074403143217480b47042104387b286b06380627481438180314031b3874387718381628631))).map Grid.toRows)
private def box5498_9_gram89_run0 : Option (Grid 12) := box5498_9_gram89_run0Rows.map Grid.ofRows
private theorem box5498_9_gram89_run0_eq : (box5498_9_gram85_right.bind (run row5498Orientation.signs 8 0x542042b85074403143217480b47042104387b286b06380627481438180314031b3874387718381628631)) = box5498_9_gram89_run0 := by decide +kernel

private def box5498_9_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram89_run0.bind (run row5498Orientation.signs 8 0x542042b85074403143217480b47042104387b286b06380627481))).map Grid.toRows)
private def box5498_9_gram89_run8 : Option (Grid 12) := box5498_9_gram89_run8Rows.map Grid.ofRows
private theorem box5498_9_gram89_run8_eq : (box5498_9_gram89_run0.bind (run row5498Orientation.signs 8 0x542042b85074403143217480b47042104387b286b06380627481)) = box5498_9_gram89_run8 := by decide +kernel

private def box5498_9_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram89_run8.bind (run row5498Orientation.signs 5 0x542042b8507440314321))).map Grid.toRows)
private def box5498_9_gram89_run16 : Option (Grid 12) := box5498_9_gram89_run16Rows.map Grid.ofRows
private theorem box5498_9_gram89_run16_eq : (box5498_9_gram89_run8.bind (run row5498Orientation.signs 5 0x542042b8507440314321)) = box5498_9_gram89_run16 := by decide +kernel

private theorem box5498_9_gram89_run : box5498_9_gram85_right.bind (run row5498Orientation.signs 21 0x542042b85074403143217480b47042104387b286b06380627481438180314031b3874387718381628631) = box5498_9_gram89_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x542042b85074403143217480b47042104387b286b06380627481438180314031b3874387718381628631 box5498_9_gram89_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x542042b85074403143217480b47042104387b286b06380627481 box5498_9_gram89_run8_eq (box5498_9_gram89_run16_eq))

def box5498_9_gram89 : Tree 12 := .close 21 0x542042b85074403143217480b47042104387b286b06380627481438180314031b3874387718381628631
private theorem box5498_9_gram89_checked : box5498_9_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box5498_9_gram89_run (by decide +kernel)

def box5498_9_gram85 : Tree 12 := .split 1 0x7285 3 8 (160649832626973) box5498_9_gram86 box5498_9_gram89
private theorem box5498_9_gram85_checked : box5498_9_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box5498_9_gram85_run box5498_9_gram85_left_eq box5498_9_gram85_right_eq box5498_9_gram86_checked box5498_9_gram89_checked

private def box5498_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram84_right.bind (run row5498Orientation.signs 8 0x8231832132808130213032868362806286328031862183218362813286218362816286328621))).map Grid.toRows)
private def box5498_9_gram90_run0 : Option (Grid 12) := box5498_9_gram90_run0Rows.map Grid.ofRows
private theorem box5498_9_gram90_run0_eq : (box5498_9_gram84_right.bind (run row5498Orientation.signs 8 0x8231832132808130213032868362806286328031862183218362813286218362816286328621)) = box5498_9_gram90_run0 := by decide +kernel

private def box5498_9_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram90_run0.bind (run row5498Orientation.signs 8 0x82318321328081302130328683628062863280318621))).map Grid.toRows)
private def box5498_9_gram90_run8 : Option (Grid 12) := box5498_9_gram90_run8Rows.map Grid.ofRows
private theorem box5498_9_gram90_run8_eq : (box5498_9_gram90_run0.bind (run row5498Orientation.signs 8 0x82318321328081302130328683628062863280318621)) = box5498_9_gram90_run8 := by decide +kernel

private def box5498_9_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_9_gram90_run8.bind (run row5498Orientation.signs 3 0x823183213280))).map Grid.toRows)
private def box5498_9_gram90_run16 : Option (Grid 12) := box5498_9_gram90_run16Rows.map Grid.ofRows
private theorem box5498_9_gram90_run16_eq : (box5498_9_gram90_run8.bind (run row5498Orientation.signs 3 0x823183213280)) = box5498_9_gram90_run16 := by decide +kernel

private theorem box5498_9_gram90_run : box5498_9_gram84_right.bind (run row5498Orientation.signs 19 0x8231832132808130213032868362806286328031862183218362813286218362816286328621) = box5498_9_gram90_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x8231832132808130213032868362806286328031862183218362813286218362816286328621 box5498_9_gram90_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x82318321328081302130328683628062863280318621 box5498_9_gram90_run8_eq (box5498_9_gram90_run16_eq))

def box5498_9_gram90 : Tree 12 := .close 19 0x8231832132808130213032868362806286328031862183218362813286218362816286328621
private theorem box5498_9_gram90_checked : box5498_9_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box5498_9_gram90_run (by decide +kernel)

def box5498_9_gram84 : Tree 12 := .split 1 0x8173 2 8 (-69358615698396) box5498_9_gram85 box5498_9_gram90
private theorem box5498_9_gram84_checked : box5498_9_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram76_right = true :=
  Tree.checkToFrom_split_eq box5498_9_gram84_run box5498_9_gram84_left_eq box5498_9_gram84_right_eq box5498_9_gram85_checked box5498_9_gram90_checked

def box5498_9_gram76 : Tree 12 := .split 22 0x3210213060323261213032102130321072633261213032103261213032103261213032104285326121303210 3 8 (114872357371953) box5498_9_gram77 box5498_9_gram84
theorem box5498_9_gram76_checked : box5498_9_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_9_gram76_run box5498_9_gram76_left_eq box5498_9_gram76_right_eq box5498_9_gram77_checked box5498_9_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
