module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_6_gram68_run : box18909_6_gram36_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram36_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram36_right

private def box18909_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram36_right 0 0 5 9 (26452327536879) false).map Grid.toRows)
private def box18909_6_gram68_left : Option (Grid 12) := box18909_6_gram68_leftRows.map Grid.ofRows
private theorem box18909_6_gram68_left_eq : splitChild? row18909Orientation.signs box18909_6_gram36_right 0 0 5 9 (26452327536879) false = box18909_6_gram68_left := by decide +kernel

private def box18909_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram36_right 0 0 5 9 (26452327536879) true).map Grid.toRows)
private def box18909_6_gram68_right : Option (Grid 12) := box18909_6_gram68_rightRows.map Grid.ofRows
private theorem box18909_6_gram68_right_eq : splitChild? row18909Orientation.signs box18909_6_gram36_right 0 0 5 9 (26452327536879) true = box18909_6_gram68_right := by decide +kernel

private theorem box18909_6_gram69_run : box18909_6_gram68_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram68_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram68_left

private def box18909_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram68_left 0 0 1 9 (50914250039888) false).map Grid.toRows)
private def box18909_6_gram69_left : Option (Grid 12) := box18909_6_gram69_leftRows.map Grid.ofRows
private theorem box18909_6_gram69_left_eq : splitChild? row18909Orientation.signs box18909_6_gram68_left 0 0 1 9 (50914250039888) false = box18909_6_gram69_left := by decide +kernel

private def box18909_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram68_left 0 0 1 9 (50914250039888) true).map Grid.toRows)
private def box18909_6_gram69_right : Option (Grid 12) := box18909_6_gram69_rightRows.map Grid.ofRows
private theorem box18909_6_gram69_right_eq : splitChild? row18909Orientation.signs box18909_6_gram68_left 0 0 1 9 (50914250039888) true = box18909_6_gram69_right := by decide +kernel

private def box18909_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram69_left.bind (run row18909Orientation.signs 31 0x6172769172912130321072962153617276916172769176539253639263902130612032102153609272919051925350312130321072966194925321535391))).map Grid.toRows)
private def box18909_6_gram70_run0 : Option (Grid 12) := box18909_6_gram70_run0Rows.map Grid.ofRows
private theorem box18909_6_gram70_run0_eq : (box18909_6_gram69_left.bind (run row18909Orientation.signs 31 0x6172769172912130321072962153617276916172769176539253639263902130612032102153609272919051925350312130321072966194925321535391)) = box18909_6_gram70_run0 := by decide +kernel

private theorem box18909_6_gram70_run : box18909_6_gram69_left.bind (run row18909Orientation.signs 31 0x6172769172912130321072962153617276916172769176539253639263902130612032102153609272919051925350312130321072966194925321535391) = box18909_6_gram70_run0 :=
  box18909_6_gram70_run0_eq

private def box18909_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram70_run0 0 0 3 9 (-39647498347963) false).map Grid.toRows)
private def box18909_6_gram70_left : Option (Grid 12) := box18909_6_gram70_leftRows.map Grid.ofRows
private theorem box18909_6_gram70_left_eq : splitChild? row18909Orientation.signs box18909_6_gram70_run0 0 0 3 9 (-39647498347963) false = box18909_6_gram70_left := by decide +kernel

private def box18909_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram70_run0 0 0 3 9 (-39647498347963) true).map Grid.toRows)
private def box18909_6_gram70_right : Option (Grid 12) := box18909_6_gram70_rightRows.map Grid.ofRows
private theorem box18909_6_gram70_right_eq : splitChild? row18909Orientation.signs box18909_6_gram70_run0 0 0 3 9 (-39647498347963) true = box18909_6_gram70_right := by decide +kernel

private def box18909_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram70_left.bind (run row18909Orientation.signs 3 0x749164916397))).map Grid.toRows)
private def box18909_6_gram71_run0 : Option (Grid 12) := box18909_6_gram71_run0Rows.map Grid.ofRows
private theorem box18909_6_gram71_run0_eq : (box18909_6_gram70_left.bind (run row18909Orientation.signs 3 0x749164916397)) = box18909_6_gram71_run0 := by decide +kernel

private theorem box18909_6_gram71_run : box18909_6_gram70_left.bind (run row18909Orientation.signs 3 0x749164916397) = box18909_6_gram71_run0 :=
  box18909_6_gram71_run0_eq

private def box18909_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram71_run0 0 0 5 9 (10988584976937) false).map Grid.toRows)
private def box18909_6_gram71_left : Option (Grid 12) := box18909_6_gram71_leftRows.map Grid.ofRows
private theorem box18909_6_gram71_left_eq : splitChild? row18909Orientation.signs box18909_6_gram71_run0 0 0 5 9 (10988584976937) false = box18909_6_gram71_left := by decide +kernel

private def box18909_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram71_run0 0 0 5 9 (10988584976937) true).map Grid.toRows)
private def box18909_6_gram71_right : Option (Grid 12) := box18909_6_gram71_rightRows.map Grid.ofRows
private theorem box18909_6_gram71_right_eq : splitChild? row18909Orientation.signs box18909_6_gram71_run0 0 0 5 9 (10988584976937) true = box18909_6_gram71_right := by decide +kernel

private def box18909_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram71_left.bind (run row18909Orientation.signs 8 0x42317296429672939253439554915391))).map Grid.toRows)
private def box18909_6_gram72_run0 : Option (Grid 12) := box18909_6_gram72_run0Rows.map Grid.ofRows
private theorem box18909_6_gram72_run0_eq : (box18909_6_gram71_left.bind (run row18909Orientation.signs 8 0x42317296429672939253439554915391)) = box18909_6_gram72_run0 := by decide +kernel

private theorem box18909_6_gram72_run : box18909_6_gram71_left.bind (run row18909Orientation.signs 8 0x42317296429672939253439554915391) = box18909_6_gram72_run0 :=
  box18909_6_gram72_run0_eq

private def box18909_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram72_run0 0 0 1 9 (35489179062933) false).map Grid.toRows)
private def box18909_6_gram72_left : Option (Grid 12) := box18909_6_gram72_leftRows.map Grid.ofRows
private theorem box18909_6_gram72_left_eq : splitChild? row18909Orientation.signs box18909_6_gram72_run0 0 0 1 9 (35489179062933) false = box18909_6_gram72_left := by decide +kernel

private def box18909_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram72_run0 0 0 1 9 (35489179062933) true).map Grid.toRows)
private def box18909_6_gram72_right : Option (Grid 12) := box18909_6_gram72_rightRows.map Grid.ofRows
private theorem box18909_6_gram72_right_eq : splitChild? row18909Orientation.signs box18909_6_gram72_run0 0 0 1 9 (35489179062933) true = box18909_6_gram72_right := by decide +kernel

private def box18909_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram72_left.bind (run row18909Orientation.signs 31 0x2196618381438631432186508540814021303210429664956395925321536172605265327691659172914051854150315021213032102153649154915391))).map Grid.toRows)
private def box18909_6_gram73_run0 : Option (Grid 12) := box18909_6_gram73_run0Rows.map Grid.ofRows
private theorem box18909_6_gram73_run0_eq : (box18909_6_gram72_left.bind (run row18909Orientation.signs 31 0x2196618381438631432186508540814021303210429664956395925321536172605265327691659172914051854150315021213032102153649154915391)) = box18909_6_gram73_run0 := by decide +kernel

private theorem box18909_6_gram73_run : box18909_6_gram72_left.bind (run row18909Orientation.signs 31 0x2196618381438631432186508540814021303210429664956395925321536172605265327691659172914051854150315021213032102153649154915391) = box18909_6_gram73_run0 :=
  box18909_6_gram73_run0_eq

def box18909_6_gram73 : Tree 12 := .close 31 0x2196618381438631432186508540814021303210429664956395925321536172605265327691659172914051854150315021213032102153649154915391
private theorem box18909_6_gram73_checked : box18909_6_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram72_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram73_run (by decide +kernel)

private def box18909_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram72_right.bind (run row18909Orientation.signs 6 0x219661946472617276917491))).map Grid.toRows)
private def box18909_6_gram74_run0 : Option (Grid 12) := box18909_6_gram74_run0Rows.map Grid.ofRows
private theorem box18909_6_gram74_run0_eq : (box18909_6_gram72_right.bind (run row18909Orientation.signs 6 0x219661946472617276917491)) = box18909_6_gram74_run0 := by decide +kernel

private theorem box18909_6_gram74_run : box18909_6_gram72_right.bind (run row18909Orientation.signs 6 0x219661946472617276917491) = box18909_6_gram74_run0 :=
  box18909_6_gram74_run0_eq

def box18909_6_gram74 : Tree 12 := .close 6 0x219661946472617276917491
private theorem box18909_6_gram74_checked : box18909_6_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram72_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram74_run (by decide +kernel)

def box18909_6_gram72 : Tree 12 := .split 8 0x42317296429672939253439554915391 1 9 (35489179062933) box18909_6_gram73 box18909_6_gram74
private theorem box18909_6_gram72_checked : box18909_6_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram72_run box18909_6_gram72_left_eq box18909_6_gram72_right_eq box18909_6_gram73_checked box18909_6_gram74_checked

private def box18909_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram71_right.bind (run row18909Orientation.signs 32 0x986298328231864021303210829664958694985392532153603263914051854198318143617265325432432150212130321042966495215364726532769132107296429672939253215364726172423121303210429672939253215350312130321043952153659154915391))).map Grid.toRows)
private def box18909_6_gram75_run0 : Option (Grid 12) := box18909_6_gram75_run0Rows.map Grid.ofRows
private theorem box18909_6_gram75_run0_eq : (box18909_6_gram71_right.bind (run row18909Orientation.signs 32 0x986298328231864021303210829664958694985392532153603263914051854198318143617265325432432150212130321042966495215364726532769132107296429672939253215364726172423121303210429672939253215350312130321043952153659154915391)) = box18909_6_gram75_run0 := by decide +kernel

private def box18909_6_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram75_run0.bind (run row18909Orientation.signs 22 0x9862983282318640213032108296649586949853925321536032639140518541983181436172653254324321))).map Grid.toRows)
private def box18909_6_gram75_run32 : Option (Grid 12) := box18909_6_gram75_run32Rows.map Grid.ofRows
private theorem box18909_6_gram75_run32_eq : (box18909_6_gram75_run0.bind (run row18909Orientation.signs 22 0x9862983282318640213032108296649586949853925321536032639140518541983181436172653254324321)) = box18909_6_gram75_run32 := by decide +kernel

private theorem box18909_6_gram75_run : box18909_6_gram71_right.bind (run row18909Orientation.signs 54 0x986298328231864021303210829664958694985392532153603263914051854198318143617265325432432150212130321042966495215364726532769132107296429672939253215364726172423121303210429672939253215350312130321043952153659154915391) = box18909_6_gram75_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x986298328231864021303210829664958694985392532153603263914051854198318143617265325432432150212130321042966495215364726532769132107296429672939253215364726172423121303210429672939253215350312130321043952153659154915391 box18909_6_gram75_run0_eq (box18909_6_gram75_run32_eq)

def box18909_6_gram75 : Tree 12 := .close 54 0x986298328231864021303210829664958694985392532153603263914051854198318143617265325432432150212130321042966495215364726532769132107296429672939253215364726172423121303210429672939253215350312130321043952153659154915391
private theorem box18909_6_gram75_checked : box18909_6_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram75_run (by decide +kernel)

def box18909_6_gram71 : Tree 12 := .split 3 0x749164916397 5 9 (10988584976937) box18909_6_gram72 box18909_6_gram75
private theorem box18909_6_gram71_checked : box18909_6_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram71_run box18909_6_gram71_left_eq box18909_6_gram71_right_eq box18909_6_gram72_checked box18909_6_gram75_checked

private def box18909_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram70_right.bind (run row18909Orientation.signs 22 0x1032327172617231762121307210321021966194729371937093917392536172769164915391729121303210))).map Grid.toRows)
private def box18909_6_gram76_run0 : Option (Grid 12) := box18909_6_gram76_run0Rows.map Grid.ofRows
private theorem box18909_6_gram76_run0_eq : (box18909_6_gram70_right.bind (run row18909Orientation.signs 22 0x1032327172617231762121307210321021966194729371937093917392536172769164915391729121303210)) = box18909_6_gram76_run0 := by decide +kernel

private theorem box18909_6_gram76_run : box18909_6_gram70_right.bind (run row18909Orientation.signs 22 0x1032327172617231762121307210321021966194729371937093917392536172769164915391729121303210) = box18909_6_gram76_run0 :=
  box18909_6_gram76_run0_eq

def box18909_6_gram76 : Tree 12 := .close 22 0x1032327172617231762121307210321021966194729371937093917392536172769164915391729121303210
private theorem box18909_6_gram76_checked : box18909_6_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram76_run (by decide +kernel)

def box18909_6_gram70 : Tree 12 := .split 31 0x6172769172912130321072962153617276916172769176539253639263902130612032102153609272919051925350312130321072966194925321535391 3 9 (-39647498347963) box18909_6_gram71 box18909_6_gram76
private theorem box18909_6_gram70_checked : box18909_6_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram70_run box18909_6_gram70_left_eq box18909_6_gram70_right_eq box18909_6_gram71_checked box18909_6_gram76_checked

private def box18909_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram69_right.bind (run row18909Orientation.signs 5 0x60924395925354919031))).map Grid.toRows)
private def box18909_6_gram77_run0 : Option (Grid 12) := box18909_6_gram77_run0Rows.map Grid.ofRows
private theorem box18909_6_gram77_run0_eq : (box18909_6_gram69_right.bind (run row18909Orientation.signs 5 0x60924395925354919031)) = box18909_6_gram77_run0 := by decide +kernel

private theorem box18909_6_gram77_run : box18909_6_gram69_right.bind (run row18909Orientation.signs 5 0x60924395925354919031) = box18909_6_gram77_run0 :=
  box18909_6_gram77_run0_eq

private def box18909_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram77_run0 0 0 3 9 (-39647498347963) false).map Grid.toRows)
private def box18909_6_gram77_left : Option (Grid 12) := box18909_6_gram77_leftRows.map Grid.ofRows
private theorem box18909_6_gram77_left_eq : splitChild? row18909Orientation.signs box18909_6_gram77_run0 0 0 3 9 (-39647498347963) false = box18909_6_gram77_left := by decide +kernel

private def box18909_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram77_run0 0 0 3 9 (-39647498347963) true).map Grid.toRows)
private def box18909_6_gram77_right : Option (Grid 12) := box18909_6_gram77_rightRows.map Grid.ofRows
private theorem box18909_6_gram77_right_eq : splitChild? row18909Orientation.signs box18909_6_gram77_run0 0 0 3 9 (-39647498347963) true = box18909_6_gram77_right := by decide +kernel

private def box18909_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram77_left.bind (run row18909Orientation.signs 20 0x61326391632121303210219661946493619363526591659461946593649361936392539143916390))).map Grid.toRows)
private def box18909_6_gram78_run0 : Option (Grid 12) := box18909_6_gram78_run0Rows.map Grid.ofRows
private theorem box18909_6_gram78_run0_eq : (box18909_6_gram77_left.bind (run row18909Orientation.signs 20 0x61326391632121303210219661946493619363526591659461946593649361936392539143916390)) = box18909_6_gram78_run0 := by decide +kernel

private theorem box18909_6_gram78_run : box18909_6_gram77_left.bind (run row18909Orientation.signs 20 0x61326391632121303210219661946493619363526591659461946593649361936392539143916390) = box18909_6_gram78_run0 :=
  box18909_6_gram78_run0_eq

def box18909_6_gram78 : Tree 12 := .close 20 0x61326391632121303210219661946493619363526591659461946593649361936392539143916390
private theorem box18909_6_gram78_checked : box18909_6_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram77_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram78_run (by decide +kernel)

private def box18909_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram77_right.bind (run row18909Orientation.signs 24 0x615265326591639132102196619465936493617263527691659161727691619476936493729361939253639243916390))).map Grid.toRows)
private def box18909_6_gram79_run0 : Option (Grid 12) := box18909_6_gram79_run0Rows.map Grid.ofRows
private theorem box18909_6_gram79_run0_eq : (box18909_6_gram77_right.bind (run row18909Orientation.signs 24 0x615265326591639132102196619465936493617263527691659161727691619476936493729361939253639243916390)) = box18909_6_gram79_run0 := by decide +kernel

private theorem box18909_6_gram79_run : box18909_6_gram77_right.bind (run row18909Orientation.signs 24 0x615265326591639132102196619465936493617263527691659161727691619476936493729361939253639243916390) = box18909_6_gram79_run0 :=
  box18909_6_gram79_run0_eq

def box18909_6_gram79 : Tree 12 := .close 24 0x615265326591639132102196619465936493617263527691659161727691619476936493729361939253639243916390
private theorem box18909_6_gram79_checked : box18909_6_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram77_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram79_run (by decide +kernel)

def box18909_6_gram77 : Tree 12 := .split 5 0x60924395925354919031 3 9 (-39647498347963) box18909_6_gram78 box18909_6_gram79
private theorem box18909_6_gram77_checked : box18909_6_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram77_run box18909_6_gram77_left_eq box18909_6_gram77_right_eq box18909_6_gram78_checked box18909_6_gram79_checked

def box18909_6_gram69 : Tree 12 := .split 0 0x0 1 9 (50914250039888) box18909_6_gram70 box18909_6_gram77
private theorem box18909_6_gram69_checked : box18909_6_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram69_run box18909_6_gram69_left_eq box18909_6_gram69_right_eq box18909_6_gram70_checked box18909_6_gram77_checked

private theorem box18909_6_gram80_run : box18909_6_gram68_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram68_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram68_right

private def box18909_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram68_right 0 0 1 9 (50914250039888) false).map Grid.toRows)
private def box18909_6_gram80_left : Option (Grid 12) := box18909_6_gram80_leftRows.map Grid.ofRows
private theorem box18909_6_gram80_left_eq : splitChild? row18909Orientation.signs box18909_6_gram68_right 0 0 1 9 (50914250039888) false = box18909_6_gram80_left := by decide +kernel

private def box18909_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram68_right 0 0 1 9 (50914250039888) true).map Grid.toRows)
private def box18909_6_gram80_right : Option (Grid 12) := box18909_6_gram80_rightRows.map Grid.ofRows
private theorem box18909_6_gram80_right_eq : splitChild? row18909Orientation.signs box18909_6_gram68_right 0 0 1 9 (50914250039888) true = box18909_6_gram80_right := by decide +kernel

private def box18909_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram80_left.bind (run row18909Orientation.signs 32 0x21966194925364726172913276912130321042962196619492536472617291327691729192314231213032107296429692532153617272919231213061203210769364937293925321536392925192316390213032102153749153919051))).map Grid.toRows)
private def box18909_6_gram81_run0 : Option (Grid 12) := box18909_6_gram81_run0Rows.map Grid.ofRows
private theorem box18909_6_gram81_run0_eq : (box18909_6_gram80_left.bind (run row18909Orientation.signs 32 0x21966194925364726172913276912130321042962196619492536472617291327691729192314231213032107296429692532153617272919231213061203210769364937293925321536392925192316390213032102153749153919051)) = box18909_6_gram81_run0 := by decide +kernel

private def box18909_6_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram81_run0.bind (run row18909Orientation.signs 15 0x219661949253647261729132769121303210429621966194925364726172))).map Grid.toRows)
private def box18909_6_gram81_run32 : Option (Grid 12) := box18909_6_gram81_run32Rows.map Grid.ofRows
private theorem box18909_6_gram81_run32_eq : (box18909_6_gram81_run0.bind (run row18909Orientation.signs 15 0x219661949253647261729132769121303210429621966194925364726172)) = box18909_6_gram81_run32 := by decide +kernel

private theorem box18909_6_gram81_run : box18909_6_gram80_left.bind (run row18909Orientation.signs 47 0x21966194925364726172913276912130321042962196619492536472617291327691729192314231213032107296429692532153617272919231213061203210769364937293925321536392925192316390213032102153749153919051) = box18909_6_gram81_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x21966194925364726172913276912130321042962196619492536472617291327691729192314231213032107296429692532153617272919231213061203210769364937293925321536392925192316390213032102153749153919051 box18909_6_gram81_run0_eq (box18909_6_gram81_run32_eq)

def box18909_6_gram81 : Tree 12 := .close 47 0x21966194925364726172913276912130321042962196619492536472617291327691729192314231213032107296429692532153617272919231213061203210769364937293925321536392925192316390213032102153749153919051
private theorem box18909_6_gram81_checked : box18909_6_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram80_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram81_run (by decide +kernel)

private def box18909_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram80_right.bind (run row18909Orientation.signs 3 0x439554919051))).map Grid.toRows)
private def box18909_6_gram82_run0 : Option (Grid 12) := box18909_6_gram82_run0Rows.map Grid.ofRows
private theorem box18909_6_gram82_run0_eq : (box18909_6_gram80_right.bind (run row18909Orientation.signs 3 0x439554919051)) = box18909_6_gram82_run0 := by decide +kernel

private theorem box18909_6_gram82_run : box18909_6_gram80_right.bind (run row18909Orientation.signs 3 0x439554919051) = box18909_6_gram82_run0 :=
  box18909_6_gram82_run0_eq

private def box18909_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram82_run0 0 0 3 9 (-39647498347963) false).map Grid.toRows)
private def box18909_6_gram82_left : Option (Grid 12) := box18909_6_gram82_leftRows.map Grid.ofRows
private theorem box18909_6_gram82_left_eq : splitChild? row18909Orientation.signs box18909_6_gram82_run0 0 0 3 9 (-39647498347963) false = box18909_6_gram82_left := by decide +kernel

private def box18909_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram82_run0 0 0 3 9 (-39647498347963) true).map Grid.toRows)
private def box18909_6_gram82_right : Option (Grid 12) := box18909_6_gram82_rightRows.map Grid.ofRows
private theorem box18909_6_gram82_right_eq : splitChild? row18909Orientation.signs box18909_6_gram82_run0 0 0 3 9 (-39647498347963) true = box18909_6_gram82_right := by decide +kernel

private def box18909_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram82_left.bind (run row18909Orientation.signs 8 0x63916194649363926390609292534391))).map Grid.toRows)
private def box18909_6_gram83_run0 : Option (Grid 12) := box18909_6_gram83_run0Rows.map Grid.ofRows
private theorem box18909_6_gram83_run0_eq : (box18909_6_gram82_left.bind (run row18909Orientation.signs 8 0x63916194649363926390609292534391)) = box18909_6_gram83_run0 := by decide +kernel

private theorem box18909_6_gram83_run : box18909_6_gram82_left.bind (run row18909Orientation.signs 8 0x63916194649363926390609292534391) = box18909_6_gram83_run0 :=
  box18909_6_gram83_run0_eq

private def box18909_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram83_run0 0 0 5 9 (41916070096820) false).map Grid.toRows)
private def box18909_6_gram83_left : Option (Grid 12) := box18909_6_gram83_leftRows.map Grid.ofRows
private theorem box18909_6_gram83_left_eq : splitChild? row18909Orientation.signs box18909_6_gram83_run0 0 0 5 9 (41916070096820) false = box18909_6_gram83_left := by decide +kernel

private def box18909_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram83_run0 0 0 5 9 (41916070096820) true).map Grid.toRows)
private def box18909_6_gram83_right : Option (Grid 12) := box18909_6_gram83_rightRows.map Grid.ofRows
private theorem box18909_6_gram83_right_eq : splitChild? row18909Orientation.signs box18909_6_gram83_run0 0 0 5 9 (41916070096820) true = box18909_6_gram83_right := by decide +kernel

private def box18909_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram83_left.bind (run row18909Orientation.signs 12 0x312021966195615265326391659461946593649363929253))).map Grid.toRows)
private def box18909_6_gram84_run0 : Option (Grid 12) := box18909_6_gram84_run0Rows.map Grid.ofRows
private theorem box18909_6_gram84_run0_eq : (box18909_6_gram83_left.bind (run row18909Orientation.signs 12 0x312021966195615265326391659461946593649363929253)) = box18909_6_gram84_run0 := by decide +kernel

private theorem box18909_6_gram84_run : box18909_6_gram83_left.bind (run row18909Orientation.signs 12 0x312021966195615265326391659461946593649363929253) = box18909_6_gram84_run0 :=
  box18909_6_gram84_run0_eq

def box18909_6_gram84 : Tree 12 := .close 12 0x312021966195615265326391659461946593649363929253
private theorem box18909_6_gram84_checked : box18909_6_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram83_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram84_run (by decide +kernel)

private def box18909_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram83_right.bind (run row18909Orientation.signs 18 0x916261526532659121303210219661946493639261526532213032106593925321535391))).map Grid.toRows)
private def box18909_6_gram85_run0 : Option (Grid 12) := box18909_6_gram85_run0Rows.map Grid.ofRows
private theorem box18909_6_gram85_run0_eq : (box18909_6_gram83_right.bind (run row18909Orientation.signs 18 0x916261526532659121303210219661946493639261526532213032106593925321535391)) = box18909_6_gram85_run0 := by decide +kernel

private theorem box18909_6_gram85_run : box18909_6_gram83_right.bind (run row18909Orientation.signs 18 0x916261526532659121303210219661946493639261526532213032106593925321535391) = box18909_6_gram85_run0 :=
  box18909_6_gram85_run0_eq

def box18909_6_gram85 : Tree 12 := .close 18 0x916261526532659121303210219661946493639261526532213032106593925321535391
private theorem box18909_6_gram85_checked : box18909_6_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram83_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram85_run (by decide +kernel)

def box18909_6_gram83 : Tree 12 := .split 8 0x63916194649363926390609292534391 5 9 (41916070096820) box18909_6_gram84 box18909_6_gram85
private theorem box18909_6_gram83_checked : box18909_6_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram82_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram83_run box18909_6_gram83_left_eq box18909_6_gram83_right_eq box18909_6_gram84_checked box18909_6_gram85_checked

private def box18909_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram82_right.bind (run row18909Orientation.signs 27 0x916261526532659163912130321021966593617276916194769364937293619392537253639263902130321092532153539143919031))).map Grid.toRows)
private def box18909_6_gram86_run0 : Option (Grid 12) := box18909_6_gram86_run0Rows.map Grid.ofRows
private theorem box18909_6_gram86_run0_eq : (box18909_6_gram82_right.bind (run row18909Orientation.signs 27 0x916261526532659163912130321021966593617276916194769364937293619392537253639263902130321092532153539143919031)) = box18909_6_gram86_run0 := by decide +kernel

private theorem box18909_6_gram86_run : box18909_6_gram82_right.bind (run row18909Orientation.signs 27 0x916261526532659163912130321021966593617276916194769364937293619392537253639263902130321092532153539143919031) = box18909_6_gram86_run0 :=
  box18909_6_gram86_run0_eq

def box18909_6_gram86 : Tree 12 := .close 27 0x916261526532659163912130321021966593617276916194769364937293619392537253639263902130321092532153539143919031
private theorem box18909_6_gram86_checked : box18909_6_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram86_run (by decide +kernel)

def box18909_6_gram82 : Tree 12 := .split 3 0x439554919051 3 9 (-39647498347963) box18909_6_gram83 box18909_6_gram86
private theorem box18909_6_gram82_checked : box18909_6_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram80_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram82_run box18909_6_gram82_left_eq box18909_6_gram82_right_eq box18909_6_gram83_checked box18909_6_gram86_checked

def box18909_6_gram80 : Tree 12 := .split 0 0x0 1 9 (50914250039888) box18909_6_gram81 box18909_6_gram82
private theorem box18909_6_gram80_checked : box18909_6_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram68_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram80_run box18909_6_gram80_left_eq box18909_6_gram80_right_eq box18909_6_gram81_checked box18909_6_gram82_checked

def box18909_6_gram68 : Tree 12 := .split 0 0x0 5 9 (26452327536879) box18909_6_gram69 box18909_6_gram80
theorem box18909_6_gram68_checked : box18909_6_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram68_run box18909_6_gram68_left_eq box18909_6_gram68_right_eq box18909_6_gram69_checked box18909_6_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
