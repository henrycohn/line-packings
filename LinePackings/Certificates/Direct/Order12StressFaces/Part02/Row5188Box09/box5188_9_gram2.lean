module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box09.Bounds

/-! # Gram checks for row 5188 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_9_gram2_run : box5188_9_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_9_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_9_gram1_left

private def box5188_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram1_left 0 0 2 9 (69094882116933) false).map Grid.toRows)
private def box5188_9_gram2_left : Option (Grid 12) := box5188_9_gram2_leftRows.map Grid.ofRows
private theorem box5188_9_gram2_left_eq : splitChild? row5188Orientation.signs box5188_9_gram1_left 0 0 2 9 (69094882116933) false = box5188_9_gram2_left := by decide +kernel

private def box5188_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram1_left 0 0 2 9 (69094882116933) true).map Grid.toRows)
private def box5188_9_gram2_right : Option (Grid 12) := box5188_9_gram2_rightRows.map Grid.ofRows
private theorem box5188_9_gram2_right_eq : splitChild? row5188Orientation.signs box5188_9_gram1_left 0 0 2 9 (69094882116933) true = box5188_9_gram2_right := by decide +kernel

private def box5188_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram2_left.bind (run row5188Orientation.signs 2 0x72959132))).map Grid.toRows)
private def box5188_9_gram3_run0 : Option (Grid 12) := box5188_9_gram3_run0Rows.map Grid.ofRows
private theorem box5188_9_gram3_run0_eq : (box5188_9_gram2_left.bind (run row5188Orientation.signs 2 0x72959132)) = box5188_9_gram3_run0 := by decide +kernel

private theorem box5188_9_gram3_run : box5188_9_gram2_left.bind (run row5188Orientation.signs 2 0x72959132) = box5188_9_gram3_run0 :=
  box5188_9_gram3_run0_eq

private def box5188_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram3_run0 0 0 3 9 (-150191471831795) false).map Grid.toRows)
private def box5188_9_gram3_left : Option (Grid 12) := box5188_9_gram3_leftRows.map Grid.ofRows
private theorem box5188_9_gram3_left_eq : splitChild? row5188Orientation.signs box5188_9_gram3_run0 0 0 3 9 (-150191471831795) false = box5188_9_gram3_left := by decide +kernel

private def box5188_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram3_run0 0 0 3 9 (-150191471831795) true).map Grid.toRows)
private def box5188_9_gram3_right : Option (Grid 12) := box5188_9_gram3_rightRows.map Grid.ofRows
private theorem box5188_9_gram3_right_eq : splitChild? row5188Orientation.signs box5188_9_gram3_run0 0 0 3 9 (-150191471831795) true = box5188_9_gram3_right := by decide +kernel

private def box5188_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram3_left.bind (run row5188Orientation.signs 8 0x42939173716376934031962193214397))).map Grid.toRows)
private def box5188_9_gram4_run0 : Option (Grid 12) := box5188_9_gram4_run0Rows.map Grid.ofRows
private theorem box5188_9_gram4_run0_eq : (box5188_9_gram3_left.bind (run row5188Orientation.signs 8 0x42939173716376934031962193214397)) = box5188_9_gram4_run0 := by decide +kernel

private theorem box5188_9_gram4_run : box5188_9_gram3_left.bind (run row5188Orientation.signs 8 0x42939173716376934031962193214397) = box5188_9_gram4_run0 :=
  box5188_9_gram4_run0_eq

private def box5188_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram4_run0 0 0 2 3 (83616407789866) false).map Grid.toRows)
private def box5188_9_gram4_left : Option (Grid 12) := box5188_9_gram4_leftRows.map Grid.ofRows
private theorem box5188_9_gram4_left_eq : splitChild? row5188Orientation.signs box5188_9_gram4_run0 0 0 2 3 (83616407789866) false = box5188_9_gram4_left := by decide +kernel

private def box5188_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram4_run0 0 0 2 3 (83616407789866) true).map Grid.toRows)
private def box5188_9_gram4_right : Option (Grid 12) := box5188_9_gram4_rightRows.map Grid.ofRows
private theorem box5188_9_gram4_right_eq : splitChild? row5188Orientation.signs box5188_9_gram4_run0 0 0 2 3 (83616407789866) true = box5188_9_gram4_right := by decide +kernel

private def box5188_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram4_left.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b397329772934293216351925062913260323261723140319321432121304210))).map Grid.toRows)
private def box5188_9_gram5_run0 : Option (Grid 12) := box5188_9_gram5_run0Rows.map Grid.ofRows
private theorem box5188_9_gram5_run0_eq : (box5188_9_gram4_left.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b397329772934293216351925062913260323261723140319321432121304210)) = box5188_9_gram5_run0 := by decide +kernel

private def box5188_9_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram5_run0.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b3973297729342932163519250629132))).map Grid.toRows)
private def box5188_9_gram5_run8 : Option (Grid 12) := box5188_9_gram5_run8Rows.map Grid.ofRows
private theorem box5188_9_gram5_run8_eq : (box5188_9_gram5_run0.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b3973297729342932163519250629132)) = box5188_9_gram5_run8 := by decide +kernel

private def box5188_9_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram5_run8.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210))).map Grid.toRows)
private def box5188_9_gram5_run16 : Option (Grid 12) := box5188_9_gram5_run16Rows.map Grid.ofRows
private theorem box5188_9_gram5_run16_eq : (box5188_9_gram5_run8.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210)) = box5188_9_gram5_run16 := by decide +kernel

private def box5188_9_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram5_run16.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b063519250629132613296314031))).map Grid.toRows)
private def box5188_9_gram5_run24 : Option (Grid 12) := box5188_9_gram5_run24Rows.map Grid.ofRows
private theorem box5188_9_gram5_run24_eq : (box5188_9_gram5_run16.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b063519250629132613296314031)) = box5188_9_gram5_run24 := by decide +kernel

private def box5188_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram5_run24.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b2657293))).map Grid.toRows)
private def box5188_9_gram5_run32 : Option (Grid 12) := box5188_9_gram5_run32Rows.map Grid.ofRows
private theorem box5188_9_gram5_run32_eq : (box5188_9_gram5_run24.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b2657293)) = box5188_9_gram5_run32 := by decide +kernel

private def box5188_9_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram5_run32.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b43260324032403196216521))).map Grid.toRows)
private def box5188_9_gram5_run40 : Option (Grid 12) := box5188_9_gram5_run40Rows.map Grid.ofRows
private theorem box5188_9_gram5_run40_eq : (box5188_9_gram5_run32.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b793769342939063924390439342b43260324032403196216521)) = box5188_9_gram5_run40 := by decide +kernel

private def box5188_9_gram5_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram5_run40.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b7937693429390639243))).map Grid.toRows)
private def box5188_9_gram5_run48 : Option (Grid 12) := box5188_9_gram5_run48Rows.map Grid.ofRows
private theorem box5188_9_gram5_run48_eq : (box5188_9_gram5_run40.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b094b7937693429390639243)) = box5188_9_gram5_run48 := by decide +kernel

private def box5188_9_gram5_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram5_run48.bind (run row5188Orientation.signs 2 0x20b6b076))).map Grid.toRows)
private def box5188_9_gram5_run56 : Option (Grid 12) := box5188_9_gram5_run56Rows.map Grid.ofRows
private theorem box5188_9_gram5_run56_eq : (box5188_9_gram5_run48.bind (run row5188Orientation.signs 2 0x20b6b076)) = box5188_9_gram5_run56 := by decide +kernel

private theorem box5188_9_gram5_run : box5188_9_gram4_left.bind (run row5188Orientation.signs 58 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b397329772934293216351925062913260323261723140319321432121304210) = box5188_9_gram5_run56 :=
  run_from_eq row5188Orientation.signs 8 50 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b397329772934293216351925062913260323261723140319321432121304210 box5188_9_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 42 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b3973297729342932163519250629132 box5188_9_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 34 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210 box5188_9_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 26 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b063519250629132613296314031 box5188_9_gram5_run24_eq (run_from_eq row5188Orientation.signs 8 18 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b2657293 box5188_9_gram5_run32_eq (run_from_eq row5188Orientation.signs 8 10 0x20b6b076b265b294b094b793769342939063924390439342b43260324032403196216521 box5188_9_gram5_run40_eq (run_from_eq row5188Orientation.signs 8 2 0x20b6b076b265b294b094b7937693429390639243 box5188_9_gram5_run48_eq (box5188_9_gram5_run56_eq)))))))

def box5188_9_gram5 : Tree 12 := .close 58 0x20b6b076b265b294b094b793769342939063924390439342b4326032403240319621652143214230213051203297b396b26572934293b06351925062913261329631403196216521932143216130213051204210b397329772934293216351925062913260323261723140319321432121304210
private theorem box5188_9_gram5_checked : box5188_9_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram5_run (by decide +kernel)

private def box5188_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram4_right.bind (run row5188Orientation.signs 4 0x3241429393212130))).map Grid.toRows)
private def box5188_9_gram6_run0 : Option (Grid 12) := box5188_9_gram6_run0Rows.map Grid.ofRows
private theorem box5188_9_gram6_run0_eq : (box5188_9_gram4_right.bind (run row5188Orientation.signs 4 0x3241429393212130)) = box5188_9_gram6_run0 := by decide +kernel

private theorem box5188_9_gram6_run : box5188_9_gram4_right.bind (run row5188Orientation.signs 4 0x3241429393212130) = box5188_9_gram6_run0 :=
  box5188_9_gram6_run0_eq

def box5188_9_gram6 : Tree 12 := .close 4 0x3241429393212130
private theorem box5188_9_gram6_checked : box5188_9_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram6_run (by decide +kernel)

def box5188_9_gram4 : Tree 12 := .split 8 0x42939173716376934031962193214397 2 3 (83616407789866) box5188_9_gram5 box5188_9_gram6
private theorem box5188_9_gram4_checked : box5188_9_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram4_run box5188_9_gram4_left_eq box5188_9_gram4_right_eq box5188_9_gram5_checked box5188_9_gram6_checked

private theorem box5188_9_gram7_run : box5188_9_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_9_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_9_gram3_right

private def box5188_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram3_right 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5188_9_gram7_left : Option (Grid 12) := box5188_9_gram7_leftRows.map Grid.ofRows
private theorem box5188_9_gram7_left_eq : splitChild? row5188Orientation.signs box5188_9_gram3_right 0 0 2 3 (83508573200288) false = box5188_9_gram7_left := by decide +kernel

private def box5188_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram3_right 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5188_9_gram7_right : Option (Grid 12) := box5188_9_gram7_rightRows.map Grid.ofRows
private theorem box5188_9_gram7_right_eq : splitChild? row5188Orientation.signs box5188_9_gram3_right 0 0 2 3 (83508573200288) true = box5188_9_gram7_right := by decide +kernel

private def box5188_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram7_left.bind (run row5188Orientation.signs 7 0x7293906350626032962172302130))).map Grid.toRows)
private def box5188_9_gram8_run0 : Option (Grid 12) := box5188_9_gram8_run0Rows.map Grid.ofRows
private theorem box5188_9_gram8_run0_eq : (box5188_9_gram7_left.bind (run row5188Orientation.signs 7 0x7293906350626032962172302130)) = box5188_9_gram8_run0 := by decide +kernel

private theorem box5188_9_gram8_run : box5188_9_gram7_left.bind (run row5188Orientation.signs 7 0x7293906350626032962172302130) = box5188_9_gram8_run0 :=
  box5188_9_gram8_run0_eq

private def box5188_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram8_run0 0 0 2 9 (46206144489423) false).map Grid.toRows)
private def box5188_9_gram8_left : Option (Grid 12) := box5188_9_gram8_leftRows.map Grid.ofRows
private theorem box5188_9_gram8_left_eq : splitChild? row5188Orientation.signs box5188_9_gram8_run0 0 0 2 9 (46206144489423) false = box5188_9_gram8_left := by decide +kernel

private def box5188_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram8_run0 0 0 2 9 (46206144489423) true).map Grid.toRows)
private def box5188_9_gram8_right : Option (Grid 12) := box5188_9_gram8_rightRows.map Grid.ofRows
private theorem box5188_9_gram8_right_eq : splitChild? row5188Orientation.signs box5188_9_gram8_run0 0 0 2 9 (46206144489423) true = box5188_9_gram8_right := by decide +kernel

private def box5188_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram8_left.bind (run row5188Orientation.signs 8 0x61526132513221305320539732977295759251925092))).map Grid.toRows)
private def box5188_9_gram9_run0 : Option (Grid 12) := box5188_9_gram9_run0Rows.map Grid.ofRows
private theorem box5188_9_gram9_run0_eq : (box5188_9_gram8_left.bind (run row5188Orientation.signs 8 0x61526132513221305320539732977295759251925092)) = box5188_9_gram9_run0 := by decide +kernel

private def box5188_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram9_run0.bind (run row5188Orientation.signs 3 0x615261325132))).map Grid.toRows)
private def box5188_9_gram9_run8 : Option (Grid 12) := box5188_9_gram9_run8Rows.map Grid.ofRows
private theorem box5188_9_gram9_run8_eq : (box5188_9_gram9_run0.bind (run row5188Orientation.signs 3 0x615261325132)) = box5188_9_gram9_run8 := by decide +kernel

private theorem box5188_9_gram9_run : box5188_9_gram8_left.bind (run row5188Orientation.signs 11 0x61526132513221305320539732977295759251925092) = box5188_9_gram9_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x61526132513221305320539732977295759251925092 box5188_9_gram9_run0_eq (box5188_9_gram9_run8_eq)

def box5188_9_gram9 : Tree 12 := .close 11 0x61526132513221305320539732977295759251925092
private theorem box5188_9_gram9_checked : box5188_9_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram9_run (by decide +kernel)

private def box5188_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_9_gram10_run0 : Option (Grid 12) := box5188_9_gram10_run0Rows.map Grid.ofRows
private theorem box5188_9_gram10_run0_eq : (box5188_9_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_9_gram10_run0 := by decide +kernel

private theorem box5188_9_gram10_run : box5188_9_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_9_gram10_run0 :=
  box5188_9_gram10_run0_eq

def box5188_9_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_9_gram10_checked : box5188_9_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram10_run (by decide +kernel)

def box5188_9_gram8 : Tree 12 := .split 7 0x7293906350626032962172302130 2 9 (46206144489423) box5188_9_gram9 box5188_9_gram10
private theorem box5188_9_gram8_checked : box5188_9_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram8_run box5188_9_gram8_left_eq box5188_9_gram8_right_eq box5188_9_gram9_checked box5188_9_gram10_checked

private def box5188_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram7_right.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230213051203210769371437192519250629132603272616431403196217621432121304210321076934293913296212130))).map Grid.toRows)
private def box5188_9_gram11_run0 : Option (Grid 12) := box5188_9_gram11_run0Rows.map Grid.ofRows
private theorem box5188_9_gram11_run0_eq : (box5188_9_gram7_right.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230213051203210769371437192519250629132603272616431403196217621432121304210321076934293913296212130)) = box5188_9_gram11_run0 := by decide +kernel

private def box5188_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram11_run0.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b39651925062914291326132603275614031962165214321643042302130512032107693714371925192506291326032726164314031962176214321))).map Grid.toRows)
private def box5188_9_gram11_run8 : Option (Grid 12) := box5188_9_gram11_run8Rows.map Grid.ofRows
private theorem box5188_9_gram11_run8_eq : (box5188_9_gram11_run0.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b39651925062914291326132603275614031962165214321643042302130512032107693714371925192506291326032726164314031962176214321)) = box5188_9_gram11_run8 := by decide +kernel

private def box5188_9_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram11_run8.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b396519250629142913261326032756140319621652143216430423021305120321076937143719251925062))).map Grid.toRows)
private def box5188_9_gram11_run16 : Option (Grid 12) := box5188_9_gram11_run16Rows.map Grid.ofRows
private theorem box5188_9_gram11_run16_eq : (box5188_9_gram11_run8.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b396519250629142913261326032756140319621652143216430423021305120321076937143719251925062)) = box5188_9_gram11_run16 := by decide +kernel

private def box5188_9_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram11_run16.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230))).map Grid.toRows)
private def box5188_9_gram11_run24 : Option (Grid 12) := box5188_9_gram11_run24Rows.map Grid.ofRows
private theorem box5188_9_gram11_run24_eq : (box5188_9_gram11_run16.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230)) = box5188_9_gram11_run24 := by decide +kernel

private def box5188_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram11_run24.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b39651925062914291326132))).map Grid.toRows)
private def box5188_9_gram11_run32 : Option (Grid 12) := box5188_9_gram11_run32Rows.map Grid.ofRows
private theorem box5188_9_gram11_run32_eq : (box5188_9_gram11_run24.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b39651925062914291326132)) = box5188_9_gram11_run32 := by decide +kernel

private def box5188_9_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram11_run32.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b4537543549253624031962165214321423021305120))).map Grid.toRows)
private def box5188_9_gram11_run40 : Option (Grid 12) := box5188_9_gram11_run40Rows.map Grid.ofRows
private theorem box5188_9_gram11_run40_eq : (box5188_9_gram11_run32.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b4537543549253624031962165214321423021305120)) = box5188_9_gram11_run40 := by decide +kernel

private def box5188_9_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram11_run40.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b45375435492))).map Grid.toRows)
private def box5188_9_gram11_run48 : Option (Grid 12) := box5188_9_gram11_run48Rows.map Grid.ofRows
private theorem box5188_9_gram11_run48_eq : (box5188_9_gram11_run40.bind (run row5188Orientation.signs 8 0x416261525132642142302130321064b95397b45375435492)) = box5188_9_gram11_run48 := by decide +kernel

private def box5188_9_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram11_run48.bind (run row5188Orientation.signs 4 0x4162615251326421))).map Grid.toRows)
private def box5188_9_gram11_run56 : Option (Grid 12) := box5188_9_gram11_run56Rows.map Grid.ofRows
private theorem box5188_9_gram11_run56_eq : (box5188_9_gram11_run48.bind (run row5188Orientation.signs 4 0x4162615251326421)) = box5188_9_gram11_run56 := by decide +kernel

private theorem box5188_9_gram11_run : box5188_9_gram7_right.bind (run row5188Orientation.signs 60 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230213051203210769371437192519250629132603272616431403196217621432121304210321076934293913296212130) = box5188_9_gram11_run56 :=
  run_from_eq row5188Orientation.signs 8 52 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230213051203210769371437192519250629132603272616431403196217621432121304210321076934293913296212130 box5188_9_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 44 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b39651925062914291326132603275614031962165214321643042302130512032107693714371925192506291326032726164314031962176214321 box5188_9_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 36 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b396519250629142913261326032756140319621652143216430423021305120321076937143719251925062 box5188_9_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 28 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230 box5188_9_gram11_run24_eq (run_from_eq row5188Orientation.signs 8 20 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b39651925062914291326132 box5188_9_gram11_run32_eq (run_from_eq row5188Orientation.signs 8 12 0x416261525132642142302130321064b95397b4537543549253624031962165214321423021305120 box5188_9_gram11_run40_eq (run_from_eq row5188Orientation.signs 8 4 0x416261525132642142302130321064b95397b45375435492 box5188_9_gram11_run48_eq (box5188_9_gram11_run56_eq)))))))

def box5188_9_gram11 : Tree 12 := .close 60 0x416261525132642142302130321064b95397b453754354925362403196216521432142302130512032105397b3965192506291429132613260327561403196216521432164304230213051203210769371437192519250629132603272616431403196217621432121304210321076934293913296212130
private theorem box5188_9_gram11_checked : box5188_9_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram11_run (by decide +kernel)

def box5188_9_gram7 : Tree 12 := .split 0 0x0 2 3 (83508573200288) box5188_9_gram8 box5188_9_gram11
private theorem box5188_9_gram7_checked : box5188_9_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram7_run box5188_9_gram7_left_eq box5188_9_gram7_right_eq box5188_9_gram8_checked box5188_9_gram11_checked

def box5188_9_gram3 : Tree 12 := .split 2 0x72959132 3 9 (-150191471831795) box5188_9_gram4 box5188_9_gram7
private theorem box5188_9_gram3_checked : box5188_9_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram3_run box5188_9_gram3_left_eq box5188_9_gram3_right_eq box5188_9_gram4_checked box5188_9_gram7_checked

private def box5188_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram2_right.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_9_gram12_run0 : Option (Grid 12) := box5188_9_gram12_run0Rows.map Grid.ofRows
private theorem box5188_9_gram12_run0_eq : (box5188_9_gram2_right.bind (run row5188Orientation.signs 1 0x7295)) = box5188_9_gram12_run0 := by decide +kernel

private theorem box5188_9_gram12_run : box5188_9_gram2_right.bind (run row5188Orientation.signs 1 0x7295) = box5188_9_gram12_run0 :=
  box5188_9_gram12_run0_eq

private def box5188_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram12_run0 0 0 2 3 (83508573200288) false).map Grid.toRows)
private def box5188_9_gram12_left : Option (Grid 12) := box5188_9_gram12_leftRows.map Grid.ofRows
private theorem box5188_9_gram12_left_eq : splitChild? row5188Orientation.signs box5188_9_gram12_run0 0 0 2 3 (83508573200288) false = box5188_9_gram12_left := by decide +kernel

private def box5188_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_9_gram12_run0 0 0 2 3 (83508573200288) true).map Grid.toRows)
private def box5188_9_gram12_right : Option (Grid 12) := box5188_9_gram12_rightRows.map Grid.ofRows
private theorem box5188_9_gram12_right_eq : splitChild? row5188Orientation.signs box5188_9_gram12_run0 0 0 2 3 (83508573200288) true = box5188_9_gram12_right := by decide +kernel

private def box5188_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram12_left.bind (run row5188Orientation.signs 8 0x3297729572939273724393214321754042302130329742937243549250629132603240319321432142704210403143214210429321633261932172302130))).map Grid.toRows)
private def box5188_9_gram13_run0 : Option (Grid 12) := box5188_9_gram13_run0Rows.map Grid.ofRows
private theorem box5188_9_gram13_run0_eq : (box5188_9_gram12_left.bind (run row5188Orientation.signs 8 0x3297729572939273724393214321754042302130329742937243549250629132603240319321432142704210403143214210429321633261932172302130)) = box5188_9_gram13_run0 := by decide +kernel

private def box5188_9_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram13_run0.bind (run row5188Orientation.signs 8 0x32977295729392737243932143217540423021303297429372435492506291326032403193214321427042104031))).map Grid.toRows)
private def box5188_9_gram13_run8 : Option (Grid 12) := box5188_9_gram13_run8Rows.map Grid.ofRows
private theorem box5188_9_gram13_run8_eq : (box5188_9_gram13_run0.bind (run row5188Orientation.signs 8 0x32977295729392737243932143217540423021303297429372435492506291326032403193214321427042104031)) = box5188_9_gram13_run8 := by decide +kernel

private def box5188_9_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram13_run8.bind (run row5188Orientation.signs 8 0x329772957293927372439321432175404230213032974293724354925062))).map Grid.toRows)
private def box5188_9_gram13_run16 : Option (Grid 12) := box5188_9_gram13_run16Rows.map Grid.ofRows
private theorem box5188_9_gram13_run16_eq : (box5188_9_gram13_run8.bind (run row5188Orientation.signs 8 0x329772957293927372439321432175404230213032974293724354925062)) = box5188_9_gram13_run16 := by decide +kernel

private def box5188_9_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram13_run16.bind (run row5188Orientation.signs 7 0x3297729572939273724393214321))).map Grid.toRows)
private def box5188_9_gram13_run24 : Option (Grid 12) := box5188_9_gram13_run24Rows.map Grid.ofRows
private theorem box5188_9_gram13_run24_eq : (box5188_9_gram13_run16.bind (run row5188Orientation.signs 7 0x3297729572939273724393214321)) = box5188_9_gram13_run24 := by decide +kernel

private theorem box5188_9_gram13_run : box5188_9_gram12_left.bind (run row5188Orientation.signs 31 0x3297729572939273724393214321754042302130329742937243549250629132603240319321432142704210403143214210429321633261932172302130) = box5188_9_gram13_run24 :=
  run_from_eq row5188Orientation.signs 8 23 0x3297729572939273724393214321754042302130329742937243549250629132603240319321432142704210403143214210429321633261932172302130 box5188_9_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 15 0x32977295729392737243932143217540423021303297429372435492506291326032403193214321427042104031 box5188_9_gram13_run8_eq (run_from_eq row5188Orientation.signs 8 7 0x329772957293927372439321432175404230213032974293724354925062 box5188_9_gram13_run16_eq (box5188_9_gram13_run24_eq)))

def box5188_9_gram13 : Tree 12 := .close 31 0x3297729572939273724393214321754042302130329742937243549250629132603240319321432142704210403143214210429321633261932172302130
private theorem box5188_9_gram13_checked : box5188_9_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_9_gram13_run (by decide +kernel)

private def box5188_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram12_right.bind (run row5188Orientation.signs 8 0x9273924372433241432142302130324140314321213042103210429393212130))).map Grid.toRows)
private def box5188_9_gram14_run0 : Option (Grid 12) := box5188_9_gram14_run0Rows.map Grid.ofRows
private theorem box5188_9_gram14_run0_eq : (box5188_9_gram12_right.bind (run row5188Orientation.signs 8 0x9273924372433241432142302130324140314321213042103210429393212130)) = box5188_9_gram14_run0 := by decide +kernel

private def box5188_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_9_gram14_run0.bind (run row5188Orientation.signs 8 0x92739243724332414321423021303241))).map Grid.toRows)
private def box5188_9_gram14_run8 : Option (Grid 12) := box5188_9_gram14_run8Rows.map Grid.ofRows
private theorem box5188_9_gram14_run8_eq : (box5188_9_gram14_run0.bind (run row5188Orientation.signs 8 0x92739243724332414321423021303241)) = box5188_9_gram14_run8 := by decide +kernel

private theorem box5188_9_gram14_run : box5188_9_gram12_right.bind (run row5188Orientation.signs 16 0x9273924372433241432142302130324140314321213042103210429393212130) = box5188_9_gram14_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x9273924372433241432142302130324140314321213042103210429393212130 box5188_9_gram14_run0_eq (box5188_9_gram14_run8_eq)

def box5188_9_gram14 : Tree 12 := .close 16 0x9273924372433241432142302130324140314321213042103210429393212130
private theorem box5188_9_gram14_checked : box5188_9_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_9_gram14_run (by decide +kernel)

def box5188_9_gram12 : Tree 12 := .split 1 0x7295 2 3 (83508573200288) box5188_9_gram13 box5188_9_gram14
private theorem box5188_9_gram12_checked : box5188_9_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_9_gram12_run box5188_9_gram12_left_eq box5188_9_gram12_right_eq box5188_9_gram13_checked box5188_9_gram14_checked

def box5188_9_gram2 : Tree 12 := .split 0 0x0 2 9 (69094882116933) box5188_9_gram3 box5188_9_gram12
theorem box5188_9_gram2_checked : box5188_9_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_9_gram2_run box5188_9_gram2_left_eq box5188_9_gram2_right_eq box5188_9_gram3_checked box5188_9_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
