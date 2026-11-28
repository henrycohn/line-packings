module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box08.Bounds

/-! # Gram checks for row 5188 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_8_gram2_run : box5188_8_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_8_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_8_gram1_left

private def box5188_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram1_left 0 0 2 9 (68451477373796) false).map Grid.toRows)
private def box5188_8_gram2_left : Option (Grid 12) := box5188_8_gram2_leftRows.map Grid.ofRows
private theorem box5188_8_gram2_left_eq : splitChild? row5188Orientation.signs box5188_8_gram1_left 0 0 2 9 (68451477373796) false = box5188_8_gram2_left := by decide +kernel

private def box5188_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram1_left 0 0 2 9 (68451477373796) true).map Grid.toRows)
private def box5188_8_gram2_right : Option (Grid 12) := box5188_8_gram2_rightRows.map Grid.ofRows
private theorem box5188_8_gram2_right_eq : splitChild? row5188Orientation.signs box5188_8_gram1_left 0 0 2 9 (68451477373796) true = box5188_8_gram2_right := by decide +kernel

private def box5188_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram2_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_8_gram3_run0 : Option (Grid 12) := box5188_8_gram3_run0Rows.map Grid.ofRows
private theorem box5188_8_gram3_run0_eq : (box5188_8_gram2_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_8_gram3_run0 := by decide +kernel

private theorem box5188_8_gram3_run : box5188_8_gram2_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_8_gram3_run0 :=
  box5188_8_gram3_run0_eq

private def box5188_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram3_run0 0 0 3 9 (-150721405609819) false).map Grid.toRows)
private def box5188_8_gram3_left : Option (Grid 12) := box5188_8_gram3_leftRows.map Grid.ofRows
private theorem box5188_8_gram3_left_eq : splitChild? row5188Orientation.signs box5188_8_gram3_run0 0 0 3 9 (-150721405609819) false = box5188_8_gram3_left := by decide +kernel

private def box5188_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram3_run0 0 0 3 9 (-150721405609819) true).map Grid.toRows)
private def box5188_8_gram3_right : Option (Grid 12) := box5188_8_gram3_rightRows.map Grid.ofRows
private theorem box5188_8_gram3_right_eq : splitChild? row5188Orientation.signs box5188_8_gram3_run0 0 0 3 9 (-150721405609819) true = box5188_8_gram3_right := by decide +kernel

private def box5188_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram3_left.bind (run row5188Orientation.signs 8 0x659291323261963121303210913232612130321032616173716376934293714340319621932143979132))).map Grid.toRows)
private def box5188_8_gram4_run0 : Option (Grid 12) := box5188_8_gram4_run0Rows.map Grid.ofRows
private theorem box5188_8_gram4_run0_eq : (box5188_8_gram3_left.bind (run row5188Orientation.signs 8 0x659291323261963121303210913232612130321032616173716376934293714340319621932143979132)) = box5188_8_gram4_run0 := by decide +kernel

private def box5188_8_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram4_run0.bind (run row5188Orientation.signs 8 0x6592913232619631213032109132326121303210326161737163))).map Grid.toRows)
private def box5188_8_gram4_run8 : Option (Grid 12) := box5188_8_gram4_run8Rows.map Grid.ofRows
private theorem box5188_8_gram4_run8_eq : (box5188_8_gram4_run0.bind (run row5188Orientation.signs 8 0x6592913232619631213032109132326121303210326161737163)) = box5188_8_gram4_run8 := by decide +kernel

private def box5188_8_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram4_run8.bind (run row5188Orientation.signs 5 0x65929132326196312130))).map Grid.toRows)
private def box5188_8_gram4_run16 : Option (Grid 12) := box5188_8_gram4_run16Rows.map Grid.ofRows
private theorem box5188_8_gram4_run16_eq : (box5188_8_gram4_run8.bind (run row5188Orientation.signs 5 0x65929132326196312130)) = box5188_8_gram4_run16 := by decide +kernel

private theorem box5188_8_gram4_run : box5188_8_gram3_left.bind (run row5188Orientation.signs 21 0x659291323261963121303210913232612130321032616173716376934293714340319621932143979132) = box5188_8_gram4_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x659291323261963121303210913232612130321032616173716376934293714340319621932143979132 box5188_8_gram4_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x6592913232619631213032109132326121303210326161737163 box5188_8_gram4_run8_eq (box5188_8_gram4_run16_eq))

private def box5188_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram4_run16 0 0 2 3 (82828330222837) false).map Grid.toRows)
private def box5188_8_gram4_left : Option (Grid 12) := box5188_8_gram4_leftRows.map Grid.ofRows
private theorem box5188_8_gram4_left_eq : splitChild? row5188Orientation.signs box5188_8_gram4_run16 0 0 2 3 (82828330222837) false = box5188_8_gram4_left := by decide +kernel

private def box5188_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram4_run16 0 0 2 3 (82828330222837) true).map Grid.toRows)
private def box5188_8_gram4_right : Option (Grid 12) := box5188_8_gram4_rightRows.map Grid.ofRows
private theorem box5188_8_gram4_right_eq : splitChild? row5188Orientation.signs box5188_8_gram4_run16 0 0 2 3 (82828330222837) true = box5188_8_gram4_right := by decide +kernel

private def box5188_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram4_left.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b39672934293216371437192519250629132603232619631723196219321432121304210))).map Grid.toRows)
private def box5188_8_gram5_run0 : Option (Grid 12) := box5188_8_gram5_run0Rows.map Grid.ofRows
private theorem box5188_8_gram5_run0_eq : (box5188_8_gram4_left.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b39672934293216371437192519250629132603232619631723196219321432121304210)) = box5188_8_gram5_run0 := by decide +kernel

private def box5188_8_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram5_run0.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b396729342932163714371925192506291326032))).map Grid.toRows)
private def box5188_8_gram5_run8 : Option (Grid 12) := box5188_8_gram5_run8Rows.map Grid.ofRows
private theorem box5188_8_gram5_run8_eq : (box5188_8_gram5_run0.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b396729342932163714371925192506291326032)) = box5188_8_gram5_run8 := by decide +kernel

private def box5188_8_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram5_run8.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b3967293))).map Grid.toRows)
private def box5188_8_gram5_run16 : Option (Grid 12) := box5188_8_gram5_run16Rows.map Grid.ofRows
private theorem box5188_8_gram5_run16_eq : (box5188_8_gram5_run8.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b3967293)) = box5188_8_gram5_run16 := by decide +kernel

private def box5188_8_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram5_run16.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b0639132613260329631403196217621652193214321))).map Grid.toRows)
private def box5188_8_gram5_run24 : Option (Grid 12) := box5188_8_gram5_run24Rows.map Grid.ofRows
private theorem box5188_8_gram5_run24_eq : (box5188_8_gram5_run16.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b0639132613260329631403196217621652193214321)) = box5188_8_gram5_run24 := by decide +kernel

private def box5188_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram5_run24.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132))).map Grid.toRows)
private def box5188_8_gram5_run32 : Option (Grid 12) := box5188_8_gram5_run32Rows.map Grid.ofRows
private theorem box5188_8_gram5_run32_eq : (box5188_8_gram5_run24.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132)) = box5188_8_gram5_run32 := by decide +kernel

private def box5188_8_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram5_run32.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265))).map Grid.toRows)
private def box5188_8_gram5_run40 : Option (Grid 12) := box5188_8_gram5_run40Rows.map Grid.ofRows
private theorem box5188_8_gram5_run40_eq : (box5188_8_gram5_run32.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265)) = box5188_8_gram5_run40 := by decide +kernel

private def box5188_8_gram5_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram5_run40.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b2614031962176214321))).map Grid.toRows)
private def box5188_8_gram5_run48 : Option (Grid 12) := box5188_8_gram5_run48Rows.map Grid.ofRows
private theorem box5188_8_gram5_run48_eq : (box5188_8_gram5_run40.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742b3429342b432b2614031962176214321)) = box5188_8_gram5_run48 := by decide +kernel

private def box5188_8_gram5_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram5_run48.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742))).map Grid.toRows)
private def box5188_8_gram5_run56 : Option (Grid 12) := box5188_8_gram5_run56Rows.map Grid.ofRows
private theorem box5188_8_gram5_run56_eq : (box5188_8_gram5_run48.bind (run row5188Orientation.signs 8 0xb076b094b7937693906390437043b742)) = box5188_8_gram5_run56 := by decide +kernel

private theorem box5188_8_gram5_run : box5188_8_gram4_left.bind (run row5188Orientation.signs 64 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b39672934293216371437192519250629132603232619631723196219321432121304210) = box5188_8_gram5_run56 :=
  run_from_eq row5188Orientation.signs 8 56 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b39672934293216371437192519250629132603232619631723196219321432121304210 box5188_8_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 48 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b396729342932163714371925192506291326032 box5188_8_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 40 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b3967293 box5188_8_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 32 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b0639132613260329631403196217621652193214321 box5188_8_gram5_run24_eq (run_from_eq row5188Orientation.signs 8 24 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132 box5188_8_gram5_run32_eq (run_from_eq row5188Orientation.signs 8 16 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265 box5188_8_gram5_run40_eq (run_from_eq row5188Orientation.signs 8 8 0xb076b094b7937693906390437043b742b3429342b432b2614031962176214321 box5188_8_gram5_run48_eq (box5188_8_gram5_run56_eq)))))))

def box5188_8_gram5 : Tree 12 := .close 64 0xb076b094b7937693906390437043b742b3429342b432b26140319621762143214021b160423021303297b396b076b265b194b793769372934293b06391326132603296314031962176216521932143216130213051204210b3973297b39672934293216371437192519250629132603232619631723196219321432121304210
private theorem box5188_8_gram5_checked : box5188_8_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram5_run (by decide +kernel)

private def box5188_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram4_right.bind (run row5188Orientation.signs 5 0x32412130321042932130))).map Grid.toRows)
private def box5188_8_gram6_run0 : Option (Grid 12) := box5188_8_gram6_run0Rows.map Grid.ofRows
private theorem box5188_8_gram6_run0_eq : (box5188_8_gram4_right.bind (run row5188Orientation.signs 5 0x32412130321042932130)) = box5188_8_gram6_run0 := by decide +kernel

private theorem box5188_8_gram6_run : box5188_8_gram4_right.bind (run row5188Orientation.signs 5 0x32412130321042932130) = box5188_8_gram6_run0 :=
  box5188_8_gram6_run0_eq

def box5188_8_gram6 : Tree 12 := .close 5 0x32412130321042932130
private theorem box5188_8_gram6_checked : box5188_8_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram6_run (by decide +kernel)

def box5188_8_gram4 : Tree 12 := .split 21 0x659291323261963121303210913232612130321032616173716376934293714340319621932143979132 2 3 (82828330222837) box5188_8_gram5 box5188_8_gram6
private theorem box5188_8_gram4_checked : box5188_8_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram4_run box5188_8_gram4_left_eq box5188_8_gram4_right_eq box5188_8_gram5_checked box5188_8_gram6_checked

private theorem box5188_8_gram7_run : box5188_8_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_8_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_8_gram3_right

private def box5188_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram3_right 0 0 2 3 (82735117254352) false).map Grid.toRows)
private def box5188_8_gram7_left : Option (Grid 12) := box5188_8_gram7_leftRows.map Grid.ofRows
private theorem box5188_8_gram7_left_eq : splitChild? row5188Orientation.signs box5188_8_gram3_right 0 0 2 3 (82735117254352) false = box5188_8_gram7_left := by decide +kernel

private def box5188_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram3_right 0 0 2 3 (82735117254352) true).map Grid.toRows)
private def box5188_8_gram7_right : Option (Grid 12) := box5188_8_gram7_rightRows.map Grid.ofRows
private theorem box5188_8_gram7_right_eq : splitChild? row5188Orientation.signs box5188_8_gram3_right 0 0 2 3 (82735117254352) true = box5188_8_gram7_right := by decide +kernel

private def box5188_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram7_left.bind (run row5188Orientation.signs 3 0x536272937230))).map Grid.toRows)
private def box5188_8_gram8_run0 : Option (Grid 12) := box5188_8_gram8_run0Rows.map Grid.ofRows
private theorem box5188_8_gram8_run0_eq : (box5188_8_gram7_left.bind (run row5188Orientation.signs 3 0x536272937230)) = box5188_8_gram8_run0 := by decide +kernel

private theorem box5188_8_gram8_run : box5188_8_gram7_left.bind (run row5188Orientation.signs 3 0x536272937230) = box5188_8_gram8_run0 :=
  box5188_8_gram8_run0_eq

private def box5188_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram8_run0 0 0 2 9 (45341255885944) false).map Grid.toRows)
private def box5188_8_gram8_left : Option (Grid 12) := box5188_8_gram8_leftRows.map Grid.ofRows
private theorem box5188_8_gram8_left_eq : splitChild? row5188Orientation.signs box5188_8_gram8_run0 0 0 2 9 (45341255885944) false = box5188_8_gram8_left := by decide +kernel

private def box5188_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram8_run0 0 0 2 9 (45341255885944) true).map Grid.toRows)
private def box5188_8_gram8_right : Option (Grid 12) := box5188_8_gram8_rightRows.map Grid.ofRows
private theorem box5188_8_gram8_right_eq : splitChild? row5188Orientation.signs box5188_8_gram8_run0 0 0 2 9 (45341255885944) true = box5188_8_gram8_right := by decide +kernel

private def box5188_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram8_left.bind (run row5188Orientation.signs 8 0x615261325132213053973297729575925192))).map Grid.toRows)
private def box5188_8_gram9_run0 : Option (Grid 12) := box5188_8_gram9_run0Rows.map Grid.ofRows
private theorem box5188_8_gram9_run0_eq : (box5188_8_gram8_left.bind (run row5188Orientation.signs 8 0x615261325132213053973297729575925192)) = box5188_8_gram9_run0 := by decide +kernel

private def box5188_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram9_run0.bind (run row5188Orientation.signs 1 0x6152))).map Grid.toRows)
private def box5188_8_gram9_run8 : Option (Grid 12) := box5188_8_gram9_run8Rows.map Grid.ofRows
private theorem box5188_8_gram9_run8_eq : (box5188_8_gram9_run0.bind (run row5188Orientation.signs 1 0x6152)) = box5188_8_gram9_run8 := by decide +kernel

private theorem box5188_8_gram9_run : box5188_8_gram8_left.bind (run row5188Orientation.signs 9 0x615261325132213053973297729575925192) = box5188_8_gram9_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x615261325132213053973297729575925192 box5188_8_gram9_run0_eq (box5188_8_gram9_run8_eq)

def box5188_8_gram9 : Tree 12 := .close 9 0x615261325132213053973297729575925192
private theorem box5188_8_gram9_checked : box5188_8_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram9_run (by decide +kernel)

private def box5188_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_8_gram10_run0 : Option (Grid 12) := box5188_8_gram10_run0Rows.map Grid.ofRows
private theorem box5188_8_gram10_run0_eq : (box5188_8_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_8_gram10_run0 := by decide +kernel

private theorem box5188_8_gram10_run : box5188_8_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_8_gram10_run0 :=
  box5188_8_gram10_run0_eq

def box5188_8_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_8_gram10_checked : box5188_8_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram10_run (by decide +kernel)

def box5188_8_gram8 : Tree 12 := .split 3 0x536272937230 2 9 (45341255885944) box5188_8_gram9 box5188_8_gram10
private theorem box5188_8_gram8_checked : box5188_8_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram8_run box5188_8_gram8_left_eq box5188_8_gram8_right_eq box5188_8_gram9_checked box5188_8_gram10_checked

private def box5188_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram7_right.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693714351925062913260326431403196214321213042103210429391322130))).map Grid.toRows)
private def box5188_8_gram11_run0 : Option (Grid 12) := box5188_8_gram11_run0Rows.map Grid.ofRows
private theorem box5188_8_gram11_run0_eq : (box5188_8_gram7_right.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693714351925062913260326431403196214321213042103210429391322130)) = box5188_8_gram11_run0 := by decide +kernel

private def box5188_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram11_run0.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b3967561403196216521432164706430423021305120321076937143519250629132603264314031))).map Grid.toRows)
private def box5188_8_gram11_run8 : Option (Grid 12) := box5188_8_gram11_run8Rows.map Grid.ofRows
private theorem box5188_8_gram11_run8_eq : (box5188_8_gram11_run0.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b3967561403196216521432164706430423021305120321076937143519250629132603264314031)) = box5188_8_gram11_run8 := by decide +kernel

private def box5188_8_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram11_run8.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210))).map Grid.toRows)
private def box5188_8_gram11_run16 : Option (Grid 12) := box5188_8_gram11_run16Rows.map Grid.ofRows
private theorem box5188_8_gram11_run16_eq : (box5188_8_gram11_run8.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210)) = box5188_8_gram11_run16 := by decide +kernel

private def box5188_8_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram11_run16.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621))).map Grid.toRows)
private def box5188_8_gram11_run24 : Option (Grid 12) := box5188_8_gram11_run24Rows.map Grid.ofRows
private theorem box5188_8_gram11_run24_eq : (box5188_8_gram11_run16.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621)) = box5188_8_gram11_run24 := by decide +kernel

private def box5188_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram11_run24.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b45375435492))).map Grid.toRows)
private def box5188_8_gram11_run32 : Option (Grid 12) := box5188_8_gram11_run32Rows.map Grid.ofRows
private theorem box5188_8_gram11_run32_eq : (box5188_8_gram11_run24.bind (run row5188Orientation.signs 8 0x4162615251326421321064b95397b45375435492)) = box5188_8_gram11_run32 := by decide +kernel

private def box5188_8_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram11_run32.bind (run row5188Orientation.signs 2 0x41626152))).map Grid.toRows)
private def box5188_8_gram11_run40 : Option (Grid 12) := box5188_8_gram11_run40Rows.map Grid.ofRows
private theorem box5188_8_gram11_run40_eq : (box5188_8_gram11_run32.bind (run row5188Orientation.signs 2 0x41626152)) = box5188_8_gram11_run40 := by decide +kernel

private theorem box5188_8_gram11_run : box5188_8_gram7_right.bind (run row5188Orientation.signs 42 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693714351925062913260326431403196214321213042103210429391322130) = box5188_8_gram11_run40 :=
  run_from_eq row5188Orientation.signs 8 34 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693714351925062913260326431403196214321213042103210429391322130 box5188_8_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 26 0x4162615251326421321064b95397b453754354925362432142305397b3967561403196216521432164706430423021305120321076937143519250629132603264314031 box5188_8_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 18 0x4162615251326421321064b95397b453754354925362432142305397b39675614031962165214321647064304230213051203210 box5188_8_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 10 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621 box5188_8_gram11_run24_eq (run_from_eq row5188Orientation.signs 8 2 0x4162615251326421321064b95397b45375435492 box5188_8_gram11_run32_eq (box5188_8_gram11_run40_eq)))))

def box5188_8_gram11 : Tree 12 := .close 42 0x4162615251326421321064b95397b453754354925362432142305397b396756140319621652143216470643042302130512032107693714351925062913260326431403196214321213042103210429391322130
private theorem box5188_8_gram11_checked : box5188_8_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram11_run (by decide +kernel)

def box5188_8_gram7 : Tree 12 := .split 0 0x0 2 3 (82735117254352) box5188_8_gram8 box5188_8_gram11
private theorem box5188_8_gram7_checked : box5188_8_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram7_run box5188_8_gram7_left_eq box5188_8_gram7_right_eq box5188_8_gram8_checked box5188_8_gram11_checked

def box5188_8_gram3 : Tree 12 := .split 1 0x7295 3 9 (-150721405609819) box5188_8_gram4 box5188_8_gram7
private theorem box5188_8_gram3_checked : box5188_8_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram3_run box5188_8_gram3_left_eq box5188_8_gram3_right_eq box5188_8_gram4_checked box5188_8_gram7_checked

private def box5188_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram2_right.bind (run row5188Orientation.signs 8 0x4210714340314321421096217295429591329321))).map Grid.toRows)
private def box5188_8_gram12_run0 : Option (Grid 12) := box5188_8_gram12_run0Rows.map Grid.ofRows
private theorem box5188_8_gram12_run0_eq : (box5188_8_gram2_right.bind (run row5188Orientation.signs 8 0x4210714340314321421096217295429591329321)) = box5188_8_gram12_run0 := by decide +kernel

private def box5188_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram12_run0.bind (run row5188Orientation.signs 2 0x42107143))).map Grid.toRows)
private def box5188_8_gram12_run8 : Option (Grid 12) := box5188_8_gram12_run8Rows.map Grid.ofRows
private theorem box5188_8_gram12_run8_eq : (box5188_8_gram12_run0.bind (run row5188Orientation.signs 2 0x42107143)) = box5188_8_gram12_run8 := by decide +kernel

private theorem box5188_8_gram12_run : box5188_8_gram2_right.bind (run row5188Orientation.signs 10 0x4210714340314321421096217295429591329321) = box5188_8_gram12_run8 :=
  run_from_eq row5188Orientation.signs 8 2 0x4210714340314321421096217295429591329321 box5188_8_gram12_run0_eq (box5188_8_gram12_run8_eq)

private def box5188_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram12_run8 0 0 3 9 (-146957045211439) false).map Grid.toRows)
private def box5188_8_gram12_left : Option (Grid 12) := box5188_8_gram12_leftRows.map Grid.ofRows
private theorem box5188_8_gram12_left_eq : splitChild? row5188Orientation.signs box5188_8_gram12_run8 0 0 3 9 (-146957045211439) false = box5188_8_gram12_left := by decide +kernel

private def box5188_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_8_gram12_run8 0 0 3 9 (-146957045211439) true).map Grid.toRows)
private def box5188_8_gram12_right : Option (Grid 12) := box5188_8_gram12_rightRows.map Grid.ofRows
private theorem box5188_8_gram12_right_eq : splitChild? row5188Orientation.signs box5188_8_gram12_run8 0 0 3 9 (-146957045211439) true = box5188_8_gram12_right := by decide +kernel

private def box5188_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram12_left.bind (run row5188Orientation.signs 8 0x3297729572613241932175402130329776936173716371435492509272613241403196214021439776934293916390639631))).map Grid.toRows)
private def box5188_8_gram13_run0 : Option (Grid 12) := box5188_8_gram13_run0Rows.map Grid.ofRows
private theorem box5188_8_gram13_run0_eq : (box5188_8_gram12_left.bind (run row5188Orientation.signs 8 0x3297729572613241932175402130329776936173716371435492509272613241403196214021439776934293916390639631)) = box5188_8_gram13_run0 := by decide +kernel

private def box5188_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram13_run0.bind (run row5188Orientation.signs 8 0x32977295726132419321754021303297769361737163714354925092726132414031))).map Grid.toRows)
private def box5188_8_gram13_run8 : Option (Grid 12) := box5188_8_gram13_run8Rows.map Grid.ofRows
private theorem box5188_8_gram13_run8_eq : (box5188_8_gram13_run0.bind (run row5188Orientation.signs 8 0x32977295726132419321754021303297769361737163714354925092726132414031)) = box5188_8_gram13_run8 := by decide +kernel

private def box5188_8_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram13_run8.bind (run row5188Orientation.signs 8 0x329772957261324193217540213032977693))).map Grid.toRows)
private def box5188_8_gram13_run16 : Option (Grid 12) := box5188_8_gram13_run16Rows.map Grid.ofRows
private theorem box5188_8_gram13_run16_eq : (box5188_8_gram13_run8.bind (run row5188Orientation.signs 8 0x329772957261324193217540213032977693)) = box5188_8_gram13_run16 := by decide +kernel

private def box5188_8_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram13_run16.bind (run row5188Orientation.signs 1 0x3297))).map Grid.toRows)
private def box5188_8_gram13_run24 : Option (Grid 12) := box5188_8_gram13_run24Rows.map Grid.ofRows
private theorem box5188_8_gram13_run24_eq : (box5188_8_gram13_run16.bind (run row5188Orientation.signs 1 0x3297)) = box5188_8_gram13_run24 := by decide +kernel

private theorem box5188_8_gram13_run : box5188_8_gram12_left.bind (run row5188Orientation.signs 25 0x3297729572613241932175402130329776936173716371435492509272613241403196214021439776934293916390639631) = box5188_8_gram13_run24 :=
  run_from_eq row5188Orientation.signs 8 17 0x3297729572613241932175402130329776936173716371435492509272613241403196214021439776934293916390639631 box5188_8_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 9 0x32977295726132419321754021303297769361737163714354925092726132414031 box5188_8_gram13_run8_eq (run_from_eq row5188Orientation.signs 8 1 0x329772957261324193217540213032977693 box5188_8_gram13_run16_eq (box5188_8_gram13_run24_eq)))

def box5188_8_gram13 : Tree 12 := .close 25 0x3297729572613241932175402130329776936173716371435492509272613241403196214021439776934293916390639631
private theorem box5188_8_gram13_checked : box5188_8_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_8_gram13_run (by decide +kernel)

private def box5188_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram12_right.bind (run row5188Orientation.signs 8 0x3297729575435492536272617621652143214230213051204210321032977693729342939673403196217621432140212130421032103297429372614031432121303297519350927261539776939063))).map Grid.toRows)
private def box5188_8_gram14_run0 : Option (Grid 12) := box5188_8_gram14_run0Rows.map Grid.ofRows
private theorem box5188_8_gram14_run0_eq : (box5188_8_gram12_right.bind (run row5188Orientation.signs 8 0x3297729575435492536272617621652143214230213051204210321032977693729342939673403196217621432140212130421032103297429372614031432121303297519350927261539776939063)) = box5188_8_gram14_run0 := by decide +kernel

private def box5188_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram14_run0.bind (run row5188Orientation.signs 8 0x32977295754354925362726176216521432142302130512042103210329776937293429396734031962176214321402121304210321032974293726140314321))).map Grid.toRows)
private def box5188_8_gram14_run8 : Option (Grid 12) := box5188_8_gram14_run8Rows.map Grid.ofRows
private theorem box5188_8_gram14_run8_eq : (box5188_8_gram14_run0.bind (run row5188Orientation.signs 8 0x32977295754354925362726176216521432142302130512042103210329776937293429396734031962176214321402121304210321032974293726140314321)) = box5188_8_gram14_run8 := by decide +kernel

private def box5188_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram14_run8.bind (run row5188Orientation.signs 8 0x329772957543549253627261762165214321423021305120421032103297769372934293967340319621762143214021))).map Grid.toRows)
private def box5188_8_gram14_run16 : Option (Grid 12) := box5188_8_gram14_run16Rows.map Grid.ofRows
private theorem box5188_8_gram14_run16_eq : (box5188_8_gram14_run8.bind (run row5188Orientation.signs 8 0x329772957543549253627261762165214321423021305120421032103297769372934293967340319621762143214021)) = box5188_8_gram14_run16 := by decide +kernel

private def box5188_8_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram14_run16.bind (run row5188Orientation.signs 8 0x3297729575435492536272617621652143214230213051204210321032977693))).map Grid.toRows)
private def box5188_8_gram14_run24 : Option (Grid 12) := box5188_8_gram14_run24Rows.map Grid.ofRows
private theorem box5188_8_gram14_run24_eq : (box5188_8_gram14_run16.bind (run row5188Orientation.signs 8 0x3297729575435492536272617621652143214230213051204210321032977693)) = box5188_8_gram14_run24 := by decide +kernel

private def box5188_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_8_gram14_run24.bind (run row5188Orientation.signs 8 0x32977295754354925362726176216521))).map Grid.toRows)
private def box5188_8_gram14_run32 : Option (Grid 12) := box5188_8_gram14_run32Rows.map Grid.ofRows
private theorem box5188_8_gram14_run32_eq : (box5188_8_gram14_run24.bind (run row5188Orientation.signs 8 0x32977295754354925362726176216521)) = box5188_8_gram14_run32 := by decide +kernel

private theorem box5188_8_gram14_run : box5188_8_gram12_right.bind (run row5188Orientation.signs 40 0x3297729575435492536272617621652143214230213051204210321032977693729342939673403196217621432140212130421032103297429372614031432121303297519350927261539776939063) = box5188_8_gram14_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x3297729575435492536272617621652143214230213051204210321032977693729342939673403196217621432140212130421032103297429372614031432121303297519350927261539776939063 box5188_8_gram14_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x32977295754354925362726176216521432142302130512042103210329776937293429396734031962176214321402121304210321032974293726140314321 box5188_8_gram14_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x329772957543549253627261762165214321423021305120421032103297769372934293967340319621762143214021 box5188_8_gram14_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x3297729575435492536272617621652143214230213051204210321032977693 box5188_8_gram14_run24_eq (box5188_8_gram14_run32_eq))))

def box5188_8_gram14 : Tree 12 := .close 40 0x3297729575435492536272617621652143214230213051204210321032977693729342939673403196217621432140212130421032103297429372614031432121303297519350927261539776939063
private theorem box5188_8_gram14_checked : box5188_8_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_8_gram14_run (by decide +kernel)

def box5188_8_gram12 : Tree 12 := .split 10 0x4210714340314321421096217295429591329321 3 9 (-146957045211439) box5188_8_gram13 box5188_8_gram14
private theorem box5188_8_gram12_checked : box5188_8_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_8_gram12_run box5188_8_gram12_left_eq box5188_8_gram12_right_eq box5188_8_gram13_checked box5188_8_gram14_checked

def box5188_8_gram2 : Tree 12 := .split 0 0x0 2 9 (68451477373796) box5188_8_gram3 box5188_8_gram12
theorem box5188_8_gram2_checked : box5188_8_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_8_gram2_run box5188_8_gram2_left_eq box5188_8_gram2_right_eq box5188_8_gram3_checked box5188_8_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
