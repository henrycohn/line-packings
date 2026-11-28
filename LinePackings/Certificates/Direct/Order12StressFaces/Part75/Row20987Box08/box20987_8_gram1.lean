module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.Bounds

/-! # Gram checks for row 20987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram0_left.bind (run row20987Orientation.signs 17 0x5410502121303210b073215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box20987_8_gram1_run0 : Option (Grid 12) := box20987_8_gram1_run0Rows.map Grid.ofRows
private theorem box20987_8_gram1_run0_eq : (box20987_8_gram0_left.bind (run row20987Orientation.signs 17 0x5410502121303210b073215321303210215321303210215321303210215321303210)) = box20987_8_gram1_run0 := by decide +kernel

private theorem box20987_8_gram1_run : box20987_8_gram0_left.bind (run row20987Orientation.signs 17 0x5410502121303210b073215321303210215321303210215321303210215321303210) = box20987_8_gram1_run0 :=
  box20987_8_gram1_run0_eq

private def box20987_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram1_run0 0 0 0 11 (-7571940109222) false).map Grid.toRows)
private def box20987_8_gram1_left : Option (Grid 12) := box20987_8_gram1_leftRows.map Grid.ofRows
private theorem box20987_8_gram1_left_eq : splitChild? row20987Orientation.signs box20987_8_gram1_run0 0 0 0 11 (-7571940109222) false = box20987_8_gram1_left := by decide +kernel

private def box20987_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram1_run0 0 0 0 11 (-7571940109222) true).map Grid.toRows)
private def box20987_8_gram1_right : Option (Grid 12) := box20987_8_gram1_rightRows.map Grid.ofRows
private theorem box20987_8_gram1_right_eq : splitChild? row20987Orientation.signs box20987_8_gram1_run0 0 0 0 11 (-7571940109222) true = box20987_8_gram1_right := by decide +kernel

private def box20987_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_8_gram2_run0 : Option (Grid 12) := box20987_8_gram2_run0Rows.map Grid.ofRows
private theorem box20987_8_gram2_run0_eq : (box20987_8_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_8_gram2_run0 := by decide +kernel

private theorem box20987_8_gram2_run : box20987_8_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_8_gram2_run0 :=
  box20987_8_gram2_run0_eq

def box20987_8_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_8_gram2_checked : box20987_8_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram2_run (by decide +kernel)

private def box20987_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram1_right.bind (run row20987Orientation.signs 1 0xb340))).map Grid.toRows)
private def box20987_8_gram3_run0 : Option (Grid 12) := box20987_8_gram3_run0Rows.map Grid.ofRows
private theorem box20987_8_gram3_run0_eq : (box20987_8_gram1_right.bind (run row20987Orientation.signs 1 0xb340)) = box20987_8_gram3_run0 := by decide +kernel

private theorem box20987_8_gram3_run : box20987_8_gram1_right.bind (run row20987Orientation.signs 1 0xb340) = box20987_8_gram3_run0 :=
  box20987_8_gram3_run0_eq

private def box20987_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram3_run0 0 0 0 7 (78893965651621) false).map Grid.toRows)
private def box20987_8_gram3_left : Option (Grid 12) := box20987_8_gram3_leftRows.map Grid.ofRows
private theorem box20987_8_gram3_left_eq : splitChild? row20987Orientation.signs box20987_8_gram3_run0 0 0 0 7 (78893965651621) false = box20987_8_gram3_left := by decide +kernel

private def box20987_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram3_run0 0 0 0 7 (78893965651621) true).map Grid.toRows)
private def box20987_8_gram3_right : Option (Grid 12) := box20987_8_gram3_rightRows.map Grid.ofRows
private theorem box20987_8_gram3_right_eq : splitChild? row20987Orientation.signs box20987_8_gram3_run0 0 0 0 7 (78893965651621) true = box20987_8_gram3_right := by decide +kernel

private def box20987_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_8_gram4_run0 : Option (Grid 12) := box20987_8_gram4_run0Rows.map Grid.ofRows
private theorem box20987_8_gram4_run0_eq : (box20987_8_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_8_gram4_run0 := by decide +kernel

private theorem box20987_8_gram4_run : box20987_8_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_8_gram4_run0 :=
  box20987_8_gram4_run0_eq

def box20987_8_gram4 : Tree 12 := .close 3 0x754154707130
private theorem box20987_8_gram4_checked : box20987_8_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram4_run (by decide +kernel)

private def box20987_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram3_right.bind (run row20987Orientation.signs 3 0xb57373647640))).map Grid.toRows)
private def box20987_8_gram5_run0 : Option (Grid 12) := box20987_8_gram5_run0Rows.map Grid.ofRows
private theorem box20987_8_gram5_run0_eq : (box20987_8_gram3_right.bind (run row20987Orientation.signs 3 0xb57373647640)) = box20987_8_gram5_run0 := by decide +kernel

private theorem box20987_8_gram5_run : box20987_8_gram3_right.bind (run row20987Orientation.signs 3 0xb57373647640) = box20987_8_gram5_run0 :=
  box20987_8_gram5_run0_eq

private def box20987_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram5_run0 0 0 0 11 (28208832504912) false).map Grid.toRows)
private def box20987_8_gram5_left : Option (Grid 12) := box20987_8_gram5_leftRows.map Grid.ofRows
private theorem box20987_8_gram5_left_eq : splitChild? row20987Orientation.signs box20987_8_gram5_run0 0 0 0 11 (28208832504912) false = box20987_8_gram5_left := by decide +kernel

private def box20987_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram5_run0 0 0 0 11 (28208832504912) true).map Grid.toRows)
private def box20987_8_gram5_right : Option (Grid 12) := box20987_8_gram5_rightRows.map Grid.ofRows
private theorem box20987_8_gram5_right_eq : splitChild? row20987Orientation.signs box20987_8_gram5_run0 0 0 0 11 (28208832504912) true = box20987_8_gram5_right := by decide +kernel

private def box20987_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram5_left.bind (run row20987Orientation.signs 11 0x93b870b394b1b340b14075b991b5b475b540b430b130))).map Grid.toRows)
private def box20987_8_gram6_run0 : Option (Grid 12) := box20987_8_gram6_run0Rows.map Grid.ofRows
private theorem box20987_8_gram6_run0_eq : (box20987_8_gram5_left.bind (run row20987Orientation.signs 11 0x93b870b394b1b340b14075b991b5b475b540b430b130)) = box20987_8_gram6_run0 := by decide +kernel

private theorem box20987_8_gram6_run : box20987_8_gram5_left.bind (run row20987Orientation.signs 11 0x93b870b394b1b340b14075b991b5b475b540b430b130) = box20987_8_gram6_run0 :=
  box20987_8_gram6_run0_eq

private def box20987_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram6_run0 0 0 0 7 (104767498044921) false).map Grid.toRows)
private def box20987_8_gram6_left : Option (Grid 12) := box20987_8_gram6_leftRows.map Grid.ofRows
private theorem box20987_8_gram6_left_eq : splitChild? row20987Orientation.signs box20987_8_gram6_run0 0 0 0 7 (104767498044921) false = box20987_8_gram6_left := by decide +kernel

private def box20987_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram6_run0 0 0 0 7 (104767498044921) true).map Grid.toRows)
private def box20987_8_gram6_right : Option (Grid 12) := box20987_8_gram6_rightRows.map Grid.ofRows
private theorem box20987_8_gram6_right_eq : splitChild? row20987Orientation.signs box20987_8_gram6_run0 0 0 0 7 (104767498044921) true = box20987_8_gram6_right := by decide +kernel

private def box20987_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram6_left.bind (run row20987Orientation.signs 32 0x53b993a69675a3756574a76497b365436372537193b05470b37093703270936096407640b5406340a5b975b990b797b594b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b470764071407130))).map Grid.toRows)
private def box20987_8_gram7_run0 : Option (Grid 12) := box20987_8_gram7_run0Rows.map Grid.ofRows
private theorem box20987_8_gram7_run0_eq : (box20987_8_gram6_left.bind (run row20987Orientation.signs 32 0x53b993a69675a3756574a76497b365436372537193b05470b37093703270936096407640b5406340a5b975b990b797b594b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b470764071407130)) = box20987_8_gram7_run0 := by decide +kernel

private def box20987_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram7_run0.bind (run row20987Orientation.signs 18 0x53b993a69675a3756574a76497b365436372537193b05470b37093703270936096407640))).map Grid.toRows)
private def box20987_8_gram7_run32 : Option (Grid 12) := box20987_8_gram7_run32Rows.map Grid.ofRows
private theorem box20987_8_gram7_run32_eq : (box20987_8_gram7_run0.bind (run row20987Orientation.signs 18 0x53b993a69675a3756574a76497b365436372537193b05470b37093703270936096407640)) = box20987_8_gram7_run32 := by decide +kernel

private theorem box20987_8_gram7_run : box20987_8_gram6_left.bind (run row20987Orientation.signs 50 0x53b993a69675a3756574a76497b365436372537193b05470b37093703270936096407640b5406340a5b975b990b797b594b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b470764071407130) = box20987_8_gram7_run32 :=
  run_from_eq row20987Orientation.signs 32 18 0x53b993a69675a3756574a76497b365436372537193b05470b37093703270936096407640b5406340a5b975b990b797b594b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b470764071407130 box20987_8_gram7_run0_eq (box20987_8_gram7_run32_eq)

def box20987_8_gram7 : Tree 12 := .close 50 0x53b993a69675a3756574a76497b365436372537193b05470b37093703270936096407640b5406340a5b975b990b797b594b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b470764071407130
private theorem box20987_8_gram7_checked : box20987_8_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram7_run (by decide +kernel)

private def box20987_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram6_right.bind (run row20987Orientation.signs 32 0x53b993b793b47364b5739753b532753294b1537173b032b0b470b370b270764063407140b430b130713093b891b5917593b470b3b573b0737143607273b0b470b3707640))).map Grid.toRows)
private def box20987_8_gram8_run0 : Option (Grid 12) := box20987_8_gram8_run0Rows.map Grid.ofRows
private theorem box20987_8_gram8_run0_eq : (box20987_8_gram6_right.bind (run row20987Orientation.signs 32 0x53b993b793b47364b5739753b532753294b1537173b032b0b470b370b270764063407140b430b130713093b891b5917593b470b3b573b0737143607273b0b470b3707640)) = box20987_8_gram8_run0 := by decide +kernel

private def box20987_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram8_run0.bind (run row20987Orientation.signs 2 0x53b993b7))).map Grid.toRows)
private def box20987_8_gram8_run32 : Option (Grid 12) := box20987_8_gram8_run32Rows.map Grid.ofRows
private theorem box20987_8_gram8_run32_eq : (box20987_8_gram8_run0.bind (run row20987Orientation.signs 2 0x53b993b7)) = box20987_8_gram8_run32 := by decide +kernel

private theorem box20987_8_gram8_run : box20987_8_gram6_right.bind (run row20987Orientation.signs 34 0x53b993b793b47364b5739753b532753294b1537173b032b0b470b370b270764063407140b430b130713093b891b5917593b470b3b573b0737143607273b0b470b3707640) = box20987_8_gram8_run32 :=
  run_from_eq row20987Orientation.signs 32 2 0x53b993b793b47364b5739753b532753294b1537173b032b0b470b370b270764063407140b430b130713093b891b5917593b470b3b573b0737143607273b0b470b3707640 box20987_8_gram8_run0_eq (box20987_8_gram8_run32_eq)

def box20987_8_gram8 : Tree 12 := .close 34 0x53b993b793b47364b5739753b532753294b1537173b032b0b470b370b270764063407140b430b130713093b891b5917593b470b3b573b0737143607273b0b470b3707640
private theorem box20987_8_gram8_checked : box20987_8_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram8_run (by decide +kernel)

def box20987_8_gram6 : Tree 12 := .split 11 0x93b870b394b1b340b14075b991b5b475b540b430b130 0 7 (104767498044921) box20987_8_gram7 box20987_8_gram8
private theorem box20987_8_gram6_checked : box20987_8_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram6_run box20987_8_gram6_left_eq box20987_8_gram6_right_eq box20987_8_gram7_checked box20987_8_gram8_checked

private theorem box20987_8_gram9_run : box20987_8_gram5_right.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram5_right :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram5_right

private def box20987_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram5_right 0 0 0 7 (105063828678470) false).map Grid.toRows)
private def box20987_8_gram9_left : Option (Grid 12) := box20987_8_gram9_leftRows.map Grid.ofRows
private theorem box20987_8_gram9_left_eq : splitChild? row20987Orientation.signs box20987_8_gram5_right 0 0 0 7 (105063828678470) false = box20987_8_gram9_left := by decide +kernel

private def box20987_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram5_right 0 0 0 7 (105063828678470) true).map Grid.toRows)
private def box20987_8_gram9_right : Option (Grid 12) := box20987_8_gram9_rightRows.map Grid.ofRows
private theorem box20987_8_gram9_right_eq : splitChild? row20987Orientation.signs box20987_8_gram5_right 0 0 0 7 (105063828678470) true = box20987_8_gram9_right := by decide +kernel

private def box20987_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram9_left.bind (run row20987Orientation.signs 32 0xb0949054945394b0b47053b993b89375907570549871945190515470b37093b797b591b5b574507473547154705487b350415470b5407540b340b140b13054109175507454717541b470b370734071407130))).map Grid.toRows)
private def box20987_8_gram10_run0 : Option (Grid 12) := box20987_8_gram10_run0Rows.map Grid.ofRows
private theorem box20987_8_gram10_run0_eq : (box20987_8_gram9_left.bind (run row20987Orientation.signs 32 0xb0949054945394b0b47053b993b89375907570549871945190515470b37093b797b591b5b574507473547154705487b350415470b5407540b340b140b13054109175507454717541b470b370734071407130)) = box20987_8_gram10_run0 := by decide +kernel

private def box20987_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram10_run0.bind (run row20987Orientation.signs 9 0xb0949054945394b0b47053b993b893759075))).map Grid.toRows)
private def box20987_8_gram10_run32 : Option (Grid 12) := box20987_8_gram10_run32Rows.map Grid.ofRows
private theorem box20987_8_gram10_run32_eq : (box20987_8_gram10_run0.bind (run row20987Orientation.signs 9 0xb0949054945394b0b47053b993b893759075)) = box20987_8_gram10_run32 := by decide +kernel

private theorem box20987_8_gram10_run : box20987_8_gram9_left.bind (run row20987Orientation.signs 41 0xb0949054945394b0b47053b993b89375907570549871945190515470b37093b797b591b5b574507473547154705487b350415470b5407540b340b140b13054109175507454717541b470b370734071407130) = box20987_8_gram10_run32 :=
  run_from_eq row20987Orientation.signs 32 9 0xb0949054945394b0b47053b993b89375907570549871945190515470b37093b797b591b5b574507473547154705487b350415470b5407540b340b140b13054109175507454717541b470b370734071407130 box20987_8_gram10_run0_eq (box20987_8_gram10_run32_eq)

def box20987_8_gram10 : Tree 12 := .close 41 0xb0949054945394b0b47053b993b89375907570549871945190515470b37093b797b591b5b574507473547154705487b350415470b5407540b340b140b13054109175507454717541b470b370734071407130
private theorem box20987_8_gram10_checked : box20987_8_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram10_run (by decide +kernel)

private def box20987_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram9_right.bind (run row20987Orientation.signs 12 0x6072703232b0b3707640703232b0b370b270607270327640))).map Grid.toRows)
private def box20987_8_gram11_run0 : Option (Grid 12) := box20987_8_gram11_run0Rows.map Grid.ofRows
private theorem box20987_8_gram11_run0_eq : (box20987_8_gram9_right.bind (run row20987Orientation.signs 12 0x6072703232b0b3707640703232b0b370b270607270327640)) = box20987_8_gram11_run0 := by decide +kernel

private theorem box20987_8_gram11_run : box20987_8_gram9_right.bind (run row20987Orientation.signs 12 0x6072703232b0b3707640703232b0b370b270607270327640) = box20987_8_gram11_run0 :=
  box20987_8_gram11_run0_eq

private def box20987_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram11_run0 0 0 0 11 (46099218811979) false).map Grid.toRows)
private def box20987_8_gram11_left : Option (Grid 12) := box20987_8_gram11_leftRows.map Grid.ofRows
private theorem box20987_8_gram11_left_eq : splitChild? row20987Orientation.signs box20987_8_gram11_run0 0 0 0 11 (46099218811979) false = box20987_8_gram11_left := by decide +kernel

private def box20987_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram11_run0 0 0 0 11 (46099218811979) true).map Grid.toRows)
private def box20987_8_gram11_right : Option (Grid 12) := box20987_8_gram11_rightRows.map Grid.ofRows
private theorem box20987_8_gram11_right_eq : splitChild? row20987Orientation.signs box20987_8_gram11_run0 0 0 0 11 (46099218811979) true = box20987_8_gram11_right := by decide +kernel

private def box20987_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram11_left.bind (run row20987Orientation.signs 32 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173ba6384636072b53275327132703232b0b470b370b270b640764063407140b1302130a5b997b5b67473646072b5327532703232b0b470b370b27076406340b430))).map Grid.toRows)
private def box20987_8_gram12_run0 : Option (Grid 12) := box20987_8_gram12_run0Rows.map Grid.ofRows
private theorem box20987_8_gram12_run0_eq : (box20987_8_gram11_left.bind (run row20987Orientation.signs 32 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173ba6384636072b53275327132703232b0b470b370b270b640764063407140b1302130a5b997b5b67473646072b5327532703232b0b470b370b27076406340b430)) = box20987_8_gram12_run0 := by decide +kernel

private def box20987_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram12_run0.bind (run row20987Orientation.signs 32 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173))).map Grid.toRows)
private def box20987_8_gram12_run32 : Option (Grid 12) := box20987_8_gram12_run32Rows.map Grid.ofRows
private theorem box20987_8_gram12_run32_eq : (box20987_8_gram12_run0.bind (run row20987Orientation.signs 32 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173)) = box20987_8_gram12_run32 := by decide +kernel

private def box20987_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram12_run32.bind (run row20987Orientation.signs 16 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba638753845360727532))).map Grid.toRows)
private def box20987_8_gram12_run64 : Option (Grid 12) := box20987_8_gram12_run64Rows.map Grid.ofRows
private theorem box20987_8_gram12_run64_eq : (box20987_8_gram12_run32.bind (run row20987Orientation.signs 16 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba638753845360727532)) = box20987_8_gram12_run64 := by decide +kernel

private theorem box20987_8_gram12_run : box20987_8_gram11_left.bind (run row20987Orientation.signs 80 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173ba6384636072b53275327132703232b0b470b370b270b640764063407140b1302130a5b997b5b67473646072b5327532703232b0b470b370b27076406340b430) = box20987_8_gram12_run64 :=
  run_from_eq row20987Orientation.signs 32 48 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173ba6384636072b53275327132703232b0b470b370b270b640764063407140b1302130a5b997b5b67473646072b5327532703232b0b470b370b27076406340b430 box20987_8_gram12_run0_eq (run_from_eq row20987Orientation.signs 32 16 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173 box20987_8_gram12_run32_eq (box20987_8_gram12_run64_eq))

def box20987_8_gram12 : Tree 12 := .close 80 0x73a5a785a764a783a4636340a5b985b9a485a3758573ba6387538453607275329871a7615410a5b985b9a1b9a795a375736487b3b573ba63b53297b19871a7615021b270b64076406340714061402130a5b9a1b991b5a7959175736487b32173ba6384636072b53275327132703232b0b470b370b270b640764063407140b1302130a5b997b5b67473646072b5327532703232b0b470b370b27076406340b430
private theorem box20987_8_gram12_checked : box20987_8_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram12_run (by decide +kernel)

private def box20987_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram11_right.bind (run row20987Orientation.signs 23 0x91b59475917587b3b57397b1714091b59175b5327532713232b0b370b27021307364703232b0b27076406340b130))).map Grid.toRows)
private def box20987_8_gram13_run0 : Option (Grid 12) := box20987_8_gram13_run0Rows.map Grid.ofRows
private theorem box20987_8_gram13_run0_eq : (box20987_8_gram11_right.bind (run row20987Orientation.signs 23 0x91b59475917587b3b57397b1714091b59175b5327532713232b0b370b27021307364703232b0b27076406340b130)) = box20987_8_gram13_run0 := by decide +kernel

private theorem box20987_8_gram13_run : box20987_8_gram11_right.bind (run row20987Orientation.signs 23 0x91b59475917587b3b57397b1714091b59175b5327532713232b0b370b27021307364703232b0b27076406340b130) = box20987_8_gram13_run0 :=
  box20987_8_gram13_run0_eq

private def box20987_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram13_run0 0 0 0 7 (116658693705598) false).map Grid.toRows)
private def box20987_8_gram13_left : Option (Grid 12) := box20987_8_gram13_leftRows.map Grid.ofRows
private theorem box20987_8_gram13_left_eq : splitChild? row20987Orientation.signs box20987_8_gram13_run0 0 0 0 7 (116658693705598) false = box20987_8_gram13_left := by decide +kernel

private def box20987_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram13_run0 0 0 0 7 (116658693705598) true).map Grid.toRows)
private def box20987_8_gram13_right : Option (Grid 12) := box20987_8_gram13_rightRows.map Grid.ofRows
private theorem box20987_8_gram13_right_eq : splitChild? row20987Orientation.signs box20987_8_gram13_run0 0 0 0 7 (116658693705598) true = box20987_8_gram13_right := by decide +kernel

private def box20987_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram13_left.bind (run row20987Orientation.signs 32 0xb097907597b390b3975375329371537197b0b34093b890b791b5907593b473649054b5735073b532753297b194b1987154715371905132b0b470b370b270764073407140))).map Grid.toRows)
private def box20987_8_gram14_run0 : Option (Grid 12) := box20987_8_gram14_run0Rows.map Grid.ofRows
private theorem box20987_8_gram14_run0_eq : (box20987_8_gram13_left.bind (run row20987Orientation.signs 32 0xb097907597b390b3975375329371537197b0b34093b890b791b5907593b473649054b5735073b532753297b194b1987154715371905132b0b470b370b270764073407140)) = box20987_8_gram14_run0 := by decide +kernel

private def box20987_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram14_run0.bind (run row20987Orientation.signs 2 0xb0979075))).map Grid.toRows)
private def box20987_8_gram14_run32 : Option (Grid 12) := box20987_8_gram14_run32Rows.map Grid.ofRows
private theorem box20987_8_gram14_run32_eq : (box20987_8_gram14_run0.bind (run row20987Orientation.signs 2 0xb0979075)) = box20987_8_gram14_run32 := by decide +kernel

private theorem box20987_8_gram14_run : box20987_8_gram13_left.bind (run row20987Orientation.signs 34 0xb097907597b390b3975375329371537197b0b34093b890b791b5907593b473649054b5735073b532753297b194b1987154715371905132b0b470b370b270764073407140) = box20987_8_gram14_run32 :=
  run_from_eq row20987Orientation.signs 32 2 0xb097907597b390b3975375329371537197b0b34093b890b791b5907593b473649054b5735073b532753297b194b1987154715371905132b0b470b370b270764073407140 box20987_8_gram14_run0_eq (box20987_8_gram14_run32_eq)

def box20987_8_gram14 : Tree 12 := .close 34 0xb097907597b390b3975375329371537197b0b34093b890b791b5907593b473649054b5735073b532753297b194b1987154715371905132b0b470b370b270764073407140
private theorem box20987_8_gram14_checked : box20987_8_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram14_run (by decide +kernel)

private def box20987_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram13_right.bind (run row20987Orientation.signs 17 0x75b99753b5325371714093b893b675327032537132b0b670b370b270764071407320))).map Grid.toRows)
private def box20987_8_gram15_run0 : Option (Grid 12) := box20987_8_gram15_run0Rows.map Grid.ofRows
private theorem box20987_8_gram15_run0_eq : (box20987_8_gram13_right.bind (run row20987Orientation.signs 17 0x75b99753b5325371714093b893b675327032537132b0b670b370b270764071407320)) = box20987_8_gram15_run0 := by decide +kernel

private theorem box20987_8_gram15_run : box20987_8_gram13_right.bind (run row20987Orientation.signs 17 0x75b99753b5325371714093b893b675327032537132b0b670b370b270764071407320) = box20987_8_gram15_run0 :=
  box20987_8_gram15_run0_eq

def box20987_8_gram15 : Tree 12 := .close 17 0x75b99753b5325371714093b893b675327032537132b0b670b370b270764071407320
private theorem box20987_8_gram15_checked : box20987_8_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram15_run (by decide +kernel)

def box20987_8_gram13 : Tree 12 := .split 23 0x91b59475917587b3b57397b1714091b59175b5327532713232b0b370b27021307364703232b0b27076406340b130 0 7 (116658693705598) box20987_8_gram14 box20987_8_gram15
private theorem box20987_8_gram13_checked : box20987_8_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram13_run box20987_8_gram13_left_eq box20987_8_gram13_right_eq box20987_8_gram14_checked box20987_8_gram15_checked

def box20987_8_gram11 : Tree 12 := .split 12 0x6072703232b0b3707640703232b0b370b270607270327640 0 11 (46099218811979) box20987_8_gram12 box20987_8_gram13
private theorem box20987_8_gram11_checked : box20987_8_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram11_run box20987_8_gram11_left_eq box20987_8_gram11_right_eq box20987_8_gram12_checked box20987_8_gram13_checked

def box20987_8_gram9 : Tree 12 := .split 0 0x0 0 7 (105063828678470) box20987_8_gram10 box20987_8_gram11
private theorem box20987_8_gram9_checked : box20987_8_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram9_run box20987_8_gram9_left_eq box20987_8_gram9_right_eq box20987_8_gram10_checked box20987_8_gram11_checked

def box20987_8_gram5 : Tree 12 := .split 3 0xb57373647640 0 11 (28208832504912) box20987_8_gram6 box20987_8_gram9
private theorem box20987_8_gram5_checked : box20987_8_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram5_run box20987_8_gram5_left_eq box20987_8_gram5_right_eq box20987_8_gram6_checked box20987_8_gram9_checked

def box20987_8_gram3 : Tree 12 := .split 1 0xb340 0 7 (78893965651621) box20987_8_gram4 box20987_8_gram5
private theorem box20987_8_gram3_checked : box20987_8_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram3_run box20987_8_gram3_left_eq box20987_8_gram3_right_eq box20987_8_gram4_checked box20987_8_gram5_checked

def box20987_8_gram1 : Tree 12 := .split 17 0x5410502121303210b073215321303210215321303210215321303210215321303210 0 11 (-7571940109222) box20987_8_gram2 box20987_8_gram3
theorem box20987_8_gram1_checked : box20987_8_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram1_run box20987_8_gram1_left_eq box20987_8_gram1_right_eq box20987_8_gram2_checked box20987_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
