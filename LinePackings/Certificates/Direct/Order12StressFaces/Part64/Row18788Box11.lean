module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18788_11_start : Option (Grid 12) := box18788_11_startRows.map Grid.ofRows
private theorem box18788_11_start_eq : (some (angleStart row18788Pattern row18788Cuts (207851678114774, 208221114021707))) = box18788_11_start := by decide +kernel

private def box18788_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_start.bind (run row18788Orientation.signs 3 0x215354a13260))).map Grid.toRows)
private def box18788_11_gram0_run0 : Option (Grid 12) := box18788_11_gram0_run0Rows.map Grid.ofRows
private theorem box18788_11_gram0_run0_eq : (box18788_11_start.bind (run row18788Orientation.signs 3 0x215354a13260)) = box18788_11_gram0_run0 := by decide +kernel

private theorem box18788_11_gram0_run : box18788_11_start.bind (run row18788Orientation.signs 3 0x215354a13260) = box18788_11_gram0_run0 :=
  box18788_11_gram0_run0_eq

private def box18788_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram0_run0 0 0 4 5 (117116582792476) false).map Grid.toRows)
private def box18788_11_gram0_left : Option (Grid 12) := box18788_11_gram0_leftRows.map Grid.ofRows
private theorem box18788_11_gram0_left_eq : splitChild? row18788Orientation.signs box18788_11_gram0_run0 0 0 4 5 (117116582792476) false = box18788_11_gram0_left := by decide +kernel

private def box18788_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram0_run0 0 0 4 5 (117116582792476) true).map Grid.toRows)
private def box18788_11_gram0_right : Option (Grid 12) := box18788_11_gram0_rightRows.map Grid.ofRows
private theorem box18788_11_gram0_right_eq : splitChild? row18788Orientation.signs box18788_11_gram0_run0 0 0 4 5 (117116582792476) true = box18788_11_gram0_right := by decide +kernel

private def box18788_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram0_left.bind (run row18788Orientation.signs 22 0x2130321021532130321021303210215360322130321021532130321098a48194915421534351425121303210))).map Grid.toRows)
private def box18788_11_gram1_run0 : Option (Grid 12) := box18788_11_gram1_run0Rows.map Grid.ofRows
private theorem box18788_11_gram1_run0_eq : (box18788_11_gram0_left.bind (run row18788Orientation.signs 22 0x2130321021532130321021303210215360322130321021532130321098a48194915421534351425121303210)) = box18788_11_gram1_run0 := by decide +kernel

private theorem box18788_11_gram1_run : box18788_11_gram0_left.bind (run row18788Orientation.signs 22 0x2130321021532130321021303210215360322130321021532130321098a48194915421534351425121303210) = box18788_11_gram1_run0 :=
  box18788_11_gram1_run0_eq

private def box18788_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram1_run0 0 0 3 4 (144601477710061) false).map Grid.toRows)
private def box18788_11_gram1_left : Option (Grid 12) := box18788_11_gram1_leftRows.map Grid.ofRows
private theorem box18788_11_gram1_left_eq : splitChild? row18788Orientation.signs box18788_11_gram1_run0 0 0 3 4 (144601477710061) false = box18788_11_gram1_left := by decide +kernel

private def box18788_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram1_run0 0 0 3 4 (144601477710061) true).map Grid.toRows)
private def box18788_11_gram1_right : Option (Grid 12) := box18788_11_gram1_rightRows.map Grid.ofRows
private theorem box18788_11_gram1_right_eq : splitChild? row18788Orientation.signs box18788_11_gram1_run0 0 0 3 4 (144601477710061) true = box18788_11_gram1_right := by decide +kernel

private def box18788_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram1_left.bind (run row18788Orientation.signs 32 0x21545463426364534362653232616431423163212130321043656184536463545463426321636453814365326132213032104286436561842163645365328231213032106184216364536532213032106184216364536532613221306120321081946184608491546453215381436532534154314031))).map Grid.toRows)
private def box18788_11_gram2_run0 : Option (Grid 12) := box18788_11_gram2_run0Rows.map Grid.ofRows
private theorem box18788_11_gram2_run0_eq : (box18788_11_gram1_left.bind (run row18788Orientation.signs 32 0x21545463426364534362653232616431423163212130321043656184536463545463426321636453814365326132213032104286436561842163645365328231213032106184216364536532213032106184216364536532613221306120321081946184608491546453215381436532534154314031)) = box18788_11_gram2_run0 := by decide +kernel

private def box18788_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram2_run0.bind (run row18788Orientation.signs 27 0x215454634263645343626532326164314231632121303210436561845364635454634263216364538143653261322130321042864365))).map Grid.toRows)
private def box18788_11_gram2_run32 : Option (Grid 12) := box18788_11_gram2_run32Rows.map Grid.ofRows
private theorem box18788_11_gram2_run32_eq : (box18788_11_gram2_run0.bind (run row18788Orientation.signs 27 0x215454634263645343626532326164314231632121303210436561845364635454634263216364538143653261322130321042864365)) = box18788_11_gram2_run32 := by decide +kernel

private theorem box18788_11_gram2_run : box18788_11_gram1_left.bind (run row18788Orientation.signs 59 0x21545463426364534362653232616431423163212130321043656184536463545463426321636453814365326132213032104286436561842163645365328231213032106184216364536532213032106184216364536532613221306120321081946184608491546453215381436532534154314031) = box18788_11_gram2_run32 :=
  run_from_eq row18788Orientation.signs 32 27 0x21545463426364534362653232616431423163212130321043656184536463545463426321636453814365326132213032104286436561842163645365328231213032106184216364536532213032106184216364536532613221306120321081946184608491546453215381436532534154314031 box18788_11_gram2_run0_eq (box18788_11_gram2_run32_eq)

def box18788_11_gram2 : Tree 12 := .close 59 0x21545463426364534362653232616431423163212130321043656184536463545463426321636453814365326132213032104286436561842163645365328231213032106184216364536532213032106184216364536532613221306120321081946184608491546453215381436532534154314031
private theorem box18788_11_gram2_checked : box18788_11_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_11_gram2_run (by decide +kernel)

private theorem box18788_11_gram3_run : box18788_11_gram1_right.bind (run row18788Orientation.signs 0 0x0) = box18788_11_gram1_right :=
  run_from_zero row18788Orientation.signs 0 box18788_11_gram1_right

private def box18788_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram1_right 0 0 4 5 (73370335857619) false).map Grid.toRows)
private def box18788_11_gram3_left : Option (Grid 12) := box18788_11_gram3_leftRows.map Grid.ofRows
private theorem box18788_11_gram3_left_eq : splitChild? row18788Orientation.signs box18788_11_gram1_right 0 0 4 5 (73370335857619) false = box18788_11_gram3_left := by decide +kernel

private def box18788_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram1_right 0 0 4 5 (73370335857619) true).map Grid.toRows)
private def box18788_11_gram3_right : Option (Grid 12) := box18788_11_gram3_rightRows.map Grid.ofRows
private theorem box18788_11_gram3_right_eq : splitChild? row18788Orientation.signs box18788_11_gram1_right 0 0 4 5 (73370335857619) true = box18788_11_gram3_right := by decide +kernel

private def box18788_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram3_left.bind (run row18788Orientation.signs 31 0x4321213032104286219491548293925332906480984021304286829380936453925365325491905193414231329098409154925354919051934191545041))).map Grid.toRows)
private def box18788_11_gram4_run0 : Option (Grid 12) := box18788_11_gram4_run0Rows.map Grid.ofRows
private theorem box18788_11_gram4_run0_eq : (box18788_11_gram3_left.bind (run row18788Orientation.signs 31 0x4321213032104286219491548293925332906480984021304286829380936453925365325491905193414231329098409154925354919051934191545041)) = box18788_11_gram4_run0 := by decide +kernel

private theorem box18788_11_gram4_run : box18788_11_gram3_left.bind (run row18788Orientation.signs 31 0x4321213032104286219491548293925332906480984021304286829380936453925365325491905193414231329098409154925354919051934191545041) = box18788_11_gram4_run0 :=
  box18788_11_gram4_run0_eq

def box18788_11_gram4 : Tree 12 := .close 31 0x4321213032104286219491548293925332906480984021304286829380936453925365325491905193414231329098409154925354919051934191545041
private theorem box18788_11_gram4_checked : box18788_11_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_11_gram4_run (by decide +kernel)

private def box18788_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram3_right.bind (run row18788Orientation.signs 11 0x21303210425321533210215321303210915421535341))).map Grid.toRows)
private def box18788_11_gram5_run0 : Option (Grid 12) := box18788_11_gram5_run0Rows.map Grid.ofRows
private theorem box18788_11_gram5_run0_eq : (box18788_11_gram3_right.bind (run row18788Orientation.signs 11 0x21303210425321533210215321303210915421535341)) = box18788_11_gram5_run0 := by decide +kernel

private theorem box18788_11_gram5_run : box18788_11_gram3_right.bind (run row18788Orientation.signs 11 0x21303210425321533210215321303210915421535341) = box18788_11_gram5_run0 :=
  box18788_11_gram5_run0_eq

private def box18788_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram5_run0 0 0 3 4 (176411295865884) false).map Grid.toRows)
private def box18788_11_gram5_left : Option (Grid 12) := box18788_11_gram5_leftRows.map Grid.ofRows
private theorem box18788_11_gram5_left_eq : splitChild? row18788Orientation.signs box18788_11_gram5_run0 0 0 3 4 (176411295865884) false = box18788_11_gram5_left := by decide +kernel

private def box18788_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram5_run0 0 0 3 4 (176411295865884) true).map Grid.toRows)
private def box18788_11_gram5_right : Option (Grid 12) := box18788_11_gram5_rightRows.map Grid.ofRows
private theorem box18788_11_gram5_right_eq : splitChild? row18788Orientation.signs box18788_11_gram5_run0 0 0 3 4 (176411295865884) true = box18788_11_gram5_right := by decide +kernel

private def box18788_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram5_left.bind (run row18788Orientation.signs 32 0x40323241423140314321213032104286829321639253934264314231984021306120321061846084645342532153814390426532603290519341534150414231403121303210))).map Grid.toRows)
private def box18788_11_gram6_run0 : Option (Grid 12) := box18788_11_gram6_run0Rows.map Grid.ofRows
private theorem box18788_11_gram6_run0_eq : (box18788_11_gram5_left.bind (run row18788Orientation.signs 32 0x40323241423140314321213032104286829321639253934264314231984021306120321061846084645342532153814390426532603290519341534150414231403121303210)) = box18788_11_gram6_run0 := by decide +kernel

private def box18788_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram6_run0.bind (run row18788Orientation.signs 3 0x403232414231))).map Grid.toRows)
private def box18788_11_gram6_run32 : Option (Grid 12) := box18788_11_gram6_run32Rows.map Grid.ofRows
private theorem box18788_11_gram6_run32_eq : (box18788_11_gram6_run0.bind (run row18788Orientation.signs 3 0x403232414231)) = box18788_11_gram6_run32 := by decide +kernel

private theorem box18788_11_gram6_run : box18788_11_gram5_left.bind (run row18788Orientation.signs 35 0x40323241423140314321213032104286829321639253934264314231984021306120321061846084645342532153814390426532603290519341534150414231403121303210) = box18788_11_gram6_run32 :=
  run_from_eq row18788Orientation.signs 32 3 0x40323241423140314321213032104286829321639253934264314231984021306120321061846084645342532153814390426532603290519341534150414231403121303210 box18788_11_gram6_run0_eq (box18788_11_gram6_run32_eq)

def box18788_11_gram6 : Tree 12 := .close 35 0x40323241423140314321213032104286829321639253934264314231984021306120321061846084645342532153814390426532603290519341534150414231403121303210
private theorem box18788_11_gram6_checked : box18788_11_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_11_gram6_run (by decide +kernel)

private def box18788_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram5_right.bind (run row18788Orientation.signs 25 0x2140213032104286829392539342405142319321502182902150984021303210645321536532905193415341504140315021))).map Grid.toRows)
private def box18788_11_gram7_run0 : Option (Grid 12) := box18788_11_gram7_run0Rows.map Grid.ofRows
private theorem box18788_11_gram7_run0_eq : (box18788_11_gram5_right.bind (run row18788Orientation.signs 25 0x2140213032104286829392539342405142319321502182902150984021303210645321536532905193415341504140315021)) = box18788_11_gram7_run0 := by decide +kernel

private theorem box18788_11_gram7_run : box18788_11_gram5_right.bind (run row18788Orientation.signs 25 0x2140213032104286829392539342405142319321502182902150984021303210645321536532905193415341504140315021) = box18788_11_gram7_run0 :=
  box18788_11_gram7_run0_eq

def box18788_11_gram7 : Tree 12 := .close 25 0x2140213032104286829392539342405142319321502182902150984021303210645321536532905193415341504140315021
private theorem box18788_11_gram7_checked : box18788_11_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_11_gram7_run (by decide +kernel)

def box18788_11_gram5 : Tree 12 := .split 11 0x21303210425321533210215321303210915421535341 3 4 (176411295865884) box18788_11_gram6 box18788_11_gram7
private theorem box18788_11_gram5_checked : box18788_11_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_11_gram5_run box18788_11_gram5_left_eq box18788_11_gram5_right_eq box18788_11_gram6_checked box18788_11_gram7_checked

def box18788_11_gram3 : Tree 12 := .split 0 0x0 4 5 (73370335857619) box18788_11_gram4 box18788_11_gram5
private theorem box18788_11_gram3_checked : box18788_11_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_11_gram3_run box18788_11_gram3_left_eq box18788_11_gram3_right_eq box18788_11_gram4_checked box18788_11_gram5_checked

def box18788_11_gram1 : Tree 12 := .split 22 0x2130321021532130321021303210215360322130321021532130321098a48194915421534351425121303210 3 4 (144601477710061) box18788_11_gram2 box18788_11_gram3
private theorem box18788_11_gram1_checked : box18788_11_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_11_gram1_run box18788_11_gram1_left_eq box18788_11_gram1_right_eq box18788_11_gram2_checked box18788_11_gram3_checked

private def box18788_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram0_right.bind (run row18788Orientation.signs 18 0x213032102153213032104253215321303210213032102153321043852153425121303210))).map Grid.toRows)
private def box18788_11_gram8_run0 : Option (Grid 12) := box18788_11_gram8_run0Rows.map Grid.ofRows
private theorem box18788_11_gram8_run0_eq : (box18788_11_gram0_right.bind (run row18788Orientation.signs 18 0x213032102153213032104253215321303210213032102153321043852153425121303210)) = box18788_11_gram8_run0 := by decide +kernel

private theorem box18788_11_gram8_run : box18788_11_gram0_right.bind (run row18788Orientation.signs 18 0x213032102153213032104253215321303210213032102153321043852153425121303210) = box18788_11_gram8_run0 :=
  box18788_11_gram8_run0_eq

private def box18788_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram8_run0 0 0 3 4 (148420187765758) false).map Grid.toRows)
private def box18788_11_gram8_left : Option (Grid 12) := box18788_11_gram8_leftRows.map Grid.ofRows
private theorem box18788_11_gram8_left_eq : splitChild? row18788Orientation.signs box18788_11_gram8_run0 0 0 3 4 (148420187765758) false = box18788_11_gram8_left := by decide +kernel

private def box18788_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram8_run0 0 0 3 4 (148420187765758) true).map Grid.toRows)
private def box18788_11_gram8_right : Option (Grid 12) := box18788_11_gram8_rightRows.map Grid.ofRows
private theorem box18788_11_gram8_right_eq : splitChild? row18788Orientation.signs box18788_11_gram8_run0 0 0 3 4 (148420187765758) true = box18788_11_gram8_right := by decide +kernel

private def box18788_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram8_left.bind (run row18788Orientation.signs 9 0x645361526532503132102153534154838143))).map Grid.toRows)
private def box18788_11_gram9_run0 : Option (Grid 12) := box18788_11_gram9_run0Rows.map Grid.ofRows
private theorem box18788_11_gram9_run0_eq : (box18788_11_gram8_left.bind (run row18788Orientation.signs 9 0x645361526532503132102153534154838143)) = box18788_11_gram9_run0 := by decide +kernel

private theorem box18788_11_gram9_run : box18788_11_gram8_left.bind (run row18788Orientation.signs 9 0x645361526532503132102153534154838143) = box18788_11_gram9_run0 :=
  box18788_11_gram9_run0_eq

private def box18788_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram9_run0 0 0 4 5 (151806760363205) false).map Grid.toRows)
private def box18788_11_gram9_left : Option (Grid 12) := box18788_11_gram9_leftRows.map Grid.ofRows
private theorem box18788_11_gram9_left_eq : splitChild? row18788Orientation.signs box18788_11_gram9_run0 0 0 4 5 (151806760363205) false = box18788_11_gram9_left := by decide +kernel

private def box18788_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram9_run0 0 0 4 5 (151806760363205) true).map Grid.toRows)
private def box18788_11_gram9_right : Option (Grid 12) := box18788_11_gram9_rightRows.map Grid.ofRows
private theorem box18788_11_gram9_right_eq : splitChild? row18788Orientation.signs box18788_11_gram9_run0 0 0 4 5 (151806760363205) true = box18788_11_gram9_right := by decide +kernel

private def box18788_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram9_left.bind (run row18788Orientation.signs 18 0x618464319840908561844051423150218540213032106132905140515021213091542153))).map Grid.toRows)
private def box18788_11_gram10_run0 : Option (Grid 12) := box18788_11_gram10_run0Rows.map Grid.ofRows
private theorem box18788_11_gram10_run0_eq : (box18788_11_gram9_left.bind (run row18788Orientation.signs 18 0x618464319840908561844051423150218540213032106132905140515021213091542153)) = box18788_11_gram10_run0 := by decide +kernel

private theorem box18788_11_gram10_run : box18788_11_gram9_left.bind (run row18788Orientation.signs 18 0x618464319840908561844051423150218540213032106132905140515021213091542153) = box18788_11_gram10_run0 :=
  box18788_11_gram10_run0_eq

private def box18788_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram10_run0 0 0 3 4 (118519724637784) false).map Grid.toRows)
private def box18788_11_gram10_left : Option (Grid 12) := box18788_11_gram10_leftRows.map Grid.ofRows
private theorem box18788_11_gram10_left_eq : splitChild? row18788Orientation.signs box18788_11_gram10_run0 0 0 3 4 (118519724637784) false = box18788_11_gram10_left := by decide +kernel

private def box18788_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_11_gram10_run0 0 0 3 4 (118519724637784) true).map Grid.toRows)
private def box18788_11_gram10_right : Option (Grid 12) := box18788_11_gram10_rightRows.map Grid.ofRows
private theorem box18788_11_gram10_right_eq : splitChild? row18788Orientation.signs box18788_11_gram10_run0 0 0 3 4 (118519724637784) true = box18788_11_gram10_right := by decide +kernel

private def box18788_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram10_left.bind (run row18788Orientation.signs 32 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a376819593856385918461848293645382532153a6438143a0436532854193415341423140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031))).map Grid.toRows)
private def box18788_11_gram11_run0 : Option (Grid 12) := box18788_11_gram11_run0Rows.map Grid.ofRows
private theorem box18788_11_gram11_run0_eq : (box18788_11_gram10_left.bind (run row18788Orientation.signs 32 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a376819593856385918461848293645382532153a6438143a0436532854193415341423140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031)) = box18788_11_gram11_run0 := by decide +kernel

private def box18788_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram11_run0.bind (run row18788Orientation.signs 32 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a37681959385638591846184829364538253))).map Grid.toRows)
private def box18788_11_gram11_run32 : Option (Grid 12) := box18788_11_gram11_run32Rows.map Grid.ofRows
private theorem box18788_11_gram11_run32_eq : (box18788_11_gram11_run0.bind (run row18788Orientation.signs 32 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a37681959385638591846184829364538253)) = box18788_11_gram11_run32 := by decide +kernel

private def box18788_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram11_run32.bind (run row18788Orientation.signs 5 0xa162a632a67132616321))).map Grid.toRows)
private def box18788_11_gram11_run64 : Option (Grid 12) := box18788_11_gram11_run64Rows.map Grid.ofRows
private theorem box18788_11_gram11_run64_eq : (box18788_11_gram11_run32.bind (run row18788Orientation.signs 5 0xa162a632a67132616321)) = box18788_11_gram11_run64 := by decide +kernel

private theorem box18788_11_gram11_run : box18788_11_gram10_left.bind (run row18788Orientation.signs 69 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a376819593856385918461848293645382532153a6438143a0436532854193415341423140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031) = box18788_11_gram11_run64 :=
  run_from_eq row18788Orientation.signs 32 37 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a376819593856385918461848293645382532153a6438143a0436532854193415341423140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031 box18788_11_gram11_run0_eq (run_from_eq row18788Orientation.signs 32 5 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a37681959385638591846184829364538253 box18788_11_gram11_run32_eq (box18788_11_gram11_run64_eq))

def box18788_11_gram11 : Tree 12 := .close 69 0xa162a632a67132616321a640a240213064203210428661846084829321638253a043a04264326032854142318031a2403240213032104286a376819593856385918461848293645382532153a6438143a0436532854193415341423140319840324021303210a3768195938543859185908591844263645342532153a64385438143a3415341a0414031
private theorem box18788_11_gram11_checked : box18788_11_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_11_gram11_run (by decide +kernel)

private def box18788_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram10_right.bind (run row18788Orientation.signs 9 0x632121303210618421538143325153416431))).map Grid.toRows)
private def box18788_11_gram12_run0 : Option (Grid 12) := box18788_11_gram12_run0Rows.map Grid.ofRows
private theorem box18788_11_gram12_run0_eq : (box18788_11_gram10_right.bind (run row18788Orientation.signs 9 0x632121303210618421538143325153416431)) = box18788_11_gram12_run0 := by decide +kernel

private theorem box18788_11_gram12_run : box18788_11_gram10_right.bind (run row18788Orientation.signs 9 0x632121303210618421538143325153416431) = box18788_11_gram12_run0 :=
  box18788_11_gram12_run0_eq

def box18788_11_gram12 : Tree 12 := .close 9 0x632121303210618421538143325153416431
private theorem box18788_11_gram12_checked : box18788_11_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_11_gram12_run (by decide +kernel)

def box18788_11_gram10 : Tree 12 := .split 18 0x618464319840908561844051423150218540213032106132905140515021213091542153 3 4 (118519724637784) box18788_11_gram11 box18788_11_gram12
private theorem box18788_11_gram10_checked : box18788_11_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_11_gram10_run box18788_11_gram10_left_eq box18788_11_gram10_right_eq box18788_11_gram11_checked box18788_11_gram12_checked

private def box18788_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram9_right.bind (run row18788Orientation.signs 7 0x43212130321042a5438521535341))).map Grid.toRows)
private def box18788_11_gram13_run0 : Option (Grid 12) := box18788_11_gram13_run0Rows.map Grid.ofRows
private theorem box18788_11_gram13_run0_eq : (box18788_11_gram9_right.bind (run row18788Orientation.signs 7 0x43212130321042a5438521535341)) = box18788_11_gram13_run0 := by decide +kernel

private theorem box18788_11_gram13_run : box18788_11_gram9_right.bind (run row18788Orientation.signs 7 0x43212130321042a5438521535341) = box18788_11_gram13_run0 :=
  box18788_11_gram13_run0_eq

def box18788_11_gram13 : Tree 12 := .close 7 0x43212130321042a5438521535341
private theorem box18788_11_gram13_checked : box18788_11_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_11_gram13_run (by decide +kernel)

def box18788_11_gram9 : Tree 12 := .split 9 0x645361526532503132102153534154838143 4 5 (151806760363205) box18788_11_gram10 box18788_11_gram13
private theorem box18788_11_gram9_checked : box18788_11_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_11_gram9_run box18788_11_gram9_left_eq box18788_11_gram9_right_eq box18788_11_gram10_checked box18788_11_gram13_checked

private def box18788_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_11_gram8_right.bind (run row18788Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031))).map Grid.toRows)
private def box18788_11_gram14_run0 : Option (Grid 12) := box18788_11_gram14_run0Rows.map Grid.ofRows
private theorem box18788_11_gram14_run0_eq : (box18788_11_gram8_right.bind (run row18788Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031)) = box18788_11_gram14_run0 := by decide +kernel

private theorem box18788_11_gram14_run : box18788_11_gram8_right.bind (run row18788Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031) = box18788_11_gram14_run0 :=
  box18788_11_gram14_run0_eq

def box18788_11_gram14 : Tree 12 := .close 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031
private theorem box18788_11_gram14_checked : box18788_11_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_11_gram14_run (by decide +kernel)

def box18788_11_gram8 : Tree 12 := .split 18 0x213032102153213032104253215321303210213032102153321043852153425121303210 3 4 (148420187765758) box18788_11_gram9 box18788_11_gram14
private theorem box18788_11_gram8_checked : box18788_11_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_11_gram8_run box18788_11_gram8_left_eq box18788_11_gram8_right_eq box18788_11_gram9_checked box18788_11_gram14_checked

def box18788_11_gram0 : Tree 12 := .split 3 0x215354a13260 4 5 (117116582792476) box18788_11_gram1 box18788_11_gram8
private theorem box18788_11_gram0_checked : box18788_11_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_11_start = true :=
  Tree.checkToFrom_split_eq box18788_11_gram0_run box18788_11_gram0_left_eq box18788_11_gram0_right_eq box18788_11_gram1_checked box18788_11_gram8_checked

def box18788_11 : CoherenceTree 12 := .box box18788_11_gram0

theorem box18788_11_checked : box18788_11.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18788_11_gram0)
    box18788_11_start_eq box18788_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
