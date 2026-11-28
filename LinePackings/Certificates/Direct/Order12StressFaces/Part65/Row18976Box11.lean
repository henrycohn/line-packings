module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18976_11_start : Option (Grid 12) := box18976_11_startRows.map Grid.ofRows
private theorem box18976_11_start_eq : (some (angleStart row18976Pattern row18976Cuts (207851678114774, 208221114021707))) = box18976_11_start := by decide +kernel

private def box18976_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_start.bind (run row18976Orientation.signs 3 0x215354b13260))).map Grid.toRows)
private def box18976_11_gram0_run0 : Option (Grid 12) := box18976_11_gram0_run0Rows.map Grid.ofRows
private theorem box18976_11_gram0_run0_eq : (box18976_11_start.bind (run row18976Orientation.signs 3 0x215354b13260)) = box18976_11_gram0_run0 := by decide +kernel

private theorem box18976_11_gram0_run : box18976_11_start.bind (run row18976Orientation.signs 3 0x215354b13260) = box18976_11_gram0_run0 :=
  box18976_11_gram0_run0_eq

private def box18976_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram0_run0 0 0 4 5 (117116582792476) false).map Grid.toRows)
private def box18976_11_gram0_left : Option (Grid 12) := box18976_11_gram0_leftRows.map Grid.ofRows
private theorem box18976_11_gram0_left_eq : splitChild? row18976Orientation.signs box18976_11_gram0_run0 0 0 4 5 (117116582792476) false = box18976_11_gram0_left := by decide +kernel

private def box18976_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram0_run0 0 0 4 5 (117116582792476) true).map Grid.toRows)
private def box18976_11_gram0_right : Option (Grid 12) := box18976_11_gram0_rightRows.map Grid.ofRows
private theorem box18976_11_gram0_right_eq : splitChild? row18976Orientation.signs box18976_11_gram0_run0 0 0 4 5 (117116582792476) true = box18976_11_gram0_right := by decide +kernel

private def box18976_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram0_left.bind (run row18976Orientation.signs 19 0x6532321021532130321021532130321021532130321021536032213032102153435121303210))).map Grid.toRows)
private def box18976_11_gram1_run0 : Option (Grid 12) := box18976_11_gram1_run0Rows.map Grid.ofRows
private theorem box18976_11_gram1_run0_eq : (box18976_11_gram0_left.bind (run row18976Orientation.signs 19 0x6532321021532130321021532130321021532130321021536032213032102153435121303210)) = box18976_11_gram1_run0 := by decide +kernel

private theorem box18976_11_gram1_run : box18976_11_gram0_left.bind (run row18976Orientation.signs 19 0x6532321021532130321021532130321021532130321021536032213032102153435121303210) = box18976_11_gram1_run0 :=
  box18976_11_gram1_run0_eq

private def box18976_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram1_run0 0 0 3 4 (144601477710061) false).map Grid.toRows)
private def box18976_11_gram1_left : Option (Grid 12) := box18976_11_gram1_leftRows.map Grid.ofRows
private theorem box18976_11_gram1_left_eq : splitChild? row18976Orientation.signs box18976_11_gram1_run0 0 0 3 4 (144601477710061) false = box18976_11_gram1_left := by decide +kernel

private def box18976_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram1_run0 0 0 3 4 (144601477710061) true).map Grid.toRows)
private def box18976_11_gram1_right : Option (Grid 12) := box18976_11_gram1_rightRows.map Grid.ofRows
private theorem box18976_11_gram1_right_eq : splitChild? row18976Orientation.signs box18976_11_gram1_run0 0 0 3 4 (144601477710061) true = box18976_11_gram1_right := by decide +kernel

private def box18976_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram1_left.bind (run row18976Orientation.signs 10 0x2153213061203210608464532153653253414031))).map Grid.toRows)
private def box18976_11_gram2_run0 : Option (Grid 12) := box18976_11_gram2_run0Rows.map Grid.ofRows
private theorem box18976_11_gram2_run0_eq : (box18976_11_gram1_left.bind (run row18976Orientation.signs 10 0x2153213061203210608464532153653253414031)) = box18976_11_gram2_run0 := by decide +kernel

private theorem box18976_11_gram2_run : box18976_11_gram1_left.bind (run row18976Orientation.signs 10 0x2153213061203210608464532153653253414031) = box18976_11_gram2_run0 :=
  box18976_11_gram2_run0_eq

private def box18976_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram2_run0 0 0 3 4 (112791659554238) false).map Grid.toRows)
private def box18976_11_gram2_left : Option (Grid 12) := box18976_11_gram2_leftRows.map Grid.ofRows
private theorem box18976_11_gram2_left_eq : splitChild? row18976Orientation.signs box18976_11_gram2_run0 0 0 3 4 (112791659554238) false = box18976_11_gram2_left := by decide +kernel

private def box18976_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram2_run0 0 0 3 4 (112791659554238) true).map Grid.toRows)
private def box18976_11_gram2_right : Option (Grid 12) := box18976_11_gram2_rightRows.map Grid.ofRows
private theorem box18976_11_gram2_right_eq : splitChild? row18976Orientation.signs box18976_11_gram2_run0 0 0 3 4 (112791659554238) true = box18976_11_gram2_right := by decide +kernel

private def box18976_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram2_left.bind (run row18976Orientation.signs 11 0x63203265608453646453654365325341543140313210))).map Grid.toRows)
private def box18976_11_gram3_run0 : Option (Grid 12) := box18976_11_gram3_run0Rows.map Grid.ofRows
private theorem box18976_11_gram3_run0_eq : (box18976_11_gram2_left.bind (run row18976Orientation.signs 11 0x63203265608453646453654365325341543140313210)) = box18976_11_gram3_run0 := by decide +kernel

private theorem box18976_11_gram3_run : box18976_11_gram2_left.bind (run row18976Orientation.signs 11 0x63203265608453646453654365325341543140313210) = box18976_11_gram3_run0 :=
  box18976_11_gram3_run0_eq

def box18976_11_gram3 : Tree 12 := .close 11 0x63203265608453646453654365325341543140313210
private theorem box18976_11_gram3_checked : box18976_11_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_11_gram3_run (by decide +kernel)

private def box18976_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram2_right.bind (run row18976Orientation.signs 28 0x6143436264326132326142316321213061203210428661842163645365328231213032102163613232106184608464532153814321303210))).map Grid.toRows)
private def box18976_11_gram4_run0 : Option (Grid 12) := box18976_11_gram4_run0Rows.map Grid.ofRows
private theorem box18976_11_gram4_run0_eq : (box18976_11_gram2_right.bind (run row18976Orientation.signs 28 0x6143436264326132326142316321213061203210428661842163645365328231213032102163613232106184608464532153814321303210)) = box18976_11_gram4_run0 := by decide +kernel

private theorem box18976_11_gram4_run : box18976_11_gram2_right.bind (run row18976Orientation.signs 28 0x6143436264326132326142316321213061203210428661842163645365328231213032102163613232106184608464532153814321303210) = box18976_11_gram4_run0 :=
  box18976_11_gram4_run0_eq

def box18976_11_gram4 : Tree 12 := .close 28 0x6143436264326132326142316321213061203210428661842163645365328231213032102163613232106184608464532153814321303210
private theorem box18976_11_gram4_checked : box18976_11_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_11_gram4_run (by decide +kernel)

def box18976_11_gram2 : Tree 12 := .split 10 0x2153213061203210608464532153653253414031 3 4 (112791659554238) box18976_11_gram3 box18976_11_gram4
private theorem box18976_11_gram2_checked : box18976_11_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_11_gram2_run box18976_11_gram2_left_eq box18976_11_gram2_right_eq box18976_11_gram3_checked box18976_11_gram4_checked

private theorem box18976_11_gram5_run : box18976_11_gram1_right.bind (run row18976Orientation.signs 0 0x0) = box18976_11_gram1_right :=
  run_from_zero row18976Orientation.signs 0 box18976_11_gram1_right

private def box18976_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram1_right 0 0 4 5 (73370335857619) false).map Grid.toRows)
private def box18976_11_gram5_left : Option (Grid 12) := box18976_11_gram5_leftRows.map Grid.ofRows
private theorem box18976_11_gram5_left_eq : splitChild? row18976Orientation.signs box18976_11_gram1_right 0 0 4 5 (73370335857619) false = box18976_11_gram5_left := by decide +kernel

private def box18976_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram1_right 0 0 4 5 (73370335857619) true).map Grid.toRows)
private def box18976_11_gram5_right : Option (Grid 12) := box18976_11_gram5_rightRows.map Grid.ofRows
private theorem box18976_11_gram5_right_eq : splitChild? row18976Orientation.signs box18976_11_gram1_right 0 0 4 5 (73370335857619) true = box18976_11_gram5_right := by decide +kernel

private theorem box18976_11_gram6_run : box18976_11_gram5_left.bind (run row18976Orientation.signs 0 0x0) = box18976_11_gram5_left :=
  run_from_zero row18976Orientation.signs 0 box18976_11_gram5_left

private def box18976_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram5_left 0 0 3 4 (176411295865884) false).map Grid.toRows)
private def box18976_11_gram6_left : Option (Grid 12) := box18976_11_gram6_leftRows.map Grid.ofRows
private theorem box18976_11_gram6_left_eq : splitChild? row18976Orientation.signs box18976_11_gram5_left 0 0 3 4 (176411295865884) false = box18976_11_gram6_left := by decide +kernel

private def box18976_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram5_left 0 0 3 4 (176411295865884) true).map Grid.toRows)
private def box18976_11_gram6_right : Option (Grid 12) := box18976_11_gram6_rightRows.map Grid.ofRows
private theorem box18976_11_gram6_right_eq : splitChild? row18976Orientation.signs box18976_11_gram5_left 0 0 3 4 (176411295865884) true = box18976_11_gram6_right := by decide +kernel

private def box18976_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram6_left.bind (run row18976Orientation.signs 26 0x31203265658485645364635485635463216364536543653261325341543161303210618453646354645321538143653253415431))).map Grid.toRows)
private def box18976_11_gram7_run0 : Option (Grid 12) := box18976_11_gram7_run0Rows.map Grid.ofRows
private theorem box18976_11_gram7_run0_eq : (box18976_11_gram6_left.bind (run row18976Orientation.signs 26 0x31203265658485645364635485635463216364536543653261325341543161303210618453646354645321538143653253415431)) = box18976_11_gram7_run0 := by decide +kernel

private theorem box18976_11_gram7_run : box18976_11_gram6_left.bind (run row18976Orientation.signs 26 0x31203265658485645364635485635463216364536543653261325341543161303210618453646354645321538143653253415431) = box18976_11_gram7_run0 :=
  box18976_11_gram7_run0_eq

def box18976_11_gram7 : Tree 12 := .close 26 0x31203265658485645364635485635463216364536543653261325341543161303210618453646354645321538143653253415431
private theorem box18976_11_gram7_checked : box18976_11_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_11_gram7_run (by decide +kernel)

private def box18976_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram6_right.bind (run row18976Orientation.signs 32 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210216321303210216361322130321021636184814061206084645381434031))).map Grid.toRows)
private def box18976_11_gram8_run0 : Option (Grid 12) := box18976_11_gram8_run0Rows.map Grid.ofRows
private theorem box18976_11_gram8_run0_eq : (box18976_11_gram6_right.bind (run row18976Orientation.signs 32 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210216321303210216361322130321021636184814061206084645381434031)) = box18976_11_gram8_run0 := by decide +kernel

private def box18976_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram8_run0.bind (run row18976Orientation.signs 8 0x41838163613232616321213032106184))).map Grid.toRows)
private def box18976_11_gram8_run32 : Option (Grid 12) := box18976_11_gram8_run32Rows.map Grid.ofRows
private theorem box18976_11_gram8_run32_eq : (box18976_11_gram8_run0.bind (run row18976Orientation.signs 8 0x41838163613232616321213032106184)) = box18976_11_gram8_run32 := by decide +kernel

private theorem box18976_11_gram8_run : box18976_11_gram6_right.bind (run row18976Orientation.signs 40 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210216321303210216361322130321021636184814061206084645381434031) = box18976_11_gram8_run32 :=
  run_from_eq row18976Orientation.signs 32 8 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210216321303210216361322130321021636184814061206084645381434031 box18976_11_gram8_run0_eq (box18976_11_gram8_run32_eq)

def box18976_11_gram8 : Tree 12 := .close 40 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210216321303210216361322130321021636184814061206084645381434031
private theorem box18976_11_gram8_checked : box18976_11_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box18976_11_gram8_run (by decide +kernel)

def box18976_11_gram6 : Tree 12 := .split 0 0x0 3 4 (176411295865884) box18976_11_gram7 box18976_11_gram8
private theorem box18976_11_gram6_checked : box18976_11_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_11_gram6_run box18976_11_gram6_left_eq box18976_11_gram6_right_eq box18976_11_gram7_checked box18976_11_gram8_checked

private def box18976_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram5_right.bind (run row18976Orientation.signs 2 0x21535341))).map Grid.toRows)
private def box18976_11_gram9_run0 : Option (Grid 12) := box18976_11_gram9_run0Rows.map Grid.ofRows
private theorem box18976_11_gram9_run0_eq : (box18976_11_gram5_right.bind (run row18976Orientation.signs 2 0x21535341)) = box18976_11_gram9_run0 := by decide +kernel

private theorem box18976_11_gram9_run : box18976_11_gram5_right.bind (run row18976Orientation.signs 2 0x21535341) = box18976_11_gram9_run0 :=
  box18976_11_gram9_run0_eq

private def box18976_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram9_run0 0 0 3 4 (176411295865884) false).map Grid.toRows)
private def box18976_11_gram9_left : Option (Grid 12) := box18976_11_gram9_leftRows.map Grid.ofRows
private theorem box18976_11_gram9_left_eq : splitChild? row18976Orientation.signs box18976_11_gram9_run0 0 0 3 4 (176411295865884) false = box18976_11_gram9_left := by decide +kernel

private def box18976_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram9_run0 0 0 3 4 (176411295865884) true).map Grid.toRows)
private def box18976_11_gram9_right : Option (Grid 12) := box18976_11_gram9_rightRows.map Grid.ofRows
private theorem box18976_11_gram9_right_eq : splitChild? row18976Orientation.signs box18976_11_gram9_run0 0 0 3 4 (176411295865884) true = box18976_11_gram9_right := by decide +kernel

private def box18976_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram9_left.bind (run row18976Orientation.signs 21 0x613232616321213032106184216361328140213061203210618460846453215381435341403121303210))).map Grid.toRows)
private def box18976_11_gram10_run0 : Option (Grid 12) := box18976_11_gram10_run0Rows.map Grid.ofRows
private theorem box18976_11_gram10_run0_eq : (box18976_11_gram9_left.bind (run row18976Orientation.signs 21 0x613232616321213032106184216361328140213061203210618460846453215381435341403121303210)) = box18976_11_gram10_run0 := by decide +kernel

private theorem box18976_11_gram10_run : box18976_11_gram9_left.bind (run row18976Orientation.signs 21 0x613232616321213032106184216361328140213061203210618460846453215381435341403121303210) = box18976_11_gram10_run0 :=
  box18976_11_gram10_run0_eq

def box18976_11_gram10 : Tree 12 := .close 21 0x613232616321213032106184216361328140213061203210618460846453215381435341403121303210
private theorem box18976_11_gram10_checked : box18976_11_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box18976_11_gram10_run (by decide +kernel)

private def box18976_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram9_right.bind (run row18976Orientation.signs 21 0x418381636132632121303210618481636132215021306120321060846453215381435341504140315021))).map Grid.toRows)
private def box18976_11_gram11_run0 : Option (Grid 12) := box18976_11_gram11_run0Rows.map Grid.ofRows
private theorem box18976_11_gram11_run0_eq : (box18976_11_gram9_right.bind (run row18976Orientation.signs 21 0x418381636132632121303210618481636132215021306120321060846453215381435341504140315021)) = box18976_11_gram11_run0 := by decide +kernel

private theorem box18976_11_gram11_run : box18976_11_gram9_right.bind (run row18976Orientation.signs 21 0x418381636132632121303210618481636132215021306120321060846453215381435341504140315021) = box18976_11_gram11_run0 :=
  box18976_11_gram11_run0_eq

def box18976_11_gram11 : Tree 12 := .close 21 0x418381636132632121303210618481636132215021306120321060846453215381435341504140315021
private theorem box18976_11_gram11_checked : box18976_11_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box18976_11_gram11_run (by decide +kernel)

def box18976_11_gram9 : Tree 12 := .split 2 0x21535341 3 4 (176411295865884) box18976_11_gram10 box18976_11_gram11
private theorem box18976_11_gram9_checked : box18976_11_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_11_gram9_run box18976_11_gram9_left_eq box18976_11_gram9_right_eq box18976_11_gram10_checked box18976_11_gram11_checked

def box18976_11_gram5 : Tree 12 := .split 0 0x0 4 5 (73370335857619) box18976_11_gram6 box18976_11_gram9
private theorem box18976_11_gram5_checked : box18976_11_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_11_gram5_run box18976_11_gram5_left_eq box18976_11_gram5_right_eq box18976_11_gram6_checked box18976_11_gram9_checked

def box18976_11_gram1 : Tree 12 := .split 19 0x6532321021532130321021532130321021532130321021536032213032102153435121303210 3 4 (144601477710061) box18976_11_gram2 box18976_11_gram5
private theorem box18976_11_gram1_checked : box18976_11_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_11_gram1_run box18976_11_gram1_left_eq box18976_11_gram1_right_eq box18976_11_gram2_checked box18976_11_gram5_checked

private def box18976_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram0_right.bind (run row18976Orientation.signs 19 0x2130321021532130321042532153213032102153213032102130321043852153425121303210))).map Grid.toRows)
private def box18976_11_gram12_run0 : Option (Grid 12) := box18976_11_gram12_run0Rows.map Grid.ofRows
private theorem box18976_11_gram12_run0_eq : (box18976_11_gram0_right.bind (run row18976Orientation.signs 19 0x2130321021532130321042532153213032102153213032102130321043852153425121303210)) = box18976_11_gram12_run0 := by decide +kernel

private theorem box18976_11_gram12_run : box18976_11_gram0_right.bind (run row18976Orientation.signs 19 0x2130321021532130321042532153213032102153213032102130321043852153425121303210) = box18976_11_gram12_run0 :=
  box18976_11_gram12_run0_eq

private def box18976_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram12_run0 0 0 3 4 (148420187765758) false).map Grid.toRows)
private def box18976_11_gram12_left : Option (Grid 12) := box18976_11_gram12_leftRows.map Grid.ofRows
private theorem box18976_11_gram12_left_eq : splitChild? row18976Orientation.signs box18976_11_gram12_run0 0 0 3 4 (148420187765758) false = box18976_11_gram12_left := by decide +kernel

private def box18976_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram12_run0 0 0 3 4 (148420187765758) true).map Grid.toRows)
private def box18976_11_gram12_right : Option (Grid 12) := box18976_11_gram12_rightRows.map Grid.ofRows
private theorem box18976_11_gram12_right_eq : splitChild? row18976Orientation.signs box18976_11_gram12_run0 0 0 3 4 (148420187765758) true = box18976_11_gram12_right := by decide +kernel

private def box18976_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram12_left.bind (run row18976Orientation.signs 11 0x615221303210615321536532534164b354838143b341))).map Grid.toRows)
private def box18976_11_gram13_run0 : Option (Grid 12) := box18976_11_gram13_run0Rows.map Grid.ofRows
private theorem box18976_11_gram13_run0_eq : (box18976_11_gram12_left.bind (run row18976Orientation.signs 11 0x615221303210615321536532534164b354838143b341)) = box18976_11_gram13_run0 := by decide +kernel

private theorem box18976_11_gram13_run : box18976_11_gram12_left.bind (run row18976Orientation.signs 11 0x615221303210615321536532534164b354838143b341) = box18976_11_gram13_run0 :=
  box18976_11_gram13_run0_eq

private def box18976_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram13_run0 0 0 4 5 (151806760363205) false).map Grid.toRows)
private def box18976_11_gram13_left : Option (Grid 12) := box18976_11_gram13_leftRows.map Grid.ofRows
private theorem box18976_11_gram13_left_eq : splitChild? row18976Orientation.signs box18976_11_gram13_run0 0 0 4 5 (151806760363205) false = box18976_11_gram13_left := by decide +kernel

private def box18976_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram13_run0 0 0 4 5 (151806760363205) true).map Grid.toRows)
private def box18976_11_gram13_right : Option (Grid 12) := box18976_11_gram13_rightRows.map Grid.ofRows
private theorem box18976_11_gram13_right_eq : splitChild? row18976Orientation.signs box18976_11_gram13_run0 0 0 4 5 (151806760363205) true = box18976_11_gram13_right := by decide +kernel

private def box18976_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram13_left.bind (run row18976Orientation.signs 11 0x61846431b05261324231502121303210b25442532153))).map Grid.toRows)
private def box18976_11_gram14_run0 : Option (Grid 12) := box18976_11_gram14_run0Rows.map Grid.ofRows
private theorem box18976_11_gram14_run0_eq : (box18976_11_gram13_left.bind (run row18976Orientation.signs 11 0x61846431b05261324231502121303210b25442532153)) = box18976_11_gram14_run0 := by decide +kernel

private theorem box18976_11_gram14_run : box18976_11_gram13_left.bind (run row18976Orientation.signs 11 0x61846431b05261324231502121303210b25442532153) = box18976_11_gram14_run0 :=
  box18976_11_gram14_run0_eq

private def box18976_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram14_run0 0 0 3 4 (118519724637784) false).map Grid.toRows)
private def box18976_11_gram14_left : Option (Grid 12) := box18976_11_gram14_leftRows.map Grid.ofRows
private theorem box18976_11_gram14_left_eq : splitChild? row18976Orientation.signs box18976_11_gram14_run0 0 0 3 4 (118519724637784) false = box18976_11_gram14_left := by decide +kernel

private def box18976_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_11_gram14_run0 0 0 3 4 (118519724637784) true).map Grid.toRows)
private def box18976_11_gram14_right : Option (Grid 12) := box18976_11_gram14_rightRows.map Grid.ofRows
private theorem box18976_11_gram14_right_eq : splitChild? row18976Orientation.signs box18976_11_gram14_run0 0 0 3 4 (118519724637784) true = box18976_11_gram14_right := by decide +kernel

private def box18976_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram14_left.bind (run row18976Orientation.signs 32 0x63a9a3b7ba53a6329361b3403240a3b763856184935495634263ba53b043b0426532643285414231b340b2403240213032106385935495634263645321538143b04265328541534142314031b240324043859354426364538143b043b341934153414031))).map Grid.toRows)
private def box18976_11_gram15_run0 : Option (Grid 12) := box18976_11_gram15_run0Rows.map Grid.ofRows
private theorem box18976_11_gram15_run0_eq : (box18976_11_gram14_left.bind (run row18976Orientation.signs 32 0x63a9a3b7ba53a6329361b3403240a3b763856184935495634263ba53b043b0426532643285414231b340b2403240213032106385935495634263645321538143b04265328541534142314031b240324043859354426364538143b043b341934153414031)) = box18976_11_gram15_run0 := by decide +kernel

private def box18976_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram15_run0.bind (run row18976Orientation.signs 18 0x63a9a3b7ba53a6329361b3403240a3b763856184935495634263ba53b043b04265326432))).map Grid.toRows)
private def box18976_11_gram15_run32 : Option (Grid 12) := box18976_11_gram15_run32Rows.map Grid.ofRows
private theorem box18976_11_gram15_run32_eq : (box18976_11_gram15_run0.bind (run row18976Orientation.signs 18 0x63a9a3b7ba53a6329361b3403240a3b763856184935495634263ba53b043b04265326432)) = box18976_11_gram15_run32 := by decide +kernel

private theorem box18976_11_gram15_run : box18976_11_gram14_left.bind (run row18976Orientation.signs 50 0x63a9a3b7ba53a6329361b3403240a3b763856184935495634263ba53b043b0426532643285414231b340b2403240213032106385935495634263645321538143b04265328541534142314031b240324043859354426364538143b043b341934153414031) = box18976_11_gram15_run32 :=
  run_from_eq row18976Orientation.signs 32 18 0x63a9a3b7ba53a6329361b3403240a3b763856184935495634263ba53b043b0426532643285414231b340b2403240213032106385935495634263645321538143b04265328541534142314031b240324043859354426364538143b043b341934153414031 box18976_11_gram15_run0_eq (box18976_11_gram15_run32_eq)

def box18976_11_gram15 : Tree 12 := .close 50 0x63a9a3b7ba53a6329361b3403240a3b763856184935495634263ba53b043b0426532643285414231b340b2403240213032106385935495634263645321538143b04265328541534142314031b240324043859354426364538143b043b341934153414031
private theorem box18976_11_gram15_checked : box18976_11_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box18976_11_gram15_run (by decide +kernel)

private def box18976_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram14_right.bind (run row18976Orientation.signs 9 0x632121303210618421538143325153416431))).map Grid.toRows)
private def box18976_11_gram16_run0 : Option (Grid 12) := box18976_11_gram16_run0Rows.map Grid.ofRows
private theorem box18976_11_gram16_run0_eq : (box18976_11_gram14_right.bind (run row18976Orientation.signs 9 0x632121303210618421538143325153416431)) = box18976_11_gram16_run0 := by decide +kernel

private theorem box18976_11_gram16_run : box18976_11_gram14_right.bind (run row18976Orientation.signs 9 0x632121303210618421538143325153416431) = box18976_11_gram16_run0 :=
  box18976_11_gram16_run0_eq

def box18976_11_gram16 : Tree 12 := .close 9 0x632121303210618421538143325153416431
private theorem box18976_11_gram16_checked : box18976_11_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box18976_11_gram16_run (by decide +kernel)

def box18976_11_gram14 : Tree 12 := .split 11 0x61846431b05261324231502121303210b25442532153 3 4 (118519724637784) box18976_11_gram15 box18976_11_gram16
private theorem box18976_11_gram14_checked : box18976_11_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box18976_11_gram14_run box18976_11_gram14_left_eq box18976_11_gram14_right_eq box18976_11_gram15_checked box18976_11_gram16_checked

private def box18976_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram13_right.bind (run row18976Orientation.signs 7 0x43212130321042b5438521535341))).map Grid.toRows)
private def box18976_11_gram17_run0 : Option (Grid 12) := box18976_11_gram17_run0Rows.map Grid.ofRows
private theorem box18976_11_gram17_run0_eq : (box18976_11_gram13_right.bind (run row18976Orientation.signs 7 0x43212130321042b5438521535341)) = box18976_11_gram17_run0 := by decide +kernel

private theorem box18976_11_gram17_run : box18976_11_gram13_right.bind (run row18976Orientation.signs 7 0x43212130321042b5438521535341) = box18976_11_gram17_run0 :=
  box18976_11_gram17_run0_eq

def box18976_11_gram17 : Tree 12 := .close 7 0x43212130321042b5438521535341
private theorem box18976_11_gram17_checked : box18976_11_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box18976_11_gram17_run (by decide +kernel)

def box18976_11_gram13 : Tree 12 := .split 11 0x615221303210615321536532534164b354838143b341 4 5 (151806760363205) box18976_11_gram14 box18976_11_gram17
private theorem box18976_11_gram13_checked : box18976_11_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box18976_11_gram13_run box18976_11_gram13_left_eq box18976_11_gram13_right_eq box18976_11_gram14_checked box18976_11_gram17_checked

private def box18976_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_11_gram12_right.bind (run row18976Orientation.signs 27 0x432121303210425321534352534254325341423121304310321042532153543240515341423150212130321021535432534142314031))).map Grid.toRows)
private def box18976_11_gram18_run0 : Option (Grid 12) := box18976_11_gram18_run0Rows.map Grid.ofRows
private theorem box18976_11_gram18_run0_eq : (box18976_11_gram12_right.bind (run row18976Orientation.signs 27 0x432121303210425321534352534254325341423121304310321042532153543240515341423150212130321021535432534142314031)) = box18976_11_gram18_run0 := by decide +kernel

private theorem box18976_11_gram18_run : box18976_11_gram12_right.bind (run row18976Orientation.signs 27 0x432121303210425321534352534254325341423121304310321042532153543240515341423150212130321021535432534142314031) = box18976_11_gram18_run0 :=
  box18976_11_gram18_run0_eq

def box18976_11_gram18 : Tree 12 := .close 27 0x432121303210425321534352534254325341423121304310321042532153543240515341423150212130321021535432534142314031
private theorem box18976_11_gram18_checked : box18976_11_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_11_gram18_run (by decide +kernel)

def box18976_11_gram12 : Tree 12 := .split 19 0x2130321021532130321042532153213032102153213032102130321043852153425121303210 3 4 (148420187765758) box18976_11_gram13 box18976_11_gram18
private theorem box18976_11_gram12_checked : box18976_11_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_11_gram12_run box18976_11_gram12_left_eq box18976_11_gram12_right_eq box18976_11_gram13_checked box18976_11_gram18_checked

def box18976_11_gram0 : Tree 12 := .split 3 0x215354b13260 4 5 (117116582792476) box18976_11_gram1 box18976_11_gram12
private theorem box18976_11_gram0_checked : box18976_11_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_11_start = true :=
  Tree.checkToFrom_split_eq box18976_11_gram0_run box18976_11_gram0_left_eq box18976_11_gram0_right_eq box18976_11_gram1_checked box18976_11_gram12_checked

def box18976_11 : CoherenceTree 12 := .box box18976_11_gram0

theorem box18976_11_checked : box18976_11.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18976_11_gram0)
    box18976_11_start_eq box18976_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
