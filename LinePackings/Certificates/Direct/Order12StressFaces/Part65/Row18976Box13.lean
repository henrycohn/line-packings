module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18976_13_start : Option (Grid 12) := box18976_13_startRows.map Grid.ofRows
private theorem box18976_13_start_eq : (some (angleStart row18976Pattern row18976Cuts (208590549928640, 208959985835573))) = box18976_13_start := by decide +kernel

private def box18976_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_start.bind (run row18976Orientation.signs 8 0x21303210215365a254b1326021303210))).map Grid.toRows)
private def box18976_13_gram0_run0 : Option (Grid 12) := box18976_13_gram0_run0Rows.map Grid.ofRows
private theorem box18976_13_gram0_run0_eq : (box18976_13_start.bind (run row18976Orientation.signs 8 0x21303210215365a254b1326021303210)) = box18976_13_gram0_run0 := by decide +kernel

private theorem box18976_13_gram0_run : box18976_13_start.bind (run row18976Orientation.signs 8 0x21303210215365a254b1326021303210) = box18976_13_gram0_run0 :=
  box18976_13_gram0_run0_eq

private def box18976_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram0_run0 0 0 4 5 (117210918677219) false).map Grid.toRows)
private def box18976_13_gram0_left : Option (Grid 12) := box18976_13_gram0_leftRows.map Grid.ofRows
private theorem box18976_13_gram0_left_eq : splitChild? row18976Orientation.signs box18976_13_gram0_run0 0 0 4 5 (117210918677219) false = box18976_13_gram0_left := by decide +kernel

private def box18976_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram0_run0 0 0 4 5 (117210918677219) true).map Grid.toRows)
private def box18976_13_gram0_right : Option (Grid 12) := box18976_13_gram0_rightRows.map Grid.ofRows
private theorem box18976_13_gram0_right_eq : splitChild? row18976Orientation.signs box18976_13_gram0_run0 0 0 4 5 (117210918677219) true = box18976_13_gram0_right := by decide +kernel

private def box18976_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram0_left.bind (run row18976Orientation.signs 16 0x6532321021536032213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box18976_13_gram1_run0 : Option (Grid 12) := box18976_13_gram1_run0Rows.map Grid.ofRows
private theorem box18976_13_gram1_run0_eq : (box18976_13_gram0_left.bind (run row18976Orientation.signs 16 0x6532321021536032213032102153213032102153213032102153435121303210)) = box18976_13_gram1_run0 := by decide +kernel

private theorem box18976_13_gram1_run : box18976_13_gram0_left.bind (run row18976Orientation.signs 16 0x6532321021536032213032102153213032102153213032102153435121303210) = box18976_13_gram1_run0 :=
  box18976_13_gram1_run0_eq

private def box18976_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram1_run0 0 0 3 4 (146288545921427) false).map Grid.toRows)
private def box18976_13_gram1_left : Option (Grid 12) := box18976_13_gram1_leftRows.map Grid.ofRows
private theorem box18976_13_gram1_left_eq : splitChild? row18976Orientation.signs box18976_13_gram1_run0 0 0 3 4 (146288545921427) false = box18976_13_gram1_left := by decide +kernel

private def box18976_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram1_run0 0 0 3 4 (146288545921427) true).map Grid.toRows)
private def box18976_13_gram1_right : Option (Grid 12) := box18976_13_gram1_rightRows.map Grid.ofRows
private theorem box18976_13_gram1_right_eq : splitChild? row18976Orientation.signs box18976_13_gram1_run0 0 0 3 4 (146288545921427) true = box18976_13_gram1_right := by decide +kernel

private def box18976_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram1_left.bind (run row18976Orientation.signs 5 0x21532130321021535341))).map Grid.toRows)
private def box18976_13_gram2_run0 : Option (Grid 12) := box18976_13_gram2_run0Rows.map Grid.ofRows
private theorem box18976_13_gram2_run0_eq : (box18976_13_gram1_left.bind (run row18976Orientation.signs 5 0x21532130321021535341)) = box18976_13_gram2_run0 := by decide +kernel

private theorem box18976_13_gram2_run : box18976_13_gram1_left.bind (run row18976Orientation.signs 5 0x21532130321021535341) = box18976_13_gram2_run0 :=
  box18976_13_gram2_run0_eq

private def box18976_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram2_run0 0 0 3 4 (114952825964354) false).map Grid.toRows)
private def box18976_13_gram2_left : Option (Grid 12) := box18976_13_gram2_leftRows.map Grid.ofRows
private theorem box18976_13_gram2_left_eq : splitChild? row18976Orientation.signs box18976_13_gram2_run0 0 0 3 4 (114952825964354) false = box18976_13_gram2_left := by decide +kernel

private def box18976_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram2_run0 0 0 3 4 (114952825964354) true).map Grid.toRows)
private def box18976_13_gram2_right : Option (Grid 12) := box18976_13_gram2_rightRows.map Grid.ofRows
private theorem box18976_13_gram2_right_eq : splitChild? row18976Orientation.signs box18976_13_gram2_run0 0 0 3 4 (114952825964354) true = box18976_13_gram2_right := by decide +kernel

private def box18976_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram2_left.bind (run row18976Orientation.signs 15 0x605265325031632032106084645321536543504365325341543140313210))).map Grid.toRows)
private def box18976_13_gram3_run0 : Option (Grid 12) := box18976_13_gram3_run0Rows.map Grid.ofRows
private theorem box18976_13_gram3_run0_eq : (box18976_13_gram2_left.bind (run row18976Orientation.signs 15 0x605265325031632032106084645321536543504365325341543140313210)) = box18976_13_gram3_run0 := by decide +kernel

private theorem box18976_13_gram3_run : box18976_13_gram2_left.bind (run row18976Orientation.signs 15 0x605265325031632032106084645321536543504365325341543140313210) = box18976_13_gram3_run0 :=
  box18976_13_gram3_run0_eq

def box18976_13_gram3 : Tree 12 := .close 15 0x605265325031632032106084645321536543504365325341543140313210
private theorem box18976_13_gram3_checked : box18976_13_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_13_gram3_run (by decide +kernel)

private def box18976_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram2_right.bind (run row18976Orientation.signs 32 0x63545463436265325361326164314231632121303210428661842163645365326132823121303210618421636453653261322130321021636132213061203210618460846453215381436532403121303210))).map Grid.toRows)
private def box18976_13_gram4_run0 : Option (Grid 12) := box18976_13_gram4_run0Rows.map Grid.ofRows
private theorem box18976_13_gram4_run0_eq : (box18976_13_gram2_right.bind (run row18976Orientation.signs 32 0x63545463436265325361326164314231632121303210428661842163645365326132823121303210618421636453653261322130321021636132213061203210618460846453215381436532403121303210)) = box18976_13_gram4_run0 := by decide +kernel

private def box18976_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram4_run0.bind (run row18976Orientation.signs 9 0x635454634362653253613261643142316321))).map Grid.toRows)
private def box18976_13_gram4_run32 : Option (Grid 12) := box18976_13_gram4_run32Rows.map Grid.ofRows
private theorem box18976_13_gram4_run32_eq : (box18976_13_gram4_run0.bind (run row18976Orientation.signs 9 0x635454634362653253613261643142316321)) = box18976_13_gram4_run32 := by decide +kernel

private theorem box18976_13_gram4_run : box18976_13_gram2_right.bind (run row18976Orientation.signs 41 0x63545463436265325361326164314231632121303210428661842163645365326132823121303210618421636453653261322130321021636132213061203210618460846453215381436532403121303210) = box18976_13_gram4_run32 :=
  run_from_eq row18976Orientation.signs 32 9 0x63545463436265325361326164314231632121303210428661842163645365326132823121303210618421636453653261322130321021636132213061203210618460846453215381436532403121303210 box18976_13_gram4_run0_eq (box18976_13_gram4_run32_eq)

def box18976_13_gram4 : Tree 12 := .close 41 0x63545463436265325361326164314231632121303210428661842163645365326132823121303210618421636453653261322130321021636132213061203210618460846453215381436532403121303210
private theorem box18976_13_gram4_checked : box18976_13_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_13_gram4_run (by decide +kernel)

def box18976_13_gram2 : Tree 12 := .split 5 0x21532130321021535341 3 4 (114952825964354) box18976_13_gram3 box18976_13_gram4
private theorem box18976_13_gram2_checked : box18976_13_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_13_gram2_run box18976_13_gram2_left_eq box18976_13_gram2_right_eq box18976_13_gram3_checked box18976_13_gram4_checked

private theorem box18976_13_gram5_run : box18976_13_gram1_right.bind (run row18976Orientation.signs 0 0x0) = box18976_13_gram1_right :=
  run_from_zero row18976Orientation.signs 0 box18976_13_gram1_right

private def box18976_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram1_right 0 0 4 5 (74447340409643) false).map Grid.toRows)
private def box18976_13_gram5_left : Option (Grid 12) := box18976_13_gram5_leftRows.map Grid.ofRows
private theorem box18976_13_gram5_left_eq : splitChild? row18976Orientation.signs box18976_13_gram1_right 0 0 4 5 (74447340409643) false = box18976_13_gram5_left := by decide +kernel

private def box18976_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram1_right 0 0 4 5 (74447340409643) true).map Grid.toRows)
private def box18976_13_gram5_right : Option (Grid 12) := box18976_13_gram5_rightRows.map Grid.ofRows
private theorem box18976_13_gram5_right_eq : splitChild? row18976Orientation.signs box18976_13_gram1_right 0 0 4 5 (74447340409643) true = box18976_13_gram5_right := by decide +kernel

private theorem box18976_13_gram6_run : box18976_13_gram5_left.bind (run row18976Orientation.signs 0 0x0) = box18976_13_gram5_left :=
  run_from_zero row18976Orientation.signs 0 box18976_13_gram5_left

private def box18976_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram5_left 0 0 3 4 (177624265878500) false).map Grid.toRows)
private def box18976_13_gram6_left : Option (Grid 12) := box18976_13_gram6_leftRows.map Grid.ofRows
private theorem box18976_13_gram6_left_eq : splitChild? row18976Orientation.signs box18976_13_gram5_left 0 0 3 4 (177624265878500) false = box18976_13_gram6_left := by decide +kernel

private def box18976_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram5_left 0 0 3 4 (177624265878500) true).map Grid.toRows)
private def box18976_13_gram6_right : Option (Grid 12) := box18976_13_gram6_rightRows.map Grid.ofRows
private theorem box18976_13_gram6_right_eq : splitChild? row18976Orientation.signs box18976_13_gram5_left 0 0 3 4 (177624265878500) true = box18976_13_gram6_right := by decide +kernel

private def box18976_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram6_left.bind (run row18976Orientation.signs 24 0x654365323261534154316321613021303210618453646354216365328140613061846084635464538143653253414031))).map Grid.toRows)
private def box18976_13_gram7_run0 : Option (Grid 12) := box18976_13_gram7_run0Rows.map Grid.ofRows
private theorem box18976_13_gram7_run0_eq : (box18976_13_gram6_left.bind (run row18976Orientation.signs 24 0x654365323261534154316321613021303210618453646354216365328140613061846084635464538143653253414031)) = box18976_13_gram7_run0 := by decide +kernel

private theorem box18976_13_gram7_run : box18976_13_gram6_left.bind (run row18976Orientation.signs 24 0x654365323261534154316321613021303210618453646354216365328140613061846084635464538143653253414031) = box18976_13_gram7_run0 :=
  box18976_13_gram7_run0_eq

def box18976_13_gram7 : Tree 12 := .close 24 0x654365323261534154316321613021303210618453646354216365328140613061846084635464538143653253414031
private theorem box18976_13_gram7_checked : box18976_13_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_13_gram7_run (by decide +kernel)

private def box18976_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram6_right.bind (run row18976Orientation.signs 6 0x748387b18140814374314031))).map Grid.toRows)
private def box18976_13_gram8_run0 : Option (Grid 12) := box18976_13_gram8_run0Rows.map Grid.ofRows
private theorem box18976_13_gram8_run0_eq : (box18976_13_gram6_right.bind (run row18976Orientation.signs 6 0x748387b18140814374314031)) = box18976_13_gram8_run0 := by decide +kernel

private theorem box18976_13_gram8_run : box18976_13_gram6_right.bind (run row18976Orientation.signs 6 0x748387b18140814374314031) = box18976_13_gram8_run0 :=
  box18976_13_gram8_run0_eq

private def box18976_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram8_run0 0 0 4 5 (53065551275855) false).map Grid.toRows)
private def box18976_13_gram8_left : Option (Grid 12) := box18976_13_gram8_leftRows.map Grid.ofRows
private theorem box18976_13_gram8_left_eq : splitChild? row18976Orientation.signs box18976_13_gram8_run0 0 0 4 5 (53065551275855) false = box18976_13_gram8_left := by decide +kernel

private def box18976_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram8_run0 0 0 4 5 (53065551275855) true).map Grid.toRows)
private def box18976_13_gram8_right : Option (Grid 12) := box18976_13_gram8_rightRows.map Grid.ofRows
private theorem box18976_13_gram8_right_eq : splitChild? row18976Orientation.signs box18976_13_gram8_run0 0 0 4 5 (53065551275855) true = box18976_13_gram8_right := by decide +kernel

private def box18976_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram8_left.bind (run row18976Orientation.signs 21 0x54a99563653232109354635421636532612095a4618460846354a45364a9a3b7a4b5ba7575b464537541))).map Grid.toRows)
private def box18976_13_gram9_run0 : Option (Grid 12) := box18976_13_gram9_run0Rows.map Grid.ofRows
private theorem box18976_13_gram9_run0_eq : (box18976_13_gram8_left.bind (run row18976Orientation.signs 21 0x54a99563653232109354635421636532612095a4618460846354a45364a9a3b7a4b5ba7575b464537541)) = box18976_13_gram9_run0 := by decide +kernel

private theorem box18976_13_gram9_run : box18976_13_gram8_left.bind (run row18976Orientation.signs 21 0x54a99563653232109354635421636532612095a4618460846354a45364a9a3b7a4b5ba7575b464537541) = box18976_13_gram9_run0 :=
  box18976_13_gram9_run0_eq

def box18976_13_gram9 : Tree 12 := .close 21 0x54a99563653232109354635421636532612095a4618460846354a45364a9a3b7a4b5ba7575b464537541
private theorem box18976_13_gram9_checked : box18976_13_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box18976_13_gram9_run (by decide +kernel)

private def box18976_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram8_right.bind (run row18976Orientation.signs 2 0x21535341))).map Grid.toRows)
private def box18976_13_gram10_run0 : Option (Grid 12) := box18976_13_gram10_run0Rows.map Grid.ofRows
private theorem box18976_13_gram10_run0_eq : (box18976_13_gram8_right.bind (run row18976Orientation.signs 2 0x21535341)) = box18976_13_gram10_run0 := by decide +kernel

private theorem box18976_13_gram10_run : box18976_13_gram8_right.bind (run row18976Orientation.signs 2 0x21535341) = box18976_13_gram10_run0 :=
  box18976_13_gram10_run0_eq

private def box18976_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram10_run0 0 0 3 4 (193292125857036) false).map Grid.toRows)
private def box18976_13_gram10_left : Option (Grid 12) := box18976_13_gram10_leftRows.map Grid.ofRows
private theorem box18976_13_gram10_left_eq : splitChild? row18976Orientation.signs box18976_13_gram10_run0 0 0 3 4 (193292125857036) false = box18976_13_gram10_left := by decide +kernel

private def box18976_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram10_run0 0 0 3 4 (193292125857036) true).map Grid.toRows)
private def box18976_13_gram10_right : Option (Grid 12) := box18976_13_gram10_rightRows.map Grid.ofRows
private theorem box18976_13_gram10_right_eq : splitChild? row18976Orientation.signs box18976_13_gram10_run0 0 0 3 4 (193292125857036) true = box18976_13_gram10_right := by decide +kernel

private def box18976_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram10_left.bind (run row18976Orientation.signs 15 0x632121306120321061842163814063206120618460846453814380434031))).map Grid.toRows)
private def box18976_13_gram11_run0 : Option (Grid 12) := box18976_13_gram11_run0Rows.map Grid.ofRows
private theorem box18976_13_gram11_run0_eq : (box18976_13_gram10_left.bind (run row18976Orientation.signs 15 0x632121306120321061842163814063206120618460846453814380434031)) = box18976_13_gram11_run0 := by decide +kernel

private theorem box18976_13_gram11_run : box18976_13_gram10_left.bind (run row18976Orientation.signs 15 0x632121306120321061842163814063206120618460846453814380434031) = box18976_13_gram11_run0 :=
  box18976_13_gram11_run0_eq

def box18976_13_gram11 : Tree 12 := .close 15 0x632121306120321061842163814063206120618460846453814380434031
private theorem box18976_13_gram11_checked : box18976_13_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box18976_13_gram11_run (by decide +kernel)

private def box18976_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram10_right.bind (run row18976Orientation.signs 21 0x816363212130321061842163613281402130612032106184608464532153814380435341403121303210))).map Grid.toRows)
private def box18976_13_gram12_run0 : Option (Grid 12) := box18976_13_gram12_run0Rows.map Grid.ofRows
private theorem box18976_13_gram12_run0_eq : (box18976_13_gram10_right.bind (run row18976Orientation.signs 21 0x816363212130321061842163613281402130612032106184608464532153814380435341403121303210)) = box18976_13_gram12_run0 := by decide +kernel

private theorem box18976_13_gram12_run : box18976_13_gram10_right.bind (run row18976Orientation.signs 21 0x816363212130321061842163613281402130612032106184608464532153814380435341403121303210) = box18976_13_gram12_run0 :=
  box18976_13_gram12_run0_eq

def box18976_13_gram12 : Tree 12 := .close 21 0x816363212130321061842163613281402130612032106184608464532153814380435341403121303210
private theorem box18976_13_gram12_checked : box18976_13_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box18976_13_gram12_run (by decide +kernel)

def box18976_13_gram10 : Tree 12 := .split 2 0x21535341 3 4 (193292125857036) box18976_13_gram11 box18976_13_gram12
private theorem box18976_13_gram10_checked : box18976_13_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box18976_13_gram10_run box18976_13_gram10_left_eq box18976_13_gram10_right_eq box18976_13_gram11_checked box18976_13_gram12_checked

def box18976_13_gram8 : Tree 12 := .split 6 0x748387b18140814374314031 4 5 (53065551275855) box18976_13_gram9 box18976_13_gram10
private theorem box18976_13_gram8_checked : box18976_13_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box18976_13_gram8_run box18976_13_gram8_left_eq box18976_13_gram8_right_eq box18976_13_gram9_checked box18976_13_gram10_checked

def box18976_13_gram6 : Tree 12 := .split 0 0x0 3 4 (177624265878500) box18976_13_gram7 box18976_13_gram8
private theorem box18976_13_gram6_checked : box18976_13_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_13_gram6_run box18976_13_gram6_left_eq box18976_13_gram6_right_eq box18976_13_gram7_checked box18976_13_gram8_checked

private def box18976_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram5_right.bind (run row18976Orientation.signs 5 0x21532130321021535341))).map Grid.toRows)
private def box18976_13_gram13_run0 : Option (Grid 12) := box18976_13_gram13_run0Rows.map Grid.ofRows
private theorem box18976_13_gram13_run0_eq : (box18976_13_gram5_right.bind (run row18976Orientation.signs 5 0x21532130321021535341)) = box18976_13_gram13_run0 := by decide +kernel

private theorem box18976_13_gram13_run : box18976_13_gram5_right.bind (run row18976Orientation.signs 5 0x21532130321021535341) = box18976_13_gram13_run0 :=
  box18976_13_gram13_run0_eq

private def box18976_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram13_run0 0 0 3 4 (177624265878500) false).map Grid.toRows)
private def box18976_13_gram13_left : Option (Grid 12) := box18976_13_gram13_leftRows.map Grid.ofRows
private theorem box18976_13_gram13_left_eq : splitChild? row18976Orientation.signs box18976_13_gram13_run0 0 0 3 4 (177624265878500) false = box18976_13_gram13_left := by decide +kernel

private def box18976_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram13_run0 0 0 3 4 (177624265878500) true).map Grid.toRows)
private def box18976_13_gram13_right : Option (Grid 12) := box18976_13_gram13_rightRows.map Grid.ofRows
private theorem box18976_13_gram13_right_eq : splitChild? row18976Orientation.signs box18976_13_gram13_run0 0 0 3 4 (177624265878500) true = box18976_13_gram13_right := by decide +kernel

private def box18976_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram13_left.bind (run row18976Orientation.signs 32 0x432142602130428682946084986492644263603232616431823142312130321042866184216342536132814021306120321092a661846084645321538143534140313210))).map Grid.toRows)
private def box18976_13_gram14_run0 : Option (Grid 12) := box18976_13_gram14_run0Rows.map Grid.ofRows
private theorem box18976_13_gram14_run0_eq : (box18976_13_gram13_left.bind (run row18976Orientation.signs 32 0x432142602130428682946084986492644263603232616431823142312130321042866184216342536132814021306120321092a661846084645321538143534140313210)) = box18976_13_gram14_run0 := by decide +kernel

private def box18976_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram14_run0.bind (run row18976Orientation.signs 2 0x43214260))).map Grid.toRows)
private def box18976_13_gram14_run32 : Option (Grid 12) := box18976_13_gram14_run32Rows.map Grid.ofRows
private theorem box18976_13_gram14_run32_eq : (box18976_13_gram14_run0.bind (run row18976Orientation.signs 2 0x43214260)) = box18976_13_gram14_run32 := by decide +kernel

private theorem box18976_13_gram14_run : box18976_13_gram13_left.bind (run row18976Orientation.signs 34 0x432142602130428682946084986492644263603232616431823142312130321042866184216342536132814021306120321092a661846084645321538143534140313210) = box18976_13_gram14_run32 :=
  run_from_eq row18976Orientation.signs 32 2 0x432142602130428682946084986492644263603232616431823142312130321042866184216342536132814021306120321092a661846084645321538143534140313210 box18976_13_gram14_run0_eq (box18976_13_gram14_run32_eq)

def box18976_13_gram14 : Tree 12 := .close 34 0x432142602130428682946084986492644263603232616431823142312130321042866184216342536132814021306120321092a661846084645321538143534140313210
private theorem box18976_13_gram14_checked : box18976_13_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box18976_13_gram14_run (by decide +kernel)

private def box18976_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram13_right.bind (run row18976Orientation.signs 32 0x216021303210618460848163814361326032405164316321502121502130431032106184816361324051502121502130612032106084645321538143534150414031502121303210))).map Grid.toRows)
private def box18976_13_gram15_run0 : Option (Grid 12) := box18976_13_gram15_run0Rows.map Grid.ofRows
private theorem box18976_13_gram15_run0_eq : (box18976_13_gram13_right.bind (run row18976Orientation.signs 32 0x216021303210618460848163814361326032405164316321502121502130431032106184816361324051502121502130612032106084645321538143534150414031502121303210)) = box18976_13_gram15_run0 := by decide +kernel

private def box18976_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram15_run0.bind (run row18976Orientation.signs 4 0x2160213032106184))).map Grid.toRows)
private def box18976_13_gram15_run32 : Option (Grid 12) := box18976_13_gram15_run32Rows.map Grid.ofRows
private theorem box18976_13_gram15_run32_eq : (box18976_13_gram15_run0.bind (run row18976Orientation.signs 4 0x2160213032106184)) = box18976_13_gram15_run32 := by decide +kernel

private theorem box18976_13_gram15_run : box18976_13_gram13_right.bind (run row18976Orientation.signs 36 0x216021303210618460848163814361326032405164316321502121502130431032106184816361324051502121502130612032106084645321538143534150414031502121303210) = box18976_13_gram15_run32 :=
  run_from_eq row18976Orientation.signs 32 4 0x216021303210618460848163814361326032405164316321502121502130431032106184816361324051502121502130612032106084645321538143534150414031502121303210 box18976_13_gram15_run0_eq (box18976_13_gram15_run32_eq)

def box18976_13_gram15 : Tree 12 := .close 36 0x216021303210618460848163814361326032405164316321502121502130431032106184816361324051502121502130612032106084645321538143534150414031502121303210
private theorem box18976_13_gram15_checked : box18976_13_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box18976_13_gram15_run (by decide +kernel)

def box18976_13_gram13 : Tree 12 := .split 5 0x21532130321021535341 3 4 (177624265878500) box18976_13_gram14 box18976_13_gram15
private theorem box18976_13_gram13_checked : box18976_13_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_13_gram13_run box18976_13_gram13_left_eq box18976_13_gram13_right_eq box18976_13_gram14_checked box18976_13_gram15_checked

def box18976_13_gram5 : Tree 12 := .split 0 0x0 4 5 (74447340409643) box18976_13_gram6 box18976_13_gram13
private theorem box18976_13_gram5_checked : box18976_13_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_13_gram5_run box18976_13_gram5_left_eq box18976_13_gram5_right_eq box18976_13_gram6_checked box18976_13_gram13_checked

def box18976_13_gram1 : Tree 12 := .split 16 0x6532321021536032213032102153213032102153213032102153435121303210 3 4 (146288545921427) box18976_13_gram2 box18976_13_gram5
private theorem box18976_13_gram1_checked : box18976_13_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_13_gram1_run box18976_13_gram1_left_eq box18976_13_gram1_right_eq box18976_13_gram2_checked box18976_13_gram5_checked

private def box18976_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram0_right.bind (run row18976Orientation.signs 32 0x405150215480213032104253215340515021548021303210215340515031502154802130321061532153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321021534051534150215480213032102153405153415021548021303210215350212130321021532130321021535341213032104385215340515021213042103210))).map Grid.toRows)
private def box18976_13_gram16_run0 : Option (Grid 12) := box18976_13_gram16_run0Rows.map Grid.ofRows
private theorem box18976_13_gram16_run0_eq : (box18976_13_gram0_right.bind (run row18976Orientation.signs 32 0x405150215480213032104253215340515021548021303210215340515031502154802130321061532153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321021534051534150215480213032102153405153415021548021303210215350212130321021532130321021535341213032104385215340515021213042103210)) = box18976_13_gram16_run0 := by decide +kernel

private def box18976_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram16_run0.bind (run row18976Orientation.signs 32 0x4051502154802130321042532153405150215480213032102153405150315021548021303210615321534051534150315021548021303210215340515341503150215480213032102153615265324051534150315021548021303210))).map Grid.toRows)
private def box18976_13_gram16_run32 : Option (Grid 12) := box18976_13_gram16_run32Rows.map Grid.ofRows
private theorem box18976_13_gram16_run32_eq : (box18976_13_gram16_run0.bind (run row18976Orientation.signs 32 0x4051502154802130321042532153405150215480213032102153405150315021548021303210615321534051534150315021548021303210215340515341503150215480213032102153615265324051534150315021548021303210)) = box18976_13_gram16_run32 := by decide +kernel

private def box18976_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram16_run32.bind (run row18976Orientation.signs 14 0x40515021548021303210425321534051502154802130321021534051))).map Grid.toRows)
private def box18976_13_gram16_run64 : Option (Grid 12) := box18976_13_gram16_run64Rows.map Grid.ofRows
private theorem box18976_13_gram16_run64_eq : (box18976_13_gram16_run32.bind (run row18976Orientation.signs 14 0x40515021548021303210425321534051502154802130321021534051)) = box18976_13_gram16_run64 := by decide +kernel

private theorem box18976_13_gram16_run : box18976_13_gram0_right.bind (run row18976Orientation.signs 78 0x405150215480213032104253215340515021548021303210215340515031502154802130321061532153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321021534051534150215480213032102153405153415021548021303210215350212130321021532130321021535341213032104385215340515021213042103210) = box18976_13_gram16_run64 :=
  run_from_eq row18976Orientation.signs 32 46 0x405150215480213032104253215340515021548021303210215340515031502154802130321061532153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321021534051534150215480213032102153405153415021548021303210215350212130321021532130321021535341213032104385215340515021213042103210 box18976_13_gram16_run0_eq (run_from_eq row18976Orientation.signs 32 14 0x4051502154802130321042532153405150215480213032102153405150315021548021303210615321534051534150315021548021303210215340515341503150215480213032102153615265324051534150315021548021303210 box18976_13_gram16_run32_eq (box18976_13_gram16_run64_eq))

private def box18976_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram16_run64 0 0 3 4 (143979573377268) false).map Grid.toRows)
private def box18976_13_gram16_left : Option (Grid 12) := box18976_13_gram16_leftRows.map Grid.ofRows
private theorem box18976_13_gram16_left_eq : splitChild? row18976Orientation.signs box18976_13_gram16_run64 0 0 3 4 (143979573377268) false = box18976_13_gram16_left := by decide +kernel

private def box18976_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram16_run64 0 0 3 4 (143979573377268) true).map Grid.toRows)
private def box18976_13_gram16_right : Option (Grid 12) := box18976_13_gram16_rightRows.map Grid.ofRows
private theorem box18976_13_gram16_right_eq : splitChild? row18976Orientation.signs box18976_13_gram16_run64 0 0 3 4 (143979573377268) true = box18976_13_gram16_right := by decide +kernel

private def box18976_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram16_left.bind (run row18976Orientation.signs 1 0x4231))).map Grid.toRows)
private def box18976_13_gram17_run0 : Option (Grid 12) := box18976_13_gram17_run0Rows.map Grid.ofRows
private theorem box18976_13_gram17_run0_eq : (box18976_13_gram16_left.bind (run row18976Orientation.signs 1 0x4231)) = box18976_13_gram17_run0 := by decide +kernel

private theorem box18976_13_gram17_run : box18976_13_gram16_left.bind (run row18976Orientation.signs 1 0x4231) = box18976_13_gram17_run0 :=
  box18976_13_gram17_run0_eq

private def box18976_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram17_run0 0 0 4 5 (147485525210622) false).map Grid.toRows)
private def box18976_13_gram17_left : Option (Grid 12) := box18976_13_gram17_leftRows.map Grid.ofRows
private theorem box18976_13_gram17_left_eq : splitChild? row18976Orientation.signs box18976_13_gram17_run0 0 0 4 5 (147485525210622) false = box18976_13_gram17_left := by decide +kernel

private def box18976_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram17_run0 0 0 4 5 (147485525210622) true).map Grid.toRows)
private def box18976_13_gram17_right : Option (Grid 12) := box18976_13_gram17_rightRows.map Grid.ofRows
private theorem box18976_13_gram17_right_eq : splitChild? row18976Orientation.signs box18976_13_gram17_run0 0 0 4 5 (147485525210622) true = box18976_13_gram17_right := by decide +kernel

private def box18976_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram17_left.bind (run row18976Orientation.signs 15 0x213032102153b052b2546132934153414231213032104385815421535341))).map Grid.toRows)
private def box18976_13_gram18_run0 : Option (Grid 12) := box18976_13_gram18_run0Rows.map Grid.ofRows
private theorem box18976_13_gram18_run0_eq : (box18976_13_gram17_left.bind (run row18976Orientation.signs 15 0x213032102153b052b2546132934153414231213032104385815421535341)) = box18976_13_gram18_run0 := by decide +kernel

private theorem box18976_13_gram18_run : box18976_13_gram17_left.bind (run row18976Orientation.signs 15 0x213032102153b052b2546132934153414231213032104385815421535341) = box18976_13_gram18_run0 :=
  box18976_13_gram18_run0_eq

private def box18976_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram18_run0 0 0 3 4 (119632528369104) false).map Grid.toRows)
private def box18976_13_gram18_left : Option (Grid 12) := box18976_13_gram18_leftRows.map Grid.ofRows
private theorem box18976_13_gram18_left_eq : splitChild? row18976Orientation.signs box18976_13_gram18_run0 0 0 3 4 (119632528369104) false = box18976_13_gram18_left := by decide +kernel

private def box18976_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_13_gram18_run0 0 0 3 4 (119632528369104) true).map Grid.toRows)
private def box18976_13_gram18_right : Option (Grid 12) := box18976_13_gram18_rightRows.map Grid.ofRows
private theorem box18976_13_gram18_right_eq : splitChild? row18976Orientation.signs box18976_13_gram18_run0 0 0 3 4 (119632528369104) true = box18976_13_gram18_right := by decide +kernel

private def box18976_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram18_left.bind (run row18976Orientation.signs 32 0x63a9a3b7ba53a6326321b340324021303210a3b742866385618493542163ba538253b352b04295326532643261328541534142314031b2403240213032104385618493544263645321538143b0436532b34153414031b3403210))).map Grid.toRows)
private def box18976_13_gram19_run0 : Option (Grid 12) := box18976_13_gram19_run0Rows.map Grid.ofRows
private theorem box18976_13_gram19_run0_eq : (box18976_13_gram18_left.bind (run row18976Orientation.signs 32 0x63a9a3b7ba53a6326321b340324021303210a3b742866385618493542163ba538253b352b04295326532643261328541534142314031b2403240213032104385618493544263645321538143b0436532b34153414031b3403210)) = box18976_13_gram19_run0 := by decide +kernel

private def box18976_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram19_run0.bind (run row18976Orientation.signs 13 0x63a9a3b7ba53a6326321b340324021303210a3b7428663856184))).map Grid.toRows)
private def box18976_13_gram19_run32 : Option (Grid 12) := box18976_13_gram19_run32Rows.map Grid.ofRows
private theorem box18976_13_gram19_run32_eq : (box18976_13_gram19_run0.bind (run row18976Orientation.signs 13 0x63a9a3b7ba53a6326321b340324021303210a3b7428663856184)) = box18976_13_gram19_run32 := by decide +kernel

private theorem box18976_13_gram19_run : box18976_13_gram18_left.bind (run row18976Orientation.signs 45 0x63a9a3b7ba53a6326321b340324021303210a3b742866385618493542163ba538253b352b04295326532643261328541534142314031b2403240213032104385618493544263645321538143b0436532b34153414031b3403210) = box18976_13_gram19_run32 :=
  run_from_eq row18976Orientation.signs 32 13 0x63a9a3b7ba53a6326321b340324021303210a3b742866385618493542163ba538253b352b04295326532643261328541534142314031b2403240213032104385618493544263645321538143b0436532b34153414031b3403210 box18976_13_gram19_run0_eq (box18976_13_gram19_run32_eq)

def box18976_13_gram19 : Tree 12 := .close 45 0x63a9a3b7ba53a6326321b340324021303210a3b742866385618493542163ba538253b352b04295326532643261328541534142314031b2403240213032104385618493544263645321538143b0436532b34153414031b3403210
private theorem box18976_13_gram19_checked : box18976_13_gram19.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box18976_13_gram19_run (by decide +kernel)

private def box18976_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram18_right.bind (run row18976Orientation.signs 8 0x63212130321061842153814353416431))).map Grid.toRows)
private def box18976_13_gram20_run0 : Option (Grid 12) := box18976_13_gram20_run0Rows.map Grid.ofRows
private theorem box18976_13_gram20_run0_eq : (box18976_13_gram18_right.bind (run row18976Orientation.signs 8 0x63212130321061842153814353416431)) = box18976_13_gram20_run0 := by decide +kernel

private theorem box18976_13_gram20_run : box18976_13_gram18_right.bind (run row18976Orientation.signs 8 0x63212130321061842153814353416431) = box18976_13_gram20_run0 :=
  box18976_13_gram20_run0_eq

def box18976_13_gram20 : Tree 12 := .close 8 0x63212130321061842153814353416431
private theorem box18976_13_gram20_checked : box18976_13_gram20.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box18976_13_gram20_run (by decide +kernel)

def box18976_13_gram18 : Tree 12 := .split 15 0x213032102153b052b2546132934153414231213032104385815421535341 3 4 (119632528369104) box18976_13_gram19 box18976_13_gram20
private theorem box18976_13_gram18_checked : box18976_13_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box18976_13_gram18_run box18976_13_gram18_left_eq box18976_13_gram18_right_eq box18976_13_gram19_checked box18976_13_gram20_checked

private def box18976_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram17_right.bind (run row18976Orientation.signs 1 0xb254))).map Grid.toRows)
private def box18976_13_gram21_run0 : Option (Grid 12) := box18976_13_gram21_run0Rows.map Grid.ofRows
private theorem box18976_13_gram21_run0_eq : (box18976_13_gram17_right.bind (run row18976Orientation.signs 1 0xb254)) = box18976_13_gram21_run0 := by decide +kernel

private theorem box18976_13_gram21_run : box18976_13_gram17_right.bind (run row18976Orientation.signs 1 0xb254) = box18976_13_gram21_run0 :=
  box18976_13_gram21_run0_eq

def box18976_13_gram21 : Tree 12 := .close 1 0xb254
private theorem box18976_13_gram21_checked : box18976_13_gram21.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box18976_13_gram21_run (by decide +kernel)

def box18976_13_gram17 : Tree 12 := .split 1 0x4231 4 5 (147485525210622) box18976_13_gram18 box18976_13_gram21
private theorem box18976_13_gram17_checked : box18976_13_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box18976_13_gram17_run box18976_13_gram17_left_eq box18976_13_gram17_right_eq box18976_13_gram18_checked box18976_13_gram21_checked

private def box18976_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_13_gram16_right.bind (run row18976Orientation.signs 13 0x4321213032104253215343525342543232515341423154804310))).map Grid.toRows)
private def box18976_13_gram22_run0 : Option (Grid 12) := box18976_13_gram22_run0Rows.map Grid.ofRows
private theorem box18976_13_gram22_run0_eq : (box18976_13_gram16_right.bind (run row18976Orientation.signs 13 0x4321213032104253215343525342543232515341423154804310)) = box18976_13_gram22_run0 := by decide +kernel

private theorem box18976_13_gram22_run : box18976_13_gram16_right.bind (run row18976Orientation.signs 13 0x4321213032104253215343525342543232515341423154804310) = box18976_13_gram22_run0 :=
  box18976_13_gram22_run0_eq

def box18976_13_gram22 : Tree 12 := .close 13 0x4321213032104253215343525342543232515341423154804310
private theorem box18976_13_gram22_checked : box18976_13_gram22.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box18976_13_gram22_run (by decide +kernel)

def box18976_13_gram16 : Tree 12 := .split 78 0x405150215480213032104253215340515021548021303210215340515031502154802130321061532153405153415031502154802130321021534051534150315021548021303210215361526532405153415031502154802130321021534051534150215480213032102153405153415021548021303210215350212130321021532130321021535341213032104385215340515021213042103210 3 4 (143979573377268) box18976_13_gram17 box18976_13_gram22
private theorem box18976_13_gram16_checked : box18976_13_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_13_gram16_run box18976_13_gram16_left_eq box18976_13_gram16_right_eq box18976_13_gram17_checked box18976_13_gram22_checked

def box18976_13_gram0 : Tree 12 := .split 8 0x21303210215365a254b1326021303210 4 5 (117210918677219) box18976_13_gram1 box18976_13_gram16
private theorem box18976_13_gram0_checked : box18976_13_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_13_start = true :=
  Tree.checkToFrom_split_eq box18976_13_gram0_run box18976_13_gram0_left_eq box18976_13_gram0_right_eq box18976_13_gram1_checked box18976_13_gram16_checked

def box18976_13 : CoherenceTree 12 := .box box18976_13_gram0

theorem box18976_13_checked : box18976_13.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18976_13_gram0)
    box18976_13_start_eq box18976_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
