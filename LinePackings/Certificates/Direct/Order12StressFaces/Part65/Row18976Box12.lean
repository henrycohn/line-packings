module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box18976_12_start : Option (Grid 12) := box18976_12_startRows.map Grid.ofRows
private theorem box18976_12_start_eq : (some (angleStart row18976Pattern row18976Cuts (208221114021707, 208590549928640))) = box18976_12_start := by decide +kernel

private def box18976_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_start.bind (run row18976Orientation.signs 10 0x21533210215321303210215365a254b121303210))).map Grid.toRows)
private def box18976_12_gram0_run0 : Option (Grid 12) := box18976_12_gram0_run0Rows.map Grid.ofRows
private theorem box18976_12_gram0_run0_eq : (box18976_12_start.bind (run row18976Orientation.signs 10 0x21533210215321303210215365a254b121303210)) = box18976_12_gram0_run0 := by decide +kernel

private theorem box18976_12_gram0_run : box18976_12_start.bind (run row18976Orientation.signs 10 0x21533210215321303210215365a254b121303210) = box18976_12_gram0_run0 :=
  box18976_12_gram0_run0_eq

private def box18976_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram0_run0 0 0 4 5 (117166467163331) false).map Grid.toRows)
private def box18976_12_gram0_left : Option (Grid 12) := box18976_12_gram0_leftRows.map Grid.ofRows
private theorem box18976_12_gram0_left_eq : splitChild? row18976Orientation.signs box18976_12_gram0_run0 0 0 4 5 (117166467163331) false = box18976_12_gram0_left := by decide +kernel

private def box18976_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram0_run0 0 0 4 5 (117166467163331) true).map Grid.toRows)
private def box18976_12_gram0_right : Option (Grid 12) := box18976_12_gram0_rightRows.map Grid.ofRows
private theorem box18976_12_gram0_right_eq : splitChild? row18976Orientation.signs box18976_12_gram0_run0 0 0 4 5 (117166467163331) true = box18976_12_gram0_right := by decide +kernel

private def box18976_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram0_left.bind (run row18976Orientation.signs 17 0x60322130321021536532213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box18976_12_gram1_run0 : Option (Grid 12) := box18976_12_gram1_run0Rows.map Grid.ofRows
private theorem box18976_12_gram1_run0_eq : (box18976_12_gram0_left.bind (run row18976Orientation.signs 17 0x60322130321021536532213032102153213032102153213032102153435121303210)) = box18976_12_gram1_run0 := by decide +kernel

private theorem box18976_12_gram1_run : box18976_12_gram0_left.bind (run row18976Orientation.signs 17 0x60322130321021536532213032102153213032102153213032102153435121303210) = box18976_12_gram1_run0 :=
  box18976_12_gram1_run0_eq

private def box18976_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram1_run0 0 0 3 4 (145442349176023) false).map Grid.toRows)
private def box18976_12_gram1_left : Option (Grid 12) := box18976_12_gram1_leftRows.map Grid.ofRows
private theorem box18976_12_gram1_left_eq : splitChild? row18976Orientation.signs box18976_12_gram1_run0 0 0 3 4 (145442349176023) false = box18976_12_gram1_left := by decide +kernel

private def box18976_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram1_run0 0 0 3 4 (145442349176023) true).map Grid.toRows)
private def box18976_12_gram1_right : Option (Grid 12) := box18976_12_gram1_rightRows.map Grid.ofRows
private theorem box18976_12_gram1_right_eq : splitChild? row18976Orientation.signs box18976_12_gram1_run0 0 0 3 4 (145442349176023) true = box18976_12_gram1_right := by decide +kernel

private def box18976_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram1_left.bind (run row18976Orientation.signs 1 0x5341))).map Grid.toRows)
private def box18976_12_gram2_run0 : Option (Grid 12) := box18976_12_gram2_run0Rows.map Grid.ofRows
private theorem box18976_12_gram2_run0_eq : (box18976_12_gram1_left.bind (run row18976Orientation.signs 1 0x5341)) = box18976_12_gram2_run0 := by decide +kernel

private theorem box18976_12_gram2_run : box18976_12_gram1_left.bind (run row18976Orientation.signs 1 0x5341) = box18976_12_gram2_run0 :=
  box18976_12_gram2_run0_eq

private def box18976_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram2_run0 0 0 3 4 (113868248799714) false).map Grid.toRows)
private def box18976_12_gram2_left : Option (Grid 12) := box18976_12_gram2_leftRows.map Grid.ofRows
private theorem box18976_12_gram2_left_eq : splitChild? row18976Orientation.signs box18976_12_gram2_run0 0 0 3 4 (113868248799714) false = box18976_12_gram2_left := by decide +kernel

private def box18976_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram2_run0 0 0 3 4 (113868248799714) true).map Grid.toRows)
private def box18976_12_gram2_right : Option (Grid 12) := box18976_12_gram2_rightRows.map Grid.ofRows
private theorem box18976_12_gram2_right_eq : splitChild? row18976Orientation.signs box18976_12_gram2_run0 0 0 3 4 (113868248799714) true = box18976_12_gram2_right := by decide +kernel

private def box18976_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram2_left.bind (run row18976Orientation.signs 9 0x605250316084645365435043653253414031))).map Grid.toRows)
private def box18976_12_gram3_run0 : Option (Grid 12) := box18976_12_gram3_run0Rows.map Grid.ofRows
private theorem box18976_12_gram3_run0_eq : (box18976_12_gram2_left.bind (run row18976Orientation.signs 9 0x605250316084645365435043653253414031)) = box18976_12_gram3_run0 := by decide +kernel

private theorem box18976_12_gram3_run : box18976_12_gram2_left.bind (run row18976Orientation.signs 9 0x605250316084645365435043653253414031) = box18976_12_gram3_run0 :=
  box18976_12_gram3_run0_eq

def box18976_12_gram3 : Tree 12 := .close 9 0x605250316084645365435043653253414031
private theorem box18976_12_gram3_checked : box18976_12_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_12_gram3_run (by decide +kernel)

private def box18976_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram2_right.bind (run row18976Orientation.signs 29 0x31203264635454634263645365323261423121303210428661842163645365326132213032102163613261203210618460846453215381434031))).map Grid.toRows)
private def box18976_12_gram4_run0 : Option (Grid 12) := box18976_12_gram4_run0Rows.map Grid.ofRows
private theorem box18976_12_gram4_run0_eq : (box18976_12_gram2_right.bind (run row18976Orientation.signs 29 0x31203264635454634263645365323261423121303210428661842163645365326132213032102163613261203210618460846453215381434031)) = box18976_12_gram4_run0 := by decide +kernel

private theorem box18976_12_gram4_run : box18976_12_gram2_right.bind (run row18976Orientation.signs 29 0x31203264635454634263645365323261423121303210428661842163645365326132213032102163613261203210618460846453215381434031) = box18976_12_gram4_run0 :=
  box18976_12_gram4_run0_eq

def box18976_12_gram4 : Tree 12 := .close 29 0x31203264635454634263645365323261423121303210428661842163645365326132213032102163613261203210618460846453215381434031
private theorem box18976_12_gram4_checked : box18976_12_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_12_gram4_run (by decide +kernel)

def box18976_12_gram2 : Tree 12 := .split 1 0x5341 3 4 (113868248799714) box18976_12_gram3 box18976_12_gram4
private theorem box18976_12_gram2_checked : box18976_12_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_12_gram2_run box18976_12_gram2_left_eq box18976_12_gram2_right_eq box18976_12_gram3_checked box18976_12_gram4_checked

private theorem box18976_12_gram5_run : box18976_12_gram1_right.bind (run row18976Orientation.signs 0 0x0) = box18976_12_gram1_right :=
  run_from_zero row18976Orientation.signs 0 box18976_12_gram1_right

private def box18976_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram1_right 0 0 4 5 (73909542334549) false).map Grid.toRows)
private def box18976_12_gram5_left : Option (Grid 12) := box18976_12_gram5_leftRows.map Grid.ofRows
private theorem box18976_12_gram5_left_eq : splitChild? row18976Orientation.signs box18976_12_gram1_right 0 0 4 5 (73909542334549) false = box18976_12_gram5_left := by decide +kernel

private def box18976_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram1_right 0 0 4 5 (73909542334549) true).map Grid.toRows)
private def box18976_12_gram5_right : Option (Grid 12) := box18976_12_gram5_rightRows.map Grid.ofRows
private theorem box18976_12_gram5_right_eq : splitChild? row18976Orientation.signs box18976_12_gram1_right 0 0 4 5 (73909542334549) true = box18976_12_gram5_right := by decide +kernel

private theorem box18976_12_gram6_run : box18976_12_gram5_left.bind (run row18976Orientation.signs 0 0x0) = box18976_12_gram5_left :=
  run_from_zero row18976Orientation.signs 0 box18976_12_gram5_left

private def box18976_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram5_left 0 0 3 4 (177016449552331) false).map Grid.toRows)
private def box18976_12_gram6_left : Option (Grid 12) := box18976_12_gram6_leftRows.map Grid.ofRows
private theorem box18976_12_gram6_left_eq : splitChild? row18976Orientation.signs box18976_12_gram5_left 0 0 3 4 (177016449552331) false = box18976_12_gram6_left := by decide +kernel

private def box18976_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram5_left 0 0 3 4 (177016449552331) true).map Grid.toRows)
private def box18976_12_gram6_right : Option (Grid 12) := box18976_12_gram6_rightRows.map Grid.ofRows
private theorem box18976_12_gram6_right_eq : splitChild? row18976Orientation.signs box18976_12_gram5_left 0 0 3 4 (177016449552331) true = box18976_12_gram6_right := by decide +kernel

private def box18976_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram6_left.bind (run row18976Orientation.signs 27 0x653232615341543163216130213032106184536463542163654365325431814061306184608453646354645381436532534154314031))).map Grid.toRows)
private def box18976_12_gram7_run0 : Option (Grid 12) := box18976_12_gram7_run0Rows.map Grid.ofRows
private theorem box18976_12_gram7_run0_eq : (box18976_12_gram6_left.bind (run row18976Orientation.signs 27 0x653232615341543163216130213032106184536463542163654365325431814061306184608453646354645381436532534154314031)) = box18976_12_gram7_run0 := by decide +kernel

private theorem box18976_12_gram7_run : box18976_12_gram6_left.bind (run row18976Orientation.signs 27 0x653232615341543163216130213032106184536463542163654365325431814061306184608453646354645381436532534154314031) = box18976_12_gram7_run0 :=
  box18976_12_gram7_run0_eq

def box18976_12_gram7 : Tree 12 := .close 27 0x653232615341543163216130213032106184536463542163654365325431814061306184608453646354645381436532534154314031
private theorem box18976_12_gram7_checked : box18976_12_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_12_gram7_run (by decide +kernel)

private def box18976_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram6_right.bind (run row18976Orientation.signs 32 0x6184816321636132213032106184816321636132213032106184816321636132213032102163213032102163b05221303210216350212130321021632130321021636132b251213061203210216321306120321021636184814061206084645381434031))).map Grid.toRows)
private def box18976_12_gram8_run0 : Option (Grid 12) := box18976_12_gram8_run0Rows.map Grid.ofRows
private theorem box18976_12_gram8_run0_eq : (box18976_12_gram6_right.bind (run row18976Orientation.signs 32 0x6184816321636132213032106184816321636132213032106184816321636132213032102163213032102163b05221303210216350212130321021632130321021636132b251213061203210216321306120321021636184814061206084645381434031)) = box18976_12_gram8_run0 := by decide +kernel

private def box18976_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram8_run0.bind (run row18976Orientation.signs 18 0x618481632163613221303210618481632163613221303210618481632163613221303210))).map Grid.toRows)
private def box18976_12_gram8_run32 : Option (Grid 12) := box18976_12_gram8_run32Rows.map Grid.ofRows
private theorem box18976_12_gram8_run32_eq : (box18976_12_gram8_run0.bind (run row18976Orientation.signs 18 0x618481632163613221303210618481632163613221303210618481632163613221303210)) = box18976_12_gram8_run32 := by decide +kernel

private theorem box18976_12_gram8_run : box18976_12_gram6_right.bind (run row18976Orientation.signs 50 0x6184816321636132213032106184816321636132213032106184816321636132213032102163213032102163b05221303210216350212130321021632130321021636132b251213061203210216321306120321021636184814061206084645381434031) = box18976_12_gram8_run32 :=
  run_from_eq row18976Orientation.signs 32 18 0x6184816321636132213032106184816321636132213032106184816321636132213032102163213032102163b05221303210216350212130321021632130321021636132b251213061203210216321306120321021636184814061206084645381434031 box18976_12_gram8_run0_eq (box18976_12_gram8_run32_eq)

private def box18976_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram8_run32 0 0 4 5 (52281079920158) false).map Grid.toRows)
private def box18976_12_gram8_left : Option (Grid 12) := box18976_12_gram8_leftRows.map Grid.ofRows
private theorem box18976_12_gram8_left_eq : splitChild? row18976Orientation.signs box18976_12_gram8_run32 0 0 4 5 (52281079920158) false = box18976_12_gram8_left := by decide +kernel

private def box18976_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram8_run32 0 0 4 5 (52281079920158) true).map Grid.toRows)
private def box18976_12_gram8_right : Option (Grid 12) := box18976_12_gram8_rightRows.map Grid.ofRows
private theorem box18976_12_gram8_right_eq : splitChild? row18976Orientation.signs box18976_12_gram8_run32 0 0 4 5 (52281079920158) true = box18976_12_gram8_right := by decide +kernel

private def box18976_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram8_left.bind (run row18976Orientation.signs 19 0x42a9a4b5926393414231ba40213032104286935463549154b054a0542163a4536532a0325041))).map Grid.toRows)
private def box18976_12_gram9_run0 : Option (Grid 12) := box18976_12_gram9_run0Rows.map Grid.ofRows
private theorem box18976_12_gram9_run0_eq : (box18976_12_gram8_left.bind (run row18976Orientation.signs 19 0x42a9a4b5926393414231ba40213032104286935463549154b054a0542163a4536532a0325041)) = box18976_12_gram9_run0 := by decide +kernel

private theorem box18976_12_gram9_run : box18976_12_gram8_left.bind (run row18976Orientation.signs 19 0x42a9a4b5926393414231ba40213032104286935463549154b054a0542163a4536532a0325041) = box18976_12_gram9_run0 :=
  box18976_12_gram9_run0_eq

def box18976_12_gram9 : Tree 12 := .close 19 0x42a9a4b5926393414231ba40213032104286935463549154b054a0542163a4536532a0325041
private theorem box18976_12_gram9_checked : box18976_12_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box18976_12_gram9_run (by decide +kernel)

private def box18976_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram8_right.bind (run row18976Orientation.signs 25 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210))).map Grid.toRows)
private def box18976_12_gram10_run0 : Option (Grid 12) := box18976_12_gram10_run0Rows.map Grid.ofRows
private theorem box18976_12_gram10_run0_eq : (box18976_12_gram8_right.bind (run row18976Orientation.signs 25 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210)) = box18976_12_gram10_run0 := by decide +kernel

private theorem box18976_12_gram10_run : box18976_12_gram8_right.bind (run row18976Orientation.signs 25 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210) = box18976_12_gram10_run0 :=
  box18976_12_gram10_run0_eq

def box18976_12_gram10 : Tree 12 := .close 25 0x4183816361323261632121303210618481632163613221303210618481632163613221303210618481632163613221303210
private theorem box18976_12_gram10_checked : box18976_12_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box18976_12_gram10_run (by decide +kernel)

def box18976_12_gram8 : Tree 12 := .split 50 0x6184816321636132213032106184816321636132213032106184816321636132213032102163213032102163b05221303210216350212130321021632130321021636132b251213061203210216321306120321021636184814061206084645381434031 4 5 (52281079920158) box18976_12_gram9 box18976_12_gram10
private theorem box18976_12_gram8_checked : box18976_12_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box18976_12_gram8_run box18976_12_gram8_left_eq box18976_12_gram8_right_eq box18976_12_gram9_checked box18976_12_gram10_checked

def box18976_12_gram6 : Tree 12 := .split 0 0x0 3 4 (177016449552331) box18976_12_gram7 box18976_12_gram8
private theorem box18976_12_gram6_checked : box18976_12_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_12_gram6_run box18976_12_gram6_left_eq box18976_12_gram6_right_eq box18976_12_gram7_checked box18976_12_gram8_checked

private def box18976_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram5_right.bind (run row18976Orientation.signs 2 0x21535341))).map Grid.toRows)
private def box18976_12_gram11_run0 : Option (Grid 12) := box18976_12_gram11_run0Rows.map Grid.ofRows
private theorem box18976_12_gram11_run0_eq : (box18976_12_gram5_right.bind (run row18976Orientation.signs 2 0x21535341)) = box18976_12_gram11_run0 := by decide +kernel

private theorem box18976_12_gram11_run : box18976_12_gram5_right.bind (run row18976Orientation.signs 2 0x21535341) = box18976_12_gram11_run0 :=
  box18976_12_gram11_run0_eq

private def box18976_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram11_run0 0 0 3 4 (177016449552331) false).map Grid.toRows)
private def box18976_12_gram11_left : Option (Grid 12) := box18976_12_gram11_leftRows.map Grid.ofRows
private theorem box18976_12_gram11_left_eq : splitChild? row18976Orientation.signs box18976_12_gram11_run0 0 0 3 4 (177016449552331) false = box18976_12_gram11_left := by decide +kernel

private def box18976_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram11_run0 0 0 3 4 (177016449552331) true).map Grid.toRows)
private def box18976_12_gram11_right : Option (Grid 12) := box18976_12_gram11_rightRows.map Grid.ofRows
private theorem box18976_12_gram11_right_eq : splitChild? row18976Orientation.signs box18976_12_gram11_run0 0 0 3 4 (177016449552331) true = box18976_12_gram11_right := by decide +kernel

private def box18976_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram11_left.bind (run row18976Orientation.signs 28 0x6143436261323261643142316321213032104286618421636132643182318140213061203210618460846453215381435341403121303210))).map Grid.toRows)
private def box18976_12_gram12_run0 : Option (Grid 12) := box18976_12_gram12_run0Rows.map Grid.ofRows
private theorem box18976_12_gram12_run0_eq : (box18976_12_gram11_left.bind (run row18976Orientation.signs 28 0x6143436261323261643142316321213032104286618421636132643182318140213061203210618460846453215381435341403121303210)) = box18976_12_gram12_run0 := by decide +kernel

private theorem box18976_12_gram12_run : box18976_12_gram11_left.bind (run row18976Orientation.signs 28 0x6143436261323261643142316321213032104286618421636132643182318140213061203210618460846453215381435341403121303210) = box18976_12_gram12_run0 :=
  box18976_12_gram12_run0_eq

def box18976_12_gram12 : Tree 12 := .close 28 0x6143436261323261643142316321213032104286618421636132643182318140213061203210618460846453215381435341403121303210
private theorem box18976_12_gram12_checked : box18976_12_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box18976_12_gram12_run (by decide +kernel)

private def box18976_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram11_right.bind (run row18976Orientation.signs 24 0x816481636132643163212130321061848163613221502130612032106084645321538143534150414031502121303210))).map Grid.toRows)
private def box18976_12_gram13_run0 : Option (Grid 12) := box18976_12_gram13_run0Rows.map Grid.ofRows
private theorem box18976_12_gram13_run0_eq : (box18976_12_gram11_right.bind (run row18976Orientation.signs 24 0x816481636132643163212130321061848163613221502130612032106084645321538143534150414031502121303210)) = box18976_12_gram13_run0 := by decide +kernel

private theorem box18976_12_gram13_run : box18976_12_gram11_right.bind (run row18976Orientation.signs 24 0x816481636132643163212130321061848163613221502130612032106084645321538143534150414031502121303210) = box18976_12_gram13_run0 :=
  box18976_12_gram13_run0_eq

def box18976_12_gram13 : Tree 12 := .close 24 0x816481636132643163212130321061848163613221502130612032106084645321538143534150414031502121303210
private theorem box18976_12_gram13_checked : box18976_12_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box18976_12_gram13_run (by decide +kernel)

def box18976_12_gram11 : Tree 12 := .split 2 0x21535341 3 4 (177016449552331) box18976_12_gram12 box18976_12_gram13
private theorem box18976_12_gram11_checked : box18976_12_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_12_gram11_run box18976_12_gram11_left_eq box18976_12_gram11_right_eq box18976_12_gram12_checked box18976_12_gram13_checked

def box18976_12_gram5 : Tree 12 := .split 0 0x0 4 5 (73909542334549) box18976_12_gram6 box18976_12_gram11
private theorem box18976_12_gram5_checked : box18976_12_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_12_gram5_run box18976_12_gram5_left_eq box18976_12_gram5_right_eq box18976_12_gram6_checked box18976_12_gram11_checked

def box18976_12_gram1 : Tree 12 := .split 17 0x60322130321021536532213032102153213032102153213032102153435121303210 3 4 (145442349176023) box18976_12_gram2 box18976_12_gram5
private theorem box18976_12_gram1_checked : box18976_12_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_12_gram1_run box18976_12_gram1_left_eq box18976_12_gram1_right_eq box18976_12_gram2_checked box18976_12_gram5_checked

private def box18976_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram0_right.bind (run row18976Orientation.signs 20 0x21303210215321303210215321303210425321532130321021532130321043852153213042103210))).map Grid.toRows)
private def box18976_12_gram14_run0 : Option (Grid 12) := box18976_12_gram14_run0Rows.map Grid.ofRows
private theorem box18976_12_gram14_run0_eq : (box18976_12_gram0_right.bind (run row18976Orientation.signs 20 0x21303210215321303210215321303210425321532130321021532130321043852153213042103210)) = box18976_12_gram14_run0 := by decide +kernel

private theorem box18976_12_gram14_run : box18976_12_gram0_right.bind (run row18976Orientation.signs 20 0x21303210215321303210215321303210425321532130321021532130321043852153213042103210) = box18976_12_gram14_run0 :=
  box18976_12_gram14_run0_eq

private def box18976_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram14_run0 0 0 3 4 (150155184722261) false).map Grid.toRows)
private def box18976_12_gram14_left : Option (Grid 12) := box18976_12_gram14_leftRows.map Grid.ofRows
private theorem box18976_12_gram14_left_eq : splitChild? row18976Orientation.signs box18976_12_gram14_run0 0 0 3 4 (150155184722261) false = box18976_12_gram14_left := by decide +kernel

private def box18976_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram14_run0 0 0 3 4 (150155184722261) true).map Grid.toRows)
private def box18976_12_gram14_right : Option (Grid 12) := box18976_12_gram14_rightRows.map Grid.ofRows
private theorem box18976_12_gram14_right_eq : splitChild? row18976Orientation.signs box18976_12_gram14_run0 0 0 3 4 (150155184722261) true = box18976_12_gram14_right := by decide +kernel

private def box18976_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram14_left.bind (run row18976Orientation.signs 11 0x2153615265325341321064b3548321538143b3415341))).map Grid.toRows)
private def box18976_12_gram15_run0 : Option (Grid 12) := box18976_12_gram15_run0Rows.map Grid.ofRows
private theorem box18976_12_gram15_run0_eq : (box18976_12_gram14_left.bind (run row18976Orientation.signs 11 0x2153615265325341321064b3548321538143b3415341)) = box18976_12_gram15_run0 := by decide +kernel

private theorem box18976_12_gram15_run : box18976_12_gram14_left.bind (run row18976Orientation.signs 11 0x2153615265325341321064b3548321538143b3415341) = box18976_12_gram15_run0 :=
  box18976_12_gram15_run0_eq

private def box18976_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram15_run0 0 0 4 5 (150837833966667) false).map Grid.toRows)
private def box18976_12_gram15_left : Option (Grid 12) := box18976_12_gram15_leftRows.map Grid.ofRows
private theorem box18976_12_gram15_left_eq : splitChild? row18976Orientation.signs box18976_12_gram15_run0 0 0 4 5 (150837833966667) false = box18976_12_gram15_left := by decide +kernel

private def box18976_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram15_run0 0 0 4 5 (150837833966667) true).map Grid.toRows)
private def box18976_12_gram15_right : Option (Grid 12) := box18976_12_gram15_rightRows.map Grid.ofRows
private theorem box18976_12_gram15_right_eq : splitChild? row18976Orientation.signs box18976_12_gram15_run0 0 0 4 5 (150837833966667) true = box18976_12_gram15_right := by decide +kernel

private def box18976_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram15_left.bind (run row18976Orientation.signs 12 0x618464316184b35261323210b25421534231213032108154))).map Grid.toRows)
private def box18976_12_gram16_run0 : Option (Grid 12) := box18976_12_gram16_run0Rows.map Grid.ofRows
private theorem box18976_12_gram16_run0_eq : (box18976_12_gram15_left.bind (run row18976Orientation.signs 12 0x618464316184b35261323210b25421534231213032108154)) = box18976_12_gram16_run0 := by decide +kernel

private theorem box18976_12_gram16_run : box18976_12_gram15_left.bind (run row18976Orientation.signs 12 0x618464316184b35261323210b25421534231213032108154) = box18976_12_gram16_run0 :=
  box18976_12_gram16_run0_eq

private def box18976_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram16_run0 0 0 3 4 (120937502119072) false).map Grid.toRows)
private def box18976_12_gram16_left : Option (Grid 12) := box18976_12_gram16_leftRows.map Grid.ofRows
private theorem box18976_12_gram16_left_eq : splitChild? row18976Orientation.signs box18976_12_gram16_run0 0 0 3 4 (120937502119072) false = box18976_12_gram16_left := by decide +kernel

private def box18976_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_12_gram16_run0 0 0 3 4 (120937502119072) true).map Grid.toRows)
private def box18976_12_gram16_right : Option (Grid 12) := box18976_12_gram16_rightRows.map Grid.ofRows
private theorem box18976_12_gram16_right_eq : splitChild? row18976Orientation.signs box18976_12_gram16_run0 0 0 3 4 (120937502119072) true = box18976_12_gram16_right := by decide +kernel

private def box18976_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram16_left.bind (run row18976Orientation.signs 32 0x604264324231632142602130321064a963856184608421636532a43264326132423121303210a3b76385618442632163ba538541b340213064203210638561846084426321538143b043b0426532643260328541534142314031324021304385426364538143b0436532b34153414031))).map Grid.toRows)
private def box18976_12_gram17_run0 : Option (Grid 12) := box18976_12_gram17_run0Rows.map Grid.ofRows
private theorem box18976_12_gram17_run0_eq : (box18976_12_gram16_left.bind (run row18976Orientation.signs 32 0x604264324231632142602130321064a963856184608421636532a43264326132423121303210a3b76385618442632163ba538541b340213064203210638561846084426321538143b043b0426532643260328541534142314031324021304385426364538143b0436532b34153414031)) = box18976_12_gram17_run0 := by decide +kernel

private def box18976_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram17_run0.bind (run row18976Orientation.signs 24 0x604264324231632142602130321064a963856184608421636532a43264326132423121303210a3b76385618442632163))).map Grid.toRows)
private def box18976_12_gram17_run32 : Option (Grid 12) := box18976_12_gram17_run32Rows.map Grid.ofRows
private theorem box18976_12_gram17_run32_eq : (box18976_12_gram17_run0.bind (run row18976Orientation.signs 24 0x604264324231632142602130321064a963856184608421636532a43264326132423121303210a3b76385618442632163)) = box18976_12_gram17_run32 := by decide +kernel

private theorem box18976_12_gram17_run : box18976_12_gram16_left.bind (run row18976Orientation.signs 56 0x604264324231632142602130321064a963856184608421636532a43264326132423121303210a3b76385618442632163ba538541b340213064203210638561846084426321538143b043b0426532643260328541534142314031324021304385426364538143b0436532b34153414031) = box18976_12_gram17_run32 :=
  run_from_eq row18976Orientation.signs 32 24 0x604264324231632142602130321064a963856184608421636532a43264326132423121303210a3b76385618442632163ba538541b340213064203210638561846084426321538143b043b0426532643260328541534142314031324021304385426364538143b0436532b34153414031 box18976_12_gram17_run0_eq (box18976_12_gram17_run32_eq)

def box18976_12_gram17 : Tree 12 := .close 56 0x604264324231632142602130321064a963856184608421636532a43264326132423121303210a3b76385618442632163ba538541b340213064203210638561846084426321538143b043b0426532643260328541534142314031324021304385426364538143b0436532b34153414031
private theorem box18976_12_gram17_checked : box18976_12_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box18976_12_gram17_run (by decide +kernel)

private def box18976_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram16_right.bind (run row18976Orientation.signs 8 0x63212130321061842153814353416431))).map Grid.toRows)
private def box18976_12_gram18_run0 : Option (Grid 12) := box18976_12_gram18_run0Rows.map Grid.ofRows
private theorem box18976_12_gram18_run0_eq : (box18976_12_gram16_right.bind (run row18976Orientation.signs 8 0x63212130321061842153814353416431)) = box18976_12_gram18_run0 := by decide +kernel

private theorem box18976_12_gram18_run : box18976_12_gram16_right.bind (run row18976Orientation.signs 8 0x63212130321061842153814353416431) = box18976_12_gram18_run0 :=
  box18976_12_gram18_run0_eq

def box18976_12_gram18 : Tree 12 := .close 8 0x63212130321061842153814353416431
private theorem box18976_12_gram18_checked : box18976_12_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box18976_12_gram18_run (by decide +kernel)

def box18976_12_gram16 : Tree 12 := .split 12 0x618464316184b35261323210b25421534231213032108154 3 4 (120937502119072) box18976_12_gram17 box18976_12_gram18
private theorem box18976_12_gram16_checked : box18976_12_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box18976_12_gram16_run box18976_12_gram16_left_eq box18976_12_gram16_right_eq box18976_12_gram17_checked box18976_12_gram18_checked

private def box18976_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram15_right.bind (run row18976Orientation.signs 4 0xb254423121303210))).map Grid.toRows)
private def box18976_12_gram19_run0 : Option (Grid 12) := box18976_12_gram19_run0Rows.map Grid.ofRows
private theorem box18976_12_gram19_run0_eq : (box18976_12_gram15_right.bind (run row18976Orientation.signs 4 0xb254423121303210)) = box18976_12_gram19_run0 := by decide +kernel

private theorem box18976_12_gram19_run : box18976_12_gram15_right.bind (run row18976Orientation.signs 4 0xb254423121303210) = box18976_12_gram19_run0 :=
  box18976_12_gram19_run0_eq

def box18976_12_gram19 : Tree 12 := .close 4 0xb254423121303210
private theorem box18976_12_gram19_checked : box18976_12_gram19.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box18976_12_gram19_run (by decide +kernel)

def box18976_12_gram15 : Tree 12 := .split 11 0x2153615265325341321064b3548321538143b3415341 4 5 (150837833966667) box18976_12_gram16 box18976_12_gram19
private theorem box18976_12_gram15_checked : box18976_12_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box18976_12_gram15_run box18976_12_gram15_left_eq box18976_12_gram15_right_eq box18976_12_gram16_checked box18976_12_gram19_checked

private def box18976_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram14_right.bind (run row18976Orientation.signs 32 0x4260642064a9608464538043a452435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031))).map Grid.toRows)
private def box18976_12_gram20_run0 : Option (Grid 12) := box18976_12_gram20_run0Rows.map Grid.ofRows
private theorem box18976_12_gram20_run0_eq : (box18976_12_gram14_right.bind (run row18976Orientation.signs 32 0x4260642064a9608464538043a452435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031)) = box18976_12_gram20_run0 := by decide +kernel

private def box18976_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_12_gram20_run0.bind (run row18976Orientation.signs 5 0x4260642064a960846453))).map Grid.toRows)
private def box18976_12_gram20_run32 : Option (Grid 12) := box18976_12_gram20_run32Rows.map Grid.ofRows
private theorem box18976_12_gram20_run32_eq : (box18976_12_gram20_run0.bind (run row18976Orientation.signs 5 0x4260642064a960846453)) = box18976_12_gram20_run32 := by decide +kernel

private theorem box18976_12_gram20_run : box18976_12_gram14_right.bind (run row18976Orientation.signs 37 0x4260642064a9608464538043a452435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031) = box18976_12_gram20_run32 :=
  run_from_eq row18976Orientation.signs 32 5 0x4260642064a9608464538043a452435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031 box18976_12_gram20_run0_eq (box18976_12_gram20_run32_eq)

def box18976_12_gram20 : Tree 12 := .close 37 0x4260642064a9608464538043a452435253426532543260323251405153414231503150212130431032104253215354324051534142315031502121303210425321535432534142314031
private theorem box18976_12_gram20_checked : box18976_12_gram20.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box18976_12_gram20_run (by decide +kernel)

def box18976_12_gram14 : Tree 12 := .split 20 0x21303210215321303210215321303210425321532130321021532130321043852153213042103210 3 4 (150155184722261) box18976_12_gram15 box18976_12_gram20
private theorem box18976_12_gram14_checked : box18976_12_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_12_gram14_run box18976_12_gram14_left_eq box18976_12_gram14_right_eq box18976_12_gram15_checked box18976_12_gram20_checked

def box18976_12_gram0 : Tree 12 := .split 10 0x21533210215321303210215365a254b121303210 4 5 (117166467163331) box18976_12_gram1 box18976_12_gram14
private theorem box18976_12_gram0_checked : box18976_12_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_12_start = true :=
  Tree.checkToFrom_split_eq box18976_12_gram0_run box18976_12_gram0_left_eq box18976_12_gram0_right_eq box18976_12_gram1_checked box18976_12_gram14_checked

def box18976_12 : CoherenceTree 12 := .box box18976_12_gram0

theorem box18976_12_checked : box18976_12.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box18976_12_gram0)
    box18976_12_start_eq box18976_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
