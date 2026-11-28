module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18788_15_start : Option (Grid 12) := box18788_15_startRows.map Grid.ofRows
private theorem box18788_15_start_eq : (some (angleStart row18788Pattern row18788Cuts (209329421742506, 209698857649439))) = box18788_15_start := by decide +kernel

private def box18788_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_start.bind (run row18788Orientation.signs 4 0x2153659254a13260))).map Grid.toRows)
private def box18788_15_gram0_run0 : Option (Grid 12) := box18788_15_gram0_run0Rows.map Grid.ofRows
private theorem box18788_15_gram0_run0_eq : (box18788_15_start.bind (run row18788Orientation.signs 4 0x2153659254a13260)) = box18788_15_gram0_run0 := by decide +kernel

private theorem box18788_15_gram0_run : box18788_15_start.bind (run row18788Orientation.signs 4 0x2153659254a13260) = box18788_15_gram0_run0 :=
  box18788_15_gram0_run0_eq

private def box18788_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram0_run0 0 0 4 5 (117282897398217) false).map Grid.toRows)
private def box18788_15_gram0_left : Option (Grid 12) := box18788_15_gram0_leftRows.map Grid.ofRows
private theorem box18788_15_gram0_left_eq : splitChild? row18788Orientation.signs box18788_15_gram0_run0 0 0 4 5 (117282897398217) false = box18788_15_gram0_left := by decide +kernel

private def box18788_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram0_run0 0 0 4 5 (117282897398217) true).map Grid.toRows)
private def box18788_15_gram0_right : Option (Grid 12) := box18788_15_gram0_rightRows.map Grid.ofRows
private theorem box18788_15_gram0_right_eq : splitChild? row18788Orientation.signs box18788_15_gram0_run0 0 0 4 5 (117282897398217) true = box18788_15_gram0_right := by decide +kernel

private def box18788_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram0_left.bind (run row18788Orientation.signs 18 0x321021303210215321303210215321303210985321539341213032109154435142512130))).map Grid.toRows)
private def box18788_15_gram1_run0 : Option (Grid 12) := box18788_15_gram1_run0Rows.map Grid.ofRows
private theorem box18788_15_gram1_run0_eq : (box18788_15_gram0_left.bind (run row18788Orientation.signs 18 0x321021303210215321303210215321303210985321539341213032109154435142512130)) = box18788_15_gram1_run0 := by decide +kernel

private theorem box18788_15_gram1_run : box18788_15_gram0_left.bind (run row18788Orientation.signs 18 0x321021303210215321303210215321303210985321539341213032109154435142512130) = box18788_15_gram1_run0 :=
  box18788_15_gram1_run0_eq

private def box18788_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram1_run0 0 0 3 4 (147997480890152) false).map Grid.toRows)
private def box18788_15_gram1_left : Option (Grid 12) := box18788_15_gram1_leftRows.map Grid.ofRows
private theorem box18788_15_gram1_left_eq : splitChild? row18788Orientation.signs box18788_15_gram1_run0 0 0 3 4 (147997480890152) false = box18788_15_gram1_left := by decide +kernel

private def box18788_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram1_run0 0 0 3 4 (147997480890152) true).map Grid.toRows)
private def box18788_15_gram1_right : Option (Grid 12) := box18788_15_gram1_rightRows.map Grid.ofRows
private theorem box18788_15_gram1_right_eq : splitChild? row18788Orientation.signs box18788_15_gram1_run0 0 0 3 4 (147997480890152) true = box18788_15_gram1_right := by decide +kernel

private def box18788_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram1_left.bind (run row18788Orientation.signs 11 0x60846453653260323210819491542153534154314031))).map Grid.toRows)
private def box18788_15_gram2_run0 : Option (Grid 12) := box18788_15_gram2_run0Rows.map Grid.ofRows
private theorem box18788_15_gram2_run0_eq : (box18788_15_gram1_left.bind (run row18788Orientation.signs 11 0x60846453653260323210819491542153534154314031)) = box18788_15_gram2_run0 := by decide +kernel

private theorem box18788_15_gram2_run : box18788_15_gram1_left.bind (run row18788Orientation.signs 11 0x60846453653260323210819491542153534154314031) = box18788_15_gram2_run0 :=
  box18788_15_gram2_run0_eq

private def box18788_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram2_run0 0 0 3 4 (117146792510508) false).map Grid.toRows)
private def box18788_15_gram2_left : Option (Grid 12) := box18788_15_gram2_leftRows.map Grid.ofRows
private theorem box18788_15_gram2_left_eq : splitChild? row18788Orientation.signs box18788_15_gram2_run0 0 0 3 4 (117146792510508) false = box18788_15_gram2_left := by decide +kernel

private def box18788_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram2_run0 0 0 3 4 (117146792510508) true).map Grid.toRows)
private def box18788_15_gram2_right : Option (Grid 12) := box18788_15_gram2_rightRows.map Grid.ofRows
private theorem box18788_15_gram2_right_eq : splitChild? row18788Orientation.signs box18788_15_gram2_run0 0 0 3 4 (117146792510508) true = box18788_15_gram2_right := by decide +kernel

private def box18788_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram2_left.bind (run row18788Orientation.signs 18 0x605265316031503163a8a376618464536153a6436543814350436532a671a34153416120))).map Grid.toRows)
private def box18788_15_gram3_run0 : Option (Grid 12) := box18788_15_gram3_run0Rows.map Grid.ofRows
private theorem box18788_15_gram3_run0_eq : (box18788_15_gram2_left.bind (run row18788Orientation.signs 18 0x605265316031503163a8a376618464536153a6436543814350436532a671a34153416120)) = box18788_15_gram3_run0 := by decide +kernel

private theorem box18788_15_gram3_run : box18788_15_gram2_left.bind (run row18788Orientation.signs 18 0x605265316031503163a8a376618464536153a6436543814350436532a671a34153416120) = box18788_15_gram3_run0 :=
  box18788_15_gram3_run0_eq

def box18788_15_gram3 : Tree 12 := .close 18 0x605265316031503163a8a376618464536153a6436543814350436532a671a34153416120
private theorem box18788_15_gram3_checked : box18788_15_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box18788_15_gram3_run (by decide +kernel)

private def box18788_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram2_right.bind (run row18788Orientation.signs 32 0x604260323261423160316321213042866184643261323261423182402130321042866184829321636132643142318240213032104286618482932163645365326132823142312130321061842163645365326132213061203210216321306120321061846084645321538143934140312130))).map Grid.toRows)
private def box18788_15_gram4_run0 : Option (Grid 12) := box18788_15_gram4_run0Rows.map Grid.ofRows
private theorem box18788_15_gram4_run0_eq : (box18788_15_gram2_right.bind (run row18788Orientation.signs 32 0x604260323261423160316321213042866184643261323261423182402130321042866184829321636132643142318240213032104286618482932163645365326132823142312130321061842163645365326132213061203210216321306120321061846084645321538143934140312130)) = box18788_15_gram4_run0 := by decide +kernel

private def box18788_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram4_run0.bind (run row18788Orientation.signs 25 0x6042603232614231603163212130428661846432613232614231824021303210428661848293216361326431423182402130))).map Grid.toRows)
private def box18788_15_gram4_run32 : Option (Grid 12) := box18788_15_gram4_run32Rows.map Grid.ofRows
private theorem box18788_15_gram4_run32_eq : (box18788_15_gram4_run0.bind (run row18788Orientation.signs 25 0x6042603232614231603163212130428661846432613232614231824021303210428661848293216361326431423182402130)) = box18788_15_gram4_run32 := by decide +kernel

private theorem box18788_15_gram4_run : box18788_15_gram2_right.bind (run row18788Orientation.signs 57 0x604260323261423160316321213042866184643261323261423182402130321042866184829321636132643142318240213032104286618482932163645365326132823142312130321061842163645365326132213061203210216321306120321061846084645321538143934140312130) = box18788_15_gram4_run32 :=
  run_from_eq row18788Orientation.signs 32 25 0x604260323261423160316321213042866184643261323261423182402130321042866184829321636132643142318240213032104286618482932163645365326132823142312130321061842163645365326132213061203210216321306120321061846084645321538143934140312130 box18788_15_gram4_run0_eq (box18788_15_gram4_run32_eq)

def box18788_15_gram4 : Tree 12 := .close 57 0x604260323261423160316321213042866184643261323261423182402130321042866184829321636132643142318240213032104286618482932163645365326132823142312130321061842163645365326132213061203210216321306120321061846084645321538143934140312130
private theorem box18788_15_gram4_checked : box18788_15_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box18788_15_gram4_run (by decide +kernel)

def box18788_15_gram2 : Tree 12 := .split 11 0x60846453653260323210819491542153534154314031 3 4 (117146792510508) box18788_15_gram3 box18788_15_gram4
private theorem box18788_15_gram2_checked : box18788_15_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box18788_15_gram2_run box18788_15_gram2_left_eq box18788_15_gram2_right_eq box18788_15_gram3_checked box18788_15_gram4_checked

private def box18788_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram1_right.bind (run row18788Orientation.signs 2 0x81404031))).map Grid.toRows)
private def box18788_15_gram5_run0 : Option (Grid 12) := box18788_15_gram5_run0Rows.map Grid.ofRows
private theorem box18788_15_gram5_run0_eq : (box18788_15_gram1_right.bind (run row18788Orientation.signs 2 0x81404031)) = box18788_15_gram5_run0 := by decide +kernel

private theorem box18788_15_gram5_run : box18788_15_gram1_right.bind (run row18788Orientation.signs 2 0x81404031) = box18788_15_gram5_run0 :=
  box18788_15_gram5_run0_eq

private def box18788_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram5_run0 0 0 4 5 (75518390487554) false).map Grid.toRows)
private def box18788_15_gram5_left : Option (Grid 12) := box18788_15_gram5_leftRows.map Grid.ofRows
private theorem box18788_15_gram5_left_eq : splitChild? row18788Orientation.signs box18788_15_gram5_run0 0 0 4 5 (75518390487554) false = box18788_15_gram5_left := by decide +kernel

private def box18788_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram5_run0 0 0 4 5 (75518390487554) true).map Grid.toRows)
private def box18788_15_gram5_right : Option (Grid 12) := box18788_15_gram5_rightRows.map Grid.ofRows
private theorem box18788_15_gram5_right_eq : splitChild? row18788Orientation.signs box18788_15_gram5_run0 0 0 4 5 (75518390487554) true = box18788_15_gram5_right := by decide +kernel

private def box18788_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram5_left.bind (run row18788Orientation.signs 32 0x2051504140314321213032104286219491548293925354918291934142319321329064802130428681946084915482938093645392532153653260325491905193413290984091548093925354919051934198409154905490515041))).map Grid.toRows)
private def box18788_15_gram6_run0 : Option (Grid 12) := box18788_15_gram6_run0Rows.map Grid.ofRows
private theorem box18788_15_gram6_run0_eq : (box18788_15_gram5_left.bind (run row18788Orientation.signs 32 0x2051504140314321213032104286219491548293925354918291934142319321329064802130428681946084915482938093645392532153653260325491905193413290984091548093925354919051934198409154905490515041)) = box18788_15_gram6_run0 := by decide +kernel

private def box18788_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram6_run0.bind (run row18788Orientation.signs 14 0x20515041403143212130321042862194915482939253549182919341))).map Grid.toRows)
private def box18788_15_gram6_run32 : Option (Grid 12) := box18788_15_gram6_run32Rows.map Grid.ofRows
private theorem box18788_15_gram6_run32_eq : (box18788_15_gram6_run0.bind (run row18788Orientation.signs 14 0x20515041403143212130321042862194915482939253549182919341)) = box18788_15_gram6_run32 := by decide +kernel

private theorem box18788_15_gram6_run : box18788_15_gram5_left.bind (run row18788Orientation.signs 46 0x2051504140314321213032104286219491548293925354918291934142319321329064802130428681946084915482938093645392532153653260325491905193413290984091548093925354919051934198409154905490515041) = box18788_15_gram6_run32 :=
  run_from_eq row18788Orientation.signs 32 14 0x2051504140314321213032104286219491548293925354918291934142319321329064802130428681946084915482938093645392532153653260325491905193413290984091548093925354919051934198409154905490515041 box18788_15_gram6_run0_eq (box18788_15_gram6_run32_eq)

def box18788_15_gram6 : Tree 12 := .close 46 0x2051504140314321213032104286219491548293925354918291934142319321329064802130428681946084915482938093645392532153653260325491905193413290984091548093925354919051934198409154905490515041
private theorem box18788_15_gram6_checked : box18788_15_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_15_gram6_run (by decide +kernel)

private def box18788_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram5_right.bind (run row18788Orientation.signs 11 0x21532130321042532153213032109154215353415041))).map Grid.toRows)
private def box18788_15_gram7_run0 : Option (Grid 12) := box18788_15_gram7_run0Rows.map Grid.ofRows
private theorem box18788_15_gram7_run0_eq : (box18788_15_gram5_right.bind (run row18788Orientation.signs 11 0x21532130321042532153213032109154215353415041)) = box18788_15_gram7_run0 := by decide +kernel

private theorem box18788_15_gram7_run : box18788_15_gram5_right.bind (run row18788Orientation.signs 11 0x21532130321042532153213032109154215353415041) = box18788_15_gram7_run0 :=
  box18788_15_gram7_run0_eq

private def box18788_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram7_run0 0 0 3 4 (178848169269795) false).map Grid.toRows)
private def box18788_15_gram7_left : Option (Grid 12) := box18788_15_gram7_leftRows.map Grid.ofRows
private theorem box18788_15_gram7_left_eq : splitChild? row18788Orientation.signs box18788_15_gram7_run0 0 0 3 4 (178848169269795) false = box18788_15_gram7_left := by decide +kernel

private def box18788_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram7_run0 0 0 3 4 (178848169269795) true).map Grid.toRows)
private def box18788_15_gram7_right : Option (Grid 12) := box18788_15_gram7_rightRows.map Grid.ofRows
private theorem box18788_15_gram7_right_eq : splitChild? row18788Orientation.signs box18788_15_gram7_run0 0 0 3 4 (178848169269795) true = box18788_15_gram7_right := by decide +kernel

private def box18788_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram7_left.bind (run row18788Orientation.signs 32 0x6240642042864062604260326431423160318240213032104286618482939253215393426132643142319840814021306120321061846084645342532153814390426532603290519341534142314031502121303210))).map Grid.toRows)
private def box18788_15_gram8_run0 : Option (Grid 12) := box18788_15_gram8_run0Rows.map Grid.ofRows
private theorem box18788_15_gram8_run0_eq : (box18788_15_gram7_left.bind (run row18788Orientation.signs 32 0x6240642042864062604260326431423160318240213032104286618482939253215393426132643142319840814021306120321061846084645342532153814390426532603290519341534142314031502121303210)) = box18788_15_gram8_run0 := by decide +kernel

private def box18788_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram8_run0.bind (run row18788Orientation.signs 11 0x62406420428640626042603264314231603182402130))).map Grid.toRows)
private def box18788_15_gram8_run32 : Option (Grid 12) := box18788_15_gram8_run32Rows.map Grid.ofRows
private theorem box18788_15_gram8_run32_eq : (box18788_15_gram8_run0.bind (run row18788Orientation.signs 11 0x62406420428640626042603264314231603182402130)) = box18788_15_gram8_run32 := by decide +kernel

private theorem box18788_15_gram8_run : box18788_15_gram7_left.bind (run row18788Orientation.signs 43 0x6240642042864062604260326431423160318240213032104286618482939253215393426132643142319840814021306120321061846084645342532153814390426532603290519341534142314031502121303210) = box18788_15_gram8_run32 :=
  run_from_eq row18788Orientation.signs 32 11 0x6240642042864062604260326431423160318240213032104286618482939253215393426132643142319840814021306120321061846084645342532153814390426532603290519341534142314031502121303210 box18788_15_gram8_run0_eq (box18788_15_gram8_run32_eq)

def box18788_15_gram8 : Tree 12 := .close 43 0x6240642042864062604260326431423160318240213032104286618482939253215393426132643142319840814021306120321061846084645342532153814390426532603290519341534142314031502121303210
private theorem box18788_15_gram8_checked : box18788_15_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box18788_15_gram8_run (by decide +kernel)

private def box18788_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram7_right.bind (run row18788Orientation.signs 31 0x4321214021304310321042868293925393424051643142319321502121509840213061203210618460846453215381436532603290515341504140315021))).map Grid.toRows)
private def box18788_15_gram9_run0 : Option (Grid 12) := box18788_15_gram9_run0Rows.map Grid.ofRows
private theorem box18788_15_gram9_run0_eq : (box18788_15_gram7_right.bind (run row18788Orientation.signs 31 0x4321214021304310321042868293925393424051643142319321502121509840213061203210618460846453215381436532603290515341504140315021)) = box18788_15_gram9_run0 := by decide +kernel

private theorem box18788_15_gram9_run : box18788_15_gram7_right.bind (run row18788Orientation.signs 31 0x4321214021304310321042868293925393424051643142319321502121509840213061203210618460846453215381436532603290515341504140315021) = box18788_15_gram9_run0 :=
  box18788_15_gram9_run0_eq

def box18788_15_gram9 : Tree 12 := .close 31 0x4321214021304310321042868293925393424051643142319321502121509840213061203210618460846453215381436532603290515341504140315021
private theorem box18788_15_gram9_checked : box18788_15_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box18788_15_gram9_run (by decide +kernel)

def box18788_15_gram7 : Tree 12 := .split 11 0x21532130321042532153213032109154215353415041 3 4 (178848169269795) box18788_15_gram8 box18788_15_gram9
private theorem box18788_15_gram7_checked : box18788_15_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box18788_15_gram7_run box18788_15_gram7_left_eq box18788_15_gram7_right_eq box18788_15_gram8_checked box18788_15_gram9_checked

def box18788_15_gram5 : Tree 12 := .split 2 0x81404031 4 5 (75518390487554) box18788_15_gram6 box18788_15_gram7
private theorem box18788_15_gram5_checked : box18788_15_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_15_gram5_run box18788_15_gram5_left_eq box18788_15_gram5_right_eq box18788_15_gram6_checked box18788_15_gram7_checked

def box18788_15_gram1 : Tree 12 := .split 18 0x321021303210215321303210215321303210985321539341213032109154435142512130 3 4 (147997480890152) box18788_15_gram2 box18788_15_gram5
private theorem box18788_15_gram1_checked : box18788_15_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_15_gram1_run box18788_15_gram1_left_eq box18788_15_gram1_right_eq box18788_15_gram2_checked box18788_15_gram5_checked

private def box18788_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram0_right.bind (run row18788Orientation.signs 32 0x405154802153405154802130321040515031502154802130321061532153534150215480213032102153615265324051503150212130321021535341213032104385425121303210))).map Grid.toRows)
private def box18788_15_gram10_run0 : Option (Grid 12) := box18788_15_gram10_run0Rows.map Grid.ofRows
private theorem box18788_15_gram10_run0_eq : (box18788_15_gram0_right.bind (run row18788Orientation.signs 32 0x405154802153405154802130321040515031502154802130321061532153534150215480213032102153615265324051503150212130321021535341213032104385425121303210)) = box18788_15_gram10_run0 := by decide +kernel

private def box18788_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram10_run0.bind (run row18788Orientation.signs 4 0x4051548021534051))).map Grid.toRows)
private def box18788_15_gram10_run32 : Option (Grid 12) := box18788_15_gram10_run32Rows.map Grid.ofRows
private theorem box18788_15_gram10_run32_eq : (box18788_15_gram10_run0.bind (run row18788Orientation.signs 4 0x4051548021534051)) = box18788_15_gram10_run32 := by decide +kernel

private theorem box18788_15_gram10_run : box18788_15_gram0_right.bind (run row18788Orientation.signs 36 0x405154802153405154802130321040515031502154802130321061532153534150215480213032102153615265324051503150212130321021535341213032104385425121303210) = box18788_15_gram10_run32 :=
  run_from_eq row18788Orientation.signs 32 4 0x405154802153405154802130321040515031502154802130321061532153534150215480213032102153615265324051503150212130321021535341213032104385425121303210 box18788_15_gram10_run0_eq (box18788_15_gram10_run32_eq)

private def box18788_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram10_run32 0 0 3 4 (141741229816855) false).map Grid.toRows)
private def box18788_15_gram10_left : Option (Grid 12) := box18788_15_gram10_leftRows.map Grid.ofRows
private theorem box18788_15_gram10_left_eq : splitChild? row18788Orientation.signs box18788_15_gram10_run32 0 0 3 4 (141741229816855) false = box18788_15_gram10_left := by decide +kernel

private def box18788_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram10_run32 0 0 3 4 (141741229816855) true).map Grid.toRows)
private def box18788_15_gram10_right : Option (Grid 12) := box18788_15_gram10_rightRows.map Grid.ofRows
private theorem box18788_15_gram10_right_eq : splitChild? row18788Orientation.signs box18788_15_gram10_run32 0 0 3 4 (141741229816855) true = box18788_15_gram10_right := by decide +kernel

private def box18788_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram10_left.bind (run row18788Orientation.signs 32 0x64314231502198402130321090856184215361329051643150218540213032102153913261329341502121303210938591545483215381434031854021303210))).map Grid.toRows)
private def box18788_15_gram11_run0 : Option (Grid 12) := box18788_15_gram11_run0Rows.map Grid.ofRows
private theorem box18788_15_gram11_run0_eq : (box18788_15_gram10_left.bind (run row18788Orientation.signs 32 0x64314231502198402130321090856184215361329051643150218540213032102153913261329341502121303210938591545483215381434031854021303210)) = box18788_15_gram11_run0 := by decide +kernel

private theorem box18788_15_gram11_run : box18788_15_gram10_left.bind (run row18788Orientation.signs 32 0x64314231502198402130321090856184215361329051643150218540213032102153913261329341502121303210938591545483215381434031854021303210) = box18788_15_gram11_run0 :=
  box18788_15_gram11_run0_eq

private def box18788_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram11_run0 0 0 4 5 (143567701915291) false).map Grid.toRows)
private def box18788_15_gram11_left : Option (Grid 12) := box18788_15_gram11_leftRows.map Grid.ofRows
private theorem box18788_15_gram11_left_eq : splitChild? row18788Orientation.signs box18788_15_gram11_run0 0 0 4 5 (143567701915291) false = box18788_15_gram11_left := by decide +kernel

private def box18788_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_15_gram11_run0 0 0 4 5 (143567701915291) true).map Grid.toRows)
private def box18788_15_gram11_right : Option (Grid 12) := box18788_15_gram11_rightRows.map Grid.ofRows
private theorem box18788_15_gram11_right_eq : splitChild? row18788Orientation.signs box18788_15_gram11_run0 0 0 4 5 (143567701915291) true = box18788_15_gram11_right := by decide +kernel

private def box18788_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram11_left.bind (run row18788Orientation.signs 32 0x6021216021303210618481642163643261326032326142316031632121304286819561848293216382536432613232614231984085402130321042868195908561848293216382536432613232614051423150219840854021303210428681959385908561842163825364326132405142315021984085402130321042868195908561848293216382536432905140514231503150219840854021303210428681959085618482938253215381439051934153416431403150219840854021303210819593854385908561849154815490542153405153418540))).map Grid.toRows)
private def box18788_15_gram12_run0 : Option (Grid 12) := box18788_15_gram12_run0Rows.map Grid.ofRows
private theorem box18788_15_gram12_run0_eq : (box18788_15_gram11_left.bind (run row18788Orientation.signs 32 0x6021216021303210618481642163643261326032326142316031632121304286819561848293216382536432613232614231984085402130321042868195908561848293216382536432613232614051423150219840854021303210428681959385908561842163825364326132405142315021984085402130321042868195908561848293216382536432905140514231503150219840854021303210428681959085618482938253215381439051934153416431403150219840854021303210819593854385908561849154815490542153405153418540)) = box18788_15_gram12_run0 := by decide +kernel

private def box18788_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram12_run0.bind (run row18788Orientation.signs 32 0x60212160213032106184816421636432613260323261423160316321213042868195618482932163825364326132326142319840854021303210428681959085618482932163825364326132326140514231502198408540213032104286819593859085618421638253643261324051423150219840854021303210428681959085618482932163825364329051405142315031502198408540))).map Grid.toRows)
private def box18788_15_gram12_run32 : Option (Grid 12) := box18788_15_gram12_run32Rows.map Grid.ofRows
private theorem box18788_15_gram12_run32_eq : (box18788_15_gram12_run0.bind (run row18788Orientation.signs 32 0x60212160213032106184816421636432613260323261423160316321213042868195618482932163825364326132326142319840854021303210428681959085618482932163825364326132326140514231502198408540213032104286819593859085618421638253643261324051423150219840854021303210428681959085618482932163825364329051405142315031502198408540)) = box18788_15_gram12_run32 := by decide +kernel

private def box18788_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram12_run32.bind (run row18788Orientation.signs 32 0x602121602130321061848164216364326132603232614231603163212130428681956184829321638253643261323261423198408540213032104286819590856184829321638253643261323261405142315021984085402130))).map Grid.toRows)
private def box18788_15_gram12_run64 : Option (Grid 12) := box18788_15_gram12_run64Rows.map Grid.ofRows
private theorem box18788_15_gram12_run64_eq : (box18788_15_gram12_run32.bind (run row18788Orientation.signs 32 0x602121602130321061848164216364326132603232614231603163212130428681956184829321638253643261323261423198408540213032104286819590856184829321638253643261323261405142315021984085402130)) = box18788_15_gram12_run64 := by decide +kernel

private def box18788_15_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram12_run64.bind (run row18788Orientation.signs 13 0x6021216021303210618481642163643261326032326142316031))).map Grid.toRows)
private def box18788_15_gram12_run96 : Option (Grid 12) := box18788_15_gram12_run96Rows.map Grid.ofRows
private theorem box18788_15_gram12_run96_eq : (box18788_15_gram12_run64.bind (run row18788Orientation.signs 13 0x6021216021303210618481642163643261326032326142316031)) = box18788_15_gram12_run96 := by decide +kernel

private theorem box18788_15_gram12_run : box18788_15_gram11_left.bind (run row18788Orientation.signs 109 0x6021216021303210618481642163643261326032326142316031632121304286819561848293216382536432613232614231984085402130321042868195908561848293216382536432613232614051423150219840854021303210428681959385908561842163825364326132405142315021984085402130321042868195908561848293216382536432905140514231503150219840854021303210428681959085618482938253215381439051934153416431403150219840854021303210819593854385908561849154815490542153405153418540) = box18788_15_gram12_run96 :=
  run_from_eq row18788Orientation.signs 32 77 0x6021216021303210618481642163643261326032326142316031632121304286819561848293216382536432613232614231984085402130321042868195908561848293216382536432613232614051423150219840854021303210428681959385908561842163825364326132405142315021984085402130321042868195908561848293216382536432905140514231503150219840854021303210428681959085618482938253215381439051934153416431403150219840854021303210819593854385908561849154815490542153405153418540 box18788_15_gram12_run0_eq (run_from_eq row18788Orientation.signs 32 45 0x60212160213032106184816421636432613260323261423160316321213042868195618482932163825364326132326142319840854021303210428681959085618482932163825364326132326140514231502198408540213032104286819593859085618421638253643261324051423150219840854021303210428681959085618482932163825364329051405142315031502198408540 box18788_15_gram12_run32_eq (run_from_eq row18788Orientation.signs 32 13 0x602121602130321061848164216364326132603232614231603163212130428681956184829321638253643261323261423198408540213032104286819590856184829321638253643261323261405142315021984085402130 box18788_15_gram12_run64_eq (box18788_15_gram12_run96_eq)))

def box18788_15_gram12 : Tree 12 := .close 109 0x6021216021303210618481642163643261326032326142316031632121304286819561848293216382536432613232614231984085402130321042868195908561848293216382536432613232614051423150219840854021303210428681959385908561842163825364326132405142315021984085402130321042868195908561848293216382536432905140514231503150219840854021303210428681959085618482938253215381439051934153416431403150219840854021303210819593854385908561849154815490542153405153418540
private theorem box18788_15_gram12_checked : box18788_15_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box18788_15_gram12_run (by decide +kernel)

private def box18788_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram11_right.bind (run row18788Orientation.signs 1 0xa254))).map Grid.toRows)
private def box18788_15_gram13_run0 : Option (Grid 12) := box18788_15_gram13_run0Rows.map Grid.ofRows
private theorem box18788_15_gram13_run0_eq : (box18788_15_gram11_right.bind (run row18788Orientation.signs 1 0xa254)) = box18788_15_gram13_run0 := by decide +kernel

private theorem box18788_15_gram13_run : box18788_15_gram11_right.bind (run row18788Orientation.signs 1 0xa254) = box18788_15_gram13_run0 :=
  box18788_15_gram13_run0_eq

def box18788_15_gram13 : Tree 12 := .close 1 0xa254
private theorem box18788_15_gram13_checked : box18788_15_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box18788_15_gram13_run (by decide +kernel)

def box18788_15_gram11 : Tree 12 := .split 32 0x64314231502198402130321090856184215361329051643150218540213032102153913261329341502121303210938591545483215381434031854021303210 4 5 (143567701915291) box18788_15_gram12 box18788_15_gram13
private theorem box18788_15_gram11_checked : box18788_15_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box18788_15_gram11_run box18788_15_gram11_left_eq box18788_15_gram11_right_eq box18788_15_gram12_checked box18788_15_gram13_checked

private def box18788_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_15_gram10_right.bind (run row18788Orientation.signs 6 0x534253414231213043103210))).map Grid.toRows)
private def box18788_15_gram14_run0 : Option (Grid 12) := box18788_15_gram14_run0Rows.map Grid.ofRows
private theorem box18788_15_gram14_run0_eq : (box18788_15_gram10_right.bind (run row18788Orientation.signs 6 0x534253414231213043103210)) = box18788_15_gram14_run0 := by decide +kernel

private theorem box18788_15_gram14_run : box18788_15_gram10_right.bind (run row18788Orientation.signs 6 0x534253414231213043103210) = box18788_15_gram14_run0 :=
  box18788_15_gram14_run0_eq

def box18788_15_gram14 : Tree 12 := .close 6 0x534253414231213043103210
private theorem box18788_15_gram14_checked : box18788_15_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_15_gram14_run (by decide +kernel)

def box18788_15_gram10 : Tree 12 := .split 36 0x405154802153405154802130321040515031502154802130321061532153534150215480213032102153615265324051503150212130321021535341213032104385425121303210 3 4 (141741229816855) box18788_15_gram11 box18788_15_gram14
private theorem box18788_15_gram10_checked : box18788_15_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_15_gram10_run box18788_15_gram10_left_eq box18788_15_gram10_right_eq box18788_15_gram11_checked box18788_15_gram14_checked

def box18788_15_gram0 : Tree 12 := .split 4 0x2153659254a13260 4 5 (117282897398217) box18788_15_gram1 box18788_15_gram10
private theorem box18788_15_gram0_checked : box18788_15_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_15_start = true :=
  Tree.checkToFrom_split_eq box18788_15_gram0_run box18788_15_gram0_left_eq box18788_15_gram0_right_eq box18788_15_gram1_checked box18788_15_gram10_checked

def box18788_15 : CoherenceTree 12 := .box box18788_15_gram0

theorem box18788_15_checked : box18788_15.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18788_15_gram0)
    box18788_15_start_eq box18788_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
