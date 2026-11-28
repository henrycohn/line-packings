module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18976_10_start : Option (Grid 12) := box18976_10_startRows.map Grid.ofRows
private theorem box18976_10_start_eq : (some (angleStart row18976Pattern row18976Cuts (207482242207841, 207851678114774))) = box18976_10_start := by decide +kernel

private def box18976_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_start.bind (run row18976Orientation.signs 4 0x215354b121303210))).map Grid.toRows)
private def box18976_10_gram0_run0 : Option (Grid 12) := box18976_10_gram0_run0Rows.map Grid.ofRows
private theorem box18976_10_gram0_run0_eq : (box18976_10_start.bind (run row18976Orientation.signs 4 0x215354b121303210)) = box18976_10_gram0_run0 := by decide +kernel

private theorem box18976_10_gram0_run : box18976_10_start.bind (run row18976Orientation.signs 4 0x215354b121303210) = box18976_10_gram0_run0 :=
  box18976_10_gram0_run0_eq

private def box18976_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram0_run0 0 0 4 5 (117061413710058) false).map Grid.toRows)
private def box18976_10_gram0_left : Option (Grid 12) := box18976_10_gram0_leftRows.map Grid.ofRows
private theorem box18976_10_gram0_left_eq : splitChild? row18976Orientation.signs box18976_10_gram0_run0 0 0 4 5 (117061413710058) false = box18976_10_gram0_left := by decide +kernel

private def box18976_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram0_run0 0 0 4 5 (117061413710058) true).map Grid.toRows)
private def box18976_10_gram0_right : Option (Grid 12) := box18976_10_gram0_rightRows.map Grid.ofRows
private theorem box18976_10_gram0_right_eq : splitChild? row18976Orientation.signs box18976_10_gram0_run0 0 0 4 5 (117061413710058) true = box18976_10_gram0_right := by decide +kernel

private def box18976_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram0_left.bind (run row18976Orientation.signs 16 0x3210215365326032213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box18976_10_gram1_run0 : Option (Grid 12) := box18976_10_gram1_run0Rows.map Grid.ofRows
private theorem box18976_10_gram1_run0_eq : (box18976_10_gram0_left.bind (run row18976Orientation.signs 16 0x3210215365326032213032102153213032102153213032102153435121303210)) = box18976_10_gram1_run0 := by decide +kernel

private theorem box18976_10_gram1_run : box18976_10_gram0_left.bind (run row18976Orientation.signs 16 0x3210215365326032213032102153213032102153213032102153435121303210) = box18976_10_gram1_run0 :=
  box18976_10_gram1_run0_eq

private def box18976_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram1_run0 0 0 3 4 (143765798784773) false).map Grid.toRows)
private def box18976_10_gram1_left : Option (Grid 12) := box18976_10_gram1_leftRows.map Grid.ofRows
private theorem box18976_10_gram1_left_eq : splitChild? row18976Orientation.signs box18976_10_gram1_run0 0 0 3 4 (143765798784773) false = box18976_10_gram1_left := by decide +kernel

private def box18976_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram1_run0 0 0 3 4 (143765798784773) true).map Grid.toRows)
private def box18976_10_gram1_right : Option (Grid 12) := box18976_10_gram1_rightRows.map Grid.ofRows
private theorem box18976_10_gram1_right_eq : splitChild? row18976Orientation.signs box18976_10_gram1_run0 0 0 3 4 (143765798784773) true = box18976_10_gram1_right := by decide +kernel

private def box18976_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram1_left.bind (run row18976Orientation.signs 8 0x21534296213061206084645353414031))).map Grid.toRows)
private def box18976_10_gram2_run0 : Option (Grid 12) := box18976_10_gram2_run0Rows.map Grid.ofRows
private theorem box18976_10_gram2_run0_eq : (box18976_10_gram1_left.bind (run row18976Orientation.signs 8 0x21534296213061206084645353414031)) = box18976_10_gram2_run0 := by decide +kernel

private theorem box18976_10_gram2_run : box18976_10_gram1_left.bind (run row18976Orientation.signs 8 0x21534296213061206084645353414031) = box18976_10_gram2_run0 :=
  box18976_10_gram2_run0_eq

private def box18976_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram2_run0 0 0 3 4 (111722859119773) false).map Grid.toRows)
private def box18976_10_gram2_left : Option (Grid 12) := box18976_10_gram2_leftRows.map Grid.ofRows
private theorem box18976_10_gram2_left_eq : splitChild? row18976Orientation.signs box18976_10_gram2_run0 0 0 3 4 (111722859119773) false = box18976_10_gram2_left := by decide +kernel

private def box18976_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram2_run0 0 0 3 4 (111722859119773) true).map Grid.toRows)
private def box18976_10_gram2_right : Option (Grid 12) := box18976_10_gram2_rightRows.map Grid.ofRows
private theorem box18976_10_gram2_right_eq : splitChild? row18976Orientation.signs box18976_10_gram2_run0 0 0 3 4 (111722859119773) true = box18976_10_gram2_right := by decide +kernel

private def box18976_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram2_left.bind (run row18976Orientation.signs 7 0x6354546364536543653253413210))).map Grid.toRows)
private def box18976_10_gram3_run0 : Option (Grid 12) := box18976_10_gram3_run0Rows.map Grid.ofRows
private theorem box18976_10_gram3_run0_eq : (box18976_10_gram2_left.bind (run row18976Orientation.signs 7 0x6354546364536543653253413210)) = box18976_10_gram3_run0 := by decide +kernel

private theorem box18976_10_gram3_run : box18976_10_gram2_left.bind (run row18976Orientation.signs 7 0x6354546364536543653253413210) = box18976_10_gram3_run0 :=
  box18976_10_gram3_run0_eq

def box18976_10_gram3 : Tree 12 := .close 7 0x6354546364536543653253413210
private theorem box18976_10_gram3_checked : box18976_10_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box18976_10_gram3_run (by decide +kernel)

private def box18976_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram2_right.bind (run row18976Orientation.signs 25 0x3264635442636453653232614231213063206120321060842163645365326132213063203210618460846453814365324031))).map Grid.toRows)
private def box18976_10_gram4_run0 : Option (Grid 12) := box18976_10_gram4_run0Rows.map Grid.ofRows
private theorem box18976_10_gram4_run0_eq : (box18976_10_gram2_right.bind (run row18976Orientation.signs 25 0x3264635442636453653232614231213063206120321060842163645365326132213063203210618460846453814365324031)) = box18976_10_gram4_run0 := by decide +kernel

private theorem box18976_10_gram4_run : box18976_10_gram2_right.bind (run row18976Orientation.signs 25 0x3264635442636453653232614231213063206120321060842163645365326132213063203210618460846453814365324031) = box18976_10_gram4_run0 :=
  box18976_10_gram4_run0_eq

def box18976_10_gram4 : Tree 12 := .close 25 0x3264635442636453653232614231213063206120321060842163645365326132213063203210618460846453814365324031
private theorem box18976_10_gram4_checked : box18976_10_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box18976_10_gram4_run (by decide +kernel)

def box18976_10_gram2 : Tree 12 := .split 8 0x21534296213061206084645353414031 3 4 (111722859119773) box18976_10_gram3 box18976_10_gram4
private theorem box18976_10_gram2_checked : box18976_10_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box18976_10_gram2_run box18976_10_gram2_left_eq box18976_10_gram2_right_eq box18976_10_gram3_checked box18976_10_gram4_checked

private def box18976_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram1_right.bind (run row18976Orientation.signs 2 0x81404031))).map Grid.toRows)
private def box18976_10_gram5_run0 : Option (Grid 12) := box18976_10_gram5_run0Rows.map Grid.ofRows
private theorem box18976_10_gram5_run0_eq : (box18976_10_gram1_right.bind (run row18976Orientation.signs 2 0x81404031)) = box18976_10_gram5_run0 := by decide +kernel

private theorem box18976_10_gram5_run : box18976_10_gram1_right.bind (run row18976Orientation.signs 2 0x81404031) = box18976_10_gram5_run0 :=
  box18976_10_gram5_run0_eq

private def box18976_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram5_run0 0 0 4 5 (72829797055200) false).map Grid.toRows)
private def box18976_10_gram5_left : Option (Grid 12) := box18976_10_gram5_leftRows.map Grid.ofRows
private theorem box18976_10_gram5_left_eq : splitChild? row18976Orientation.signs box18976_10_gram5_run0 0 0 4 5 (72829797055200) false = box18976_10_gram5_left := by decide +kernel

private def box18976_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram5_run0 0 0 4 5 (72829797055200) true).map Grid.toRows)
private def box18976_10_gram5_right : Option (Grid 12) := box18976_10_gram5_rightRows.map Grid.ofRows
private theorem box18976_10_gram5_right_eq : splitChild? row18976Orientation.signs box18976_10_gram5_run0 0 0 4 5 (72829797055200) true = box18976_10_gram5_right := by decide +kernel

private theorem box18976_10_gram6_run : box18976_10_gram5_left.bind (run row18976Orientation.signs 0 0x0) = box18976_10_gram5_left :=
  run_from_zero row18976Orientation.signs 0 box18976_10_gram5_left

private def box18976_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram5_left 0 0 3 4 (175808738449773) false).map Grid.toRows)
private def box18976_10_gram6_left : Option (Grid 12) := box18976_10_gram6_leftRows.map Grid.ofRows
private theorem box18976_10_gram6_left_eq : splitChild? row18976Orientation.signs box18976_10_gram5_left 0 0 3 4 (175808738449773) false = box18976_10_gram6_left := by decide +kernel

private def box18976_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram5_left 0 0 3 4 (175808738449773) true).map Grid.toRows)
private def box18976_10_gram6_right : Option (Grid 12) := box18976_10_gram6_rightRows.map Grid.ofRows
private theorem box18976_10_gram6_right_eq : splitChild? row18976Orientation.signs box18976_10_gram5_left 0 0 3 4 (175808738449773) true = box18976_10_gram6_right := by decide +kernel

private def box18976_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram6_left.bind (run row18976Orientation.signs 17 0x86548563546364538543654365325341543132105364635464532153653253415431))).map Grid.toRows)
private def box18976_10_gram7_run0 : Option (Grid 12) := box18976_10_gram7_run0Rows.map Grid.ofRows
private theorem box18976_10_gram7_run0_eq : (box18976_10_gram6_left.bind (run row18976Orientation.signs 17 0x86548563546364538543654365325341543132105364635464532153653253415431)) = box18976_10_gram7_run0 := by decide +kernel

private theorem box18976_10_gram7_run : box18976_10_gram6_left.bind (run row18976Orientation.signs 17 0x86548563546364538543654365325341543132105364635464532153653253415431) = box18976_10_gram7_run0 :=
  box18976_10_gram7_run0_eq

def box18976_10_gram7 : Tree 12 := .close 17 0x86548563546364538543654365325341543132105364635464532153653253415431
private theorem box18976_10_gram7_checked : box18976_10_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box18976_10_gram7_run (by decide +kernel)

private def box18976_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram6_right.bind (run row18976Orientation.signs 29 0x41838163613232616321213032106184816321636132213032102163213032102163213032106184216361328140612061846084645381434031))).map Grid.toRows)
private def box18976_10_gram8_run0 : Option (Grid 12) := box18976_10_gram8_run0Rows.map Grid.ofRows
private theorem box18976_10_gram8_run0_eq : (box18976_10_gram6_right.bind (run row18976Orientation.signs 29 0x41838163613232616321213032106184816321636132213032102163213032102163213032106184216361328140612061846084645381434031)) = box18976_10_gram8_run0 := by decide +kernel

private theorem box18976_10_gram8_run : box18976_10_gram6_right.bind (run row18976Orientation.signs 29 0x41838163613232616321213032106184816321636132213032102163213032102163213032106184216361328140612061846084645381434031) = box18976_10_gram8_run0 :=
  box18976_10_gram8_run0_eq

def box18976_10_gram8 : Tree 12 := .close 29 0x41838163613232616321213032106184816321636132213032102163213032102163213032106184216361328140612061846084645381434031
private theorem box18976_10_gram8_checked : box18976_10_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box18976_10_gram8_run (by decide +kernel)

def box18976_10_gram6 : Tree 12 := .split 0 0x0 3 4 (175808738449773) box18976_10_gram7 box18976_10_gram8
private theorem box18976_10_gram6_checked : box18976_10_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box18976_10_gram6_run box18976_10_gram6_left_eq box18976_10_gram6_right_eq box18976_10_gram7_checked box18976_10_gram8_checked

private def box18976_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram5_right.bind (run row18976Orientation.signs 5 0x21536120608464535341))).map Grid.toRows)
private def box18976_10_gram9_run0 : Option (Grid 12) := box18976_10_gram9_run0Rows.map Grid.ofRows
private theorem box18976_10_gram9_run0_eq : (box18976_10_gram5_right.bind (run row18976Orientation.signs 5 0x21536120608464535341)) = box18976_10_gram9_run0 := by decide +kernel

private theorem box18976_10_gram9_run : box18976_10_gram5_right.bind (run row18976Orientation.signs 5 0x21536120608464535341) = box18976_10_gram9_run0 :=
  box18976_10_gram9_run0_eq

private def box18976_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram9_run0 0 0 3 4 (175808738449773) false).map Grid.toRows)
private def box18976_10_gram9_left : Option (Grid 12) := box18976_10_gram9_leftRows.map Grid.ofRows
private theorem box18976_10_gram9_left_eq : splitChild? row18976Orientation.signs box18976_10_gram9_run0 0 0 3 4 (175808738449773) false = box18976_10_gram9_left := by decide +kernel

private def box18976_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram9_run0 0 0 3 4 (175808738449773) true).map Grid.toRows)
private def box18976_10_gram9_right : Option (Grid 12) := box18976_10_gram9_rightRows.map Grid.ofRows
private theorem box18976_10_gram9_right_eq : splitChild? row18976Orientation.signs box18976_10_gram9_run0 0 0 3 4 (175808738449773) true = box18976_10_gram9_right := by decide +kernel

private def box18976_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram9_left.bind (run row18976Orientation.signs 14 0x63212130321061842163613281402130321061842153814353414031))).map Grid.toRows)
private def box18976_10_gram10_run0 : Option (Grid 12) := box18976_10_gram10_run0Rows.map Grid.ofRows
private theorem box18976_10_gram10_run0_eq : (box18976_10_gram9_left.bind (run row18976Orientation.signs 14 0x63212130321061842163613281402130321061842153814353414031)) = box18976_10_gram10_run0 := by decide +kernel

private theorem box18976_10_gram10_run : box18976_10_gram9_left.bind (run row18976Orientation.signs 14 0x63212130321061842163613281402130321061842153814353414031) = box18976_10_gram10_run0 :=
  box18976_10_gram10_run0_eq

def box18976_10_gram10 : Tree 12 := .close 14 0x63212130321061842163613281402130321061842153814353414031
private theorem box18976_10_gram10_checked : box18976_10_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box18976_10_gram10_run (by decide +kernel)

private def box18976_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram9_right.bind (run row18976Orientation.signs 23 0x81638143613263212130431032106184816361324051502121502130321021538143534150414031502121303210))).map Grid.toRows)
private def box18976_10_gram11_run0 : Option (Grid 12) := box18976_10_gram11_run0Rows.map Grid.ofRows
private theorem box18976_10_gram11_run0_eq : (box18976_10_gram9_right.bind (run row18976Orientation.signs 23 0x81638143613263212130431032106184816361324051502121502130321021538143534150414031502121303210)) = box18976_10_gram11_run0 := by decide +kernel

private theorem box18976_10_gram11_run : box18976_10_gram9_right.bind (run row18976Orientation.signs 23 0x81638143613263212130431032106184816361324051502121502130321021538143534150414031502121303210) = box18976_10_gram11_run0 :=
  box18976_10_gram11_run0_eq

def box18976_10_gram11 : Tree 12 := .close 23 0x81638143613263212130431032106184816361324051502121502130321021538143534150414031502121303210
private theorem box18976_10_gram11_checked : box18976_10_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box18976_10_gram11_run (by decide +kernel)

def box18976_10_gram9 : Tree 12 := .split 5 0x21536120608464535341 3 4 (175808738449773) box18976_10_gram10 box18976_10_gram11
private theorem box18976_10_gram9_checked : box18976_10_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box18976_10_gram9_run box18976_10_gram9_left_eq box18976_10_gram9_right_eq box18976_10_gram10_checked box18976_10_gram11_checked

def box18976_10_gram5 : Tree 12 := .split 2 0x81404031 4 5 (72829797055200) box18976_10_gram6 box18976_10_gram9
private theorem box18976_10_gram5_checked : box18976_10_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_10_gram5_run box18976_10_gram5_left_eq box18976_10_gram5_right_eq box18976_10_gram6_checked box18976_10_gram9_checked

def box18976_10_gram1 : Tree 12 := .split 16 0x3210215365326032213032102153213032102153213032102153435121303210 3 4 (143765798784773) box18976_10_gram2 box18976_10_gram5
private theorem box18976_10_gram1_checked : box18976_10_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_10_gram1_run box18976_10_gram1_left_eq box18976_10_gram1_right_eq box18976_10_gram2_checked box18976_10_gram5_checked

private def box18976_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram0_right.bind (run row18976Orientation.signs 20 0x21303210215321303210425321532130321021532130321021532130321043852153425121303210))).map Grid.toRows)
private def box18976_10_gram12_run0 : Option (Grid 12) := box18976_10_gram12_run0Rows.map Grid.ofRows
private theorem box18976_10_gram12_run0_eq : (box18976_10_gram0_right.bind (run row18976Orientation.signs 20 0x21303210215321303210425321532130321021532130321021532130321043852153425121303210)) = box18976_10_gram12_run0 := by decide +kernel

private theorem box18976_10_gram12_run : box18976_10_gram0_right.bind (run row18976Orientation.signs 20 0x21303210215321303210425321532130321021532130321021532130321043852153425121303210) = box18976_10_gram12_run0 :=
  box18976_10_gram12_run0_eq

private def box18976_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram12_run0 0 0 3 4 (146705200383614) false).map Grid.toRows)
private def box18976_10_gram12_left : Option (Grid 12) := box18976_10_gram12_leftRows.map Grid.ofRows
private theorem box18976_10_gram12_left_eq : splitChild? row18976Orientation.signs box18976_10_gram12_run0 0 0 3 4 (146705200383614) false = box18976_10_gram12_left := by decide +kernel

private def box18976_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram12_run0 0 0 3 4 (146705200383614) true).map Grid.toRows)
private def box18976_10_gram12_right : Option (Grid 12) := box18976_10_gram12_rightRows.map Grid.ofRows
private theorem box18976_10_gram12_right_eq : splitChild? row18976Orientation.signs box18976_10_gram12_run0 0 0 3 4 (146705200383614) true = box18976_10_gram12_right := by decide +kernel

private def box18976_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram12_left.bind (run row18976Orientation.signs 10 0x6152653221303210645321536532534154838143))).map Grid.toRows)
private def box18976_10_gram13_run0 : Option (Grid 12) := box18976_10_gram13_run0Rows.map Grid.ofRows
private theorem box18976_10_gram13_run0_eq : (box18976_10_gram12_left.bind (run row18976Orientation.signs 10 0x6152653221303210645321536532534154838143)) = box18976_10_gram13_run0 := by decide +kernel

private theorem box18976_10_gram13_run : box18976_10_gram12_left.bind (run row18976Orientation.signs 10 0x6152653221303210645321536532534154838143) = box18976_10_gram13_run0 :=
  box18976_10_gram13_run0_eq

private def box18976_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram13_run0 0 0 4 5 (152767171936571) false).map Grid.toRows)
private def box18976_10_gram13_left : Option (Grid 12) := box18976_10_gram13_leftRows.map Grid.ofRows
private theorem box18976_10_gram13_left_eq : splitChild? row18976Orientation.signs box18976_10_gram13_run0 0 0 4 5 (152767171936571) false = box18976_10_gram13_left := by decide +kernel

private def box18976_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram13_run0 0 0 4 5 (152767171936571) true).map Grid.toRows)
private def box18976_10_gram13_right : Option (Grid 12) := box18976_10_gram13_rightRows.map Grid.ofRows
private theorem box18976_10_gram13_right_eq : splitChild? row18976Orientation.signs box18976_10_gram13_run0 0 0 4 5 (152767171936571) true = box18976_10_gram13_right := by decide +kernel

private def box18976_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram13_left.bind (run row18976Orientation.signs 21 0x6184b052613264315021213032106184b254425321536132643121303210618481542153613221303210))).map Grid.toRows)
private def box18976_10_gram14_run0 : Option (Grid 12) := box18976_10_gram14_run0Rows.map Grid.ofRows
private theorem box18976_10_gram14_run0_eq : (box18976_10_gram13_left.bind (run row18976Orientation.signs 21 0x6184b052613264315021213032106184b254425321536132643121303210618481542153613221303210)) = box18976_10_gram14_run0 := by decide +kernel

private theorem box18976_10_gram14_run : box18976_10_gram13_left.bind (run row18976Orientation.signs 21 0x6184b052613264315021213032106184b254425321536132643121303210618481542153613221303210) = box18976_10_gram14_run0 :=
  box18976_10_gram14_run0_eq

private def box18976_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram14_run0 0 0 3 4 (116131961518034) false).map Grid.toRows)
private def box18976_10_gram14_left : Option (Grid 12) := box18976_10_gram14_leftRows.map Grid.ofRows
private theorem box18976_10_gram14_left_eq : splitChild? row18976Orientation.signs box18976_10_gram14_run0 0 0 3 4 (116131961518034) false = box18976_10_gram14_left := by decide +kernel

private def box18976_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_10_gram14_run0 0 0 3 4 (116131961518034) true).map Grid.toRows)
private def box18976_10_gram14_right : Option (Grid 12) := box18976_10_gram14_rightRows.map Grid.ofRows
private theorem box18976_10_gram14_right_eq : splitChild? row18976Orientation.signs box18976_10_gram14_run0 0 0 3 4 (116131961518034) true = box18976_10_gram14_right := by decide +kernel

private def box18976_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram14_left.bind (run row18976Orientation.signs 32 0x63a9a3b79342a63293614231b3403240213063b8a3b792a6b685618493544263ba536453b643b042a63265328541b340b24032408143b043b042534142314031438542636453b34193415341))).map Grid.toRows)
private def box18976_10_gram15_run0 : Option (Grid 12) := box18976_10_gram15_run0Rows.map Grid.ofRows
private theorem box18976_10_gram15_run0_eq : (box18976_10_gram14_left.bind (run row18976Orientation.signs 32 0x63a9a3b79342a63293614231b3403240213063b8a3b792a6b685618493544263ba536453b643b042a63265328541b340b24032408143b043b042534142314031438542636453b34193415341)) = box18976_10_gram15_run0 := by decide +kernel

private def box18976_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram15_run0.bind (run row18976Orientation.signs 6 0x63a9a3b79342a63293614231))).map Grid.toRows)
private def box18976_10_gram15_run32 : Option (Grid 12) := box18976_10_gram15_run32Rows.map Grid.ofRows
private theorem box18976_10_gram15_run32_eq : (box18976_10_gram15_run0.bind (run row18976Orientation.signs 6 0x63a9a3b79342a63293614231)) = box18976_10_gram15_run32 := by decide +kernel

private theorem box18976_10_gram15_run : box18976_10_gram14_left.bind (run row18976Orientation.signs 38 0x63a9a3b79342a63293614231b3403240213063b8a3b792a6b685618493544263ba536453b643b042a63265328541b340b24032408143b043b042534142314031438542636453b34193415341) = box18976_10_gram15_run32 :=
  run_from_eq row18976Orientation.signs 32 6 0x63a9a3b79342a63293614231b3403240213063b8a3b792a6b685618493544263ba536453b643b042a63265328541b340b24032408143b043b042534142314031438542636453b34193415341 box18976_10_gram15_run0_eq (box18976_10_gram15_run32_eq)

def box18976_10_gram15 : Tree 12 := .close 38 0x63a9a3b79342a63293614231b3403240213063b8a3b792a6b685618493544263ba536453b643b042a63265328541b340b24032408143b043b042534142314031438542636453b34193415341
private theorem box18976_10_gram15_checked : box18976_10_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box18976_10_gram15_run (by decide +kernel)

private def box18976_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram14_right.bind (run row18976Orientation.signs 9 0x632121303210618421538143325153416431))).map Grid.toRows)
private def box18976_10_gram16_run0 : Option (Grid 12) := box18976_10_gram16_run0Rows.map Grid.ofRows
private theorem box18976_10_gram16_run0_eq : (box18976_10_gram14_right.bind (run row18976Orientation.signs 9 0x632121303210618421538143325153416431)) = box18976_10_gram16_run0 := by decide +kernel

private theorem box18976_10_gram16_run : box18976_10_gram14_right.bind (run row18976Orientation.signs 9 0x632121303210618421538143325153416431) = box18976_10_gram16_run0 :=
  box18976_10_gram16_run0_eq

def box18976_10_gram16 : Tree 12 := .close 9 0x632121303210618421538143325153416431
private theorem box18976_10_gram16_checked : box18976_10_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box18976_10_gram16_run (by decide +kernel)

def box18976_10_gram14 : Tree 12 := .split 21 0x6184b052613264315021213032106184b254425321536132643121303210618481542153613221303210 3 4 (116131961518034) box18976_10_gram15 box18976_10_gram16
private theorem box18976_10_gram14_checked : box18976_10_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box18976_10_gram14_run box18976_10_gram14_left_eq box18976_10_gram14_right_eq box18976_10_gram15_checked box18976_10_gram16_checked

private def box18976_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram13_right.bind (run row18976Orientation.signs 7 0x43212130321042b5438521535341))).map Grid.toRows)
private def box18976_10_gram17_run0 : Option (Grid 12) := box18976_10_gram17_run0Rows.map Grid.ofRows
private theorem box18976_10_gram17_run0_eq : (box18976_10_gram13_right.bind (run row18976Orientation.signs 7 0x43212130321042b5438521535341)) = box18976_10_gram17_run0 := by decide +kernel

private theorem box18976_10_gram17_run : box18976_10_gram13_right.bind (run row18976Orientation.signs 7 0x43212130321042b5438521535341) = box18976_10_gram17_run0 :=
  box18976_10_gram17_run0_eq

def box18976_10_gram17 : Tree 12 := .close 7 0x43212130321042b5438521535341
private theorem box18976_10_gram17_checked : box18976_10_gram17.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box18976_10_gram17_run (by decide +kernel)

def box18976_10_gram13 : Tree 12 := .split 10 0x6152653221303210645321536532534154838143 4 5 (152767171936571) box18976_10_gram14 box18976_10_gram17
private theorem box18976_10_gram13_checked : box18976_10_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box18976_10_gram13_run box18976_10_gram13_left_eq box18976_10_gram13_right_eq box18976_10_gram14_checked box18976_10_gram17_checked

private def box18976_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_10_gram12_right.bind (run row18976Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031))).map Grid.toRows)
private def box18976_10_gram18_run0 : Option (Grid 12) := box18976_10_gram18_run0Rows.map Grid.ofRows
private theorem box18976_10_gram18_run0_eq : (box18976_10_gram12_right.bind (run row18976Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031)) = box18976_10_gram18_run0 := by decide +kernel

private theorem box18976_10_gram18_run : box18976_10_gram12_right.bind (run row18976Orientation.signs 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031) = box18976_10_gram18_run0 :=
  box18976_10_gram18_run0_eq

def box18976_10_gram18 : Tree 12 := .close 28 0x4321213032104253215343525342543253414231213043103210425321535432405153414231502121303210425321535432534142314031
private theorem box18976_10_gram18_checked : box18976_10_gram18.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_10_gram18_run (by decide +kernel)

def box18976_10_gram12 : Tree 12 := .split 20 0x21303210215321303210425321532130321021532130321021532130321043852153425121303210 3 4 (146705200383614) box18976_10_gram13 box18976_10_gram18
private theorem box18976_10_gram12_checked : box18976_10_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_10_gram12_run box18976_10_gram12_left_eq box18976_10_gram12_right_eq box18976_10_gram13_checked box18976_10_gram18_checked

def box18976_10_gram0 : Tree 12 := .split 4 0x215354b121303210 4 5 (117061413710058) box18976_10_gram1 box18976_10_gram12
private theorem box18976_10_gram0_checked : box18976_10_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_10_start = true :=
  Tree.checkToFrom_split_eq box18976_10_gram0_run box18976_10_gram0_left_eq box18976_10_gram0_right_eq box18976_10_gram1_checked box18976_10_gram12_checked

def box18976_10 : CoherenceTree 12 := .box box18976_10_gram0

theorem box18976_10_checked : box18976_10.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18976_10_gram0)
    box18976_10_start_eq box18976_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
