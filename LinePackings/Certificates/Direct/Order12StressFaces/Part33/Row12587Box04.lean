module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12587_4_start : Option (Grid 12) := box12587_4_startRows.map Grid.ofRows
private theorem box12587_4_start_eq : (some (angleStart row12587Pattern row12587Cuts (205265626766245, 205635062673177))) = box12587_4_start := by decide +kernel

private def box12587_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_start.bind (run row12587Orientation.signs 19 0x40313240439842a5a265b4939183984343989843814365a24031321043989843438121303210))).map Grid.toRows)
private def box12587_4_gram0_run0 : Option (Grid 12) := box12587_4_gram0_run0Rows.map Grid.ofRows
private theorem box12587_4_gram0_run0_eq : (box12587_4_start.bind (run row12587Orientation.signs 19 0x40313240439842a5a265b4939183984343989843814365a24031321043989843438121303210)) = box12587_4_gram0_run0 := by decide +kernel

private theorem box12587_4_gram0_run : box12587_4_start.bind (run row12587Orientation.signs 19 0x40313240439842a5a265b4939183984343989843814365a24031321043989843438121303210) = box12587_4_gram0_run0 :=
  box12587_4_gram0_run0_eq

private def box12587_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram0_run0 0 0 3 10 (-115716335466229) false).map Grid.toRows)
private def box12587_4_gram0_left : Option (Grid 12) := box12587_4_gram0_leftRows.map Grid.ofRows
private theorem box12587_4_gram0_left_eq : splitChild? row12587Orientation.signs box12587_4_gram0_run0 0 0 3 10 (-115716335466229) false = box12587_4_gram0_left := by decide +kernel

private def box12587_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram0_run0 0 0 3 10 (-115716335466229) true).map Grid.toRows)
private def box12587_4_gram0_right : Option (Grid 12) := box12587_4_gram0_rightRows.map Grid.ofRows
private theorem box12587_4_gram0_right_eq : splitChild? row12587Orientation.signs box12587_4_gram0_run0 0 0 3 10 (-115716335466229) true = box12587_4_gram0_right := by decide +kernel

private def box12587_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram0_left.bind (run row12587Orientation.signs 4 0x64a5659796baa943))).map Grid.toRows)
private def box12587_4_gram1_run0 : Option (Grid 12) := box12587_4_gram1_run0Rows.map Grid.ofRows
private theorem box12587_4_gram1_run0_eq : (box12587_4_gram0_left.bind (run row12587Orientation.signs 4 0x64a5659796baa943)) = box12587_4_gram1_run0 := by decide +kernel

private theorem box12587_4_gram1_run : box12587_4_gram0_left.bind (run row12587Orientation.signs 4 0x64a5659796baa943) = box12587_4_gram1_run0 :=
  box12587_4_gram1_run0_eq

private def box12587_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram1_run0 0 0 3 4 (64834261063085) false).map Grid.toRows)
private def box12587_4_gram1_left : Option (Grid 12) := box12587_4_gram1_leftRows.map Grid.ofRows
private theorem box12587_4_gram1_left_eq : splitChild? row12587Orientation.signs box12587_4_gram1_run0 0 0 3 4 (64834261063085) false = box12587_4_gram1_left := by decide +kernel

private def box12587_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram1_run0 0 0 3 4 (64834261063085) true).map Grid.toRows)
private def box12587_4_gram1_right : Option (Grid 12) := box12587_4_gram1_rightRows.map Grid.ofRows
private theorem box12587_4_gram1_right_eq : splitChild? row12587Orientation.signs box12587_4_gram1_run0 0 0 3 4 (64834261063085) true = box12587_4_gram1_right := by decide +kernel

private def box12587_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram1_left.bind (run row12587Orientation.signs 9 0x2130324064b9b49890849843814390414031))).map Grid.toRows)
private def box12587_4_gram2_run0 : Option (Grid 12) := box12587_4_gram2_run0Rows.map Grid.ofRows
private theorem box12587_4_gram2_run0_eq : (box12587_4_gram1_left.bind (run row12587Orientation.signs 9 0x2130324064b9b49890849843814390414031)) = box12587_4_gram2_run0 := by decide +kernel

private theorem box12587_4_gram2_run : box12587_4_gram1_left.bind (run row12587Orientation.signs 9 0x2130324064b9b49890849843814390414031) = box12587_4_gram2_run0 :=
  box12587_4_gram2_run0_eq

private def box12587_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram2_run0 0 0 3 10 (-160675699069703) false).map Grid.toRows)
private def box12587_4_gram2_left : Option (Grid 12) := box12587_4_gram2_leftRows.map Grid.ofRows
private theorem box12587_4_gram2_left_eq : splitChild? row12587Orientation.signs box12587_4_gram2_run0 0 0 3 10 (-160675699069703) false = box12587_4_gram2_left := by decide +kernel

private def box12587_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram2_run0 0 0 3 10 (-160675699069703) true).map Grid.toRows)
private def box12587_4_gram2_right : Option (Grid 12) := box12587_4_gram2_rightRows.map Grid.ofRows
private theorem box12587_4_gram2_right_eq : splitChild? row12587Orientation.signs box12587_4_gram2_run0 0 0 3 10 (-160675699069703) true = box12587_4_gram2_right := by decide +kernel

private def box12587_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram2_left.bind (run row12587Orientation.signs 5 0x6597817396ba87a3a943))).map Grid.toRows)
private def box12587_4_gram3_run0 : Option (Grid 12) := box12587_4_gram3_run0Rows.map Grid.ofRows
private theorem box12587_4_gram3_run0_eq : (box12587_4_gram2_left.bind (run row12587Orientation.signs 5 0x6597817396ba87a3a943)) = box12587_4_gram3_run0 := by decide +kernel

private theorem box12587_4_gram3_run : box12587_4_gram2_left.bind (run row12587Orientation.signs 5 0x6597817396ba87a3a943) = box12587_4_gram3_run0 :=
  box12587_4_gram3_run0_eq

private def box12587_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram3_run0 0 0 3 4 (41369600495497) false).map Grid.toRows)
private def box12587_4_gram3_left : Option (Grid 12) := box12587_4_gram3_leftRows.map Grid.ofRows
private theorem box12587_4_gram3_left_eq : splitChild? row12587Orientation.signs box12587_4_gram3_run0 0 0 3 4 (41369600495497) false = box12587_4_gram3_left := by decide +kernel

private def box12587_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram3_run0 0 0 3 4 (41369600495497) true).map Grid.toRows)
private def box12587_4_gram3_right : Option (Grid 12) := box12587_4_gram3_rightRows.map Grid.ofRows
private theorem box12587_4_gram3_right_eq : splitChild? row12587Orientation.signs box12587_4_gram3_run0 0 0 3 4 (41369600495497) true = box12587_4_gram3_right := by decide +kernel

private def box12587_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram3_left.bind (run row12587Orientation.signs 9 0x61527081324061a751947183914381434031))).map Grid.toRows)
private def box12587_4_gram4_run0 : Option (Grid 12) := box12587_4_gram4_run0Rows.map Grid.ofRows
private theorem box12587_4_gram4_run0_eq : (box12587_4_gram3_left.bind (run row12587Orientation.signs 9 0x61527081324061a751947183914381434031)) = box12587_4_gram4_run0 := by decide +kernel

private theorem box12587_4_gram4_run : box12587_4_gram3_left.bind (run row12587Orientation.signs 9 0x61527081324061a751947183914381434031) = box12587_4_gram4_run0 :=
  box12587_4_gram4_run0_eq

private def box12587_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram4_run0 0 0 3 10 (-183155380871440) false).map Grid.toRows)
private def box12587_4_gram4_left : Option (Grid 12) := box12587_4_gram4_leftRows.map Grid.ofRows
private theorem box12587_4_gram4_left_eq : splitChild? row12587Orientation.signs box12587_4_gram4_run0 0 0 3 10 (-183155380871440) false = box12587_4_gram4_left := by decide +kernel

private def box12587_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram4_run0 0 0 3 10 (-183155380871440) true).map Grid.toRows)
private def box12587_4_gram4_right : Option (Grid 12) := box12587_4_gram4_rightRows.map Grid.ofRows
private theorem box12587_4_gram4_right_eq : splitChild? row12587Orientation.signs box12587_4_gram4_run0 0 0 3 10 (-183155380871440) true = box12587_4_gram4_right := by decide +kernel

private def box12587_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram4_left.bind (run row12587Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12587_4_gram5_run0 : Option (Grid 12) := box12587_4_gram5_run0Rows.map Grid.ofRows
private theorem box12587_4_gram5_run0_eq : (box12587_4_gram4_left.bind (run row12587Orientation.signs 1 0xa031)) = box12587_4_gram5_run0 := by decide +kernel

private theorem box12587_4_gram5_run : box12587_4_gram4_left.bind (run row12587Orientation.signs 1 0xa031) = box12587_4_gram5_run0 :=
  box12587_4_gram5_run0_eq

def box12587_4_gram5 : Tree 12 := .close 1 0xa031
private theorem box12587_4_gram5_checked : box12587_4_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12587_4_gram5_run (by decide +kernel)

private def box12587_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram4_right.bind (run row12587Orientation.signs 12 0x6493964363a161a064306320605260a193a750a4a073a043))).map Grid.toRows)
private def box12587_4_gram6_run0 : Option (Grid 12) := box12587_4_gram6_run0Rows.map Grid.ofRows
private theorem box12587_4_gram6_run0_eq : (box12587_4_gram4_right.bind (run row12587Orientation.signs 12 0x6493964363a161a064306320605260a193a750a4a073a043)) = box12587_4_gram6_run0 := by decide +kernel

private theorem box12587_4_gram6_run : box12587_4_gram4_right.bind (run row12587Orientation.signs 12 0x6493964363a161a064306320605260a193a750a4a073a043) = box12587_4_gram6_run0 :=
  box12587_4_gram6_run0_eq

def box12587_4_gram6 : Tree 12 := .close 12 0x6493964363a161a064306320605260a193a750a4a073a043
private theorem box12587_4_gram6_checked : box12587_4_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12587_4_gram6_run (by decide +kernel)

def box12587_4_gram4 : Tree 12 := .split 9 0x61527081324061a751947183914381434031 3 10 (-183155380871440) box12587_4_gram5 box12587_4_gram6
private theorem box12587_4_gram4_checked : box12587_4_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box12587_4_gram4_run box12587_4_gram4_left_eq box12587_4_gram4_right_eq box12587_4_gram5_checked box12587_4_gram6_checked

private def box12587_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram3_right.bind (run row12587Orientation.signs 1 0xa043))).map Grid.toRows)
private def box12587_4_gram7_run0 : Option (Grid 12) := box12587_4_gram7_run0Rows.map Grid.ofRows
private theorem box12587_4_gram7_run0_eq : (box12587_4_gram3_right.bind (run row12587Orientation.signs 1 0xa043)) = box12587_4_gram7_run0 := by decide +kernel

private theorem box12587_4_gram7_run : box12587_4_gram3_right.bind (run row12587Orientation.signs 1 0xa043) = box12587_4_gram7_run0 :=
  box12587_4_gram7_run0_eq

def box12587_4_gram7 : Tree 12 := .close 1 0xa043
private theorem box12587_4_gram7_checked : box12587_4_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_4_gram7_run (by decide +kernel)

def box12587_4_gram3 : Tree 12 := .split 5 0x6597817396ba87a3a943 3 4 (41369600495497) box12587_4_gram4 box12587_4_gram7
private theorem box12587_4_gram3_checked : box12587_4_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12587_4_gram3_run box12587_4_gram3_left_eq box12587_4_gram3_right_eq box12587_4_gram4_checked box12587_4_gram7_checked

private def box12587_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram2_right.bind (run row12587Orientation.signs 4 0xa073708163a787a3))).map Grid.toRows)
private def box12587_4_gram8_run0 : Option (Grid 12) := box12587_4_gram8_run0Rows.map Grid.ofRows
private theorem box12587_4_gram8_run0_eq : (box12587_4_gram2_right.bind (run row12587Orientation.signs 4 0xa073708163a787a3)) = box12587_4_gram8_run0 := by decide +kernel

private theorem box12587_4_gram8_run : box12587_4_gram2_right.bind (run row12587Orientation.signs 4 0xa073708163a787a3) = box12587_4_gram8_run0 :=
  box12587_4_gram8_run0_eq

private def box12587_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram8_run0 0 0 3 4 (41369600495497) false).map Grid.toRows)
private def box12587_4_gram8_left : Option (Grid 12) := box12587_4_gram8_leftRows.map Grid.ofRows
private theorem box12587_4_gram8_left_eq : splitChild? row12587Orientation.signs box12587_4_gram8_run0 0 0 3 4 (41369600495497) false = box12587_4_gram8_left := by decide +kernel

private def box12587_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram8_run0 0 0 3 4 (41369600495497) true).map Grid.toRows)
private def box12587_4_gram8_right : Option (Grid 12) := box12587_4_gram8_rightRows.map Grid.ofRows
private theorem box12587_4_gram8_right_eq : splitChild? row12587Orientation.signs box12587_4_gram8_run0 0 0 3 4 (41369600495497) true = box12587_4_gram8_right := by decide +kernel

private def box12587_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram8_left.bind (run row12587Orientation.signs 8 0x213053627081324063a8984381434031))).map Grid.toRows)
private def box12587_4_gram9_run0 : Option (Grid 12) := box12587_4_gram9_run0Rows.map Grid.ofRows
private theorem box12587_4_gram9_run0_eq : (box12587_4_gram8_left.bind (run row12587Orientation.signs 8 0x213053627081324063a8984381434031)) = box12587_4_gram9_run0 := by decide +kernel

private theorem box12587_4_gram9_run : box12587_4_gram8_left.bind (run row12587Orientation.signs 8 0x213053627081324063a8984381434031) = box12587_4_gram9_run0 :=
  box12587_4_gram9_run0_eq

private def box12587_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram9_run0 0 0 3 10 (-138196017267966) false).map Grid.toRows)
private def box12587_4_gram9_left : Option (Grid 12) := box12587_4_gram9_leftRows.map Grid.ofRows
private theorem box12587_4_gram9_left_eq : splitChild? row12587Orientation.signs box12587_4_gram9_run0 0 0 3 10 (-138196017267966) false = box12587_4_gram9_left := by decide +kernel

private def box12587_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_4_gram9_run0 0 0 3 10 (-138196017267966) true).map Grid.toRows)
private def box12587_4_gram9_right : Option (Grid 12) := box12587_4_gram9_rightRows.map Grid.ofRows
private theorem box12587_4_gram9_right_eq : splitChild? row12587Orientation.signs box12587_4_gram9_run0 0 0 3 10 (-138196017267966) true = box12587_4_gram9_right := by decide +kernel

private def box12587_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram9_left.bind (run row12587Orientation.signs 32 0x306263526052324053a8659750a4a07342538543536296a13240612053a861a742a5a26585937093a983914390435362605263a853a885a793a786976597968750a487a3a073a943))).map Grid.toRows)
private def box12587_4_gram10_run0 : Option (Grid 12) := box12587_4_gram10_run0Rows.map Grid.ofRows
private theorem box12587_4_gram10_run0_eq : (box12587_4_gram9_left.bind (run row12587Orientation.signs 32 0x306263526052324053a8659750a4a07342538543536296a13240612053a861a742a5a26585937093a983914390435362605263a853a885a793a786976597968750a487a3a073a943)) = box12587_4_gram10_run0 := by decide +kernel

private def box12587_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram10_run0.bind (run row12587Orientation.signs 4 0x3062635260523240))).map Grid.toRows)
private def box12587_4_gram10_run32 : Option (Grid 12) := box12587_4_gram10_run32Rows.map Grid.ofRows
private theorem box12587_4_gram10_run32_eq : (box12587_4_gram10_run0.bind (run row12587Orientation.signs 4 0x3062635260523240)) = box12587_4_gram10_run32 := by decide +kernel

private theorem box12587_4_gram10_run : box12587_4_gram9_left.bind (run row12587Orientation.signs 36 0x306263526052324053a8659750a4a07342538543536296a13240612053a861a742a5a26585937093a983914390435362605263a853a885a793a786976597968750a487a3a073a943) = box12587_4_gram10_run32 :=
  run_from_eq row12587Orientation.signs 32 4 0x306263526052324053a8659750a4a07342538543536296a13240612053a861a742a5a26585937093a983914390435362605263a853a885a793a786976597968750a487a3a073a943 box12587_4_gram10_run0_eq (box12587_4_gram10_run32_eq)

def box12587_4_gram10 : Tree 12 := .close 36 0x306263526052324053a8659750a4a07342538543536296a13240612053a861a742a5a26585937093a983914390435362605263a853a885a793a786976597968750a487a3a073a943
private theorem box12587_4_gram10_checked : box12587_4_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12587_4_gram10_run (by decide +kernel)

private def box12587_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram9_right.bind (run row12587Orientation.signs 11 0x30626352605253a953a8659795a450a496a3a073a943))).map Grid.toRows)
private def box12587_4_gram11_run0 : Option (Grid 12) := box12587_4_gram11_run0Rows.map Grid.ofRows
private theorem box12587_4_gram11_run0_eq : (box12587_4_gram9_right.bind (run row12587Orientation.signs 11 0x30626352605253a953a8659795a450a496a3a073a943)) = box12587_4_gram11_run0 := by decide +kernel

private theorem box12587_4_gram11_run : box12587_4_gram9_right.bind (run row12587Orientation.signs 11 0x30626352605253a953a8659795a450a496a3a073a943) = box12587_4_gram11_run0 :=
  box12587_4_gram11_run0_eq

def box12587_4_gram11 : Tree 12 := .close 11 0x30626352605253a953a8659795a450a496a3a073a943
private theorem box12587_4_gram11_checked : box12587_4_gram11.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box12587_4_gram11_run (by decide +kernel)

def box12587_4_gram9 : Tree 12 := .split 8 0x213053627081324063a8984381434031 3 10 (-138196017267966) box12587_4_gram10 box12587_4_gram11
private theorem box12587_4_gram9_checked : box12587_4_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box12587_4_gram9_run box12587_4_gram9_left_eq box12587_4_gram9_right_eq box12587_4_gram10_checked box12587_4_gram11_checked

private def box12587_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram8_right.bind (run row12587Orientation.signs 24 0x907696a460a4708474839043605287a1403164a064204320421064b9b49860a450a4b493a94398438143a04150414031))).map Grid.toRows)
private def box12587_4_gram12_run0 : Option (Grid 12) := box12587_4_gram12_run0Rows.map Grid.ofRows
private theorem box12587_4_gram12_run0_eq : (box12587_4_gram8_right.bind (run row12587Orientation.signs 24 0x907696a460a4708474839043605287a1403164a064204320421064b9b49860a450a4b493a94398438143a04150414031)) = box12587_4_gram12_run0 := by decide +kernel

private theorem box12587_4_gram12_run : box12587_4_gram8_right.bind (run row12587Orientation.signs 24 0x907696a460a4708474839043605287a1403164a064204320421064b9b49860a450a4b493a94398438143a04150414031) = box12587_4_gram12_run0 :=
  box12587_4_gram12_run0_eq

def box12587_4_gram12 : Tree 12 := .close 24 0x907696a460a4708474839043605287a1403164a064204320421064b9b49860a450a4b493a94398438143a04150414031
private theorem box12587_4_gram12_checked : box12587_4_gram12.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box12587_4_gram12_run (by decide +kernel)

def box12587_4_gram8 : Tree 12 := .split 4 0xa073708163a787a3 3 4 (41369600495497) box12587_4_gram9 box12587_4_gram12
private theorem box12587_4_gram8_checked : box12587_4_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12587_4_gram8_run box12587_4_gram8_left_eq box12587_4_gram8_right_eq box12587_4_gram9_checked box12587_4_gram12_checked

def box12587_4_gram2 : Tree 12 := .split 9 0x2130324064b9b49890849843814390414031 3 10 (-160675699069703) box12587_4_gram3 box12587_4_gram8
private theorem box12587_4_gram2_checked : box12587_4_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_4_gram2_run box12587_4_gram2_left_eq box12587_4_gram2_right_eq box12587_4_gram3_checked box12587_4_gram8_checked

private def box12587_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram1_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_4_gram13_run0 : Option (Grid 12) := box12587_4_gram13_run0Rows.map Grid.ofRows
private theorem box12587_4_gram13_run0_eq : (box12587_4_gram1_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_4_gram13_run0 := by decide +kernel

private theorem box12587_4_gram13_run : box12587_4_gram1_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_4_gram13_run0 :=
  box12587_4_gram13_run0_eq

def box12587_4_gram13 : Tree 12 := .close 2 0x43204031
private theorem box12587_4_gram13_checked : box12587_4_gram13.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12587_4_gram13_run (by decide +kernel)

def box12587_4_gram1 : Tree 12 := .split 4 0x64a5659796baa943 3 4 (64834261063085) box12587_4_gram2 box12587_4_gram13
private theorem box12587_4_gram1_checked : box12587_4_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_4_gram1_run box12587_4_gram1_left_eq box12587_4_gram1_right_eq box12587_4_gram2_checked box12587_4_gram13_checked

private def box12587_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_4_gram0_right.bind (run row12587Orientation.signs 30 0xa39595a4a95495a3a95353626352324053a953a8439898a763a7a6976597a38642a5a26595a496a38573a953536263a863a753a76597968787a3a983))).map Grid.toRows)
private def box12587_4_gram14_run0 : Option (Grid 12) := box12587_4_gram14_run0Rows.map Grid.ofRows
private theorem box12587_4_gram14_run0_eq : (box12587_4_gram0_right.bind (run row12587Orientation.signs 30 0xa39595a4a95495a3a95353626352324053a953a8439898a763a7a6976597a38642a5a26595a496a38573a953536263a863a753a76597968787a3a983)) = box12587_4_gram14_run0 := by decide +kernel

private theorem box12587_4_gram14_run : box12587_4_gram0_right.bind (run row12587Orientation.signs 30 0xa39595a4a95495a3a95353626352324053a953a8439898a763a7a6976597a38642a5a26595a496a38573a953536263a863a753a76597968787a3a983) = box12587_4_gram14_run0 :=
  box12587_4_gram14_run0_eq

def box12587_4_gram14 : Tree 12 := .close 30 0xa39595a4a95495a3a95353626352324053a953a8439898a763a7a6976597a38642a5a26595a496a38573a953536263a863a753a76597968787a3a983
private theorem box12587_4_gram14_checked : box12587_4_gram14.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_4_gram14_run (by decide +kernel)

def box12587_4_gram0 : Tree 12 := .split 19 0x40313240439842a5a265b4939183984343989843814365a24031321043989843438121303210 3 10 (-115716335466229) box12587_4_gram1 box12587_4_gram14
private theorem box12587_4_gram0_checked : box12587_4_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_4_start = true :=
  Tree.checkToFrom_split_eq box12587_4_gram0_run box12587_4_gram0_left_eq box12587_4_gram0_right_eq box12587_4_gram1_checked box12587_4_gram14_checked

def box12587_4 : CoherenceTree 12 := .box box12587_4_gram0

theorem box12587_4_checked : box12587_4.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12587_4_gram0)
    box12587_4_start_eq box12587_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
