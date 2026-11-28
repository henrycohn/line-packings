module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box19567_6_start : Option (Grid 12) := box19567_6_startRows.map Grid.ofRows
private theorem box19567_6_start_eq : (some (angleStart row19567Pattern row19567Cuts (206004498580110, 206373934487043))) = box19567_6_start := by decide +kernel

private def box19567_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_start.bind (run row19567Orientation.signs 11 0x2130321091a4a1742153213032102153ba7121303210))).map Grid.toRows)
private def box19567_6_gram0_run0 : Option (Grid 12) := box19567_6_gram0_run0Rows.map Grid.ofRows
private theorem box19567_6_gram0_run0_eq : (box19567_6_start.bind (run row19567Orientation.signs 11 0x2130321091a4a1742153213032102153ba7121303210)) = box19567_6_gram0_run0 := by decide +kernel

private theorem box19567_6_gram0_run : box19567_6_start.bind (run row19567Orientation.signs 11 0x2130321091a4a1742153213032102153ba7121303210) = box19567_6_gram0_run0 :=
  box19567_6_gram0_run0_eq

private def box19567_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram0_run0 0 0 3 9 (113219021286510) false).map Grid.toRows)
private def box19567_6_gram0_left : Option (Grid 12) := box19567_6_gram0_leftRows.map Grid.ofRows
private theorem box19567_6_gram0_left_eq : splitChild? row19567Orientation.signs box19567_6_gram0_run0 0 0 3 9 (113219021286510) false = box19567_6_gram0_left := by decide +kernel

private def box19567_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram0_run0 0 0 3 9 (113219021286510) true).map Grid.toRows)
private def box19567_6_gram0_right : Option (Grid 12) := box19567_6_gram0_rightRows.map Grid.ofRows
private theorem box19567_6_gram0_right_eq : splitChild? row19567Orientation.signs box19567_6_gram0_run0 0 0 3 9 (113219021286510) true = box19567_6_gram0_right := by decide +kernel

private def box19567_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram0_left.bind (run row19567Orientation.signs 22 0xa29692434321213032102153213032106531213032106394a2942153924343212130321043a9215321303210))).map Grid.toRows)
private def box19567_6_gram1_run0 : Option (Grid 12) := box19567_6_gram1_run0Rows.map Grid.ofRows
private theorem box19567_6_gram1_run0_eq : (box19567_6_gram0_left.bind (run row19567Orientation.signs 22 0xa29692434321213032102153213032106531213032106394a2942153924343212130321043a9215321303210)) = box19567_6_gram1_run0 := by decide +kernel

private theorem box19567_6_gram1_run : box19567_6_gram0_left.bind (run row19567Orientation.signs 22 0xa29692434321213032102153213032106531213032106394a2942153924343212130321043a9215321303210) = box19567_6_gram1_run0 :=
  box19567_6_gram1_run0_eq

private def box19567_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram1_run0 0 0 3 4 (82578295566365) false).map Grid.toRows)
private def box19567_6_gram1_left : Option (Grid 12) := box19567_6_gram1_leftRows.map Grid.ofRows
private theorem box19567_6_gram1_left_eq : splitChild? row19567Orientation.signs box19567_6_gram1_run0 0 0 3 4 (82578295566365) false = box19567_6_gram1_left := by decide +kernel

private def box19567_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram1_run0 0 0 3 4 (82578295566365) true).map Grid.toRows)
private def box19567_6_gram1_right : Option (Grid 12) := box19567_6_gram1_rightRows.map Grid.ofRows
private theorem box19567_6_gram1_right_eq : splitChild? row19567Orientation.signs box19567_6_gram1_run0 0 0 3 4 (82578295566365) true = box19567_6_gram1_right := by decide +kernel

private def box19567_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram1_left.bind (run row19567Orientation.signs 10 0x3120215353626532635132102153536253616394))).map Grid.toRows)
private def box19567_6_gram2_run0 : Option (Grid 12) := box19567_6_gram2_run0Rows.map Grid.ofRows
private theorem box19567_6_gram2_run0_eq : (box19567_6_gram1_left.bind (run row19567Orientation.signs 10 0x3120215353626532635132102153536253616394)) = box19567_6_gram2_run0 := by decide +kernel

private theorem box19567_6_gram2_run : box19567_6_gram1_left.bind (run row19567Orientation.signs 10 0x3120215353626532635132102153536253616394) = box19567_6_gram2_run0 :=
  box19567_6_gram2_run0_eq

def box19567_6_gram2 : Tree 12 := .close 10 0x3120215353626532635132102153536253616394
private theorem box19567_6_gram2_checked : box19567_6_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram2_run (by decide +kernel)

private def box19567_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram1_right.bind (run row19567Orientation.signs 7 0x312032a9a296a394924393a2a342))).map Grid.toRows)
private def box19567_6_gram3_run0 : Option (Grid 12) := box19567_6_gram3_run0Rows.map Grid.ofRows
private theorem box19567_6_gram3_run0_eq : (box19567_6_gram1_right.bind (run row19567Orientation.signs 7 0x312032a9a296a394924393a2a342)) = box19567_6_gram3_run0 := by decide +kernel

private theorem box19567_6_gram3_run : box19567_6_gram1_right.bind (run row19567Orientation.signs 7 0x312032a9a296a394924393a2a342) = box19567_6_gram3_run0 :=
  box19567_6_gram3_run0_eq

def box19567_6_gram3 : Tree 12 := .close 7 0x312032a9a296a394924393a2a342
private theorem box19567_6_gram3_checked : box19567_6_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_6_gram3_run (by decide +kernel)

def box19567_6_gram1 : Tree 12 := .split 22 0xa29692434321213032102153213032106531213032106394a2942153924343212130321043a9215321303210 3 4 (82578295566365) box19567_6_gram2 box19567_6_gram3
private theorem box19567_6_gram1_checked : box19567_6_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_6_gram1_run box19567_6_gram1_left_eq box19567_6_gram1_right_eq box19567_6_gram2_checked box19567_6_gram3_checked

private def box19567_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram0_right.bind (run row19567Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_6_gram4_run0 : Option (Grid 12) := box19567_6_gram4_run0Rows.map Grid.ofRows
private theorem box19567_6_gram4_run0_eq : (box19567_6_gram0_right.bind (run row19567Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box19567_6_gram4_run0 := by decide +kernel

private theorem box19567_6_gram4_run : box19567_6_gram0_right.bind (run row19567Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box19567_6_gram4_run0 :=
  box19567_6_gram4_run0_eq

private def box19567_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram4_run0 0 0 3 4 (115447380884958) false).map Grid.toRows)
private def box19567_6_gram4_left : Option (Grid 12) := box19567_6_gram4_leftRows.map Grid.ofRows
private theorem box19567_6_gram4_left_eq : splitChild? row19567Orientation.signs box19567_6_gram4_run0 0 0 3 4 (115447380884958) false = box19567_6_gram4_left := by decide +kernel

private def box19567_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram4_run0 0 0 3 4 (115447380884958) true).map Grid.toRows)
private def box19567_6_gram4_right : Option (Grid 12) := box19567_6_gram4_rightRows.map Grid.ofRows
private theorem box19567_6_gram4_right_eq : splitChild? row19567Orientation.signs box19567_6_gram4_run0 0 0 3 4 (115447380884958) true = box19567_6_gram4_right := by decide +kernel

private theorem box19567_6_gram5_run : box19567_6_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_6_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_6_gram4_left

private def box19567_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram4_left 0 0 3 9 (159796477886776) false).map Grid.toRows)
private def box19567_6_gram5_left : Option (Grid 12) := box19567_6_gram5_leftRows.map Grid.ofRows
private theorem box19567_6_gram5_left_eq : splitChild? row19567Orientation.signs box19567_6_gram4_left 0 0 3 9 (159796477886776) false = box19567_6_gram5_left := by decide +kernel

private def box19567_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram4_left 0 0 3 9 (159796477886776) true).map Grid.toRows)
private def box19567_6_gram5_right : Option (Grid 12) := box19567_6_gram5_rightRows.map Grid.ofRows
private theorem box19567_6_gram5_right_eq : splitChild? row19567Orientation.signs box19567_6_gram4_left 0 0 3 9 (159796477886776) true = box19567_6_gram5_right := by decide +kernel

private def box19567_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram5_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_6_gram6_run0 : Option (Grid 12) := box19567_6_gram6_run0Rows.map Grid.ofRows
private theorem box19567_6_gram6_run0_eq : (box19567_6_gram5_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_6_gram6_run0 := by decide +kernel

private theorem box19567_6_gram6_run : box19567_6_gram5_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_6_gram6_run0 :=
  box19567_6_gram6_run0_eq

private def box19567_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram6_run0 0 0 3 4 (69984104083915) false).map Grid.toRows)
private def box19567_6_gram6_left : Option (Grid 12) := box19567_6_gram6_leftRows.map Grid.ofRows
private theorem box19567_6_gram6_left_eq : splitChild? row19567Orientation.signs box19567_6_gram6_run0 0 0 3 4 (69984104083915) false = box19567_6_gram6_left := by decide +kernel

private def box19567_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram6_run0 0 0 3 4 (69984104083915) true).map Grid.toRows)
private def box19567_6_gram6_right : Option (Grid 12) := box19567_6_gram6_rightRows.map Grid.ofRows
private theorem box19567_6_gram6_right_eq : splitChild? row19567Orientation.signs box19567_6_gram6_run0 0 0 3 4 (69984104083915) true = box19567_6_gram6_right := by decide +kernel

private theorem box19567_6_gram7_run : box19567_6_gram6_left.bind (run row19567Orientation.signs 0 0x0) = box19567_6_gram6_left :=
  run_from_zero row19567Orientation.signs 0 box19567_6_gram6_left

private def box19567_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram6_left 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box19567_6_gram7_left : Option (Grid 12) := box19567_6_gram7_leftRows.map Grid.ofRows
private theorem box19567_6_gram7_left_eq : splitChild? row19567Orientation.signs box19567_6_gram6_left 0 0 3 9 (136507749586643) false = box19567_6_gram7_left := by decide +kernel

private def box19567_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram6_left 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box19567_6_gram7_right : Option (Grid 12) := box19567_6_gram7_rightRows.map Grid.ofRows
private theorem box19567_6_gram7_right_eq : splitChild? row19567Orientation.signs box19567_6_gram6_left 0 0 3 9 (136507749586643) true = box19567_6_gram7_right := by decide +kernel

private def box19567_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram7_left.bind (run row19567Orientation.signs 20 0xa197917697a476a4976497837483876176a176a4748387b374a1b3a78694a394a194849381939143))).map Grid.toRows)
private def box19567_6_gram8_run0 : Option (Grid 12) := box19567_6_gram8_run0Rows.map Grid.ofRows
private theorem box19567_6_gram8_run0_eq : (box19567_6_gram7_left.bind (run row19567Orientation.signs 20 0xa197917697a476a4976497837483876176a176a4748387b374a1b3a78694a394a194849381939143)) = box19567_6_gram8_run0 := by decide +kernel

private theorem box19567_6_gram8_run : box19567_6_gram7_left.bind (run row19567Orientation.signs 20 0xa197917697a476a4976497837483876176a176a4748387b374a1b3a78694a394a194849381939143) = box19567_6_gram8_run0 :=
  box19567_6_gram8_run0_eq

def box19567_6_gram8 : Tree 12 := .close 20 0xa197917697a476a4976497837483876176a176a4748387b374a1b3a78694a394a194849381939143
private theorem box19567_6_gram8_checked : box19567_6_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram8_run (by decide +kernel)

private def box19567_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram7_right.bind (run row19567Orientation.signs 17 0x74a676949783748397a1876174a69764976376a174a186946394a194849381939143))).map Grid.toRows)
private def box19567_6_gram9_run0 : Option (Grid 12) := box19567_6_gram9_run0Rows.map Grid.ofRows
private theorem box19567_6_gram9_run0_eq : (box19567_6_gram7_right.bind (run row19567Orientation.signs 17 0x74a676949783748397a1876174a69764976376a174a186946394a194849381939143)) = box19567_6_gram9_run0 := by decide +kernel

private theorem box19567_6_gram9_run : box19567_6_gram7_right.bind (run row19567Orientation.signs 17 0x74a676949783748397a1876174a69764976376a174a186946394a194849381939143) = box19567_6_gram9_run0 :=
  box19567_6_gram9_run0_eq

def box19567_6_gram9 : Tree 12 := .close 17 0x74a676949783748397a1876174a69764976376a174a186946394a194849381939143
private theorem box19567_6_gram9_checked : box19567_6_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box19567_6_gram9_run (by decide +kernel)

def box19567_6_gram7 : Tree 12 := .split 0 0x0 3 9 (136507749586643) box19567_6_gram8 box19567_6_gram9
private theorem box19567_6_gram7_checked : box19567_6_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box19567_6_gram7_run box19567_6_gram7_left_eq box19567_6_gram7_right_eq box19567_6_gram8_checked box19567_6_gram9_checked

private def box19567_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram6_right.bind (run row19567Orientation.signs 27 0x9062a89460948490956290626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031))).map Grid.toRows)
private def box19567_6_gram10_run0 : Option (Grid 12) := box19567_6_gram10_run0Rows.map Grid.ofRows
private theorem box19567_6_gram10_run0_eq : (box19567_6_gram6_right.bind (run row19567Orientation.signs 27 0x9062a89460948490956290626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031)) = box19567_6_gram10_run0 := by decide +kernel

private theorem box19567_6_gram10_run : box19567_6_gram6_right.bind (run row19567Orientation.signs 27 0x9062a89460948490956290626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031) = box19567_6_gram10_run0 :=
  box19567_6_gram10_run0_eq

private def box19567_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram10_run0 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box19567_6_gram10_left : Option (Grid 12) := box19567_6_gram10_leftRows.map Grid.ofRows
private theorem box19567_6_gram10_left_eq : splitChild? row19567Orientation.signs box19567_6_gram10_run0 0 0 3 9 (136507749586643) false = box19567_6_gram10_left := by decide +kernel

private def box19567_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram10_run0 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box19567_6_gram10_right : Option (Grid 12) := box19567_6_gram10_rightRows.map Grid.ofRows
private theorem box19567_6_gram10_right_eq : splitChild? row19567Orientation.signs box19567_6_gram10_run0 0 0 3 9 (136507749586643) true = box19567_6_gram10_right := by decide +kernel

private def box19567_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram10_left.bind (run row19567Orientation.signs 32 0x763070a960a990a8a09890a6a09676a49783a873a07397538753854374a2536260525021a8908490743072302130321070a9549670a397839753725321538043956253629062a042536187318490a296a3946394a09460948193924391439043))).map Grid.toRows)
private def box19567_6_gram11_run0 : Option (Grid 12) := box19567_6_gram11_run0Rows.map Grid.ofRows
private theorem box19567_6_gram11_run0_eq : (box19567_6_gram10_left.bind (run row19567Orientation.signs 32 0x763070a960a990a8a09890a6a09676a49783a873a07397538753854374a2536260525021a8908490743072302130321070a9549670a397839753725321538043956253629062a042536187318490a296a3946394a09460948193924391439043)) = box19567_6_gram11_run0 := by decide +kernel

private def box19567_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram11_run0.bind (run row19567Orientation.signs 16 0x763070a960a990a8a09890a6a09676a49783a873a07397538753854374a25362))).map Grid.toRows)
private def box19567_6_gram11_run32 : Option (Grid 12) := box19567_6_gram11_run32Rows.map Grid.ofRows
private theorem box19567_6_gram11_run32_eq : (box19567_6_gram11_run0.bind (run row19567Orientation.signs 16 0x763070a960a990a8a09890a6a09676a49783a873a07397538753854374a25362)) = box19567_6_gram11_run32 := by decide +kernel

private theorem box19567_6_gram11_run : box19567_6_gram10_left.bind (run row19567Orientation.signs 48 0x763070a960a990a8a09890a6a09676a49783a873a07397538753854374a2536260525021a8908490743072302130321070a9549670a397839753725321538043956253629062a042536187318490a296a3946394a09460948193924391439043) = box19567_6_gram11_run32 :=
  run_from_eq row19567Orientation.signs 32 16 0x763070a960a990a8a09890a6a09676a49783a873a07397538753854374a2536260525021a8908490743072302130321070a9549670a397839753725321538043956253629062a042536187318490a296a3946394a09460948193924391439043 box19567_6_gram11_run0_eq (box19567_6_gram11_run32_eq)

def box19567_6_gram11 : Tree 12 := .close 48 0x763070a960a990a8a09890a6a09676a49783a873a07397538753854374a2536260525021a8908490743072302130321070a9549670a397839753725321538043956253629062a042536187318490a296a3946394a09460948193924391439043
private theorem box19567_6_gram11_checked : box19567_6_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram11_run (by decide +kernel)

private def box19567_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram10_right.bind (run row19567Orientation.signs 15 0x70a990a470a3a07370a9a3989783a87370818731a394819397539143a890))).map Grid.toRows)
private def box19567_6_gram12_run0 : Option (Grid 12) := box19567_6_gram12_run0Rows.map Grid.ofRows
private theorem box19567_6_gram12_run0_eq : (box19567_6_gram10_right.bind (run row19567Orientation.signs 15 0x70a990a470a3a07370a9a3989783a87370818731a394819397539143a890)) = box19567_6_gram12_run0 := by decide +kernel

private theorem box19567_6_gram12_run : box19567_6_gram10_right.bind (run row19567Orientation.signs 15 0x70a990a470a3a07370a9a3989783a87370818731a394819397539143a890) = box19567_6_gram12_run0 :=
  box19567_6_gram12_run0_eq

def box19567_6_gram12 : Tree 12 := .close 15 0x70a990a470a3a07370a9a3989783a87370818731a394819397539143a890
private theorem box19567_6_gram12_checked : box19567_6_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box19567_6_gram12_run (by decide +kernel)

def box19567_6_gram10 : Tree 12 := .split 27 0x9062a89460948490956290626052a04250212130a296a094609421539243906260526532502132406394a294609492439043a0414031 3 9 (136507749586643) box19567_6_gram11 box19567_6_gram12
private theorem box19567_6_gram10_checked : box19567_6_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box19567_6_gram10_run box19567_6_gram10_left_eq box19567_6_gram10_right_eq box19567_6_gram11_checked box19567_6_gram12_checked

def box19567_6_gram6 : Tree 12 := .split 1 0x9031 3 4 (69984104083915) box19567_6_gram7 box19567_6_gram10
private theorem box19567_6_gram6_checked : box19567_6_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_6_gram6_run box19567_6_gram6_left_eq box19567_6_gram6_right_eq box19567_6_gram7_checked box19567_6_gram10_checked

private def box19567_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram5_right.bind (run row19567Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box19567_6_gram13_run0 : Option (Grid 12) := box19567_6_gram13_run0Rows.map Grid.ofRows
private theorem box19567_6_gram13_run0_eq : (box19567_6_gram5_right.bind (run row19567Orientation.signs 2 0x81939031)) = box19567_6_gram13_run0 := by decide +kernel

private theorem box19567_6_gram13_run : box19567_6_gram5_right.bind (run row19567Orientation.signs 2 0x81939031) = box19567_6_gram13_run0 :=
  box19567_6_gram13_run0_eq

private def box19567_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram13_run0 0 0 3 4 (69984104083915) false).map Grid.toRows)
private def box19567_6_gram13_left : Option (Grid 12) := box19567_6_gram13_leftRows.map Grid.ofRows
private theorem box19567_6_gram13_left_eq : splitChild? row19567Orientation.signs box19567_6_gram13_run0 0 0 3 4 (69984104083915) false = box19567_6_gram13_left := by decide +kernel

private def box19567_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram13_run0 0 0 3 4 (69984104083915) true).map Grid.toRows)
private def box19567_6_gram13_right : Option (Grid 12) := box19567_6_gram13_rightRows.map Grid.ofRows
private theorem box19567_6_gram13_right_eq : splitChild? row19567Orientation.signs box19567_6_gram13_run0 0 0 3 4 (69984104083915) true = box19567_6_gram13_right := by decide +kernel

private def box19567_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram13_left.bind (run row19567Orientation.signs 15 0xa197978397a1876186949764978376a174a18490a1946194914390438431))).map Grid.toRows)
private def box19567_6_gram14_run0 : Option (Grid 12) := box19567_6_gram14_run0Rows.map Grid.ofRows
private theorem box19567_6_gram14_run0_eq : (box19567_6_gram13_left.bind (run row19567Orientation.signs 15 0xa197978397a1876186949764978376a174a18490a1946194914390438431)) = box19567_6_gram14_run0 := by decide +kernel

private theorem box19567_6_gram14_run : box19567_6_gram13_left.bind (run row19567Orientation.signs 15 0xa197978397a1876186949764978376a174a18490a1946194914390438431) = box19567_6_gram14_run0 :=
  box19567_6_gram14_run0_eq

def box19567_6_gram14 : Tree 12 := .close 15 0xa197978397a1876186949764978376a174a18490a1946194914390438431
private theorem box19567_6_gram14_checked : box19567_6_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram14_run (by decide +kernel)

private def box19567_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram13_right.bind (run row19567Orientation.signs 4 0x5021213032404031))).map Grid.toRows)
private def box19567_6_gram15_run0 : Option (Grid 12) := box19567_6_gram15_run0Rows.map Grid.ofRows
private theorem box19567_6_gram15_run0_eq : (box19567_6_gram13_right.bind (run row19567Orientation.signs 4 0x5021213032404031)) = box19567_6_gram15_run0 := by decide +kernel

private theorem box19567_6_gram15_run : box19567_6_gram13_right.bind (run row19567Orientation.signs 4 0x5021213032404031) = box19567_6_gram15_run0 :=
  box19567_6_gram15_run0_eq

private def box19567_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram15_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box19567_6_gram15_left : Option (Grid 12) := box19567_6_gram15_leftRows.map Grid.ofRows
private theorem box19567_6_gram15_left_eq : splitChild? row19567Orientation.signs box19567_6_gram15_run0 0 0 3 9 (183085206186909) false = box19567_6_gram15_left := by decide +kernel

private def box19567_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram15_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box19567_6_gram15_right : Option (Grid 12) := box19567_6_gram15_rightRows.map Grid.ofRows
private theorem box19567_6_gram15_right_eq : splitChild? row19567Orientation.signs box19567_6_gram15_run0 0 0 3 9 (183085206186909) true = box19567_6_gram15_right := by decide +kernel

private def box19567_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram15_left.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_6_gram16_run0 : Option (Grid 12) := box19567_6_gram16_run0Rows.map Grid.ofRows
private theorem box19567_6_gram16_run0_eq : (box19567_6_gram15_left.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_6_gram16_run0 := by decide +kernel

private theorem box19567_6_gram16_run : box19567_6_gram15_left.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_6_gram16_run0 :=
  box19567_6_gram16_run0_eq

private def box19567_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram16_run0 0 0 3 4 (92715742484436) false).map Grid.toRows)
private def box19567_6_gram16_left : Option (Grid 12) := box19567_6_gram16_leftRows.map Grid.ofRows
private theorem box19567_6_gram16_left_eq : splitChild? row19567Orientation.signs box19567_6_gram16_run0 0 0 3 4 (92715742484436) false = box19567_6_gram16_left := by decide +kernel

private def box19567_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram16_run0 0 0 3 4 (92715742484436) true).map Grid.toRows)
private def box19567_6_gram16_right : Option (Grid 12) := box19567_6_gram16_rightRows.map Grid.ofRows
private theorem box19567_6_gram16_right_eq : splitChild? row19567Orientation.signs box19567_6_gram16_run0 0 0 3 4 (92715742484436) true = box19567_6_gram16_right := by decide +kernel

private def box19567_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram16_left.bind (run row19567Orientation.signs 22 0x817687b5876586947563854381436532543276a175618490324085106394a194619491438143904380434031))).map Grid.toRows)
private def box19567_6_gram17_run0 : Option (Grid 12) := box19567_6_gram17_run0Rows.map Grid.ofRows
private theorem box19567_6_gram17_run0_eq : (box19567_6_gram16_left.bind (run row19567Orientation.signs 22 0x817687b5876586947563854381436532543276a175618490324085106394a194619491438143904380434031)) = box19567_6_gram17_run0 := by decide +kernel

private theorem box19567_6_gram17_run : box19567_6_gram16_left.bind (run row19567Orientation.signs 22 0x817687b5876586947563854381436532543276a175618490324085106394a194619491438143904380434031) = box19567_6_gram17_run0 :=
  box19567_6_gram17_run0_eq

def box19567_6_gram17 : Tree 12 := .close 22 0x817687b5876586947563854381436532543276a175618490324085106394a194619491438143904380434031
private theorem box19567_6_gram17_checked : box19567_6_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram17_run (by decide +kernel)

private def box19567_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram16_right.bind (run row19567Orientation.signs 32 0xa09790a69765a0849764a0649783a8737563706395439562605260426532543276a176817081756187314231502132402130321076a48694a3946394a1946194a09460949264849374839243914381432143904342314031))).map Grid.toRows)
private def box19567_6_gram18_run0 : Option (Grid 12) := box19567_6_gram18_run0Rows.map Grid.ofRows
private theorem box19567_6_gram18_run0_eq : (box19567_6_gram16_right.bind (run row19567Orientation.signs 32 0xa09790a69765a0849764a0649783a8737563706395439562605260426532543276a176817081756187314231502132402130321076a48694a3946394a1946194a09460949264849374839243914381432143904342314031)) = box19567_6_gram18_run0 := by decide +kernel

private def box19567_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram18_run0.bind (run row19567Orientation.signs 12 0xa09790a69765a0849764a0649783a8737563706395439562))).map Grid.toRows)
private def box19567_6_gram18_run32 : Option (Grid 12) := box19567_6_gram18_run32Rows.map Grid.ofRows
private theorem box19567_6_gram18_run32_eq : (box19567_6_gram18_run0.bind (run row19567Orientation.signs 12 0xa09790a69765a0849764a0649783a8737563706395439562)) = box19567_6_gram18_run32 := by decide +kernel

private theorem box19567_6_gram18_run : box19567_6_gram16_right.bind (run row19567Orientation.signs 44 0xa09790a69765a0849764a0649783a8737563706395439562605260426532543276a176817081756187314231502132402130321076a48694a3946394a1946194a09460949264849374839243914381432143904342314031) = box19567_6_gram18_run32 :=
  run_from_eq row19567Orientation.signs 32 12 0xa09790a69765a0849764a0649783a8737563706395439562605260426532543276a176817081756187314231502132402130321076a48694a3946394a1946194a09460949264849374839243914381432143904342314031 box19567_6_gram18_run0_eq (box19567_6_gram18_run32_eq)

def box19567_6_gram18 : Tree 12 := .close 44 0xa09790a69765a0849764a0649783a8737563706395439562605260426532543276a176817081756187314231502132402130321076a48694a3946394a1946194a09460949264849374839243914381432143904342314031
private theorem box19567_6_gram18_checked : box19567_6_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box19567_6_gram18_run (by decide +kernel)

def box19567_6_gram16 : Tree 12 := .split 2 0xa8948493 3 4 (92715742484436) box19567_6_gram17 box19567_6_gram18
private theorem box19567_6_gram16_checked : box19567_6_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box19567_6_gram16_run box19567_6_gram16_left_eq box19567_6_gram16_right_eq box19567_6_gram17_checked box19567_6_gram18_checked

private def box19567_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram15_right.bind (run row19567Orientation.signs 1 0x8493))).map Grid.toRows)
private def box19567_6_gram19_run0 : Option (Grid 12) := box19567_6_gram19_run0Rows.map Grid.ofRows
private theorem box19567_6_gram19_run0_eq : (box19567_6_gram15_right.bind (run row19567Orientation.signs 1 0x8493)) = box19567_6_gram19_run0 := by decide +kernel

private theorem box19567_6_gram19_run : box19567_6_gram15_right.bind (run row19567Orientation.signs 1 0x8493) = box19567_6_gram19_run0 :=
  box19567_6_gram19_run0_eq

private def box19567_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram19_run0 0 0 3 4 (92715742484436) false).map Grid.toRows)
private def box19567_6_gram19_left : Option (Grid 12) := box19567_6_gram19_leftRows.map Grid.ofRows
private theorem box19567_6_gram19_left_eq : splitChild? row19567Orientation.signs box19567_6_gram19_run0 0 0 3 4 (92715742484436) false = box19567_6_gram19_left := by decide +kernel

private def box19567_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram19_run0 0 0 3 4 (92715742484436) true).map Grid.toRows)
private def box19567_6_gram19_right : Option (Grid 12) := box19567_6_gram19_rightRows.map Grid.ofRows
private theorem box19567_6_gram19_right_eq : splitChild? row19567Orientation.signs box19567_6_gram19_run0 0 0 3 4 (92715742484436) true = box19567_6_gram19_right := by decide +kernel

private def box19567_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram19_left.bind (run row19567Orientation.signs 28 0x7186817687b587658694756371638643854381436532543276a17561632184903240213085106394a1946194914381439043804340313240))).map Grid.toRows)
private def box19567_6_gram20_run0 : Option (Grid 12) := box19567_6_gram20_run0Rows.map Grid.ofRows
private theorem box19567_6_gram20_run0_eq : (box19567_6_gram19_left.bind (run row19567Orientation.signs 28 0x7186817687b587658694756371638643854381436532543276a17561632184903240213085106394a1946194914381439043804340313240)) = box19567_6_gram20_run0 := by decide +kernel

private theorem box19567_6_gram20_run : box19567_6_gram19_left.bind (run row19567Orientation.signs 28 0x7186817687b587658694756371638643854381436532543276a17561632184903240213085106394a1946194914381439043804340313240) = box19567_6_gram20_run0 :=
  box19567_6_gram20_run0_eq

def box19567_6_gram20 : Tree 12 := .close 28 0x7186817687b587658694756371638643854381436532543276a17561632184903240213085106394a1946194914381439043804340313240
private theorem box19567_6_gram20_checked : box19567_6_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram20_run (by decide +kernel)

private def box19567_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram19_right.bind (run row19567Orientation.signs 14 0x20644263634260426032423121303210639460942143904340313240))).map Grid.toRows)
private def box19567_6_gram21_run0 : Option (Grid 12) := box19567_6_gram21_run0Rows.map Grid.ofRows
private theorem box19567_6_gram21_run0_eq : (box19567_6_gram19_right.bind (run row19567Orientation.signs 14 0x20644263634260426032423121303210639460942143904340313240)) = box19567_6_gram21_run0 := by decide +kernel

private theorem box19567_6_gram21_run : box19567_6_gram19_right.bind (run row19567Orientation.signs 14 0x20644263634260426032423121303210639460942143904340313240) = box19567_6_gram21_run0 :=
  box19567_6_gram21_run0_eq

def box19567_6_gram21 : Tree 12 := .close 14 0x20644263634260426032423121303210639460942143904340313240
private theorem box19567_6_gram21_checked : box19567_6_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box19567_6_gram21_run (by decide +kernel)

def box19567_6_gram19 : Tree 12 := .split 1 0x8493 3 4 (92715742484436) box19567_6_gram20 box19567_6_gram21
private theorem box19567_6_gram19_checked : box19567_6_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box19567_6_gram19_run box19567_6_gram19_left_eq box19567_6_gram19_right_eq box19567_6_gram20_checked box19567_6_gram21_checked

def box19567_6_gram15 : Tree 12 := .split 4 0x5021213032404031 3 9 (183085206186909) box19567_6_gram16 box19567_6_gram19
private theorem box19567_6_gram15_checked : box19567_6_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box19567_6_gram15_run box19567_6_gram15_left_eq box19567_6_gram15_right_eq box19567_6_gram16_checked box19567_6_gram19_checked

def box19567_6_gram13 : Tree 12 := .split 2 0x81939031 3 4 (69984104083915) box19567_6_gram14 box19567_6_gram15
private theorem box19567_6_gram13_checked : box19567_6_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_6_gram13_run box19567_6_gram13_left_eq box19567_6_gram13_right_eq box19567_6_gram14_checked box19567_6_gram15_checked

def box19567_6_gram5 : Tree 12 := .split 0 0x0 3 9 (159796477886776) box19567_6_gram6 box19567_6_gram13
private theorem box19567_6_gram5_checked : box19567_6_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_6_gram5_run box19567_6_gram5_left_eq box19567_6_gram5_right_eq box19567_6_gram6_checked box19567_6_gram13_checked

private theorem box19567_6_gram22_run : box19567_6_gram4_right.bind (run row19567Orientation.signs 0 0x0) = box19567_6_gram4_right :=
  run_from_zero row19567Orientation.signs 0 box19567_6_gram4_right

private def box19567_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram4_right 0 0 3 9 (159796477886776) false).map Grid.toRows)
private def box19567_6_gram22_left : Option (Grid 12) := box19567_6_gram22_leftRows.map Grid.ofRows
private theorem box19567_6_gram22_left_eq : splitChild? row19567Orientation.signs box19567_6_gram4_right 0 0 3 9 (159796477886776) false = box19567_6_gram22_left := by decide +kernel

private def box19567_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram4_right 0 0 3 9 (159796477886776) true).map Grid.toRows)
private def box19567_6_gram22_right : Option (Grid 12) := box19567_6_gram22_rightRows.map Grid.ofRows
private theorem box19567_6_gram22_right_eq : splitChild? row19567Orientation.signs box19567_6_gram4_right 0 0 3 9 (159796477886776) true = box19567_6_gram22_right := by decide +kernel

private def box19567_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram22_left.bind (run row19567Orientation.signs 13 0x10535362634265323241423143215021213063942153324143a9))).map Grid.toRows)
private def box19567_6_gram23_run0 : Option (Grid 12) := box19567_6_gram23_run0Rows.map Grid.ofRows
private theorem box19567_6_gram23_run0_eq : (box19567_6_gram22_left.bind (run row19567Orientation.signs 13 0x10535362634265323241423143215021213063942153324143a9)) = box19567_6_gram23_run0 := by decide +kernel

private theorem box19567_6_gram23_run : box19567_6_gram22_left.bind (run row19567Orientation.signs 13 0x10535362634265323241423143215021213063942153324143a9) = box19567_6_gram23_run0 :=
  box19567_6_gram23_run0_eq

def box19567_6_gram23 : Tree 12 := .close 13 0x10535362634265323241423143215021213063942153324143a9
private theorem box19567_6_gram23_checked : box19567_6_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram23_run (by decide +kernel)

private theorem box19567_6_gram24_run : box19567_6_gram22_right.bind (run row19567Orientation.signs 0 0x0) = box19567_6_gram22_right :=
  run_from_zero row19567Orientation.signs 0 box19567_6_gram22_right

private def box19567_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram22_right 0 0 3 4 (157874524947834) false).map Grid.toRows)
private def box19567_6_gram24_left : Option (Grid 12) := box19567_6_gram24_leftRows.map Grid.ofRows
private theorem box19567_6_gram24_left_eq : splitChild? row19567Orientation.signs box19567_6_gram22_right 0 0 3 4 (157874524947834) false = box19567_6_gram24_left := by decide +kernel

private def box19567_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_6_gram22_right 0 0 3 4 (157874524947834) true).map Grid.toRows)
private def box19567_6_gram24_right : Option (Grid 12) := box19567_6_gram24_rightRows.map Grid.ofRows
private theorem box19567_6_gram24_right_eq : splitChild? row19567Orientation.signs box19567_6_gram22_right 0 0 3 4 (157874524947834) true = box19567_6_gram24_right := by decide +kernel

private def box19567_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram24_left.bind (run row19567Orientation.signs 12 0x604260323241423140314321213032106394214332414321))).map Grid.toRows)
private def box19567_6_gram25_run0 : Option (Grid 12) := box19567_6_gram25_run0Rows.map Grid.ofRows
private theorem box19567_6_gram25_run0_eq : (box19567_6_gram24_left.bind (run row19567Orientation.signs 12 0x604260323241423140314321213032106394214332414321)) = box19567_6_gram25_run0 := by decide +kernel

private theorem box19567_6_gram25_run : box19567_6_gram24_left.bind (run row19567Orientation.signs 12 0x604260323241423140314321213032106394214332414321) = box19567_6_gram25_run0 :=
  box19567_6_gram25_run0_eq

def box19567_6_gram25 : Tree 12 := .close 12 0x604260323241423140314321213032106394214332414321
private theorem box19567_6_gram25_checked : box19567_6_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_6_gram25_run (by decide +kernel)

private def box19567_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_6_gram24_right.bind (run row19567Orientation.signs 2 0x70434321))).map Grid.toRows)
private def box19567_6_gram26_run0 : Option (Grid 12) := box19567_6_gram26_run0Rows.map Grid.ofRows
private theorem box19567_6_gram26_run0_eq : (box19567_6_gram24_right.bind (run row19567Orientation.signs 2 0x70434321)) = box19567_6_gram26_run0 := by decide +kernel

private theorem box19567_6_gram26_run : box19567_6_gram24_right.bind (run row19567Orientation.signs 2 0x70434321) = box19567_6_gram26_run0 :=
  box19567_6_gram26_run0_eq

def box19567_6_gram26 : Tree 12 := .close 2 0x70434321
private theorem box19567_6_gram26_checked : box19567_6_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box19567_6_gram26_run (by decide +kernel)

def box19567_6_gram24 : Tree 12 := .split 0 0x0 3 4 (157874524947834) box19567_6_gram25 box19567_6_gram26
private theorem box19567_6_gram24_checked : box19567_6_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box19567_6_gram24_run box19567_6_gram24_left_eq box19567_6_gram24_right_eq box19567_6_gram25_checked box19567_6_gram26_checked

def box19567_6_gram22 : Tree 12 := .split 0 0x0 3 9 (159796477886776) box19567_6_gram23 box19567_6_gram24
private theorem box19567_6_gram22_checked : box19567_6_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_6_gram22_run box19567_6_gram22_left_eq box19567_6_gram22_right_eq box19567_6_gram23_checked box19567_6_gram24_checked

def box19567_6_gram4 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 3 4 (115447380884958) box19567_6_gram5 box19567_6_gram22
private theorem box19567_6_gram4_checked : box19567_6_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_6_gram4_run box19567_6_gram4_left_eq box19567_6_gram4_right_eq box19567_6_gram5_checked box19567_6_gram22_checked

def box19567_6_gram0 : Tree 12 := .split 11 0x2130321091a4a1742153213032102153ba7121303210 3 9 (113219021286510) box19567_6_gram1 box19567_6_gram4
private theorem box19567_6_gram0_checked : box19567_6_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_6_start = true :=
  Tree.checkToFrom_split_eq box19567_6_gram0_run box19567_6_gram0_left_eq box19567_6_gram0_right_eq box19567_6_gram1_checked box19567_6_gram4_checked

def box19567_6 : CoherenceTree 12 := .box box19567_6_gram0

theorem box19567_6_checked : box19567_6.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box19567_6_gram0)
    box19567_6_start_eq box19567_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
