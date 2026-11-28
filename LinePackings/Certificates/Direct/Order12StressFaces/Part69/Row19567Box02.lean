module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19567_2_start : Option (Grid 12) := box19567_2_startRows.map Grid.ofRows
private theorem box19567_2_start_eq : (some (angleStart row19567Pattern row19567Cuts (204526754952379, 204896190859312))) = box19567_2_start := by decide +kernel

private def box19567_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_start.bind (run row19567Orientation.signs 7 0x215321303210a174215387b16351))).map Grid.toRows)
private def box19567_2_gram0_run0 : Option (Grid 12) := box19567_2_gram0_run0Rows.map Grid.ofRows
private theorem box19567_2_gram0_run0_eq : (box19567_2_start.bind (run row19567Orientation.signs 7 0x215321303210a174215387b16351)) = box19567_2_gram0_run0 := by decide +kernel

private theorem box19567_2_gram0_run : box19567_2_start.bind (run row19567Orientation.signs 7 0x215321303210a174215387b16351) = box19567_2_gram0_run0 :=
  box19567_2_gram0_run0_eq

private def box19567_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram0_run0 0 0 3 9 (110324860391599) false).map Grid.toRows)
private def box19567_2_gram0_left : Option (Grid 12) := box19567_2_gram0_leftRows.map Grid.ofRows
private theorem box19567_2_gram0_left_eq : splitChild? row19567Orientation.signs box19567_2_gram0_run0 0 0 3 9 (110324860391599) false = box19567_2_gram0_left := by decide +kernel

private def box19567_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram0_run0 0 0 3 9 (110324860391599) true).map Grid.toRows)
private def box19567_2_gram0_right : Option (Grid 12) := box19567_2_gram0_rightRows.map Grid.ofRows
private theorem box19567_2_gram0_right_eq : splitChild? row19567Orientation.signs box19567_2_gram0_run0 0 0 3 9 (110324860391599) true = box19567_2_gram0_right := by decide +kernel

private def box19567_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram0_left.bind (run row19567Orientation.signs 11 0xa2966394a294924343212130321043a9215321303210))).map Grid.toRows)
private def box19567_2_gram1_run0 : Option (Grid 12) := box19567_2_gram1_run0Rows.map Grid.ofRows
private theorem box19567_2_gram1_run0_eq : (box19567_2_gram0_left.bind (run row19567Orientation.signs 11 0xa2966394a294924343212130321043a9215321303210)) = box19567_2_gram1_run0 := by decide +kernel

private theorem box19567_2_gram1_run : box19567_2_gram0_left.bind (run row19567Orientation.signs 11 0xa2966394a294924343212130321043a9215321303210) = box19567_2_gram1_run0 :=
  box19567_2_gram1_run0_eq

private def box19567_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram1_run0 0 0 3 4 (73842631610506) false).map Grid.toRows)
private def box19567_2_gram1_left : Option (Grid 12) := box19567_2_gram1_leftRows.map Grid.ofRows
private theorem box19567_2_gram1_left_eq : splitChild? row19567Orientation.signs box19567_2_gram1_run0 0 0 3 4 (73842631610506) false = box19567_2_gram1_left := by decide +kernel

private def box19567_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram1_run0 0 0 3 4 (73842631610506) true).map Grid.toRows)
private def box19567_2_gram1_right : Option (Grid 12) := box19567_2_gram1_rightRows.map Grid.ofRows
private theorem box19567_2_gram1_right_eq : splitChild? row19567Orientation.signs box19567_2_gram1_run0 0 0 3 4 (73842631610506) true = box19567_2_gram1_right := by decide +kernel

private def box19567_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram1_left.bind (run row19567Orientation.signs 19 0x60526532536160516531503150212130321061532153536253612130639493a2a34265323240))).map Grid.toRows)
private def box19567_2_gram2_run0 : Option (Grid 12) := box19567_2_gram2_run0Rows.map Grid.ofRows
private theorem box19567_2_gram2_run0_eq : (box19567_2_gram1_left.bind (run row19567Orientation.signs 19 0x60526532536160516531503150212130321061532153536253612130639493a2a34265323240)) = box19567_2_gram2_run0 := by decide +kernel

private theorem box19567_2_gram2_run : box19567_2_gram1_left.bind (run row19567Orientation.signs 19 0x60526532536160516531503150212130321061532153536253612130639493a2a34265323240) = box19567_2_gram2_run0 :=
  box19567_2_gram2_run0_eq

def box19567_2_gram2 : Tree 12 := .close 19 0x60526532536160516531503150212130321061532153536253612130639493a2a34265323240
private theorem box19567_2_gram2_checked : box19567_2_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_2_gram2_run (by decide +kernel)

private def box19567_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243))).map Grid.toRows)
private def box19567_2_gram3_run0 : Option (Grid 12) := box19567_2_gram3_run0Rows.map Grid.ofRows
private theorem box19567_2_gram3_run0_eq : (box19567_2_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243)) = box19567_2_gram3_run0 := by decide +kernel

private theorem box19567_2_gram3_run : box19567_2_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243) = box19567_2_gram3_run0 :=
  box19567_2_gram3_run0_eq

def box19567_2_gram3 : Tree 12 := .close 5 0x312032a9a296a3949243
private theorem box19567_2_gram3_checked : box19567_2_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_2_gram3_run (by decide +kernel)

def box19567_2_gram1 : Tree 12 := .split 11 0xa2966394a294924343212130321043a9215321303210 3 4 (73842631610506) box19567_2_gram2 box19567_2_gram3
private theorem box19567_2_gram1_checked : box19567_2_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_2_gram1_run box19567_2_gram1_left_eq box19567_2_gram1_right_eq box19567_2_gram2_checked box19567_2_gram3_checked

private def box19567_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram0_right.bind (run row19567Orientation.signs 12 0x213032102153502121303210215321303210215321303210))).map Grid.toRows)
private def box19567_2_gram4_run0 : Option (Grid 12) := box19567_2_gram4_run0Rows.map Grid.ofRows
private theorem box19567_2_gram4_run0_eq : (box19567_2_gram0_right.bind (run row19567Orientation.signs 12 0x213032102153502121303210215321303210215321303210)) = box19567_2_gram4_run0 := by decide +kernel

private theorem box19567_2_gram4_run : box19567_2_gram0_right.bind (run row19567Orientation.signs 12 0x213032102153502121303210215321303210215321303210) = box19567_2_gram4_run0 :=
  box19567_2_gram4_run0_eq

private def box19567_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram4_run0 0 0 3 4 (112690954108126) false).map Grid.toRows)
private def box19567_2_gram4_left : Option (Grid 12) := box19567_2_gram4_leftRows.map Grid.ofRows
private theorem box19567_2_gram4_left_eq : splitChild? row19567Orientation.signs box19567_2_gram4_run0 0 0 3 4 (112690954108126) false = box19567_2_gram4_left := by decide +kernel

private def box19567_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram4_run0 0 0 3 4 (112690954108126) true).map Grid.toRows)
private def box19567_2_gram4_right : Option (Grid 12) := box19567_2_gram4_rightRows.map Grid.ofRows
private theorem box19567_2_gram4_right_eq : splitChild? row19567Orientation.signs box19567_2_gram4_run0 0 0 3 4 (112690954108126) true = box19567_2_gram4_right := by decide +kernel

private theorem box19567_2_gram5_run : box19567_2_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_2_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_2_gram4_left

private def box19567_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram4_left 0 0 3 9 (157610525625455) false).map Grid.toRows)
private def box19567_2_gram5_left : Option (Grid 12) := box19567_2_gram5_leftRows.map Grid.ofRows
private theorem box19567_2_gram5_left_eq : splitChild? row19567Orientation.signs box19567_2_gram4_left 0 0 3 9 (157610525625455) false = box19567_2_gram5_left := by decide +kernel

private def box19567_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram4_left 0 0 3 9 (157610525625455) true).map Grid.toRows)
private def box19567_2_gram5_right : Option (Grid 12) := box19567_2_gram5_rightRows.map Grid.ofRows
private theorem box19567_2_gram5_right_eq : splitChild? row19567Orientation.signs box19567_2_gram4_left 0 0 3 9 (157610525625455) true = box19567_2_gram5_right := by decide +kernel

private def box19567_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram5_left.bind (run row19567Orientation.signs 8 0xa062605165326394a294819392439031))).map Grid.toRows)
private def box19567_2_gram6_run0 : Option (Grid 12) := box19567_2_gram6_run0Rows.map Grid.ofRows
private theorem box19567_2_gram6_run0_eq : (box19567_2_gram5_left.bind (run row19567Orientation.signs 8 0xa062605165326394a294819392439031)) = box19567_2_gram6_run0 := by decide +kernel

private theorem box19567_2_gram6_run : box19567_2_gram5_left.bind (run row19567Orientation.signs 8 0xa062605165326394a294819392439031) = box19567_2_gram6_run0 :=
  box19567_2_gram6_run0_eq

private def box19567_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram6_run0 0 0 3 4 (66588335732533) false).map Grid.toRows)
private def box19567_2_gram6_left : Option (Grid 12) := box19567_2_gram6_leftRows.map Grid.ofRows
private theorem box19567_2_gram6_left_eq : splitChild? row19567Orientation.signs box19567_2_gram6_run0 0 0 3 4 (66588335732533) false = box19567_2_gram6_left := by decide +kernel

private def box19567_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram6_run0 0 0 3 4 (66588335732533) true).map Grid.toRows)
private def box19567_2_gram6_right : Option (Grid 12) := box19567_2_gram6_rightRows.map Grid.ofRows
private theorem box19567_2_gram6_right_eq : splitChild? row19567Orientation.signs box19567_2_gram6_run0 0 0 3 4 (66588335732533) true = box19567_2_gram6_right := by decide +kernel

private def box19567_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram6_left.bind (run row19567Orientation.signs 16 0xa64161a991a7a19797649783876197a674a676a176a474a18694a19484939143))).map Grid.toRows)
private def box19567_2_gram7_run0 : Option (Grid 12) := box19567_2_gram7_run0Rows.map Grid.ofRows
private theorem box19567_2_gram7_run0_eq : (box19567_2_gram6_left.bind (run row19567Orientation.signs 16 0xa64161a991a7a19797649783876197a674a676a176a474a18694a19484939143)) = box19567_2_gram7_run0 := by decide +kernel

private theorem box19567_2_gram7_run : box19567_2_gram6_left.bind (run row19567Orientation.signs 16 0xa64161a991a7a19797649783876197a674a676a176a474a18694a19484939143) = box19567_2_gram7_run0 :=
  box19567_2_gram7_run0_eq

def box19567_2_gram7 : Tree 12 := .close 16 0xa64161a991a7a19797649783876197a674a676a176a474a18694a19484939143
private theorem box19567_2_gram7_checked : box19567_2_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box19567_2_gram7_run (by decide +kernel)

private def box19567_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram6_right.bind (run row19567Orientation.signs 32 0x763276a17261637072407630723070a990a890a697a476a49783a873a07374a287317430723070a960949783814370818731a8908490814390628490a894609490626052a342a142a042502184902130a296609472532153924353629062605250213240a3946394a09460949243904340313240))).map Grid.toRows)
private def box19567_2_gram8_run0 : Option (Grid 12) := box19567_2_gram8_run0Rows.map Grid.ofRows
private theorem box19567_2_gram8_run0_eq : (box19567_2_gram6_right.bind (run row19567Orientation.signs 32 0x763276a17261637072407630723070a990a890a697a476a49783a873a07374a287317430723070a960949783814370818731a8908490814390628490a894609490626052a342a142a042502184902130a296609472532153924353629062605250213240a3946394a09460949243904340313240)) = box19567_2_gram8_run0 := by decide +kernel

private def box19567_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram8_run0.bind (run row19567Orientation.signs 26 0x763276a17261637072407630723070a990a890a697a476a49783a873a07374a287317430723070a960949783814370818731a890))).map Grid.toRows)
private def box19567_2_gram8_run32 : Option (Grid 12) := box19567_2_gram8_run32Rows.map Grid.ofRows
private theorem box19567_2_gram8_run32_eq : (box19567_2_gram8_run0.bind (run row19567Orientation.signs 26 0x763276a17261637072407630723070a990a890a697a476a49783a873a07374a287317430723070a960949783814370818731a890)) = box19567_2_gram8_run32 := by decide +kernel

private theorem box19567_2_gram8_run : box19567_2_gram6_right.bind (run row19567Orientation.signs 58 0x763276a17261637072407630723070a990a890a697a476a49783a873a07374a287317430723070a960949783814370818731a8908490814390628490a894609490626052a342a142a042502184902130a296609472532153924353629062605250213240a3946394a09460949243904340313240) = box19567_2_gram8_run32 :=
  run_from_eq row19567Orientation.signs 32 26 0x763276a17261637072407630723070a990a890a697a476a49783a873a07374a287317430723070a960949783814370818731a8908490814390628490a894609490626052a342a142a042502184902130a296609472532153924353629062605250213240a3946394a09460949243904340313240 box19567_2_gram8_run0_eq (box19567_2_gram8_run32_eq)

def box19567_2_gram8 : Tree 12 := .close 58 0x763276a17261637072407630723070a990a890a697a476a49783a873a07374a287317430723070a960949783814370818731a8908490814390628490a894609490626052a342a142a042502184902130a296609472532153924353629062605250213240a3946394a09460949243904340313240
private theorem box19567_2_gram8_checked : box19567_2_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box19567_2_gram8_run (by decide +kernel)

def box19567_2_gram6 : Tree 12 := .split 8 0xa062605165326394a294819392439031 3 4 (66588335732533) box19567_2_gram7 box19567_2_gram8
private theorem box19567_2_gram6_checked : box19567_2_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_2_gram6_run box19567_2_gram6_left_eq box19567_2_gram6_right_eq box19567_2_gram7_checked box19567_2_gram8_checked

private def box19567_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram5_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_2_gram9_run0 : Option (Grid 12) := box19567_2_gram9_run0Rows.map Grid.ofRows
private theorem box19567_2_gram9_run0_eq : (box19567_2_gram5_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_2_gram9_run0 := by decide +kernel

private theorem box19567_2_gram9_run : box19567_2_gram5_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_2_gram9_run0 :=
  box19567_2_gram9_run0_eq

private def box19567_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram9_run0 0 0 3 4 (66588335732533) false).map Grid.toRows)
private def box19567_2_gram9_left : Option (Grid 12) := box19567_2_gram9_leftRows.map Grid.ofRows
private theorem box19567_2_gram9_left_eq : splitChild? row19567Orientation.signs box19567_2_gram9_run0 0 0 3 4 (66588335732533) false = box19567_2_gram9_left := by decide +kernel

private def box19567_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram9_run0 0 0 3 4 (66588335732533) true).map Grid.toRows)
private def box19567_2_gram9_right : Option (Grid 12) := box19567_2_gram9_rightRows.map Grid.ofRows
private theorem box19567_2_gram9_right_eq : splitChild? row19567Orientation.signs box19567_2_gram9_run0 0 0 3 4 (66588335732533) true = box19567_2_gram9_right := by decide +kernel

private def box19567_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram9_left.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a16394a1946194914381436341))).map Grid.toRows)
private def box19567_2_gram10_run0 : Option (Grid 12) := box19567_2_gram10_run0Rows.map Grid.ofRows
private theorem box19567_2_gram10_run0_eq : (box19567_2_gram9_left.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a16394a1946194914381436341)) = box19567_2_gram10_run0 := by decide +kernel

private theorem box19567_2_gram10_run : box19567_2_gram9_left.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a16394a1946194914381436341) = box19567_2_gram10_run0 :=
  box19567_2_gram10_run0_eq

def box19567_2_gram10 : Tree 12 := .close 14 0xa197978397a187619764976376a174a16394a1946194914381436341
private theorem box19567_2_gram10_checked : box19567_2_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box19567_2_gram10_run (by decide +kernel)

private def box19567_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram9_right.bind (run row19567Orientation.signs 25 0x41a991a7a19797649783748376a1876174a6a194916476a191a4a1646152653263212130324086946394a194849391434031))).map Grid.toRows)
private def box19567_2_gram11_run0 : Option (Grid 12) := box19567_2_gram11_run0Rows.map Grid.ofRows
private theorem box19567_2_gram11_run0_eq : (box19567_2_gram9_right.bind (run row19567Orientation.signs 25 0x41a991a7a19797649783748376a1876174a6a194916476a191a4a1646152653263212130324086946394a194849391434031)) = box19567_2_gram11_run0 := by decide +kernel

private theorem box19567_2_gram11_run : box19567_2_gram9_right.bind (run row19567Orientation.signs 25 0x41a991a7a19797649783748376a1876174a6a194916476a191a4a1646152653263212130324086946394a194849391434031) = box19567_2_gram11_run0 :=
  box19567_2_gram11_run0_eq

def box19567_2_gram11 : Tree 12 := .close 25 0x41a991a7a19797649783748376a1876174a6a194916476a191a4a1646152653263212130324086946394a194849391434031
private theorem box19567_2_gram11_checked : box19567_2_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box19567_2_gram11_run (by decide +kernel)

def box19567_2_gram9 : Tree 12 := .split 2 0x81939143 3 4 (66588335732533) box19567_2_gram10 box19567_2_gram11
private theorem box19567_2_gram9_checked : box19567_2_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_2_gram9_run box19567_2_gram9_left_eq box19567_2_gram9_right_eq box19567_2_gram10_checked box19567_2_gram11_checked

def box19567_2_gram5 : Tree 12 := .split 0 0x0 3 9 (157610525625455) box19567_2_gram6 box19567_2_gram9
private theorem box19567_2_gram5_checked : box19567_2_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_2_gram5_run box19567_2_gram5_left_eq box19567_2_gram5_right_eq box19567_2_gram6_checked box19567_2_gram9_checked

private def box19567_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram4_right.bind (run row19567Orientation.signs 1 0x4231))).map Grid.toRows)
private def box19567_2_gram12_run0 : Option (Grid 12) := box19567_2_gram12_run0Rows.map Grid.ofRows
private theorem box19567_2_gram12_run0_eq : (box19567_2_gram4_right.bind (run row19567Orientation.signs 1 0x4231)) = box19567_2_gram12_run0 := by decide +kernel

private theorem box19567_2_gram12_run : box19567_2_gram4_right.bind (run row19567Orientation.signs 1 0x4231) = box19567_2_gram12_run0 :=
  box19567_2_gram12_run0_eq

private def box19567_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram12_run0 0 0 3 9 (157610525625455) false).map Grid.toRows)
private def box19567_2_gram12_left : Option (Grid 12) := box19567_2_gram12_leftRows.map Grid.ofRows
private theorem box19567_2_gram12_left_eq : splitChild? row19567Orientation.signs box19567_2_gram12_run0 0 0 3 9 (157610525625455) false = box19567_2_gram12_left := by decide +kernel

private def box19567_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram12_run0 0 0 3 9 (157610525625455) true).map Grid.toRows)
private def box19567_2_gram12_right : Option (Grid 12) := box19567_2_gram12_rightRows.map Grid.ofRows
private theorem box19567_2_gram12_right_eq : splitChild? row19567Orientation.signs box19567_2_gram12_run0 0 0 3 9 (157610525625455) true = box19567_2_gram12_right := by decide +kernel

private def box19567_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram12_left.bind (run row19567Orientation.signs 27 0x10a990a8a198a09891a4a894a09484938193a8739143904393a2a342a1429042a0329032324142314031432143a9a296a29492649243))).map Grid.toRows)
private def box19567_2_gram13_run0 : Option (Grid 12) := box19567_2_gram13_run0Rows.map Grid.ofRows
private theorem box19567_2_gram13_run0_eq : (box19567_2_gram12_left.bind (run row19567Orientation.signs 27 0x10a990a8a198a09891a4a894a09484938193a8739143904393a2a342a1429042a0329032324142314031432143a9a296a29492649243)) = box19567_2_gram13_run0 := by decide +kernel

private theorem box19567_2_gram13_run : box19567_2_gram12_left.bind (run row19567Orientation.signs 27 0x10a990a8a198a09891a4a894a09484938193a8739143904393a2a342a1429042a0329032324142314031432143a9a296a29492649243) = box19567_2_gram13_run0 :=
  box19567_2_gram13_run0_eq

def box19567_2_gram13 : Tree 12 := .close 27 0x10a990a8a198a09891a4a894a09484938193a8739143904393a2a342a1429042a0329032324142314031432143a9a296a29492649243
private theorem box19567_2_gram13_checked : box19567_2_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box19567_2_gram13_run (by decide +kernel)

private def box19567_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram12_right.bind (run row19567Orientation.signs 2 0x43a96394))).map Grid.toRows)
private def box19567_2_gram14_run0 : Option (Grid 12) := box19567_2_gram14_run0Rows.map Grid.ofRows
private theorem box19567_2_gram14_run0_eq : (box19567_2_gram12_right.bind (run row19567Orientation.signs 2 0x43a96394)) = box19567_2_gram14_run0 := by decide +kernel

private theorem box19567_2_gram14_run : box19567_2_gram12_right.bind (run row19567Orientation.signs 2 0x43a96394) = box19567_2_gram14_run0 :=
  box19567_2_gram14_run0_eq

private def box19567_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram14_run0 0 0 3 4 (158444126383676) false).map Grid.toRows)
private def box19567_2_gram14_left : Option (Grid 12) := box19567_2_gram14_leftRows.map Grid.ofRows
private theorem box19567_2_gram14_left_eq : splitChild? row19567Orientation.signs box19567_2_gram14_run0 0 0 3 4 (158444126383676) false = box19567_2_gram14_left := by decide +kernel

private def box19567_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_2_gram14_run0 0 0 3 4 (158444126383676) true).map Grid.toRows)
private def box19567_2_gram14_right : Option (Grid 12) := box19567_2_gram14_rightRows.map Grid.ofRows
private theorem box19567_2_gram14_right_eq : splitChild? row19567Orientation.signs box19567_2_gram14_run0 0 0 3 4 (158444126383676) true = box19567_2_gram14_right := by decide +kernel

private def box19567_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram14_left.bind (run row19567Orientation.signs 9 0x532050626042653232416041423140314321))).map Grid.toRows)
private def box19567_2_gram15_run0 : Option (Grid 12) := box19567_2_gram15_run0Rows.map Grid.ofRows
private theorem box19567_2_gram15_run0_eq : (box19567_2_gram14_left.bind (run row19567Orientation.signs 9 0x532050626042653232416041423140314321)) = box19567_2_gram15_run0 := by decide +kernel

private theorem box19567_2_gram15_run : box19567_2_gram14_left.bind (run row19567Orientation.signs 9 0x532050626042653232416041423140314321) = box19567_2_gram15_run0 :=
  box19567_2_gram15_run0_eq

def box19567_2_gram15 : Tree 12 := .close 9 0x532050626042653232416041423140314321
private theorem box19567_2_gram15_checked : box19567_2_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box19567_2_gram15_run (by decide +kernel)

private def box19567_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_2_gram14_right.bind (run row19567Orientation.signs 5 0x40323241423140314321))).map Grid.toRows)
private def box19567_2_gram16_run0 : Option (Grid 12) := box19567_2_gram16_run0Rows.map Grid.ofRows
private theorem box19567_2_gram16_run0_eq : (box19567_2_gram14_right.bind (run row19567Orientation.signs 5 0x40323241423140314321)) = box19567_2_gram16_run0 := by decide +kernel

private theorem box19567_2_gram16_run : box19567_2_gram14_right.bind (run row19567Orientation.signs 5 0x40323241423140314321) = box19567_2_gram16_run0 :=
  box19567_2_gram16_run0_eq

def box19567_2_gram16 : Tree 12 := .close 5 0x40323241423140314321
private theorem box19567_2_gram16_checked : box19567_2_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box19567_2_gram16_run (by decide +kernel)

def box19567_2_gram14 : Tree 12 := .split 2 0x43a96394 3 4 (158444126383676) box19567_2_gram15 box19567_2_gram16
private theorem box19567_2_gram14_checked : box19567_2_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box19567_2_gram14_run box19567_2_gram14_left_eq box19567_2_gram14_right_eq box19567_2_gram15_checked box19567_2_gram16_checked

def box19567_2_gram12 : Tree 12 := .split 1 0x4231 3 9 (157610525625455) box19567_2_gram13 box19567_2_gram14
private theorem box19567_2_gram12_checked : box19567_2_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_2_gram12_run box19567_2_gram12_left_eq box19567_2_gram12_right_eq box19567_2_gram13_checked box19567_2_gram14_checked

def box19567_2_gram4 : Tree 12 := .split 12 0x213032102153502121303210215321303210215321303210 3 4 (112690954108126) box19567_2_gram5 box19567_2_gram12
private theorem box19567_2_gram4_checked : box19567_2_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_2_gram4_run box19567_2_gram4_left_eq box19567_2_gram4_right_eq box19567_2_gram5_checked box19567_2_gram12_checked

def box19567_2_gram0 : Tree 12 := .split 7 0x215321303210a174215387b16351 3 9 (110324860391599) box19567_2_gram1 box19567_2_gram4
private theorem box19567_2_gram0_checked : box19567_2_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_2_start = true :=
  Tree.checkToFrom_split_eq box19567_2_gram0_run box19567_2_gram0_left_eq box19567_2_gram0_right_eq box19567_2_gram1_checked box19567_2_gram4_checked

def box19567_2 : CoherenceTree 12 := .box box19567_2_gram0

theorem box19567_2_checked : box19567_2.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19567_2_gram0)
    box19567_2_start_eq box19567_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
