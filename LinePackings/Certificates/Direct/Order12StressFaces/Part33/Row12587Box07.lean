module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12587_7_start : Option (Grid 12) := box12587_7_startRows.map Grid.ofRows
private theorem box12587_7_start_eq : (some (angleStart row12587Pattern row12587Cuts (206373934487043, 206743370393976))) = box12587_7_start := by decide +kernel

private def box12587_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_start.bind (run row12587Orientation.signs 16 0x3240439842a5b4939843403132104398a2655394b3849083984365a243812130))).map Grid.toRows)
private def box12587_7_gram0_run0 : Option (Grid 12) := box12587_7_gram0_run0Rows.map Grid.ofRows
private theorem box12587_7_gram0_run0_eq : (box12587_7_start.bind (run row12587Orientation.signs 16 0x3240439842a5b4939843403132104398a2655394b3849083984365a243812130)) = box12587_7_gram0_run0 := by decide +kernel

private theorem box12587_7_gram0_run : box12587_7_start.bind (run row12587Orientation.signs 16 0x3240439842a5b4939843403132104398a2655394b3849083984365a243812130) = box12587_7_gram0_run0 :=
  box12587_7_gram0_run0_eq

private def box12587_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram0_run0 0 0 3 10 (-119337200496868) false).map Grid.toRows)
private def box12587_7_gram0_left : Option (Grid 12) := box12587_7_gram0_leftRows.map Grid.ofRows
private theorem box12587_7_gram0_left_eq : splitChild? row12587Orientation.signs box12587_7_gram0_run0 0 0 3 10 (-119337200496868) false = box12587_7_gram0_left := by decide +kernel

private def box12587_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram0_run0 0 0 3 10 (-119337200496868) true).map Grid.toRows)
private def box12587_7_gram0_right : Option (Grid 12) := box12587_7_gram0_rightRows.map Grid.ofRows
private theorem box12587_7_gram0_right_eq : splitChild? row12587Orientation.signs box12587_7_gram0_run0 0 0 3 10 (-119337200496868) true = box12587_7_gram0_right := by decide +kernel

private def box12587_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram0_left.bind (run row12587Orientation.signs 6 0x64a542a5a265659796baa943))).map Grid.toRows)
private def box12587_7_gram1_run0 : Option (Grid 12) := box12587_7_gram1_run0Rows.map Grid.ofRows
private theorem box12587_7_gram1_run0_eq : (box12587_7_gram0_left.bind (run row12587Orientation.signs 6 0x64a542a5a265659796baa943)) = box12587_7_gram1_run0 := by decide +kernel

private theorem box12587_7_gram1_run : box12587_7_gram0_left.bind (run row12587Orientation.signs 6 0x64a542a5a265659796baa943) = box12587_7_gram1_run0 :=
  box12587_7_gram1_run0_eq

private def box12587_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram1_run0 0 0 3 10 (-163040285445422) false).map Grid.toRows)
private def box12587_7_gram1_left : Option (Grid 12) := box12587_7_gram1_leftRows.map Grid.ofRows
private theorem box12587_7_gram1_left_eq : splitChild? row12587Orientation.signs box12587_7_gram1_run0 0 0 3 10 (-163040285445422) false = box12587_7_gram1_left := by decide +kernel

private def box12587_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram1_run0 0 0 3 10 (-163040285445422) true).map Grid.toRows)
private def box12587_7_gram1_right : Option (Grid 12) := box12587_7_gram1_rightRows.map Grid.ofRows
private theorem box12587_7_gram1_right_eq : splitChild? row12587Orientation.signs box12587_7_gram1_run0 0 0 3 10 (-163040285445422) true = box12587_7_gram1_right := by decide +kernel

private def box12587_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram1_left.bind (run row12587Orientation.signs 7 0x42a5a2656597817396ba87a3a943))).map Grid.toRows)
private def box12587_7_gram2_run0 : Option (Grid 12) := box12587_7_gram2_run0Rows.map Grid.ofRows
private theorem box12587_7_gram2_run0_eq : (box12587_7_gram1_left.bind (run row12587Orientation.signs 7 0x42a5a2656597817396ba87a3a943)) = box12587_7_gram2_run0 := by decide +kernel

private theorem box12587_7_gram2_run : box12587_7_gram1_left.bind (run row12587Orientation.signs 7 0x42a5a2656597817396ba87a3a943) = box12587_7_gram2_run0 :=
  box12587_7_gram2_run0_eq

private def box12587_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram2_run0 0 0 3 4 (46419482913136) false).map Grid.toRows)
private def box12587_7_gram2_left : Option (Grid 12) := box12587_7_gram2_leftRows.map Grid.ofRows
private theorem box12587_7_gram2_left_eq : splitChild? row12587Orientation.signs box12587_7_gram2_run0 0 0 3 4 (46419482913136) false = box12587_7_gram2_left := by decide +kernel

private def box12587_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram2_run0 0 0 3 4 (46419482913136) true).map Grid.toRows)
private def box12587_7_gram2_right : Option (Grid 12) := box12587_7_gram2_rightRows.map Grid.ofRows
private theorem box12587_7_gram2_right_eq : splitChild? row12587Orientation.signs box12587_7_gram2_run0 0 0 3 4 (46419482913136) true = box12587_7_gram2_right := by decide +kernel

private def box12587_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram2_left.bind (run row12587Orientation.signs 13 0x615270812130324064b9b49861a7519471839843914381434031))).map Grid.toRows)
private def box12587_7_gram3_run0 : Option (Grid 12) := box12587_7_gram3_run0Rows.map Grid.ofRows
private theorem box12587_7_gram3_run0_eq : (box12587_7_gram2_left.bind (run row12587Orientation.signs 13 0x615270812130324064b9b49861a7519471839843914381434031)) = box12587_7_gram3_run0 := by decide +kernel

private theorem box12587_7_gram3_run : box12587_7_gram2_left.bind (run row12587Orientation.signs 13 0x615270812130324064b9b49861a7519471839843914381434031) = box12587_7_gram3_run0 :=
  box12587_7_gram3_run0_eq

private def box12587_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram3_run0 0 0 3 10 (-184891827919699) false).map Grid.toRows)
private def box12587_7_gram3_left : Option (Grid 12) := box12587_7_gram3_leftRows.map Grid.ofRows
private theorem box12587_7_gram3_left_eq : splitChild? row12587Orientation.signs box12587_7_gram3_run0 0 0 3 10 (-184891827919699) false = box12587_7_gram3_left := by decide +kernel

private def box12587_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram3_run0 0 0 3 10 (-184891827919699) true).map Grid.toRows)
private def box12587_7_gram3_right : Option (Grid 12) := box12587_7_gram3_rightRows.map Grid.ofRows
private theorem box12587_7_gram3_right_eq : splitChild? row12587Orientation.signs box12587_7_gram3_run0 0 0 3 10 (-184891827919699) true = box12587_7_gram3_right := by decide +kernel

private def box12587_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram3_left.bind (run row12587Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12587_7_gram4_run0 : Option (Grid 12) := box12587_7_gram4_run0Rows.map Grid.ofRows
private theorem box12587_7_gram4_run0_eq : (box12587_7_gram3_left.bind (run row12587Orientation.signs 1 0xa031)) = box12587_7_gram4_run0 := by decide +kernel

private theorem box12587_7_gram4_run : box12587_7_gram3_left.bind (run row12587Orientation.signs 1 0xa031) = box12587_7_gram4_run0 :=
  box12587_7_gram4_run0_eq

def box12587_7_gram4 : Tree 12 := .close 1 0xa031
private theorem box12587_7_gram4_checked : box12587_7_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12587_7_gram4_run (by decide +kernel)

private def box12587_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram3_right.bind (run row12587Orientation.signs 12 0x4360634064306320605260a1324050a440a3a073a143a043))).map Grid.toRows)
private def box12587_7_gram5_run0 : Option (Grid 12) := box12587_7_gram5_run0Rows.map Grid.ofRows
private theorem box12587_7_gram5_run0_eq : (box12587_7_gram3_right.bind (run row12587Orientation.signs 12 0x4360634064306320605260a1324050a440a3a073a143a043)) = box12587_7_gram5_run0 := by decide +kernel

private theorem box12587_7_gram5_run : box12587_7_gram3_right.bind (run row12587Orientation.signs 12 0x4360634064306320605260a1324050a440a3a073a143a043) = box12587_7_gram5_run0 :=
  box12587_7_gram5_run0_eq

def box12587_7_gram5 : Tree 12 := .close 12 0x4360634064306320605260a1324050a440a3a073a143a043
private theorem box12587_7_gram5_checked : box12587_7_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_7_gram5_run (by decide +kernel)

def box12587_7_gram3 : Tree 12 := .split 13 0x615270812130324064b9b49861a7519471839843914381434031 3 10 (-184891827919699) box12587_7_gram4 box12587_7_gram5
private theorem box12587_7_gram3_checked : box12587_7_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12587_7_gram3_run box12587_7_gram3_left_eq box12587_7_gram3_right_eq box12587_7_gram4_checked box12587_7_gram5_checked

private def box12587_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram2_right.bind (run row12587Orientation.signs 1 0xa043))).map Grid.toRows)
private def box12587_7_gram6_run0 : Option (Grid 12) := box12587_7_gram6_run0Rows.map Grid.ofRows
private theorem box12587_7_gram6_run0_eq : (box12587_7_gram2_right.bind (run row12587Orientation.signs 1 0xa043)) = box12587_7_gram6_run0 := by decide +kernel

private theorem box12587_7_gram6_run : box12587_7_gram2_right.bind (run row12587Orientation.signs 1 0xa043) = box12587_7_gram6_run0 :=
  box12587_7_gram6_run0_eq

def box12587_7_gram6 : Tree 12 := .close 1 0xa043
private theorem box12587_7_gram6_checked : box12587_7_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box12587_7_gram6_run (by decide +kernel)

def box12587_7_gram2 : Tree 12 := .split 7 0x42a5a2656597817396ba87a3a943 3 4 (46419482913136) box12587_7_gram3 box12587_7_gram6
private theorem box12587_7_gram2_checked : box12587_7_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_7_gram2_run box12587_7_gram2_left_eq box12587_7_gram2_right_eq box12587_7_gram3_checked box12587_7_gram6_checked

private def box12587_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram1_right.bind (run row12587Orientation.signs 3 0x817393a787a3))).map Grid.toRows)
private def box12587_7_gram7_run0 : Option (Grid 12) := box12587_7_gram7_run0Rows.map Grid.ofRows
private theorem box12587_7_gram7_run0_eq : (box12587_7_gram1_right.bind (run row12587Orientation.signs 3 0x817393a787a3)) = box12587_7_gram7_run0 := by decide +kernel

private theorem box12587_7_gram7_run : box12587_7_gram1_right.bind (run row12587Orientation.signs 3 0x817393a787a3) = box12587_7_gram7_run0 :=
  box12587_7_gram7_run0_eq

private def box12587_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram7_run0 0 0 3 4 (57801714983490) false).map Grid.toRows)
private def box12587_7_gram7_left : Option (Grid 12) := box12587_7_gram7_leftRows.map Grid.ofRows
private theorem box12587_7_gram7_left_eq : splitChild? row12587Orientation.signs box12587_7_gram7_run0 0 0 3 4 (57801714983490) false = box12587_7_gram7_left := by decide +kernel

private def box12587_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram7_run0 0 0 3 4 (57801714983490) true).map Grid.toRows)
private def box12587_7_gram7_right : Option (Grid 12) := box12587_7_gram7_rightRows.map Grid.ofRows
private theorem box12587_7_gram7_right_eq : splitChild? row12587Orientation.signs box12587_7_gram7_run0 0 0 3 4 (57801714983490) true = box12587_7_gram7_right := by decide +kernel

private def box12587_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram7_left.bind (run row12587Orientation.signs 12 0x21309043908170813240b498519490849843914381434031))).map Grid.toRows)
private def box12587_7_gram8_run0 : Option (Grid 12) := box12587_7_gram8_run0Rows.map Grid.ofRows
private theorem box12587_7_gram8_run0_eq : (box12587_7_gram7_left.bind (run row12587Orientation.signs 12 0x21309043908170813240b498519490849843914381434031)) = box12587_7_gram8_run0 := by decide +kernel

private theorem box12587_7_gram8_run : box12587_7_gram7_left.bind (run row12587Orientation.signs 12 0x21309043908170813240b498519490849843914381434031) = box12587_7_gram8_run0 :=
  box12587_7_gram8_run0_eq

private def box12587_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram8_run0 0 0 3 10 (-141188742971145) false).map Grid.toRows)
private def box12587_7_gram8_left : Option (Grid 12) := box12587_7_gram8_leftRows.map Grid.ofRows
private theorem box12587_7_gram8_left_eq : splitChild? row12587Orientation.signs box12587_7_gram8_run0 0 0 3 10 (-141188742971145) false = box12587_7_gram8_left := by decide +kernel

private def box12587_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_7_gram8_run0 0 0 3 10 (-141188742971145) true).map Grid.toRows)
private def box12587_7_gram8_right : Option (Grid 12) := box12587_7_gram8_rightRows.map Grid.ofRows
private theorem box12587_7_gram8_right_eq : splitChild? row12587Orientation.signs box12587_7_gram8_run0 0 0 3 10 (-141188742971145) true = box12587_7_gram8_right := by decide +kernel

private def box12587_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram8_left.bind (run row12587Orientation.signs 32 0x643063a7a6976493604396a163a160a1a6716471a96161a0612064b9a093a983a073605293a761a76597749595a450a491847093a98371838173a07391439043708196ba93a787a3a943))).map Grid.toRows)
private def box12587_7_gram9_run0 : Option (Grid 12) := box12587_7_gram9_run0Rows.map Grid.ofRows
private theorem box12587_7_gram9_run0_eq : (box12587_7_gram8_left.bind (run row12587Orientation.signs 32 0x643063a7a6976493604396a163a160a1a6716471a96161a0612064b9a093a983a073605293a761a76597749595a450a491847093a98371838173a07391439043708196ba93a787a3a943)) = box12587_7_gram9_run0 := by decide +kernel

private def box12587_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram9_run0.bind (run row12587Orientation.signs 5 0x643063a7a69764936043))).map Grid.toRows)
private def box12587_7_gram9_run32 : Option (Grid 12) := box12587_7_gram9_run32Rows.map Grid.ofRows
private theorem box12587_7_gram9_run32_eq : (box12587_7_gram9_run0.bind (run row12587Orientation.signs 5 0x643063a7a69764936043)) = box12587_7_gram9_run32 := by decide +kernel

private theorem box12587_7_gram9_run : box12587_7_gram8_left.bind (run row12587Orientation.signs 37 0x643063a7a6976493604396a163a160a1a6716471a96161a0612064b9a093a983a073605293a761a76597749595a450a491847093a98371838173a07391439043708196ba93a787a3a943) = box12587_7_gram9_run32 :=
  run_from_eq row12587Orientation.signs 32 5 0x643063a7a6976493604396a163a160a1a6716471a96161a0612064b9a093a983a073605293a761a76597749595a450a491847093a98371838173a07391439043708196ba93a787a3a943 box12587_7_gram9_run0_eq (box12587_7_gram9_run32_eq)

def box12587_7_gram9 : Tree 12 := .close 37 0x643063a7a6976493604396a163a160a1a6716471a96161a0612064b9a093a983a073605293a761a76597749595a450a491847093a98371838173a07391439043708196ba93a787a3a943
private theorem box12587_7_gram9_checked : box12587_7_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box12587_7_gram9_run (by decide +kernel)

private def box12587_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram8_right.bind (run row12587Orientation.signs 32 0x653161a063406430613064b9b498609898a786a7a697659795a490846084a954a054a0634063a9539543536250626052603264b963a886a763a76597968750a487a3a983a073a043))).map Grid.toRows)
private def box12587_7_gram10_run0 : Option (Grid 12) := box12587_7_gram10_run0Rows.map Grid.ofRows
private theorem box12587_7_gram10_run0_eq : (box12587_7_gram8_right.bind (run row12587Orientation.signs 32 0x653161a063406430613064b9b498609898a786a7a697659795a490846084a954a054a0634063a9539543536250626052603264b963a886a763a76597968750a487a3a983a073a043)) = box12587_7_gram10_run0 := by decide +kernel

private def box12587_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram10_run0.bind (run row12587Orientation.signs 4 0x653161a063406430))).map Grid.toRows)
private def box12587_7_gram10_run32 : Option (Grid 12) := box12587_7_gram10_run32Rows.map Grid.ofRows
private theorem box12587_7_gram10_run32_eq : (box12587_7_gram10_run0.bind (run row12587Orientation.signs 4 0x653161a063406430)) = box12587_7_gram10_run32 := by decide +kernel

private theorem box12587_7_gram10_run : box12587_7_gram8_right.bind (run row12587Orientation.signs 36 0x653161a063406430613064b9b498609898a786a7a697659795a490846084a954a054a0634063a9539543536250626052603264b963a886a763a76597968750a487a3a983a073a043) = box12587_7_gram10_run32 :=
  run_from_eq row12587Orientation.signs 32 4 0x653161a063406430613064b9b498609898a786a7a697659795a490846084a954a054a0634063a9539543536250626052603264b963a886a763a76597968750a487a3a983a073a043 box12587_7_gram10_run0_eq (box12587_7_gram10_run32_eq)

def box12587_7_gram10 : Tree 12 := .close 36 0x653161a063406430613064b9b498609898a786a7a697659795a490846084a954a054a0634063a9539543536250626052603264b963a886a763a76597968750a487a3a983a073a043
private theorem box12587_7_gram10_checked : box12587_7_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12587_7_gram10_run (by decide +kernel)

def box12587_7_gram8 : Tree 12 := .split 12 0x21309043908170813240b498519490849843914381434031 3 10 (-141188742971145) box12587_7_gram9 box12587_7_gram10
private theorem box12587_7_gram8_checked : box12587_7_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box12587_7_gram8_run box12587_7_gram8_left_eq box12587_7_gram8_right_eq box12587_7_gram9_checked box12587_7_gram10_checked

private def box12587_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram7_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_7_gram11_run0 : Option (Grid 12) := box12587_7_gram11_run0Rows.map Grid.ofRows
private theorem box12587_7_gram11_run0_eq : (box12587_7_gram7_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_7_gram11_run0 := by decide +kernel

private theorem box12587_7_gram11_run : box12587_7_gram7_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_7_gram11_run0 :=
  box12587_7_gram11_run0_eq

def box12587_7_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12587_7_gram11_checked : box12587_7_gram11.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box12587_7_gram11_run (by decide +kernel)

def box12587_7_gram7 : Tree 12 := .split 3 0x817393a787a3 3 4 (57801714983490) box12587_7_gram8 box12587_7_gram11
private theorem box12587_7_gram7_checked : box12587_7_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_7_gram7_run box12587_7_gram7_left_eq box12587_7_gram7_right_eq box12587_7_gram8_checked box12587_7_gram11_checked

def box12587_7_gram1 : Tree 12 := .split 6 0x64a542a5a265659796baa943 3 10 (-163040285445422) box12587_7_gram2 box12587_7_gram7
private theorem box12587_7_gram1_checked : box12587_7_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_7_gram1_run box12587_7_gram1_left_eq box12587_7_gram1_right_eq box12587_7_gram2_checked box12587_7_gram7_checked

private def box12587_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_7_gram0_right.bind (run row12587Orientation.signs 22 0x53626352324053a9659793a542a5a395a26595a45394a95495a3a9539543536263a863a76597968787a3a983))).map Grid.toRows)
private def box12587_7_gram12_run0 : Option (Grid 12) := box12587_7_gram12_run0Rows.map Grid.ofRows
private theorem box12587_7_gram12_run0_eq : (box12587_7_gram0_right.bind (run row12587Orientation.signs 22 0x53626352324053a9659793a542a5a395a26595a45394a95495a3a9539543536263a863a76597968787a3a983)) = box12587_7_gram12_run0 := by decide +kernel

private theorem box12587_7_gram12_run : box12587_7_gram0_right.bind (run row12587Orientation.signs 22 0x53626352324053a9659793a542a5a395a26595a45394a95495a3a9539543536263a863a76597968787a3a983) = box12587_7_gram12_run0 :=
  box12587_7_gram12_run0_eq

def box12587_7_gram12 : Tree 12 := .close 22 0x53626352324053a9659793a542a5a395a26595a45394a95495a3a9539543536263a863a76597968787a3a983
private theorem box12587_7_gram12_checked : box12587_7_gram12.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_7_gram12_run (by decide +kernel)

def box12587_7_gram0 : Tree 12 := .split 16 0x3240439842a5b4939843403132104398a2655394b3849083984365a243812130 3 10 (-119337200496868) box12587_7_gram1 box12587_7_gram12
private theorem box12587_7_gram0_checked : box12587_7_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_7_start = true :=
  Tree.checkToFrom_split_eq box12587_7_gram0_run box12587_7_gram0_left_eq box12587_7_gram0_right_eq box12587_7_gram1_checked box12587_7_gram12_checked

def box12587_7 : CoherenceTree 12 := .box box12587_7_gram0

theorem box12587_7_checked : box12587_7.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12587_7_gram0)
    box12587_7_start_eq box12587_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
