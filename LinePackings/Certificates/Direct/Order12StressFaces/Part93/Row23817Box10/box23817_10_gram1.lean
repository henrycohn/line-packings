module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10.Bounds

/-! # Gram checks for row 23817 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_10_gram1_run0 : Option (Grid 12) := box23817_10_gram1_run0Rows.map Grid.ofRows
private theorem box23817_10_gram1_run0_eq : (box23817_10_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_10_gram1_run0 := by decide +kernel

private theorem box23817_10_gram1_run : box23817_10_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_10_gram1_run0 :=
  box23817_10_gram1_run0_eq

private def box23817_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram1_run0 0 0 0 7 (97792882822274) false).map Grid.toRows)
private def box23817_10_gram1_left : Option (Grid 12) := box23817_10_gram1_leftRows.map Grid.ofRows
private theorem box23817_10_gram1_left_eq : splitChild? row23817Orientation.signs box23817_10_gram1_run0 0 0 0 7 (97792882822274) false = box23817_10_gram1_left := by decide +kernel

private def box23817_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram1_run0 0 0 0 7 (97792882822274) true).map Grid.toRows)
private def box23817_10_gram1_right : Option (Grid 12) := box23817_10_gram1_rightRows.map Grid.ofRows
private theorem box23817_10_gram1_right_eq : splitChild? row23817Orientation.signs box23817_10_gram1_run0 0 0 0 7 (97792882822274) true = box23817_10_gram1_right := by decide +kernel

private def box23817_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_10_gram2_run0 : Option (Grid 12) := box23817_10_gram2_run0Rows.map Grid.ofRows
private theorem box23817_10_gram2_run0_eq : (box23817_10_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_10_gram2_run0 := by decide +kernel

private theorem box23817_10_gram2_run : box23817_10_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_10_gram2_run0 :=
  box23817_10_gram2_run0_eq

def box23817_10_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_10_gram2_checked : box23817_10_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram2_run (by decide +kernel)

private def box23817_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram1_right.bind (run row23817Orientation.signs 20 0x21303210216021303210605221303210507373517130735171302130735171307351713073517120))).map Grid.toRows)
private def box23817_10_gram3_run0 : Option (Grid 12) := box23817_10_gram3_run0Rows.map Grid.ofRows
private theorem box23817_10_gram3_run0_eq : (box23817_10_gram1_right.bind (run row23817Orientation.signs 20 0x21303210216021303210605221303210507373517130735171302130735171307351713073517120)) = box23817_10_gram3_run0 := by decide +kernel

private theorem box23817_10_gram3_run : box23817_10_gram1_right.bind (run row23817Orientation.signs 20 0x21303210216021303210605221303210507373517130735171302130735171307351713073517120) = box23817_10_gram3_run0 :=
  box23817_10_gram3_run0_eq

private def box23817_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram3_run0 0 0 1 2 (85464330772537) false).map Grid.toRows)
private def box23817_10_gram3_left : Option (Grid 12) := box23817_10_gram3_leftRows.map Grid.ofRows
private theorem box23817_10_gram3_left_eq : splitChild? row23817Orientation.signs box23817_10_gram3_run0 0 0 1 2 (85464330772537) false = box23817_10_gram3_left := by decide +kernel

private def box23817_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram3_run0 0 0 1 2 (85464330772537) true).map Grid.toRows)
private def box23817_10_gram3_right : Option (Grid 12) := box23817_10_gram3_rightRows.map Grid.ofRows
private theorem box23817_10_gram3_right_eq : splitChild? row23817Orientation.signs box23817_10_gram3_run0 0 0 1 2 (85464330772537) true = box23817_10_gram3_right := by decide +kernel

private def box23817_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram3_left.bind (run row23817Orientation.signs 8 0x91603210915361522160605253215021))).map Grid.toRows)
private def box23817_10_gram4_run0 : Option (Grid 12) := box23817_10_gram4_run0Rows.map Grid.ofRows
private theorem box23817_10_gram4_run0_eq : (box23817_10_gram3_left.bind (run row23817Orientation.signs 8 0x91603210915361522160605253215021)) = box23817_10_gram4_run0 := by decide +kernel

private theorem box23817_10_gram4_run : box23817_10_gram3_left.bind (run row23817Orientation.signs 8 0x91603210915361522160605253215021) = box23817_10_gram4_run0 :=
  box23817_10_gram4_run0_eq

private def box23817_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram4_run0 0 0 0 7 (116135982693503) false).map Grid.toRows)
private def box23817_10_gram4_left : Option (Grid 12) := box23817_10_gram4_leftRows.map Grid.ofRows
private theorem box23817_10_gram4_left_eq : splitChild? row23817Orientation.signs box23817_10_gram4_run0 0 0 0 7 (116135982693503) false = box23817_10_gram4_left := by decide +kernel

private def box23817_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram4_run0 0 0 0 7 (116135982693503) true).map Grid.toRows)
private def box23817_10_gram4_right : Option (Grid 12) := box23817_10_gram4_rightRows.map Grid.ofRows
private theorem box23817_10_gram4_right_eq : splitChild? row23817Orientation.signs box23817_10_gram4_run0 0 0 0 7 (116135982693503) true = box23817_10_gram4_right := by decide +kernel

private def box23817_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_10_gram5_run0 : Option (Grid 12) := box23817_10_gram5_run0Rows.map Grid.ofRows
private theorem box23817_10_gram5_run0_eq : (box23817_10_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_10_gram5_run0 := by decide +kernel

private theorem box23817_10_gram5_run : box23817_10_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_10_gram5_run0 :=
  box23817_10_gram5_run0_eq

def box23817_10_gram5 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_10_gram5_checked : box23817_10_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram5_run (by decide +kernel)

private def box23817_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram4_right.bind (run row23817Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23817_10_gram6_run0 : Option (Grid 12) := box23817_10_gram6_run0Rows.map Grid.ofRows
private theorem box23817_10_gram6_run0_eq : (box23817_10_gram4_right.bind (run row23817Orientation.signs 1 0x7620)) = box23817_10_gram6_run0 := by decide +kernel

private theorem box23817_10_gram6_run : box23817_10_gram4_right.bind (run row23817Orientation.signs 1 0x7620) = box23817_10_gram6_run0 :=
  box23817_10_gram6_run0_eq

private def box23817_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram6_run0 0 0 1 2 (72260154208769) false).map Grid.toRows)
private def box23817_10_gram6_left : Option (Grid 12) := box23817_10_gram6_leftRows.map Grid.ofRows
private theorem box23817_10_gram6_left_eq : splitChild? row23817Orientation.signs box23817_10_gram6_run0 0 0 1 2 (72260154208769) false = box23817_10_gram6_left := by decide +kernel

private def box23817_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_10_gram6_run0 0 0 1 2 (72260154208769) true).map Grid.toRows)
private def box23817_10_gram6_right : Option (Grid 12) := box23817_10_gram6_rightRows.map Grid.ofRows
private theorem box23817_10_gram6_right_eq : splitChild? row23817Orientation.signs box23817_10_gram6_run0 0 0 1 2 (72260154208769) true = box23817_10_gram6_right := by decide +kernel

private def box23817_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram6_left.bind (run row23817Orientation.signs 32 0x20a7a29797a670a6a296a096a076a69397539053a3729562605276327532a671a071a2419231762153215021426071602160762073206310a1769163915371536352605276327532406173513251a6416321532160215021712061204210))).map Grid.toRows)
private def box23817_10_gram7_run0 : Option (Grid 12) := box23817_10_gram7_run0Rows.map Grid.ofRows
private theorem box23817_10_gram7_run0_eq : (box23817_10_gram6_left.bind (run row23817Orientation.signs 32 0x20a7a29797a670a6a296a096a076a69397539053a3729562605276327532a671a071a2419231762153215021426071602160762073206310a1769163915371536352605276327532406173513251a6416321532160215021712061204210)) = box23817_10_gram7_run0 := by decide +kernel

private def box23817_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram7_run0.bind (run row23817Orientation.signs 15 0x20a7a29797a670a6a296a096a076a69397539053a3729562605276327532))).map Grid.toRows)
private def box23817_10_gram7_run32 : Option (Grid 12) := box23817_10_gram7_run32Rows.map Grid.ofRows
private theorem box23817_10_gram7_run32_eq : (box23817_10_gram7_run0.bind (run row23817Orientation.signs 15 0x20a7a29797a670a6a296a096a076a69397539053a3729562605276327532)) = box23817_10_gram7_run32 := by decide +kernel

private theorem box23817_10_gram7_run : box23817_10_gram6_left.bind (run row23817Orientation.signs 47 0x20a7a29797a670a6a296a096a076a69397539053a3729562605276327532a671a071a2419231762153215021426071602160762073206310a1769163915371536352605276327532406173513251a6416321532160215021712061204210) = box23817_10_gram7_run32 :=
  run_from_eq row23817Orientation.signs 32 15 0x20a7a29797a670a6a296a096a076a69397539053a3729562605276327532a671a071a2419231762153215021426071602160762073206310a1769163915371536352605276327532406173513251a6416321532160215021712061204210 box23817_10_gram7_run0_eq (box23817_10_gram7_run32_eq)

def box23817_10_gram7 : Tree 12 := .close 47 0x20a7a29797a670a6a296a096a076a69397539053a3729562605276327532a671a071a2419231762153215021426071602160762073206310a1769163915371536352605276327532406173513251a6416321532160215021712061204210
private theorem box23817_10_gram7_checked : box23817_10_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_10_gram7_run (by decide +kernel)

private def box23817_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram6_right.bind (run row23817Orientation.signs 32 0xa670a630763063a9a396a096a076a693a372a07276a9a396a29697536352a6715371a641923176217620915391626152605275327132923153215021732071203210))).map Grid.toRows)
private def box23817_10_gram8_run0 : Option (Grid 12) := box23817_10_gram8_run0Rows.map Grid.ofRows
private theorem box23817_10_gram8_run0_eq : (box23817_10_gram6_right.bind (run row23817Orientation.signs 32 0xa670a630763063a9a396a096a076a693a372a07276a9a396a29697536352a6715371a641923176217620915391626152605275327132923153215021732071203210)) = box23817_10_gram8_run0 := by decide +kernel

private def box23817_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram8_run0.bind (run row23817Orientation.signs 1 0xa670))).map Grid.toRows)
private def box23817_10_gram8_run32 : Option (Grid 12) := box23817_10_gram8_run32Rows.map Grid.ofRows
private theorem box23817_10_gram8_run32_eq : (box23817_10_gram8_run0.bind (run row23817Orientation.signs 1 0xa670)) = box23817_10_gram8_run32 := by decide +kernel

private theorem box23817_10_gram8_run : box23817_10_gram6_right.bind (run row23817Orientation.signs 33 0xa670a630763063a9a396a096a076a693a372a07276a9a396a29697536352a6715371a641923176217620915391626152605275327132923153215021732071203210) = box23817_10_gram8_run32 :=
  run_from_eq row23817Orientation.signs 32 1 0xa670a630763063a9a396a096a076a693a372a07276a9a396a29697536352a6715371a641923176217620915391626152605275327132923153215021732071203210 box23817_10_gram8_run0_eq (box23817_10_gram8_run32_eq)

def box23817_10_gram8 : Tree 12 := .close 33 0xa670a630763063a9a396a096a076a693a372a07276a9a396a29697536352a6715371a641923176217620915391626152605275327132923153215021732071203210
private theorem box23817_10_gram8_checked : box23817_10_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram8_run (by decide +kernel)

def box23817_10_gram6 : Tree 12 := .split 1 0x7620 1 2 (72260154208769) box23817_10_gram7 box23817_10_gram8
private theorem box23817_10_gram6_checked : box23817_10_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram6_run box23817_10_gram6_left_eq box23817_10_gram6_right_eq box23817_10_gram7_checked box23817_10_gram8_checked

def box23817_10_gram4 : Tree 12 := .split 8 0x91603210915361522160605253215021 0 7 (116135982693503) box23817_10_gram5 box23817_10_gram6
private theorem box23817_10_gram4_checked : box23817_10_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram4_run box23817_10_gram4_left_eq box23817_10_gram4_right_eq box23817_10_gram5_checked box23817_10_gram6_checked

private def box23817_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_10_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210))).map Grid.toRows)
private def box23817_10_gram9_run0 : Option (Grid 12) := box23817_10_gram9_run0Rows.map Grid.ofRows
private theorem box23817_10_gram9_run0_eq : (box23817_10_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210)) = box23817_10_gram9_run0 := by decide +kernel

private theorem box23817_10_gram9_run : box23817_10_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210) = box23817_10_gram9_run0 :=
  box23817_10_gram9_run0_eq

def box23817_10_gram9 : Tree 12 := .close 12 0x731071327031732171302130732032107132703221303210
private theorem box23817_10_gram9_checked : box23817_10_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_10_gram9_run (by decide +kernel)

def box23817_10_gram3 : Tree 12 := .split 20 0x21303210216021303210605221303210507373517130735171302130735171307351713073517120 1 2 (85464330772537) box23817_10_gram4 box23817_10_gram9
private theorem box23817_10_gram3_checked : box23817_10_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_10_gram3_run box23817_10_gram3_left_eq box23817_10_gram3_right_eq box23817_10_gram4_checked box23817_10_gram9_checked

def box23817_10_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (97792882822274) box23817_10_gram2 box23817_10_gram3
theorem box23817_10_gram1_checked : box23817_10_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_10_gram1_run box23817_10_gram1_left_eq box23817_10_gram1_right_eq box23817_10_gram2_checked box23817_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
