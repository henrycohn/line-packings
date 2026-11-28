module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12286_12_start : Option (Grid 12) := box12286_12_startRows.map Grid.ofRows
private theorem box12286_12_start_eq : (some (angleStart row12286Pattern row12286Cuts (208221114021707, 208590549928640))) = box12286_12_start := by decide +kernel

private def box12286_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_start.bind (run row12286Orientation.signs 9 0x2130321021303260321074b965a260824031))).map Grid.toRows)
private def box12286_12_gram0_run0 : Option (Grid 12) := box12286_12_gram0_run0Rows.map Grid.ofRows
private theorem box12286_12_gram0_run0_eq : (box12286_12_start.bind (run row12286Orientation.signs 9 0x2130321021303260321074b965a260824031)) = box12286_12_gram0_run0 := by decide +kernel

private theorem box12286_12_gram0_run : box12286_12_start.bind (run row12286Orientation.signs 9 0x2130321021303260321074b965a260824031) = box12286_12_gram0_run0 :=
  box12286_12_gram0_run0_eq

private def box12286_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram0_run0 0 0 6 11 (-112849024147790) false).map Grid.toRows)
private def box12286_12_gram0_left : Option (Grid 12) := box12286_12_gram0_leftRows.map Grid.ofRows
private theorem box12286_12_gram0_left_eq : splitChild? row12286Orientation.signs box12286_12_gram0_run0 0 0 6 11 (-112849024147790) false = box12286_12_gram0_left := by decide +kernel

private def box12286_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram0_run0 0 0 6 11 (-112849024147790) true).map Grid.toRows)
private def box12286_12_gram0_right : Option (Grid 12) := box12286_12_gram0_rightRows.map Grid.ofRows
private theorem box12286_12_gram0_right_eq : splitChild? row12286Orientation.signs box12286_12_gram0_run0 0 0 6 11 (-112849024147790) true = box12286_12_gram0_right := by decide +kernel

private def box12286_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram0_left.bind (run row12286Orientation.signs 1 0x64ba))).map Grid.toRows)
private def box12286_12_gram1_run0 : Option (Grid 12) := box12286_12_gram1_run0Rows.map Grid.ofRows
private theorem box12286_12_gram1_run0_eq : (box12286_12_gram0_left.bind (run row12286Orientation.signs 1 0x64ba)) = box12286_12_gram1_run0 := by decide +kernel

private theorem box12286_12_gram1_run : box12286_12_gram0_left.bind (run row12286Orientation.signs 1 0x64ba) = box12286_12_gram1_run0 :=
  box12286_12_gram1_run0_eq

private def box12286_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram1_run0 0 0 5 6 (94702599953426) false).map Grid.toRows)
private def box12286_12_gram1_left : Option (Grid 12) := box12286_12_gram1_leftRows.map Grid.ofRows
private theorem box12286_12_gram1_left_eq : splitChild? row12286Orientation.signs box12286_12_gram1_run0 0 0 5 6 (94702599953426) false = box12286_12_gram1_left := by decide +kernel

private def box12286_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram1_run0 0 0 5 6 (94702599953426) true).map Grid.toRows)
private def box12286_12_gram1_right : Option (Grid 12) := box12286_12_gram1_rightRows.map Grid.ofRows
private theorem box12286_12_gram1_right_eq : splitChild? row12286Orientation.signs box12286_12_gram1_run0 0 0 5 6 (94702599953426) true = box12286_12_gram1_right := by decide +kernel

private def box12286_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram1_left.bind (run row12286Orientation.signs 21 0x213051203210326021303210b685b8656582608250623260429686956495829592656582608282959265))).map Grid.toRows)
private def box12286_12_gram2_run0 : Option (Grid 12) := box12286_12_gram2_run0Rows.map Grid.ofRows
private theorem box12286_12_gram2_run0_eq : (box12286_12_gram1_left.bind (run row12286Orientation.signs 21 0x213051203210326021303210b685b8656582608250623260429686956495829592656582608282959265)) = box12286_12_gram2_run0 := by decide +kernel

private theorem box12286_12_gram2_run : box12286_12_gram1_left.bind (run row12286Orientation.signs 21 0x213051203210326021303210b685b8656582608250623260429686956495829592656582608282959265) = box12286_12_gram2_run0 :=
  box12286_12_gram2_run0_eq

private def box12286_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram2_run0 0 0 6 11 (-136890251885435) false).map Grid.toRows)
private def box12286_12_gram2_left : Option (Grid 12) := box12286_12_gram2_leftRows.map Grid.ofRows
private theorem box12286_12_gram2_left_eq : splitChild? row12286Orientation.signs box12286_12_gram2_run0 0 0 6 11 (-136890251885435) false = box12286_12_gram2_left := by decide +kernel

private def box12286_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram2_run0 0 0 6 11 (-136890251885435) true).map Grid.toRows)
private def box12286_12_gram2_right : Option (Grid 12) := box12286_12_gram2_rightRows.map Grid.ofRows
private theorem box12286_12_gram2_right_eq : splitChild? row12286Orientation.signs box12286_12_gram2_run0 0 0 6 11 (-136890251885435) true = box12286_12_gram2_right := by decide +kernel

private def box12286_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram2_left.bind (run row12286Orientation.signs 18 0xa1424271a24174a64296a17661a4a172613064ba64b972b9a7b672b6b265213063203210))).map Grid.toRows)
private def box12286_12_gram3_run0 : Option (Grid 12) := box12286_12_gram3_run0Rows.map Grid.ofRows
private theorem box12286_12_gram3_run0_eq : (box12286_12_gram2_left.bind (run row12286Orientation.signs 18 0xa1424271a24174a64296a17661a4a172613064ba64b972b9a7b672b6b265213063203210)) = box12286_12_gram3_run0 := by decide +kernel

private theorem box12286_12_gram3_run : box12286_12_gram2_left.bind (run row12286Orientation.signs 18 0xa1424271a24174a64296a17661a4a172613064ba64b972b9a7b672b6b265213063203210) = box12286_12_gram3_run0 :=
  box12286_12_gram3_run0_eq

def box12286_12_gram3 : Tree 12 := .close 18 0xa1424271a24174a64296a17661a4a172613064ba64b972b9a7b672b6b265213063203210
private theorem box12286_12_gram3_checked : box12286_12_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram3_run (by decide +kernel)

private def box12286_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram2_right.bind (run row12286Orientation.signs 10 0x4051517474a6a7b675b672b65142213063203210))).map Grid.toRows)
private def box12286_12_gram4_run0 : Option (Grid 12) := box12286_12_gram4_run0Rows.map Grid.ofRows
private theorem box12286_12_gram4_run0_eq : (box12286_12_gram2_right.bind (run row12286Orientation.signs 10 0x4051517474a6a7b675b672b65142213063203210)) = box12286_12_gram4_run0 := by decide +kernel

private theorem box12286_12_gram4_run : box12286_12_gram2_right.bind (run row12286Orientation.signs 10 0x4051517474a6a7b675b672b65142213063203210) = box12286_12_gram4_run0 :=
  box12286_12_gram4_run0_eq

private def box12286_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram4_run0 0 0 5 6 (76939485172065) false).map Grid.toRows)
private def box12286_12_gram4_left : Option (Grid 12) := box12286_12_gram4_leftRows.map Grid.ofRows
private theorem box12286_12_gram4_left_eq : splitChild? row12286Orientation.signs box12286_12_gram4_run0 0 0 5 6 (76939485172065) false = box12286_12_gram4_left := by decide +kernel

private def box12286_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram4_run0 0 0 5 6 (76939485172065) true).map Grid.toRows)
private def box12286_12_gram4_right : Option (Grid 12) := box12286_12_gram4_rightRows.map Grid.ofRows
private theorem box12286_12_gram4_right_eq : splitChild? row12286Orientation.signs box12286_12_gram4_run0 0 0 5 6 (76939485172065) true = box12286_12_gram4_right := by decide +kernel

private def box12286_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram4_left.bind (run row12286Orientation.signs 32 0x61949174745391525142427174516451613021306320431075b674a642965386649592655174658260824052514242714021326075a674a642965086a5766495829592656082506286525360))).map Grid.toRows)
private def box12286_12_gram5_run0 : Option (Grid 12) := box12286_12_gram5_run0Rows.map Grid.ofRows
private theorem box12286_12_gram5_run0_eq : (box12286_12_gram4_left.bind (run row12286Orientation.signs 32 0x61949174745391525142427174516451613021306320431075b674a642965386649592655174658260824052514242714021326075a674a642965086a5766495829592656082506286525360)) = box12286_12_gram5_run0 := by decide +kernel

private def box12286_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram5_run0.bind (run row12286Orientation.signs 6 0x619491747453915251424271))).map Grid.toRows)
private def box12286_12_gram5_run32 : Option (Grid 12) := box12286_12_gram5_run32Rows.map Grid.ofRows
private theorem box12286_12_gram5_run32_eq : (box12286_12_gram5_run0.bind (run row12286Orientation.signs 6 0x619491747453915251424271)) = box12286_12_gram5_run32 := by decide +kernel

private theorem box12286_12_gram5_run : box12286_12_gram4_left.bind (run row12286Orientation.signs 38 0x61949174745391525142427174516451613021306320431075b674a642965386649592655174658260824052514242714021326075a674a642965086a5766495829592656082506286525360) = box12286_12_gram5_run32 :=
  run_from_eq row12286Orientation.signs 32 6 0x61949174745391525142427174516451613021306320431075b674a642965386649592655174658260824052514242714021326075a674a642965086a5766495829592656082506286525360 box12286_12_gram5_run0_eq (box12286_12_gram5_run32_eq)

def box12286_12_gram5 : Tree 12 := .close 38 0x61949174745391525142427174516451613021306320431075b674a642965386649592655174658260824052514242714021326075a674a642965086a5766495829592656082506286525360
private theorem box12286_12_gram5_checked : box12286_12_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram5_run (by decide +kernel)

private def box12286_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram4_right.bind (run row12286Orientation.signs 32 0x90747043905250424031431074a670626452405242717451425140314310508643754265406560825082514275b674a6429653865086869564958295926542655360))).map Grid.toRows)
private def box12286_12_gram6_run0 : Option (Grid 12) := box12286_12_gram6_run0Rows.map Grid.ofRows
private theorem box12286_12_gram6_run0_eq : (box12286_12_gram4_right.bind (run row12286Orientation.signs 32 0x90747043905250424031431074a670626452405242717451425140314310508643754265406560825082514275b674a6429653865086869564958295926542655360)) = box12286_12_gram6_run0 := by decide +kernel

private def box12286_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram6_run0.bind (run row12286Orientation.signs 1 0x9074))).map Grid.toRows)
private def box12286_12_gram6_run32 : Option (Grid 12) := box12286_12_gram6_run32Rows.map Grid.ofRows
private theorem box12286_12_gram6_run32_eq : (box12286_12_gram6_run0.bind (run row12286Orientation.signs 1 0x9074)) = box12286_12_gram6_run32 := by decide +kernel

private theorem box12286_12_gram6_run : box12286_12_gram4_right.bind (run row12286Orientation.signs 33 0x90747043905250424031431074a670626452405242717451425140314310508643754265406560825082514275b674a6429653865086869564958295926542655360) = box12286_12_gram6_run32 :=
  run_from_eq row12286Orientation.signs 32 1 0x90747043905250424031431074a670626452405242717451425140314310508643754265406560825082514275b674a6429653865086869564958295926542655360 box12286_12_gram6_run0_eq (box12286_12_gram6_run32_eq)

def box12286_12_gram6 : Tree 12 := .close 33 0x90747043905250424031431074a670626452405242717451425140314310508643754265406560825082514275b674a6429653865086869564958295926542655360
private theorem box12286_12_gram6_checked : box12286_12_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram6_run (by decide +kernel)

def box12286_12_gram4 : Tree 12 := .split 10 0x4051517474a6a7b675b672b65142213063203210 5 6 (76939485172065) box12286_12_gram5 box12286_12_gram6
private theorem box12286_12_gram4_checked : box12286_12_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram4_run box12286_12_gram4_left_eq box12286_12_gram4_right_eq box12286_12_gram5_checked box12286_12_gram6_checked

def box12286_12_gram2 : Tree 12 := .split 21 0x213051203210326021303210b685b8656582608250623260429686956495829592656582608282959265 6 11 (-136890251885435) box12286_12_gram3 box12286_12_gram4
private theorem box12286_12_gram2_checked : box12286_12_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12286_12_gram2_run box12286_12_gram2_left_eq box12286_12_gram2_right_eq box12286_12_gram3_checked box12286_12_gram4_checked

private def box12286_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_12_gram7_run0 : Option (Grid 12) := box12286_12_gram7_run0Rows.map Grid.ofRows
private theorem box12286_12_gram7_run0_eq : (box12286_12_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_12_gram7_run0 := by decide +kernel

private theorem box12286_12_gram7_run : box12286_12_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_12_gram7_run0 :=
  box12286_12_gram7_run0_eq

def box12286_12_gram7 : Tree 12 := .close 1 0xb065
private theorem box12286_12_gram7_checked : box12286_12_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram7_run (by decide +kernel)

def box12286_12_gram1 : Tree 12 := .split 1 0x64ba 5 6 (94702599953426) box12286_12_gram2 box12286_12_gram7
private theorem box12286_12_gram1_checked : box12286_12_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_12_gram1_run box12286_12_gram1_left_eq box12286_12_gram1_right_eq box12286_12_gram2_checked box12286_12_gram7_checked

private def box12286_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram0_right.bind (run row12286Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12286_12_gram8_run0 : Option (Grid 12) := box12286_12_gram8_run0Rows.map Grid.ofRows
private theorem box12286_12_gram8_run0_eq : (box12286_12_gram0_right.bind (run row12286Orientation.signs 1 0x3210)) = box12286_12_gram8_run0 := by decide +kernel

private theorem box12286_12_gram8_run : box12286_12_gram0_right.bind (run row12286Orientation.signs 1 0x3210) = box12286_12_gram8_run0 :=
  box12286_12_gram8_run0_eq

private def box12286_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram8_run0 0 0 5 6 (129464795569416) false).map Grid.toRows)
private def box12286_12_gram8_left : Option (Grid 12) := box12286_12_gram8_leftRows.map Grid.ofRows
private theorem box12286_12_gram8_left_eq : splitChild? row12286Orientation.signs box12286_12_gram8_run0 0 0 5 6 (129464795569416) false = box12286_12_gram8_left := by decide +kernel

private def box12286_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram8_run0 0 0 5 6 (129464795569416) true).map Grid.toRows)
private def box12286_12_gram8_right : Option (Grid 12) := box12286_12_gram8_rightRows.map Grid.ofRows
private theorem box12286_12_gram8_right_eq : splitChild? row12286Orientation.signs box12286_12_gram8_run0 0 0 5 6 (129464795569416) true = box12286_12_gram8_right := by decide +kernel

private theorem box12286_12_gram9_run : box12286_12_gram8_left.bind (run row12286Orientation.signs 0 0x0) = box12286_12_gram8_left :=
  run_from_zero row12286Orientation.signs 0 box12286_12_gram8_left

private def box12286_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram8_left 0 0 6 11 (-69718592816124) false).map Grid.toRows)
private def box12286_12_gram9_left : Option (Grid 12) := box12286_12_gram9_leftRows.map Grid.ofRows
private theorem box12286_12_gram9_left_eq : splitChild? row12286Orientation.signs box12286_12_gram8_left 0 0 6 11 (-69718592816124) false = box12286_12_gram9_left := by decide +kernel

private def box12286_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram8_left 0 0 6 11 (-69718592816124) true).map Grid.toRows)
private def box12286_12_gram9_right : Option (Grid 12) := box12286_12_gram9_rightRows.map Grid.ofRows
private theorem box12286_12_gram9_right_eq : splitChild? row12286Orientation.signs box12286_12_gram8_left 0 0 6 11 (-69718592816124) true = box12286_12_gram9_right := by decide +kernel

private def box12286_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram9_left.bind (run row12286Orientation.signs 1 0xb062))).map Grid.toRows)
private def box12286_12_gram10_run0 : Option (Grid 12) := box12286_12_gram10_run0Rows.map Grid.ofRows
private theorem box12286_12_gram10_run0_eq : (box12286_12_gram9_left.bind (run row12286Orientation.signs 1 0xb062)) = box12286_12_gram10_run0 := by decide +kernel

private theorem box12286_12_gram10_run : box12286_12_gram9_left.bind (run row12286Orientation.signs 1 0xb062) = box12286_12_gram10_run0 :=
  box12286_12_gram10_run0_eq

private def box12286_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram10_run0 0 0 5 6 (92357034943677) false).map Grid.toRows)
private def box12286_12_gram10_left : Option (Grid 12) := box12286_12_gram10_leftRows.map Grid.ofRows
private theorem box12286_12_gram10_left_eq : splitChild? row12286Orientation.signs box12286_12_gram10_run0 0 0 5 6 (92357034943677) false = box12286_12_gram10_left := by decide +kernel

private def box12286_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram10_run0 0 0 5 6 (92357034943677) true).map Grid.toRows)
private def box12286_12_gram10_right : Option (Grid 12) := box12286_12_gram10_rightRows.map Grid.ofRows
private theorem box12286_12_gram10_right_eq : splitChild? row12286Orientation.signs box12286_12_gram10_run0 0 0 5 6 (92357034943677) true = box12286_12_gram10_right := by decide +kernel

private def box12286_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram10_left.bind (run row12286Orientation.signs 17 0x21303210326021306582608250623260869582959265658260828695829592656582))).map Grid.toRows)
private def box12286_12_gram11_run0 : Option (Grid 12) := box12286_12_gram11_run0Rows.map Grid.ofRows
private theorem box12286_12_gram11_run0_eq : (box12286_12_gram10_left.bind (run row12286Orientation.signs 17 0x21303210326021306582608250623260869582959265658260828695829592656582)) = box12286_12_gram11_run0 := by decide +kernel

private theorem box12286_12_gram11_run : box12286_12_gram10_left.bind (run row12286Orientation.signs 17 0x21303210326021306582608250623260869582959265658260828695829592656582) = box12286_12_gram11_run0 :=
  box12286_12_gram11_run0_eq

private def box12286_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram11_run0 0 0 6 11 (-91283808481957) false).map Grid.toRows)
private def box12286_12_gram11_left : Option (Grid 12) := box12286_12_gram11_leftRows.map Grid.ofRows
private theorem box12286_12_gram11_left_eq : splitChild? row12286Orientation.signs box12286_12_gram11_run0 0 0 6 11 (-91283808481957) false = box12286_12_gram11_left := by decide +kernel

private def box12286_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram11_run0 0 0 6 11 (-91283808481957) true).map Grid.toRows)
private def box12286_12_gram11_right : Option (Grid 12) := box12286_12_gram11_rightRows.map Grid.ofRows
private theorem box12286_12_gram11_right_eq : splitChild? row12286Orientation.signs box12286_12_gram11_run0 0 0 6 11 (-91283808481957) true = box12286_12_gram11_right := by decide +kernel

private def box12286_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram11_left.bind (run row12286Orientation.signs 2 0xa7b63210))).map Grid.toRows)
private def box12286_12_gram12_run0 : Option (Grid 12) := box12286_12_gram12_run0Rows.map Grid.ofRows
private theorem box12286_12_gram12_run0_eq : (box12286_12_gram11_left.bind (run row12286Orientation.signs 2 0xa7b63210)) = box12286_12_gram12_run0 := by decide +kernel

private theorem box12286_12_gram12_run : box12286_12_gram11_left.bind (run row12286Orientation.signs 2 0xa7b63210) = box12286_12_gram12_run0 :=
  box12286_12_gram12_run0_eq

private def box12286_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram12_run0 0 0 5 6 (76025504537507) false).map Grid.toRows)
private def box12286_12_gram12_left : Option (Grid 12) := box12286_12_gram12_leftRows.map Grid.ofRows
private theorem box12286_12_gram12_left_eq : splitChild? row12286Orientation.signs box12286_12_gram12_run0 0 0 5 6 (76025504537507) false = box12286_12_gram12_left := by decide +kernel

private def box12286_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram12_run0 0 0 5 6 (76025504537507) true).map Grid.toRows)
private def box12286_12_gram12_right : Option (Grid 12) := box12286_12_gram12_rightRows.map Grid.ofRows
private theorem box12286_12_gram12_right_eq : splitChild? row12286Orientation.signs box12286_12_gram12_run0 0 0 5 6 (76025504537507) true = box12286_12_gram12_right := by decide +kernel

private def box12286_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram12_left.bind (run row12286Orientation.signs 32 0xa2412130321042963286a176635461546453a1425142425161302130632051204310321042964096538663546582608250829052514240313260213063204310409653866495829592656582608250829052402132606320429650866495829592656082506286525360))).map Grid.toRows)
private def box12286_12_gram13_run0 : Option (Grid 12) := box12286_12_gram13_run0Rows.map Grid.ofRows
private theorem box12286_12_gram13_run0_eq : (box12286_12_gram12_left.bind (run row12286Orientation.signs 32 0xa2412130321042963286a176635461546453a1425142425161302130632051204310321042964096538663546582608250829052514240313260213063204310409653866495829592656582608250829052402132606320429650866495829592656082506286525360)) = box12286_12_gram13_run0 := by decide +kernel

private def box12286_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram13_run0.bind (run row12286Orientation.signs 21 0xa2412130321042963286a176635461546453a14251424251613021306320512043103210429640965386))).map Grid.toRows)
private def box12286_12_gram13_run32 : Option (Grid 12) := box12286_12_gram13_run32Rows.map Grid.ofRows
private theorem box12286_12_gram13_run32_eq : (box12286_12_gram13_run0.bind (run row12286Orientation.signs 21 0xa2412130321042963286a176635461546453a14251424251613021306320512043103210429640965386)) = box12286_12_gram13_run32 := by decide +kernel

private theorem box12286_12_gram13_run : box12286_12_gram12_left.bind (run row12286Orientation.signs 53 0xa2412130321042963286a176635461546453a1425142425161302130632051204310321042964096538663546582608250829052514240313260213063204310409653866495829592656582608250829052402132606320429650866495829592656082506286525360) = box12286_12_gram13_run32 :=
  run_from_eq row12286Orientation.signs 32 21 0xa2412130321042963286a176635461546453a1425142425161302130632051204310321042964096538663546582608250829052514240313260213063204310409653866495829592656582608250829052402132606320429650866495829592656082506286525360 box12286_12_gram13_run0_eq (box12286_12_gram13_run32_eq)

def box12286_12_gram13 : Tree 12 := .close 53 0xa2412130321042963286a176635461546453a1425142425161302130632051204310321042964096538663546582608250829052514240313260213063204310409653866495829592656582608250829052402132606320429650866495829592656082506286525360
private theorem box12286_12_gram13_checked : box12286_12_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram13_run (by decide +kernel)

private def box12286_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram12_right.bind (run row12286Orientation.signs 16 0x5386632032102130326040656082508290524296508686956495829592655360))).map Grid.toRows)
private def box12286_12_gram14_run0 : Option (Grid 12) := box12286_12_gram14_run0Rows.map Grid.ofRows
private theorem box12286_12_gram14_run0_eq : (box12286_12_gram12_right.bind (run row12286Orientation.signs 16 0x5386632032102130326040656082508290524296508686956495829592655360)) = box12286_12_gram14_run0 := by decide +kernel

private theorem box12286_12_gram14_run : box12286_12_gram12_right.bind (run row12286Orientation.signs 16 0x5386632032102130326040656082508290524296508686956495829592655360) = box12286_12_gram14_run0 :=
  box12286_12_gram14_run0_eq

private def box12286_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram14_run0 0 0 6 11 (-102066416314874) false).map Grid.toRows)
private def box12286_12_gram14_left : Option (Grid 12) := box12286_12_gram14_leftRows.map Grid.ofRows
private theorem box12286_12_gram14_left_eq : splitChild? row12286Orientation.signs box12286_12_gram14_run0 0 0 6 11 (-102066416314874) false = box12286_12_gram14_left := by decide +kernel

private def box12286_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram14_run0 0 0 6 11 (-102066416314874) true).map Grid.toRows)
private def box12286_12_gram14_right : Option (Grid 12) := box12286_12_gram14_rightRows.map Grid.ofRows
private theorem box12286_12_gram14_right_eq : splitChild? row12286Orientation.signs box12286_12_gram14_run0 0 0 6 11 (-102066416314874) true = box12286_12_gram14_right := by decide +kernel

private def box12286_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram14_left.bind (run row12286Orientation.signs 32 0x7430431074a640967094609490747453645290524052504242714031431074a6429643754065745340316480431074a64031648043104031431043754031431074a68465406570624031431064baa7b697b675b672b6))).map Grid.toRows)
private def box12286_12_gram15_run0 : Option (Grid 12) := box12286_12_gram15_run0Rows.map Grid.ofRows
private theorem box12286_12_gram15_run0_eq : (box12286_12_gram14_left.bind (run row12286Orientation.signs 32 0x7430431074a640967094609490747453645290524052504242714031431074a6429643754065745340316480431074a64031648043104031431043754031431074a68465406570624031431064baa7b697b675b672b6)) = box12286_12_gram15_run0 := by decide +kernel

private def box12286_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram15_run0.bind (run row12286Orientation.signs 11 0x7430431074a640967094609490747453645290524052))).map Grid.toRows)
private def box12286_12_gram15_run32 : Option (Grid 12) := box12286_12_gram15_run32Rows.map Grid.ofRows
private theorem box12286_12_gram15_run32_eq : (box12286_12_gram15_run0.bind (run row12286Orientation.signs 11 0x7430431074a640967094609490747453645290524052)) = box12286_12_gram15_run32 := by decide +kernel

private theorem box12286_12_gram15_run : box12286_12_gram14_left.bind (run row12286Orientation.signs 43 0x7430431074a640967094609490747453645290524052504242714031431074a6429643754065745340316480431074a64031648043104031431043754031431074a68465406570624031431064baa7b697b675b672b6) = box12286_12_gram15_run32 :=
  run_from_eq row12286Orientation.signs 32 11 0x7430431074a640967094609490747453645290524052504242714031431074a6429643754065745340316480431074a64031648043104031431043754031431074a68465406570624031431064baa7b697b675b672b6 box12286_12_gram15_run0_eq (box12286_12_gram15_run32_eq)

def box12286_12_gram15 : Tree 12 := .close 43 0x7430431074a640967094609490747453645290524052504242714031431074a6429643754065745340316480431074a64031648043104031431043754031431074a68465406570624031431064baa7b697b675b672b6
private theorem box12286_12_gram15_checked : box12286_12_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram15_run (by decide +kernel)

private def box12286_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram14_right.bind (run row12286Orientation.signs 8 0x40314310a076a9b7a7b697b670b6b086))).map Grid.toRows)
private def box12286_12_gram16_run0 : Option (Grid 12) := box12286_12_gram16_run0Rows.map Grid.ofRows
private theorem box12286_12_gram16_run0_eq : (box12286_12_gram14_right.bind (run row12286Orientation.signs 8 0x40314310a076a9b7a7b697b670b6b086)) = box12286_12_gram16_run0 := by decide +kernel

private theorem box12286_12_gram16_run : box12286_12_gram14_right.bind (run row12286Orientation.signs 8 0x40314310a076a9b7a7b697b670b6b086) = box12286_12_gram16_run0 :=
  box12286_12_gram16_run0_eq

private def box12286_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram16_run0 0 0 5 6 (84191269740592) false).map Grid.toRows)
private def box12286_12_gram16_left : Option (Grid 12) := box12286_12_gram16_leftRows.map Grid.ofRows
private theorem box12286_12_gram16_left_eq : splitChild? row12286Orientation.signs box12286_12_gram16_run0 0 0 5 6 (84191269740592) false = box12286_12_gram16_left := by decide +kernel

private def box12286_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram16_run0 0 0 5 6 (84191269740592) true).map Grid.toRows)
private def box12286_12_gram16_right : Option (Grid 12) := box12286_12_gram16_rightRows.map Grid.ofRows
private theorem box12286_12_gram16_right_eq : splitChild? row12286Orientation.signs box12286_12_gram16_run0 0 0 5 6 (84191269740592) true = box12286_12_gram16_right := by decide +kernel

private def box12286_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram16_left.bind (run row12286Orientation.signs 16 0x97419170741074ba74b9b498409797b670b6b4a674a6b0868695b965b8658465))).map Grid.toRows)
private def box12286_12_gram17_run0 : Option (Grid 12) := box12286_12_gram17_run0Rows.map Grid.ofRows
private theorem box12286_12_gram17_run0_eq : (box12286_12_gram16_left.bind (run row12286Orientation.signs 16 0x97419170741074ba74b9b498409797b670b6b4a674a6b0868695b965b8658465)) = box12286_12_gram17_run0 := by decide +kernel

private theorem box12286_12_gram17_run : box12286_12_gram16_left.bind (run row12286Orientation.signs 16 0x97419170741074ba74b9b498409797b670b6b4a674a6b0868695b965b8658465) = box12286_12_gram17_run0 :=
  box12286_12_gram17_run0_eq

def box12286_12_gram17 : Tree 12 := .close 16 0x97419170741074ba74b9b498409797b670b6b4a674a6b0868695b965b8658465
private theorem box12286_12_gram17_checked : box12286_12_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram17_run (by decide +kernel)

private def box12286_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram16_right.bind (run row12286Orientation.signs 19 0xa0949052a042504240714031431074a942a9a9b697b670b674a6b086b8958695b96592654065))).map Grid.toRows)
private def box12286_12_gram18_run0 : Option (Grid 12) := box12286_12_gram18_run0Rows.map Grid.ofRows
private theorem box12286_12_gram18_run0_eq : (box12286_12_gram16_right.bind (run row12286Orientation.signs 19 0xa0949052a042504240714031431074a942a9a9b697b670b674a6b086b8958695b96592654065)) = box12286_12_gram18_run0 := by decide +kernel

private theorem box12286_12_gram18_run : box12286_12_gram16_right.bind (run row12286Orientation.signs 19 0xa0949052a042504240714031431074a942a9a9b697b670b674a6b086b8958695b96592654065) = box12286_12_gram18_run0 :=
  box12286_12_gram18_run0_eq

def box12286_12_gram18 : Tree 12 := .close 19 0xa0949052a042504240714031431074a942a9a9b697b670b674a6b086b8958695b96592654065
private theorem box12286_12_gram18_checked : box12286_12_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram18_run (by decide +kernel)

def box12286_12_gram16 : Tree 12 := .split 8 0x40314310a076a9b7a7b697b670b6b086 5 6 (84191269740592) box12286_12_gram17 box12286_12_gram18
private theorem box12286_12_gram16_checked : box12286_12_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram16_run box12286_12_gram16_left_eq box12286_12_gram16_right_eq box12286_12_gram17_checked box12286_12_gram18_checked

def box12286_12_gram14 : Tree 12 := .split 16 0x5386632032102130326040656082508290524296508686956495829592655360 6 11 (-102066416314874) box12286_12_gram15 box12286_12_gram16
private theorem box12286_12_gram14_checked : box12286_12_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram14_run box12286_12_gram14_left_eq box12286_12_gram14_right_eq box12286_12_gram15_checked box12286_12_gram16_checked

def box12286_12_gram12 : Tree 12 := .split 2 0xa7b63210 5 6 (76025504537507) box12286_12_gram13 box12286_12_gram14
private theorem box12286_12_gram12_checked : box12286_12_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box12286_12_gram12_run box12286_12_gram12_left_eq box12286_12_gram12_right_eq box12286_12_gram13_checked box12286_12_gram14_checked

private def box12286_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram11_right.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_12_gram19_run0 : Option (Grid 12) := box12286_12_gram19_run0Rows.map Grid.ofRows
private theorem box12286_12_gram19_run0_eq : (box12286_12_gram11_right.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_12_gram19_run0 := by decide +kernel

private theorem box12286_12_gram19_run : box12286_12_gram11_right.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_12_gram19_run0 :=
  box12286_12_gram19_run0_eq

private def box12286_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram19_run0 0 0 5 6 (76025504537507) false).map Grid.toRows)
private def box12286_12_gram19_left : Option (Grid 12) := box12286_12_gram19_leftRows.map Grid.ofRows
private theorem box12286_12_gram19_left_eq : splitChild? row12286Orientation.signs box12286_12_gram19_run0 0 0 5 6 (76025504537507) false = box12286_12_gram19_left := by decide +kernel

private def box12286_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram19_run0 0 0 5 6 (76025504537507) true).map Grid.toRows)
private def box12286_12_gram19_right : Option (Grid 12) := box12286_12_gram19_rightRows.map Grid.ofRows
private theorem box12286_12_gram19_right_eq : splitChild? row12286Orientation.signs box12286_12_gram19_run0 0 0 5 6 (76025504537507) true = box12286_12_gram19_right := by decide +kernel

private def box12286_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram19_left.bind (run row12286Orientation.signs 24 0x654151b06170b13061306320b120512064bab49860b7b39770b650b6b0865086b0766495b285b965b865846582658652))).map Grid.toRows)
private def box12286_12_gram20_run0 : Option (Grid 12) := box12286_12_gram20_run0Rows.map Grid.ofRows
private theorem box12286_12_gram20_run0_eq : (box12286_12_gram19_left.bind (run row12286Orientation.signs 24 0x654151b06170b13061306320b120512064bab49860b7b39770b650b6b0865086b0766495b285b965b865846582658652)) = box12286_12_gram20_run0 := by decide +kernel

private theorem box12286_12_gram20_run : box12286_12_gram19_left.bind (run row12286Orientation.signs 24 0x654151b06170b13061306320b120512064bab49860b7b39770b650b6b0865086b0766495b285b965b865846582658652) = box12286_12_gram20_run0 :=
  box12286_12_gram20_run0_eq

def box12286_12_gram20 : Tree 12 := .close 24 0x654151b06170b13061306320b120512064bab49860b7b39770b650b6b0865086b0766495b285b965b865846582658652
private theorem box12286_12_gram20_checked : box12286_12_gram20.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram20_run (by decide +kernel)

private def box12286_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram19_right.bind (run row12286Orientation.signs 21 0xa17661a4a194a172917061306320a9b672b670b6b086b865b2659052a9b7b296508686956495b9659265))).map Grid.toRows)
private def box12286_12_gram21_run0 : Option (Grid 12) := box12286_12_gram21_run0Rows.map Grid.ofRows
private theorem box12286_12_gram21_run0_eq : (box12286_12_gram19_right.bind (run row12286Orientation.signs 21 0xa17661a4a194a172917061306320a9b672b670b6b086b865b2659052a9b7b296508686956495b9659265)) = box12286_12_gram21_run0 := by decide +kernel

private theorem box12286_12_gram21_run : box12286_12_gram19_right.bind (run row12286Orientation.signs 21 0xa17661a4a194a172917061306320a9b672b670b6b086b865b2659052a9b7b296508686956495b9659265) = box12286_12_gram21_run0 :=
  box12286_12_gram21_run0_eq

def box12286_12_gram21 : Tree 12 := .close 21 0xa17661a4a194a172917061306320a9b672b670b6b086b865b2659052a9b7b296508686956495b9659265
private theorem box12286_12_gram21_checked : box12286_12_gram21.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram21_run (by decide +kernel)

def box12286_12_gram19 : Tree 12 := .split 1 0xa7b6 5 6 (76025504537507) box12286_12_gram20 box12286_12_gram21
private theorem box12286_12_gram19_checked : box12286_12_gram19.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram19_run box12286_12_gram19_left_eq box12286_12_gram19_right_eq box12286_12_gram20_checked box12286_12_gram21_checked

def box12286_12_gram11 : Tree 12 := .split 17 0x21303210326021306582608250623260869582959265658260828695829592656582 6 11 (-91283808481957) box12286_12_gram12 box12286_12_gram19
private theorem box12286_12_gram11_checked : box12286_12_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box12286_12_gram11_run box12286_12_gram11_left_eq box12286_12_gram11_right_eq box12286_12_gram12_checked box12286_12_gram19_checked

private def box12286_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram10_right.bind (run row12286Orientation.signs 13 0x21303210213032102130321021303260608264a5869582959265))).map Grid.toRows)
private def box12286_12_gram22_run0 : Option (Grid 12) := box12286_12_gram22_run0Rows.map Grid.ofRows
private theorem box12286_12_gram22_run0_eq : (box12286_12_gram10_right.bind (run row12286Orientation.signs 13 0x21303210213032102130321021303260608264a5869582959265)) = box12286_12_gram22_run0 := by decide +kernel

private theorem box12286_12_gram22_run : box12286_12_gram10_right.bind (run row12286Orientation.signs 13 0x21303210213032102130321021303260608264a5869582959265) = box12286_12_gram22_run0 :=
  box12286_12_gram22_run0_eq

private def box12286_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram22_run0 0 0 6 11 (-91283808481957) false).map Grid.toRows)
private def box12286_12_gram22_left : Option (Grid 12) := box12286_12_gram22_leftRows.map Grid.ofRows
private theorem box12286_12_gram22_left_eq : splitChild? row12286Orientation.signs box12286_12_gram22_run0 0 0 6 11 (-91283808481957) false = box12286_12_gram22_left := by decide +kernel

private def box12286_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram22_run0 0 0 6 11 (-91283808481957) true).map Grid.toRows)
private def box12286_12_gram22_right : Option (Grid 12) := box12286_12_gram22_rightRows.map Grid.ofRows
private theorem box12286_12_gram22_right_eq : splitChild? row12286Orientation.signs box12286_12_gram22_run0 0 0 6 11 (-91283808481957) true = box12286_12_gram22_right := by decide +kernel

private def box12286_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram22_left.bind (run row12286Orientation.signs 7 0x42a5a7b6a5b672b6613063203210))).map Grid.toRows)
private def box12286_12_gram23_run0 : Option (Grid 12) := box12286_12_gram23_run0Rows.map Grid.ofRows
private theorem box12286_12_gram23_run0_eq : (box12286_12_gram22_left.bind (run row12286Orientation.signs 7 0x42a5a7b6a5b672b6613063203210)) = box12286_12_gram23_run0 := by decide +kernel

private theorem box12286_12_gram23_run : box12286_12_gram22_left.bind (run row12286Orientation.signs 7 0x42a5a7b6a5b672b6613063203210) = box12286_12_gram23_run0 :=
  box12286_12_gram23_run0_eq

private def box12286_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram23_run0 0 0 5 6 (110910915256546) false).map Grid.toRows)
private def box12286_12_gram23_left : Option (Grid 12) := box12286_12_gram23_leftRows.map Grid.ofRows
private theorem box12286_12_gram23_left_eq : splitChild? row12286Orientation.signs box12286_12_gram23_run0 0 0 5 6 (110910915256546) false = box12286_12_gram23_left := by decide +kernel

private def box12286_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram23_run0 0 0 5 6 (110910915256546) true).map Grid.toRows)
private def box12286_12_gram23_right : Option (Grid 12) := box12286_12_gram23_rightRows.map Grid.ofRows
private theorem box12286_12_gram23_right_eq : splitChild? row12286Orientation.signs box12286_12_gram23_run0 0 0 5 6 (110910915256546) true = box12286_12_gram23_right := by decide +kernel

private def box12286_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram23_left.bind (run row12286Orientation.signs 32 0xa57375437562a542a3425342427142517241742143212130321074a64296745364535142425143212130431053863286a37651427261425140316130632051204310508640656082508251425360a5b675b642965086869582959265))).map Grid.toRows)
private def box12286_12_gram24_run0 : Option (Grid 12) := box12286_12_gram24_run0Rows.map Grid.ofRows
private theorem box12286_12_gram24_run0_eq : (box12286_12_gram23_left.bind (run row12286Orientation.signs 32 0xa57375437562a542a3425342427142517241742143212130321074a64296745364535142425143212130431053863286a37651427261425140316130632051204310508640656082508251425360a5b675b642965086869582959265)) = box12286_12_gram24_run0 := by decide +kernel

private def box12286_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram24_run0.bind (run row12286Orientation.signs 14 0xa57375437562a542a3425342427142517241742143212130321074a6))).map Grid.toRows)
private def box12286_12_gram24_run32 : Option (Grid 12) := box12286_12_gram24_run32Rows.map Grid.ofRows
private theorem box12286_12_gram24_run32_eq : (box12286_12_gram24_run0.bind (run row12286Orientation.signs 14 0xa57375437562a542a3425342427142517241742143212130321074a6)) = box12286_12_gram24_run32 := by decide +kernel

private theorem box12286_12_gram24_run : box12286_12_gram23_left.bind (run row12286Orientation.signs 46 0xa57375437562a542a3425342427142517241742143212130321074a64296745364535142425143212130431053863286a37651427261425140316130632051204310508640656082508251425360a5b675b642965086869582959265) = box12286_12_gram24_run32 :=
  run_from_eq row12286Orientation.signs 32 14 0xa57375437562a542a3425342427142517241742143212130321074a64296745364535142425143212130431053863286a37651427261425140316130632051204310508640656082508251425360a5b675b642965086869582959265 box12286_12_gram24_run0_eq (box12286_12_gram24_run32_eq)

def box12286_12_gram24 : Tree 12 := .close 46 0xa57375437562a542a3425342427142517241742143212130321074a64296745364535142425143212130431053863286a37651427261425140316130632051204310508640656082508251425360a5b675b642965086869582959265
private theorem box12286_12_gram24_checked : box12286_12_gram24.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram24_run (by decide +kernel)

private def box12286_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram23_right.bind (run row12286Orientation.signs 29 0x5461645151606130632061bab197b1655174a15491b2608251425042b1205120b197a5b675b674a64296b086508664a58695b2958295b2659265))).map Grid.toRows)
private def box12286_12_gram25_run0 : Option (Grid 12) := box12286_12_gram25_run0Rows.map Grid.ofRows
private theorem box12286_12_gram25_run0_eq : (box12286_12_gram23_right.bind (run row12286Orientation.signs 29 0x5461645151606130632061bab197b1655174a15491b2608251425042b1205120b197a5b675b674a64296b086508664a58695b2958295b2659265)) = box12286_12_gram25_run0 := by decide +kernel

private theorem box12286_12_gram25_run : box12286_12_gram23_right.bind (run row12286Orientation.signs 29 0x5461645151606130632061bab197b1655174a15491b2608251425042b1205120b197a5b675b674a64296b086508664a58695b2958295b2659265) = box12286_12_gram25_run0 :=
  box12286_12_gram25_run0_eq

def box12286_12_gram25 : Tree 12 := .close 29 0x5461645151606130632061bab197b1655174a15491b2608251425042b1205120b197a5b675b674a64296b086508664a58695b2958295b2659265
private theorem box12286_12_gram25_checked : box12286_12_gram25.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram25_run (by decide +kernel)

def box12286_12_gram23 : Tree 12 := .split 7 0x42a5a7b6a5b672b6613063203210 5 6 (110910915256546) box12286_12_gram24 box12286_12_gram25
private theorem box12286_12_gram23_checked : box12286_12_gram23.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box12286_12_gram23_run box12286_12_gram23_left_eq box12286_12_gram23_right_eq box12286_12_gram24_checked box12286_12_gram25_checked

private def box12286_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram22_right.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_12_gram26_run0 : Option (Grid 12) := box12286_12_gram26_run0Rows.map Grid.ofRows
private theorem box12286_12_gram26_run0_eq : (box12286_12_gram22_right.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_12_gram26_run0 := by decide +kernel

private theorem box12286_12_gram26_run : box12286_12_gram22_right.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_12_gram26_run0 :=
  box12286_12_gram26_run0_eq

private def box12286_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram26_run0 0 0 5 6 (110910915256546) false).map Grid.toRows)
private def box12286_12_gram26_left : Option (Grid 12) := box12286_12_gram26_leftRows.map Grid.ofRows
private theorem box12286_12_gram26_left_eq : splitChild? row12286Orientation.signs box12286_12_gram26_run0 0 0 5 6 (110910915256546) false = box12286_12_gram26_left := by decide +kernel

private def box12286_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram26_run0 0 0 5 6 (110910915256546) true).map Grid.toRows)
private def box12286_12_gram26_right : Option (Grid 12) := box12286_12_gram26_rightRows.map Grid.ofRows
private theorem box12286_12_gram26_right_eq : splitChild? row12286Orientation.signs box12286_12_gram26_run0 0 0 5 6 (110910915256546) true = box12286_12_gram26_right := by decide +kernel

private def box12286_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram26_left.bind (run row12286Orientation.signs 32 0xa17661546453a1425142425143216130213063203210429664535142432121304310538632864031632051204310406560825082536042965086869582959265))).map Grid.toRows)
private def box12286_12_gram27_run0 : Option (Grid 12) := box12286_12_gram27_run0Rows.map Grid.ofRows
private theorem box12286_12_gram27_run0_eq : (box12286_12_gram26_left.bind (run row12286Orientation.signs 32 0xa17661546453a1425142425143216130213063203210429664535142432121304310538632864031632051204310406560825082536042965086869582959265)) = box12286_12_gram27_run0 := by decide +kernel

private theorem box12286_12_gram27_run : box12286_12_gram26_left.bind (run row12286Orientation.signs 32 0xa17661546453a1425142425143216130213063203210429664535142432121304310538632864031632051204310406560825082536042965086869582959265) = box12286_12_gram27_run0 :=
  box12286_12_gram27_run0_eq

def box12286_12_gram27 : Tree 12 := .close 32 0xa17661546453a1425142425143216130213063203210429664535142432121304310538632864031632051204310406560825082536042965086869582959265
private theorem box12286_12_gram27_checked : box12286_12_gram27.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram27_run (by decide +kernel)

private def box12286_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram26_right.bind (run row12286Orientation.signs 30 0xa142a1324251a2415421a3212130a120a3b742963286b376a0766452a1424251b3606320512070b6b0865086b07660825142429664a5869582959265))).map Grid.toRows)
private def box12286_12_gram28_run0 : Option (Grid 12) := box12286_12_gram28_run0Rows.map Grid.ofRows
private theorem box12286_12_gram28_run0_eq : (box12286_12_gram26_right.bind (run row12286Orientation.signs 30 0xa142a1324251a2415421a3212130a120a3b742963286b376a0766452a1424251b3606320512070b6b0865086b07660825142429664a5869582959265)) = box12286_12_gram28_run0 := by decide +kernel

private theorem box12286_12_gram28_run : box12286_12_gram26_right.bind (run row12286Orientation.signs 30 0xa142a1324251a2415421a3212130a120a3b742963286b376a0766452a1424251b3606320512070b6b0865086b07660825142429664a5869582959265) = box12286_12_gram28_run0 :=
  box12286_12_gram28_run0_eq

def box12286_12_gram28 : Tree 12 := .close 30 0xa142a1324251a2415421a3212130a120a3b742963286b376a0766452a1424251b3606320512070b6b0865086b07660825142429664a5869582959265
private theorem box12286_12_gram28_checked : box12286_12_gram28.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram28_run (by decide +kernel)

def box12286_12_gram26 : Tree 12 := .split 1 0xa7b6 5 6 (110910915256546) box12286_12_gram27 box12286_12_gram28
private theorem box12286_12_gram26_checked : box12286_12_gram26.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram26_run box12286_12_gram26_left_eq box12286_12_gram26_right_eq box12286_12_gram27_checked box12286_12_gram28_checked

def box12286_12_gram22 : Tree 12 := .split 13 0x21303210213032102130321021303260608264a5869582959265 6 11 (-91283808481957) box12286_12_gram23 box12286_12_gram26
private theorem box12286_12_gram22_checked : box12286_12_gram22.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram22_run box12286_12_gram22_left_eq box12286_12_gram22_right_eq box12286_12_gram23_checked box12286_12_gram26_checked

def box12286_12_gram10 : Tree 12 := .split 1 0xb062 5 6 (92357034943677) box12286_12_gram11 box12286_12_gram22
private theorem box12286_12_gram10_checked : box12286_12_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box12286_12_gram10_run box12286_12_gram10_left_eq box12286_12_gram10_right_eq box12286_12_gram11_checked box12286_12_gram22_checked

private def box12286_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram9_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12286_12_gram29_run0 : Option (Grid 12) := box12286_12_gram29_run0Rows.map Grid.ofRows
private theorem box12286_12_gram29_run0_eq : (box12286_12_gram9_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6)) = box12286_12_gram29_run0 := by decide +kernel

private theorem box12286_12_gram29_run : box12286_12_gram9_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6) = box12286_12_gram29_run0 :=
  box12286_12_gram29_run0_eq

def box12286_12_gram29 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12286_12_gram29_checked : box12286_12_gram29.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram29_run (by decide +kernel)

def box12286_12_gram9 : Tree 12 := .split 0 0x0 6 11 (-69718592816124) box12286_12_gram10 box12286_12_gram29
private theorem box12286_12_gram9_checked : box12286_12_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box12286_12_gram9_run box12286_12_gram9_left_eq box12286_12_gram9_right_eq box12286_12_gram10_checked box12286_12_gram29_checked

private def box12286_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram8_right.bind (run row12286Orientation.signs 2 0x64a5a765))).map Grid.toRows)
private def box12286_12_gram30_run0 : Option (Grid 12) := box12286_12_gram30_run0Rows.map Grid.ofRows
private theorem box12286_12_gram30_run0_eq : (box12286_12_gram8_right.bind (run row12286Orientation.signs 2 0x64a5a765)) = box12286_12_gram30_run0 := by decide +kernel

private theorem box12286_12_gram30_run : box12286_12_gram8_right.bind (run row12286Orientation.signs 2 0x64a5a765) = box12286_12_gram30_run0 :=
  box12286_12_gram30_run0_eq

private def box12286_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram30_run0 0 0 6 11 (-69718592816124) false).map Grid.toRows)
private def box12286_12_gram30_left : Option (Grid 12) := box12286_12_gram30_leftRows.map Grid.ofRows
private theorem box12286_12_gram30_left_eq : splitChild? row12286Orientation.signs box12286_12_gram30_run0 0 0 6 11 (-69718592816124) false = box12286_12_gram30_left := by decide +kernel

private def box12286_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_12_gram30_run0 0 0 6 11 (-69718592816124) true).map Grid.toRows)
private def box12286_12_gram30_right : Option (Grid 12) := box12286_12_gram30_rightRows.map Grid.ofRows
private theorem box12286_12_gram30_right_eq : splitChild? row12286Orientation.signs box12286_12_gram30_run0 0 0 6 11 (-69718592816124) true = box12286_12_gram30_right := by decide +kernel

private def box12286_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram30_left.bind (run row12286Orientation.signs 32 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b865608232602130a5b64296508692b5b69586958295b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865))).map Grid.toRows)
private def box12286_12_gram31_run0 : Option (Grid 12) := box12286_12_gram31_run0Rows.map Grid.ofRows
private theorem box12286_12_gram31_run0_eq : (box12286_12_gram30_left.bind (run row12286Orientation.signs 32 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b865608232602130a5b64296508692b5b69586958295b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865)) = box12286_12_gram31_run0 := by decide +kernel

private def box12286_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram31_run0.bind (run row12286Orientation.signs 32 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b86560823260))).map Grid.toRows)
private def box12286_12_gram31_run32 : Option (Grid 12) := box12286_12_gram31_run32Rows.map Grid.ofRows
private theorem box12286_12_gram31_run32_eq : (box12286_12_gram31_run0.bind (run row12286Orientation.signs 32 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b86560823260)) = box12286_12_gram31_run32 := by decide +kernel

private def box12286_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram31_run32.bind (run row12286Orientation.signs 4 0xa17661a4a142a132))).map Grid.toRows)
private def box12286_12_gram31_run64 : Option (Grid 12) := box12286_12_gram31_run64Rows.map Grid.ofRows
private theorem box12286_12_gram31_run64_eq : (box12286_12_gram31_run32.bind (run row12286Orientation.signs 4 0xa17661a4a142a132)) = box12286_12_gram31_run64 := by decide +kernel

private theorem box12286_12_gram31_run : box12286_12_gram30_left.bind (run row12286Orientation.signs 68 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b865608232602130a5b64296508692b5b69586958295b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865) = box12286_12_gram31_run64 :=
  run_from_eq row12286Orientation.signs 32 36 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b865608232602130a5b64296508692b5b69586958295b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865 box12286_12_gram31_run0_eq (run_from_eq row12286Orientation.signs 32 4 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b86560823260 box12286_12_gram31_run32_eq (box12286_12_gram31_run64_eq))

def box12286_12_gram31 : Tree 12 := .close 68 0xa17661a4a142a1324251a321326061302130632051203210a3b74296508692b58695b385b265926560825362a14251425360326021306320321065b942a58295b985b865608232602130a5b64296508692b5b69586958295b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865
private theorem box12286_12_gram31_checked : box12286_12_gram31.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box12286_12_gram31_run (by decide +kernel)

private def box12286_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_12_gram30_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12286_12_gram32_run0 : Option (Grid 12) := box12286_12_gram32_run0Rows.map Grid.ofRows
private theorem box12286_12_gram32_run0_eq : (box12286_12_gram30_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6)) = box12286_12_gram32_run0 := by decide +kernel

private theorem box12286_12_gram32_run : box12286_12_gram30_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6) = box12286_12_gram32_run0 :=
  box12286_12_gram32_run0_eq

def box12286_12_gram32 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12286_12_gram32_checked : box12286_12_gram32.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box12286_12_gram32_run (by decide +kernel)

def box12286_12_gram30 : Tree 12 := .split 2 0x64a5a765 6 11 (-69718592816124) box12286_12_gram31 box12286_12_gram32
private theorem box12286_12_gram30_checked : box12286_12_gram30.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram30_run box12286_12_gram30_left_eq box12286_12_gram30_right_eq box12286_12_gram31_checked box12286_12_gram32_checked

def box12286_12_gram8 : Tree 12 := .split 1 0x3210 5 6 (129464795569416) box12286_12_gram9 box12286_12_gram30
private theorem box12286_12_gram8_checked : box12286_12_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_12_gram8_run box12286_12_gram8_left_eq box12286_12_gram8_right_eq box12286_12_gram9_checked box12286_12_gram30_checked

def box12286_12_gram0 : Tree 12 := .split 9 0x2130321021303260321074b965a260824031 6 11 (-112849024147790) box12286_12_gram1 box12286_12_gram8
private theorem box12286_12_gram0_checked : box12286_12_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_12_start = true :=
  Tree.checkToFrom_split_eq box12286_12_gram0_run box12286_12_gram0_left_eq box12286_12_gram0_right_eq box12286_12_gram1_checked box12286_12_gram8_checked

def box12286_12 : CoherenceTree 12 := .box box12286_12_gram0

theorem box12286_12_checked : box12286_12.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12286_12_gram0)
    box12286_12_start_eq box12286_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
