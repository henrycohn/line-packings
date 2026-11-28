module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12286_7_start : Option (Grid 12) := box12286_7_startRows.map Grid.ofRows
private theorem box12286_7_start_eq : (some (angleStart row12286Pattern row12286Cuts (206373934487043, 206743370393976))) = box12286_7_start := by decide +kernel

private def box12286_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_start.bind (run row12286Orientation.signs 12 0x2130321021303210213032102130b2a5b062326065826082))).map Grid.toRows)
private def box12286_7_gram0_run0 : Option (Grid 12) := box12286_7_gram0_run0Rows.map Grid.ofRows
private theorem box12286_7_gram0_run0_eq : (box12286_7_start.bind (run row12286Orientation.signs 12 0x2130321021303210213032102130b2a5b062326065826082)) = box12286_7_gram0_run0 := by decide +kernel

private theorem box12286_7_gram0_run : box12286_7_start.bind (run row12286Orientation.signs 12 0x2130321021303210213032102130b2a5b062326065826082) = box12286_7_gram0_run0 :=
  box12286_7_gram0_run0_eq

private def box12286_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram0_run0 0 0 6 11 (-113338388246312) false).map Grid.toRows)
private def box12286_7_gram0_left : Option (Grid 12) := box12286_7_gram0_leftRows.map Grid.ofRows
private theorem box12286_7_gram0_left_eq : splitChild? row12286Orientation.signs box12286_7_gram0_run0 0 0 6 11 (-113338388246312) false = box12286_7_gram0_left := by decide +kernel

private def box12286_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram0_run0 0 0 6 11 (-113338388246312) true).map Grid.toRows)
private def box12286_7_gram0_right : Option (Grid 12) := box12286_7_gram0_rightRows.map Grid.ofRows
private theorem box12286_7_gram0_right_eq : splitChild? row12286Orientation.signs box12286_7_gram0_run0 0 0 6 11 (-113338388246312) true = box12286_7_gram0_right := by decide +kernel

private def box12286_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram0_left.bind (run row12286Orientation.signs 12 0x51424251514242515142512042965086926564ba65b964b9))).map Grid.toRows)
private def box12286_7_gram1_run0 : Option (Grid 12) := box12286_7_gram1_run0Rows.map Grid.ofRows
private theorem box12286_7_gram1_run0_eq : (box12286_7_gram0_left.bind (run row12286Orientation.signs 12 0x51424251514242515142512042965086926564ba65b964b9)) = box12286_7_gram1_run0 := by decide +kernel

private theorem box12286_7_gram1_run : box12286_7_gram0_left.bind (run row12286Orientation.signs 12 0x51424251514242515142512042965086926564ba65b964b9) = box12286_7_gram1_run0 :=
  box12286_7_gram1_run0_eq

private def box12286_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram1_run0 0 0 5 6 (93103988311983) false).map Grid.toRows)
private def box12286_7_gram1_left : Option (Grid 12) := box12286_7_gram1_leftRows.map Grid.ofRows
private theorem box12286_7_gram1_left_eq : splitChild? row12286Orientation.signs box12286_7_gram1_run0 0 0 5 6 (93103988311983) false = box12286_7_gram1_left := by decide +kernel

private def box12286_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram1_run0 0 0 5 6 (93103988311983) true).map Grid.toRows)
private def box12286_7_gram1_right : Option (Grid 12) := box12286_7_gram1_rightRows.map Grid.ofRows
private theorem box12286_7_gram1_right_eq : splitChild? row12286Orientation.signs box12286_7_gram1_run0 0 0 5 6 (93103988311983) true = box12286_7_gram1_right := by decide +kernel

private def box12286_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram1_left.bind (run row12286Orientation.signs 32 0x41a6a1766154a142514264514251a721613063205120a7b64296508686956495b685b86561a465826082a1425142425151204296869564958295b68592655062))).map Grid.toRows)
private def box12286_7_gram2_run0 : Option (Grid 12) := box12286_7_gram2_run0Rows.map Grid.ofRows
private theorem box12286_7_gram2_run0_eq : (box12286_7_gram1_left.bind (run row12286Orientation.signs 32 0x41a6a1766154a142514264514251a721613063205120a7b64296508686956495b685b86561a465826082a1425142425151204296869564958295b68592655062)) = box12286_7_gram2_run0 := by decide +kernel

private theorem box12286_7_gram2_run : box12286_7_gram1_left.bind (run row12286Orientation.signs 32 0x41a6a1766154a142514264514251a721613063205120a7b64296508686956495b685b86561a465826082a1425142425151204296869564958295b68592655062) = box12286_7_gram2_run0 :=
  box12286_7_gram2_run0_eq

def box12286_7_gram2 : Tree 12 := .close 32 0x41a6a1766154a142514264514251a721613063205120a7b64296508686956495b685b86561a465826082a1425142425151204296869564958295b68592655062
private theorem box12286_7_gram2_checked : box12286_7_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box12286_7_gram2_run (by decide +kernel)

private def box12286_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_7_gram3_run0 : Option (Grid 12) := box12286_7_gram3_run0Rows.map Grid.ofRows
private theorem box12286_7_gram3_run0_eq : (box12286_7_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_7_gram3_run0 := by decide +kernel

private theorem box12286_7_gram3_run : box12286_7_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_7_gram3_run0 :=
  box12286_7_gram3_run0_eq

def box12286_7_gram3 : Tree 12 := .close 1 0xb065
private theorem box12286_7_gram3_checked : box12286_7_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_7_gram3_run (by decide +kernel)

def box12286_7_gram1 : Tree 12 := .split 12 0x51424251514242515142512042965086926564ba65b964b9 5 6 (93103988311983) box12286_7_gram2 box12286_7_gram3
private theorem box12286_7_gram1_checked : box12286_7_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_7_gram1_run box12286_7_gram1_left_eq box12286_7_gram1_right_eq box12286_7_gram2_checked box12286_7_gram3_checked

private def box12286_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210))).map Grid.toRows)
private def box12286_7_gram4_run0 : Option (Grid 12) := box12286_7_gram4_run0Rows.map Grid.ofRows
private theorem box12286_7_gram4_run0_eq : (box12286_7_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210)) = box12286_7_gram4_run0 := by decide +kernel

private theorem box12286_7_gram4_run : box12286_7_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210) = box12286_7_gram4_run0 :=
  box12286_7_gram4_run0_eq

private def box12286_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram4_run0 0 0 5 6 (128729686645062) false).map Grid.toRows)
private def box12286_7_gram4_left : Option (Grid 12) := box12286_7_gram4_leftRows.map Grid.ofRows
private theorem box12286_7_gram4_left_eq : splitChild? row12286Orientation.signs box12286_7_gram4_run0 0 0 5 6 (128729686645062) false = box12286_7_gram4_left := by decide +kernel

private def box12286_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram4_run0 0 0 5 6 (128729686645062) true).map Grid.toRows)
private def box12286_7_gram4_right : Option (Grid 12) := box12286_7_gram4_rightRows.map Grid.ofRows
private theorem box12286_7_gram4_right_eq : splitChild? row12286Orientation.signs box12286_7_gram4_run0 0 0 5 6 (128729686645062) true = box12286_7_gram4_right := by decide +kernel

private def box12286_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram4_left.bind (run row12286Orientation.signs 1 0x9265))).map Grid.toRows)
private def box12286_7_gram5_run0 : Option (Grid 12) := box12286_7_gram5_run0Rows.map Grid.ofRows
private theorem box12286_7_gram5_run0_eq : (box12286_7_gram4_left.bind (run row12286Orientation.signs 1 0x9265)) = box12286_7_gram5_run0 := by decide +kernel

private theorem box12286_7_gram5_run : box12286_7_gram4_left.bind (run row12286Orientation.signs 1 0x9265) = box12286_7_gram5_run0 :=
  box12286_7_gram5_run0_eq

private def box12286_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram5_run0 0 0 6 11 (-67242494859546) false).map Grid.toRows)
private def box12286_7_gram5_left : Option (Grid 12) := box12286_7_gram5_leftRows.map Grid.ofRows
private theorem box12286_7_gram5_left_eq : splitChild? row12286Orientation.signs box12286_7_gram5_run0 0 0 6 11 (-67242494859546) false = box12286_7_gram5_left := by decide +kernel

private def box12286_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram5_run0 0 0 6 11 (-67242494859546) true).map Grid.toRows)
private def box12286_7_gram5_right : Option (Grid 12) := box12286_7_gram5_rightRows.map Grid.ofRows
private theorem box12286_7_gram5_right_eq : splitChild? row12286Orientation.signs box12286_7_gram5_run0 0 0 6 11 (-67242494859546) true = box12286_7_gram5_right := by decide +kernel

private def box12286_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_7_gram6_run0 : Option (Grid 12) := box12286_7_gram6_run0Rows.map Grid.ofRows
private theorem box12286_7_gram6_run0_eq : (box12286_7_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_7_gram6_run0 := by decide +kernel

private theorem box12286_7_gram6_run : box12286_7_gram5_left.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_7_gram6_run0 :=
  box12286_7_gram6_run0_eq

private def box12286_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram6_run0 0 0 5 6 (89722844770605) false).map Grid.toRows)
private def box12286_7_gram6_left : Option (Grid 12) := box12286_7_gram6_leftRows.map Grid.ofRows
private theorem box12286_7_gram6_left_eq : splitChild? row12286Orientation.signs box12286_7_gram6_run0 0 0 5 6 (89722844770605) false = box12286_7_gram6_left := by decide +kernel

private def box12286_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram6_run0 0 0 5 6 (89722844770605) true).map Grid.toRows)
private def box12286_7_gram6_right : Option (Grid 12) := box12286_7_gram6_rightRows.map Grid.ofRows
private theorem box12286_7_gram6_right_eq : splitChild? row12286Orientation.signs box12286_7_gram6_run0 0 0 5 6 (89722844770605) true = box12286_7_gram6_right := by decide +kernel

private def box12286_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram6_left.bind (run row12286Orientation.signs 32 0x603161306320631032106154514264514251613021306320512032106194508291525142425132602130608251423260512042965086869565826082649582959265))).map Grid.toRows)
private def box12286_7_gram7_run0 : Option (Grid 12) := box12286_7_gram7_run0Rows.map Grid.ofRows
private theorem box12286_7_gram7_run0_eq : (box12286_7_gram6_left.bind (run row12286Orientation.signs 32 0x603161306320631032106154514264514251613021306320512032106194508291525142425132602130608251423260512042965086869565826082649582959265)) = box12286_7_gram7_run0 := by decide +kernel

private def box12286_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram7_run0.bind (run row12286Orientation.signs 1 0x6031))).map Grid.toRows)
private def box12286_7_gram7_run32 : Option (Grid 12) := box12286_7_gram7_run32Rows.map Grid.ofRows
private theorem box12286_7_gram7_run32_eq : (box12286_7_gram7_run0.bind (run row12286Orientation.signs 1 0x6031)) = box12286_7_gram7_run32 := by decide +kernel

private theorem box12286_7_gram7_run : box12286_7_gram6_left.bind (run row12286Orientation.signs 33 0x603161306320631032106154514264514251613021306320512032106194508291525142425132602130608251423260512042965086869565826082649582959265) = box12286_7_gram7_run32 :=
  run_from_eq row12286Orientation.signs 32 1 0x603161306320631032106154514264514251613021306320512032106194508291525142425132602130608251423260512042965086869565826082649582959265 box12286_7_gram7_run0_eq (box12286_7_gram7_run32_eq)

def box12286_7_gram7 : Tree 12 := .close 33 0x603161306320631032106154514264514251613021306320512032106194508291525142425132602130608251423260512042965086869565826082649582959265
private theorem box12286_7_gram7_checked : box12286_7_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_7_gram7_run (by decide +kernel)

private def box12286_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram6_right.bind (run row12286Orientation.signs 32 0xa2414296a176615451426451425142966194645291525142425161302130632032104296645251424251213032103286514242512130632032105142425121303260512050866082429664a5869582959265))).map Grid.toRows)
private def box12286_7_gram8_run0 : Option (Grid 12) := box12286_7_gram8_run0Rows.map Grid.ofRows
private theorem box12286_7_gram8_run0_eq : (box12286_7_gram6_right.bind (run row12286Orientation.signs 32 0xa2414296a176615451426451425142966194645291525142425161302130632032104296645251424251213032103286514242512130632032105142425121303260512050866082429664a5869582959265)) = box12286_7_gram8_run0 := by decide +kernel

private def box12286_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram8_run0.bind (run row12286Orientation.signs 9 0xa2414296a176615451426451425142966194))).map Grid.toRows)
private def box12286_7_gram8_run32 : Option (Grid 12) := box12286_7_gram8_run32Rows.map Grid.ofRows
private theorem box12286_7_gram8_run32_eq : (box12286_7_gram8_run0.bind (run row12286Orientation.signs 9 0xa2414296a176615451426451425142966194)) = box12286_7_gram8_run32 := by decide +kernel

private theorem box12286_7_gram8_run : box12286_7_gram6_right.bind (run row12286Orientation.signs 41 0xa2414296a176615451426451425142966194645291525142425161302130632032104296645251424251213032103286514242512130632032105142425121303260512050866082429664a5869582959265) = box12286_7_gram8_run32 :=
  run_from_eq row12286Orientation.signs 32 9 0xa2414296a176615451426451425142966194645291525142425161302130632032104296645251424251213032103286514242512130632032105142425121303260512050866082429664a5869582959265 box12286_7_gram8_run0_eq (box12286_7_gram8_run32_eq)

def box12286_7_gram8 : Tree 12 := .close 41 0xa2414296a176615451426451425142966194645291525142425161302130632032104296645251424251213032103286514242512130632032105142425121303260512050866082429664a5869582959265
private theorem box12286_7_gram8_checked : box12286_7_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12286_7_gram8_run (by decide +kernel)

def box12286_7_gram6 : Tree 12 := .split 1 0xa7b6 5 6 (89722844770605) box12286_7_gram7 box12286_7_gram8
private theorem box12286_7_gram6_checked : box12286_7_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12286_7_gram6_run box12286_7_gram6_left_eq box12286_7_gram6_right_eq box12286_7_gram7_checked box12286_7_gram8_checked

private def box12286_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram5_right.bind (run row12286Orientation.signs 25 0x91a6a19691a461a4a19491b2a132a3b7b197a9b6a7b6b376b2a591a4a594a132b120a9b7a3b7b6a7a7b6b296b086b376b176))).map Grid.toRows)
private def box12286_7_gram9_run0 : Option (Grid 12) := box12286_7_gram9_run0Rows.map Grid.ofRows
private theorem box12286_7_gram9_run0_eq : (box12286_7_gram5_right.bind (run row12286Orientation.signs 25 0x91a6a19691a461a4a19491b2a132a3b7b197a9b6a7b6b376b2a591a4a594a132b120a9b7a3b7b6a7a7b6b296b086b376b176)) = box12286_7_gram9_run0 := by decide +kernel

private theorem box12286_7_gram9_run : box12286_7_gram5_right.bind (run row12286Orientation.signs 25 0x91a6a19691a461a4a19491b2a132a3b7b197a9b6a7b6b376b2a591a4a594a132b120a9b7a3b7b6a7a7b6b296b086b376b176) = box12286_7_gram9_run0 :=
  box12286_7_gram9_run0_eq

def box12286_7_gram9 : Tree 12 := .close 25 0x91a6a19691a461a4a19491b2a132a3b7b197a9b6a7b6b376b2a591a4a594a132b120a9b7a3b7b6a7a7b6b296b086b376b176
private theorem box12286_7_gram9_checked : box12286_7_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12286_7_gram9_run (by decide +kernel)

def box12286_7_gram5 : Tree 12 := .split 1 0x9265 6 11 (-67242494859546) box12286_7_gram6 box12286_7_gram9
private theorem box12286_7_gram5_checked : box12286_7_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12286_7_gram5_run box12286_7_gram5_left_eq box12286_7_gram5_right_eq box12286_7_gram6_checked box12286_7_gram9_checked

private def box12286_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram4_right.bind (run row12286Orientation.signs 5 0x64a5b2a542a5a765a562))).map Grid.toRows)
private def box12286_7_gram10_run0 : Option (Grid 12) := box12286_7_gram10_run0Rows.map Grid.ofRows
private theorem box12286_7_gram10_run0_eq : (box12286_7_gram4_right.bind (run row12286Orientation.signs 5 0x64a5b2a542a5a765a562)) = box12286_7_gram10_run0 := by decide +kernel

private theorem box12286_7_gram10_run : box12286_7_gram4_right.bind (run row12286Orientation.signs 5 0x64a5b2a542a5a765a562) = box12286_7_gram10_run0 :=
  box12286_7_gram10_run0_eq

private def box12286_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram10_run0 0 0 6 11 (-67242494859546) false).map Grid.toRows)
private def box12286_7_gram10_left : Option (Grid 12) := box12286_7_gram10_leftRows.map Grid.ofRows
private theorem box12286_7_gram10_left_eq : splitChild? row12286Orientation.signs box12286_7_gram10_run0 0 0 6 11 (-67242494859546) false = box12286_7_gram10_left := by decide +kernel

private def box12286_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_7_gram10_run0 0 0 6 11 (-67242494859546) true).map Grid.toRows)
private def box12286_7_gram10_right : Option (Grid 12) := box12286_7_gram10_rightRows.map Grid.ofRows
private theorem box12286_7_gram10_right_eq : splitChild? row12286Orientation.signs box12286_7_gram10_run0 0 0 6 11 (-67242494859546) true = box12286_7_gram10_right := by decide +kernel

private def box12286_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram10_left.bind (run row12286Orientation.signs 32 0x61a4a154a5625162a241a17661a451a4a1425142a1326130a3b7b397429692b5b3859385b2659265536232606320321065b95398b9859385b865608253622130632032105398869593855362213065b9539832606320b9859385b8656082539886959385536265b9))).map Grid.toRows)
private def box12286_7_gram11_run0 : Option (Grid 12) := box12286_7_gram11_run0Rows.map Grid.ofRows
private theorem box12286_7_gram11_run0_eq : (box12286_7_gram10_left.bind (run row12286Orientation.signs 32 0x61a4a154a5625162a241a17661a451a4a1425142a1326130a3b7b397429692b5b3859385b2659265536232606320321065b95398b9859385b865608253622130632032105398869593855362213065b9539832606320b9859385b8656082539886959385536265b9)) = box12286_7_gram11_run0 := by decide +kernel

private def box12286_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram11_run0.bind (run row12286Orientation.signs 20 0x61a4a154a5625162a241a17661a451a4a1425142a1326130a3b7b397429692b5b3859385b2659265))).map Grid.toRows)
private def box12286_7_gram11_run32 : Option (Grid 12) := box12286_7_gram11_run32Rows.map Grid.ofRows
private theorem box12286_7_gram11_run32_eq : (box12286_7_gram11_run0.bind (run row12286Orientation.signs 20 0x61a4a154a5625162a241a17661a451a4a1425142a1326130a3b7b397429692b5b3859385b2659265)) = box12286_7_gram11_run32 := by decide +kernel

private theorem box12286_7_gram11_run : box12286_7_gram10_left.bind (run row12286Orientation.signs 52 0x61a4a154a5625162a241a17661a451a4a1425142a1326130a3b7b397429692b5b3859385b2659265536232606320321065b95398b9859385b865608253622130632032105398869593855362213065b9539832606320b9859385b8656082539886959385536265b9) = box12286_7_gram11_run32 :=
  run_from_eq row12286Orientation.signs 32 20 0x61a4a154a5625162a241a17661a451a4a1425142a1326130a3b7b397429692b5b3859385b2659265536232606320321065b95398b9859385b865608253622130632032105398869593855362213065b9539832606320b9859385b8656082539886959385536265b9 box12286_7_gram11_run0_eq (box12286_7_gram11_run32_eq)

def box12286_7_gram11 : Tree 12 := .close 52 0x61a4a154a5625162a241a17661a451a4a1425142a1326130a3b7b397429692b5b3859385b2659265536232606320321065b95398b9859385b865608253622130632032105398869593855362213065b9539832606320b9859385b8656082539886959385536265b9
private theorem box12286_7_gram11_checked : box12286_7_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box12286_7_gram11_run (by decide +kernel)

private def box12286_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_7_gram10_right.bind (run row12286Orientation.signs 18 0xa17661a4a19491b2a13264a9a3b7a9b6a7b69265b12065b9a9b7b6a7a7b6b086b376b176))).map Grid.toRows)
private def box12286_7_gram12_run0 : Option (Grid 12) := box12286_7_gram12_run0Rows.map Grid.ofRows
private theorem box12286_7_gram12_run0_eq : (box12286_7_gram10_right.bind (run row12286Orientation.signs 18 0xa17661a4a19491b2a13264a9a3b7a9b6a7b69265b12065b9a9b7b6a7a7b6b086b376b176)) = box12286_7_gram12_run0 := by decide +kernel

private theorem box12286_7_gram12_run : box12286_7_gram10_right.bind (run row12286Orientation.signs 18 0xa17661a4a19491b2a13264a9a3b7a9b6a7b69265b12065b9a9b7b6a7a7b6b086b376b176) = box12286_7_gram12_run0 :=
  box12286_7_gram12_run0_eq

def box12286_7_gram12 : Tree 12 := .close 18 0xa17661a4a19491b2a13264a9a3b7a9b6a7b69265b12065b9a9b7b6a7a7b6b086b376b176
private theorem box12286_7_gram12_checked : box12286_7_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box12286_7_gram12_run (by decide +kernel)

def box12286_7_gram10 : Tree 12 := .split 5 0x64a5b2a542a5a765a562 6 11 (-67242494859546) box12286_7_gram11 box12286_7_gram12
private theorem box12286_7_gram10_checked : box12286_7_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_7_gram10_run box12286_7_gram10_left_eq box12286_7_gram10_right_eq box12286_7_gram11_checked box12286_7_gram12_checked

def box12286_7_gram4 : Tree 12 := .split 3 0x613063203210 5 6 (128729686645062) box12286_7_gram5 box12286_7_gram10
private theorem box12286_7_gram4_checked : box12286_7_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_7_gram4_run box12286_7_gram4_left_eq box12286_7_gram4_right_eq box12286_7_gram5_checked box12286_7_gram10_checked

def box12286_7_gram0 : Tree 12 := .split 12 0x2130321021303210213032102130b2a5b062326065826082 6 11 (-113338388246312) box12286_7_gram1 box12286_7_gram4
private theorem box12286_7_gram0_checked : box12286_7_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_7_start = true :=
  Tree.checkToFrom_split_eq box12286_7_gram0_run box12286_7_gram0_left_eq box12286_7_gram0_right_eq box12286_7_gram1_checked box12286_7_gram4_checked

def box12286_7 : CoherenceTree 12 := .box box12286_7_gram0

theorem box12286_7_checked : box12286_7.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12286_7_gram0)
    box12286_7_start_eq box12286_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
