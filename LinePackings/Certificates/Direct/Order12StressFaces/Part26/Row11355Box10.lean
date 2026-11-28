module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11355_10_start : Option (Grid 12) := box11355_10_startRows.map Grid.ofRows
private theorem box11355_10_start_eq : (some (angleStart row11355Pattern row11355Cuts (207482242207841, 207851678114774))) = box11355_10_start := by decide +kernel

private def box11355_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_start.bind (run row11355Orientation.signs 4 0xa3b797b697a676a1))).map Grid.toRows)
private def box11355_10_gram0_run0 : Option (Grid 12) := box11355_10_gram0_run0Rows.map Grid.ofRows
private theorem box11355_10_gram0_run0_eq : (box11355_10_start.bind (run row11355Orientation.signs 4 0xa3b797b697a676a1)) = box11355_10_gram0_run0 := by decide +kernel

private theorem box11355_10_gram0_run : box11355_10_start.bind (run row11355Orientation.signs 4 0xa3b797b697a676a1) = box11355_10_gram0_run0 :=
  box11355_10_gram0_run0_eq

private def box11355_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram0_run0 0 0 3 4 (103659857800506) false).map Grid.toRows)
private def box11355_10_gram0_left : Option (Grid 12) := box11355_10_gram0_leftRows.map Grid.ofRows
private theorem box11355_10_gram0_left_eq : splitChild? row11355Orientation.signs box11355_10_gram0_run0 0 0 3 4 (103659857800506) false = box11355_10_gram0_left := by decide +kernel

private def box11355_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram0_run0 0 0 3 4 (103659857800506) true).map Grid.toRows)
private def box11355_10_gram0_right : Option (Grid 12) := box11355_10_gram0_rightRows.map Grid.ofRows
private theorem box11355_10_gram0_right_eq : splitChild? row11355Orientation.signs box11355_10_gram0_run0 0 0 3 4 (103659857800506) true = box11355_10_gram0_right := by decide +kernel

private def box11355_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram0_left.bind (run row11355Orientation.signs 2 0xa1b4b176))).map Grid.toRows)
private def box11355_10_gram1_run0 : Option (Grid 12) := box11355_10_gram1_run0Rows.map Grid.ofRows
private theorem box11355_10_gram1_run0_eq : (box11355_10_gram0_left.bind (run row11355Orientation.signs 2 0xa1b4b176)) = box11355_10_gram1_run0 := by decide +kernel

private theorem box11355_10_gram1_run : box11355_10_gram0_left.bind (run row11355Orientation.signs 2 0xa1b4b176) = box11355_10_gram1_run0 :=
  box11355_10_gram1_run0_eq

private def box11355_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram1_run0 0 0 3 10 (-100959297264348) false).map Grid.toRows)
private def box11355_10_gram1_left : Option (Grid 12) := box11355_10_gram1_leftRows.map Grid.ofRows
private theorem box11355_10_gram1_left_eq : splitChild? row11355Orientation.signs box11355_10_gram1_run0 0 0 3 10 (-100959297264348) false = box11355_10_gram1_left := by decide +kernel

private def box11355_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram1_run0 0 0 3 10 (-100959297264348) true).map Grid.toRows)
private def box11355_10_gram1_right : Option (Grid 12) := box11355_10_gram1_rightRows.map Grid.ofRows
private theorem box11355_10_gram1_right_eq : splitChild? row11355Orientation.signs box11355_10_gram1_run0 0 0 3 10 (-100959297264348) true = box11355_10_gram1_right := by decide +kernel

private def box11355_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram1_left.bind (run row11355Orientation.signs 10 0x97a1a1b4b17691a476a1a1b4b3a7b17676a163a1))).map Grid.toRows)
private def box11355_10_gram2_run0 : Option (Grid 12) := box11355_10_gram2_run0Rows.map Grid.ofRows
private theorem box11355_10_gram2_run0_eq : (box11355_10_gram1_left.bind (run row11355Orientation.signs 10 0x97a1a1b4b17691a476a1a1b4b3a7b17676a163a1)) = box11355_10_gram2_run0 := by decide +kernel

private theorem box11355_10_gram2_run : box11355_10_gram1_left.bind (run row11355Orientation.signs 10 0x97a1a1b4b17691a476a1a1b4b3a7b17676a163a1) = box11355_10_gram2_run0 :=
  box11355_10_gram2_run0_eq

private def box11355_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram2_run0 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11355_10_gram2_left : Option (Grid 12) := box11355_10_gram2_leftRows.map Grid.ofRows
private theorem box11355_10_gram2_left_eq : splitChild? row11355Orientation.signs box11355_10_gram2_run0 0 0 3 4 (64032788332378) false = box11355_10_gram2_left := by decide +kernel

private def box11355_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram2_run0 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11355_10_gram2_right : Option (Grid 12) := box11355_10_gram2_rightRows.map Grid.ofRows
private theorem box11355_10_gram2_right_eq : splitChild? row11355Orientation.signs box11355_10_gram2_run0 0 0 3 4 (64032788332378) true = box11355_10_gram2_right := by decide +kernel

private def box11355_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram2_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_10_gram3_run0 : Option (Grid 12) := box11355_10_gram3_run0Rows.map Grid.ofRows
private theorem box11355_10_gram3_run0_eq : (box11355_10_gram2_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_10_gram3_run0 := by decide +kernel

private theorem box11355_10_gram3_run : box11355_10_gram2_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_10_gram3_run0 :=
  box11355_10_gram3_run0_eq

private def box11355_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram3_run0 0 0 3 10 (-139236086464397) false).map Grid.toRows)
private def box11355_10_gram3_left : Option (Grid 12) := box11355_10_gram3_leftRows.map Grid.ofRows
private theorem box11355_10_gram3_left_eq : splitChild? row11355Orientation.signs box11355_10_gram3_run0 0 0 3 10 (-139236086464397) false = box11355_10_gram3_left := by decide +kernel

private def box11355_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram3_run0 0 0 3 10 (-139236086464397) true).map Grid.toRows)
private def box11355_10_gram3_right : Option (Grid 12) := box11355_10_gram3_rightRows.map Grid.ofRows
private theorem box11355_10_gram3_right_eq : splitChild? row11355Orientation.signs box11355_10_gram3_run0 0 0 3 10 (-139236086464397) true = box11355_10_gram3_right := by decide +kernel

private def box11355_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram3_left.bind (run row11355Orientation.signs 11 0xa197978393b663b4a1b4b6a487b3ba73b3a763a7ba73))).map Grid.toRows)
private def box11355_10_gram4_run0 : Option (Grid 12) := box11355_10_gram4_run0Rows.map Grid.ofRows
private theorem box11355_10_gram4_run0_eq : (box11355_10_gram3_left.bind (run row11355Orientation.signs 11 0xa197978393b663b4a1b4b6a487b3ba73b3a763a7ba73)) = box11355_10_gram4_run0 := by decide +kernel

private theorem box11355_10_gram4_run : box11355_10_gram3_left.bind (run row11355Orientation.signs 11 0xa197978393b663b4a1b4b6a487b3ba73b3a763a7ba73) = box11355_10_gram4_run0 :=
  box11355_10_gram4_run0_eq

def box11355_10_gram4 : Tree 12 := .close 11 0xa197978393b663b4a1b4b6a487b3ba73b3a763a7ba73
private theorem box11355_10_gram4_checked : box11355_10_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_10_gram4_run (by decide +kernel)

private def box11355_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram3_right.bind (run row11355Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box11355_10_gram5_run0 : Option (Grid 12) := box11355_10_gram5_run0Rows.map Grid.ofRows
private theorem box11355_10_gram5_run0_eq : (box11355_10_gram3_right.bind (run row11355Orientation.signs 1 0x87b3)) = box11355_10_gram5_run0 := by decide +kernel

private theorem box11355_10_gram5_run : box11355_10_gram3_right.bind (run row11355Orientation.signs 1 0x87b3) = box11355_10_gram5_run0 :=
  box11355_10_gram5_run0_eq

private def box11355_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram5_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11355_10_gram5_left : Option (Grid 12) := box11355_10_gram5_leftRows.map Grid.ofRows
private theorem box11355_10_gram5_left_eq : splitChild? row11355Orientation.signs box11355_10_gram5_run0 0 0 3 4 (44219253598314) false = box11355_10_gram5_left := by decide +kernel

private def box11355_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram5_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11355_10_gram5_right : Option (Grid 12) := box11355_10_gram5_rightRows.map Grid.ofRows
private theorem box11355_10_gram5_right_eq : splitChild? row11355Orientation.signs box11355_10_gram5_run0 0 0 3 4 (44219253598314) true = box11355_10_gram5_right := by decide +kernel

private def box11355_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram5_left.bind (run row11355Orientation.signs 3 0xb9a3ba439341))).map Grid.toRows)
private def box11355_10_gram6_run0 : Option (Grid 12) := box11355_10_gram6_run0Rows.map Grid.ofRows
private theorem box11355_10_gram6_run0_eq : (box11355_10_gram5_left.bind (run row11355Orientation.signs 3 0xb9a3ba439341)) = box11355_10_gram6_run0 := by decide +kernel

private theorem box11355_10_gram6_run : box11355_10_gram5_left.bind (run row11355Orientation.signs 3 0xb9a3ba439341) = box11355_10_gram6_run0 :=
  box11355_10_gram6_run0_eq

def box11355_10_gram6 : Tree 12 := .close 3 0xb9a3ba439341
private theorem box11355_10_gram6_checked : box11355_10_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_10_gram6_run (by decide +kernel)

private def box11355_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram5_right.bind (run row11355Orientation.signs 28 0x81a991a4a87381438791849097838143804397a1849090438496a1b491a4936487b38673b14376a1b3a763b4a1b4ba64b643b14390414031))).map Grid.toRows)
private def box11355_10_gram7_run0 : Option (Grid 12) := box11355_10_gram7_run0Rows.map Grid.ofRows
private theorem box11355_10_gram7_run0_eq : (box11355_10_gram5_right.bind (run row11355Orientation.signs 28 0x81a991a4a87381438791849097838143804397a1849090438496a1b491a4936487b38673b14376a1b3a763b4a1b4ba64b643b14390414031)) = box11355_10_gram7_run0 := by decide +kernel

private theorem box11355_10_gram7_run : box11355_10_gram5_right.bind (run row11355Orientation.signs 28 0x81a991a4a87381438791849097838143804397a1849090438496a1b491a4936487b38673b14376a1b3a763b4a1b4ba64b643b14390414031) = box11355_10_gram7_run0 :=
  box11355_10_gram7_run0_eq

def box11355_10_gram7 : Tree 12 := .close 28 0x81a991a4a87381438791849097838143804397a1849090438496a1b491a4936487b38673b14376a1b3a763b4a1b4ba64b643b14390414031
private theorem box11355_10_gram7_checked : box11355_10_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_10_gram7_run (by decide +kernel)

def box11355_10_gram5 : Tree 12 := .split 1 0x87b3 3 4 (44219253598314) box11355_10_gram6 box11355_10_gram7
private theorem box11355_10_gram5_checked : box11355_10_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_10_gram5_run box11355_10_gram5_left_eq box11355_10_gram5_right_eq box11355_10_gram6_checked box11355_10_gram7_checked

def box11355_10_gram3 : Tree 12 := .split 1 0x6341 3 10 (-139236086464397) box11355_10_gram4 box11355_10_gram5
private theorem box11355_10_gram3_checked : box11355_10_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_10_gram3_run box11355_10_gram3_left_eq box11355_10_gram3_right_eq box11355_10_gram4_checked box11355_10_gram5_checked

private def box11355_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram2_right.bind (run row11355Orientation.signs 17 0xa276a0b487b375b3b04372612130b3a7a3647263324093b663b4a094b04190414031))).map Grid.toRows)
private def box11355_10_gram8_run0 : Option (Grid 12) := box11355_10_gram8_run0Rows.map Grid.ofRows
private theorem box11355_10_gram8_run0_eq : (box11355_10_gram2_right.bind (run row11355Orientation.signs 17 0xa276a0b487b375b3b04372612130b3a7a3647263324093b663b4a094b04190414031)) = box11355_10_gram8_run0 := by decide +kernel

private theorem box11355_10_gram8_run : box11355_10_gram2_right.bind (run row11355Orientation.signs 17 0xa276a0b487b375b3b04372612130b3a7a3647263324093b663b4a094b04190414031) = box11355_10_gram8_run0 :=
  box11355_10_gram8_run0_eq

private def box11355_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram8_run0 0 0 3 10 (-136335789385121) false).map Grid.toRows)
private def box11355_10_gram8_left : Option (Grid 12) := box11355_10_gram8_leftRows.map Grid.ofRows
private theorem box11355_10_gram8_left_eq : splitChild? row11355Orientation.signs box11355_10_gram8_run0 0 0 3 10 (-136335789385121) false = box11355_10_gram8_left := by decide +kernel

private def box11355_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram8_run0 0 0 3 10 (-136335789385121) true).map Grid.toRows)
private def box11355_10_gram8_right : Option (Grid 12) := box11355_10_gram8_rightRows.map Grid.ofRows
private theorem box11355_10_gram8_right_eq : splitChild? row11355Orientation.signs box11355_10_gram8_run0 0 0 3 10 (-136335789385121) true = box11355_10_gram8_right := by decide +kernel

private def box11355_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram8_left.bind (run row11355Orientation.signs 2 0xa3b7ba43))).map Grid.toRows)
private def box11355_10_gram9_run0 : Option (Grid 12) := box11355_10_gram9_run0Rows.map Grid.ofRows
private theorem box11355_10_gram9_run0_eq : (box11355_10_gram8_left.bind (run row11355Orientation.signs 2 0xa3b7ba43)) = box11355_10_gram9_run0 := by decide +kernel

private theorem box11355_10_gram9_run : box11355_10_gram8_left.bind (run row11355Orientation.signs 2 0xa3b7ba43) = box11355_10_gram9_run0 :=
  box11355_10_gram9_run0_eq

def box11355_10_gram9 : Tree 12 := .close 2 0xa3b7ba43
private theorem box11355_10_gram9_checked : box11355_10_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box11355_10_gram9_run (by decide +kernel)

private def box11355_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram8_right.bind (run row11355Orientation.signs 20 0x93a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978370a3a873))).map Grid.toRows)
private def box11355_10_gram10_run0 : Option (Grid 12) := box11355_10_gram10_run0Rows.map Grid.ofRows
private theorem box11355_10_gram10_run0_eq : (box11355_10_gram8_right.bind (run row11355Orientation.signs 20 0x93a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978370a3a873)) = box11355_10_gram10_run0 := by decide +kernel

private theorem box11355_10_gram10_run : box11355_10_gram8_right.bind (run row11355Orientation.signs 20 0x93a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978370a3a873) = box11355_10_gram10_run0 :=
  box11355_10_gram10_run0_eq

private def box11355_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram10_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11355_10_gram10_left : Option (Grid 12) := box11355_10_gram10_leftRows.map Grid.ofRows
private theorem box11355_10_gram10_left_eq : splitChild? row11355Orientation.signs box11355_10_gram10_run0 0 0 3 4 (83846323066442) false = box11355_10_gram10_left := by decide +kernel

private def box11355_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram10_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11355_10_gram10_right : Option (Grid 12) := box11355_10_gram10_rightRows.map Grid.ofRows
private theorem box11355_10_gram10_right_eq : splitChild? row11355Orientation.signs box11355_10_gram10_run0 0 0 3 4 (83846323066442) true = box11355_10_gram10_right := by decide +kernel

private def box11355_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram10_left.bind (run row11355Orientation.signs 32 0x92a7a29792b672b692a6928682b572b5b28586a486949783a873b843824376a1a2618790849032402130709890b6a296a1b493649783b2639243b1432143b04390436032634140313240))).map Grid.toRows)
private def box11355_10_gram11_run0 : Option (Grid 12) := box11355_10_gram11_run0Rows.map Grid.ofRows
private theorem box11355_10_gram11_run0_eq : (box11355_10_gram10_left.bind (run row11355Orientation.signs 32 0x92a7a29792b672b692a6928682b572b5b28586a486949783a873b843824376a1a2618790849032402130709890b6a296a1b493649783b2639243b1432143b04390436032634140313240)) = box11355_10_gram11_run0 := by decide +kernel

private def box11355_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram11_run0.bind (run row11355Orientation.signs 5 0x92a7a29792b672b692a6))).map Grid.toRows)
private def box11355_10_gram11_run32 : Option (Grid 12) := box11355_10_gram11_run32Rows.map Grid.ofRows
private theorem box11355_10_gram11_run32_eq : (box11355_10_gram11_run0.bind (run row11355Orientation.signs 5 0x92a7a29792b672b692a6)) = box11355_10_gram11_run32 := by decide +kernel

private theorem box11355_10_gram11_run : box11355_10_gram10_left.bind (run row11355Orientation.signs 37 0x92a7a29792b672b692a6928682b572b5b28586a486949783a873b843824376a1a2618790849032402130709890b6a296a1b493649783b2639243b1432143b04390436032634140313240) = box11355_10_gram11_run32 :=
  run_from_eq row11355Orientation.signs 32 5 0x92a7a29792b672b692a6928682b572b5b28586a486949783a873b843824376a1a2618790849032402130709890b6a296a1b493649783b2639243b1432143b04390436032634140313240 box11355_10_gram11_run0_eq (box11355_10_gram11_run32_eq)

def box11355_10_gram11 : Tree 12 := .close 37 0x92a7a29792b672b692a6928682b572b5b28586a486949783a873b843824376a1a2618790849032402130709890b6a296a1b493649783b2639243b1432143b04390436032634140313240
private theorem box11355_10_gram11_checked : box11355_10_gram11.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box11355_10_gram11_run (by decide +kernel)

private def box11355_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram10_right.bind (run row11355Orientation.signs 13 0x86a48694849080a990a890b6a094a8b3ba43b043904360324031))).map Grid.toRows)
private def box11355_10_gram12_run0 : Option (Grid 12) := box11355_10_gram12_run0Rows.map Grid.ofRows
private theorem box11355_10_gram12_run0_eq : (box11355_10_gram10_right.bind (run row11355Orientation.signs 13 0x86a48694849080a990a890b6a094a8b3ba43b043904360324031)) = box11355_10_gram12_run0 := by decide +kernel

private theorem box11355_10_gram12_run : box11355_10_gram10_right.bind (run row11355Orientation.signs 13 0x86a48694849080a990a890b6a094a8b3ba43b043904360324031) = box11355_10_gram12_run0 :=
  box11355_10_gram12_run0_eq

def box11355_10_gram12 : Tree 12 := .close 13 0x86a48694849080a990a890b6a094a8b3ba43b043904360324031
private theorem box11355_10_gram12_checked : box11355_10_gram12.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11355_10_gram12_run (by decide +kernel)

def box11355_10_gram10 : Tree 12 := .split 20 0x93a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978393a7978370a3a873 3 4 (83846323066442) box11355_10_gram11 box11355_10_gram12
private theorem box11355_10_gram10_checked : box11355_10_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box11355_10_gram10_run box11355_10_gram10_left_eq box11355_10_gram10_right_eq box11355_10_gram11_checked box11355_10_gram12_checked

def box11355_10_gram8 : Tree 12 := .split 17 0xa276a0b487b375b3b04372612130b3a7a3647263324093b663b4a094b04190414031 3 10 (-136335789385121) box11355_10_gram9 box11355_10_gram10
private theorem box11355_10_gram8_checked : box11355_10_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11355_10_gram8_run box11355_10_gram8_left_eq box11355_10_gram8_right_eq box11355_10_gram9_checked box11355_10_gram10_checked

def box11355_10_gram2 : Tree 12 := .split 10 0x97a1a1b4b17691a476a1a1b4b3a7b17676a163a1 3 4 (64032788332378) box11355_10_gram3 box11355_10_gram8
private theorem box11355_10_gram2_checked : box11355_10_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_10_gram2_run box11355_10_gram2_left_eq box11355_10_gram2_right_eq box11355_10_gram3_checked box11355_10_gram8_checked

private def box11355_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram1_right.bind (run row11355Orientation.signs 7 0x93baa1b497a1b36163a7b17676a1))).map Grid.toRows)
private def box11355_10_gram13_run0 : Option (Grid 12) := box11355_10_gram13_run0Rows.map Grid.ofRows
private theorem box11355_10_gram13_run0_eq : (box11355_10_gram1_right.bind (run row11355Orientation.signs 7 0x93baa1b497a1b36163a7b17676a1)) = box11355_10_gram13_run0 := by decide +kernel

private theorem box11355_10_gram13_run : box11355_10_gram1_right.bind (run row11355Orientation.signs 7 0x93baa1b497a1b36163a7b17676a1) = box11355_10_gram13_run0 :=
  box11355_10_gram13_run0_eq

private def box11355_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram13_run0 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11355_10_gram13_left : Option (Grid 12) := box11355_10_gram13_leftRows.map Grid.ofRows
private theorem box11355_10_gram13_left_eq : splitChild? row11355Orientation.signs box11355_10_gram13_run0 0 0 3 4 (64032788332378) false = box11355_10_gram13_left := by decide +kernel

private def box11355_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_10_gram13_run0 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11355_10_gram13_right : Option (Grid 12) := box11355_10_gram13_rightRows.map Grid.ofRows
private theorem box11355_10_gram13_right_eq : splitChild? row11355Orientation.signs box11355_10_gram13_run0 0 0 3 4 (64032788332378) true = box11355_10_gram13_right := by decide +kernel

private def box11355_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341))).map Grid.toRows)
private def box11355_10_gram14_run0 : Option (Grid 12) := box11355_10_gram14_run0Rows.map Grid.ofRows
private theorem box11355_10_gram14_run0_eq : (box11355_10_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341)) = box11355_10_gram14_run0 := by decide +kernel

private theorem box11355_10_gram14_run : box11355_10_gram13_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341) = box11355_10_gram14_run0 :=
  box11355_10_gram14_run0_eq

def box11355_10_gram14 : Tree 12 := .close 5 0x309693a463a4a3646341
private theorem box11355_10_gram14_checked : box11355_10_gram14.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box11355_10_gram14_run (by decide +kernel)

private def box11355_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram13_right.bind (run row11355Orientation.signs 21 0x71a991a79783876186948143849090b690a4603263a1324063b4a0b48493b04393a19341b04190414031))).map Grid.toRows)
private def box11355_10_gram15_run0 : Option (Grid 12) := box11355_10_gram15_run0Rows.map Grid.ofRows
private theorem box11355_10_gram15_run0_eq : (box11355_10_gram13_right.bind (run row11355Orientation.signs 21 0x71a991a79783876186948143849090b690a4603263a1324063b4a0b48493b04393a19341b04190414031)) = box11355_10_gram15_run0 := by decide +kernel

private theorem box11355_10_gram15_run : box11355_10_gram13_right.bind (run row11355Orientation.signs 21 0x71a991a79783876186948143849090b690a4603263a1324063b4a0b48493b04393a19341b04190414031) = box11355_10_gram15_run0 :=
  box11355_10_gram15_run0_eq

def box11355_10_gram15 : Tree 12 := .close 21 0x71a991a79783876186948143849090b690a4603263a1324063b4a0b48493b04393a19341b04190414031
private theorem box11355_10_gram15_checked : box11355_10_gram15.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box11355_10_gram15_run (by decide +kernel)

def box11355_10_gram13 : Tree 12 := .split 7 0x93baa1b497a1b36163a7b17676a1 3 4 (64032788332378) box11355_10_gram14 box11355_10_gram15
private theorem box11355_10_gram13_checked : box11355_10_gram13.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_10_gram13_run box11355_10_gram13_left_eq box11355_10_gram13_right_eq box11355_10_gram14_checked box11355_10_gram15_checked

def box11355_10_gram1 : Tree 12 := .split 2 0xa1b4b176 3 10 (-100959297264348) box11355_10_gram2 box11355_10_gram13
private theorem box11355_10_gram1_checked : box11355_10_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_10_gram1_run box11355_10_gram1_left_eq box11355_10_gram1_right_eq box11355_10_gram2_checked box11355_10_gram13_checked

private def box11355_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_10_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_10_gram16_run0 : Option (Grid 12) := box11355_10_gram16_run0Rows.map Grid.ofRows
private theorem box11355_10_gram16_run0_eq : (box11355_10_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_10_gram16_run0 := by decide +kernel

private theorem box11355_10_gram16_run : box11355_10_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_10_gram16_run0 :=
  box11355_10_gram16_run0_eq

def box11355_10_gram16 : Tree 12 := .close 1 0x3041
private theorem box11355_10_gram16_checked : box11355_10_gram16.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_10_gram16_run (by decide +kernel)

def box11355_10_gram0 : Tree 12 := .split 4 0xa3b797b697a676a1 3 4 (103659857800506) box11355_10_gram1 box11355_10_gram16
private theorem box11355_10_gram0_checked : box11355_10_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_10_start = true :=
  Tree.checkToFrom_split_eq box11355_10_gram0_run box11355_10_gram0_left_eq box11355_10_gram0_right_eq box11355_10_gram1_checked box11355_10_gram16_checked

def box11355_10 : CoherenceTree 12 := .box box11355_10_gram0

theorem box11355_10_checked : box11355_10.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11355_10_gram0)
    box11355_10_start_eq box11355_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
