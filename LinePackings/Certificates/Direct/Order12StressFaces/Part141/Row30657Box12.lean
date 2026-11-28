module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30657_12_start : Option (Grid 12) := box30657_12_startRows.map Grid.ofRows
private theorem box30657_12_start_eq : (some (angleStart row30657Pattern row30657Cuts (208221114021707, 208590549928640))) = box30657_12_start := by decide +kernel

private def box30657_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_start.bind (run row30657Orientation.signs 9 0x84a7a287a4b782b782ba73a9a4b85396a685))).map Grid.toRows)
private def box30657_12_gram0_run0 : Option (Grid 12) := box30657_12_gram0_run0Rows.map Grid.ofRows
private theorem box30657_12_gram0_run0_eq : (box30657_12_start.bind (run row30657Orientation.signs 9 0x84a7a287a4b782b782ba73a9a4b85396a685)) = box30657_12_gram0_run0 := by decide +kernel

private theorem box30657_12_gram0_run : box30657_12_start.bind (run row30657Orientation.signs 9 0x84a7a287a4b782b782ba73a9a4b85396a685) = box30657_12_gram0_run0 :=
  box30657_12_gram0_run0_eq

private def box30657_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram0_run0 0 0 6 7 (80735492289545) false).map Grid.toRows)
private def box30657_12_gram0_left : Option (Grid 12) := box30657_12_gram0_leftRows.map Grid.ofRows
private theorem box30657_12_gram0_left_eq : splitChild? row30657Orientation.signs box30657_12_gram0_run0 0 0 6 7 (80735492289545) false = box30657_12_gram0_left := by decide +kernel

private def box30657_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram0_run0 0 0 6 7 (80735492289545) true).map Grid.toRows)
private def box30657_12_gram0_right : Option (Grid 12) := box30657_12_gram0_rightRows.map Grid.ofRows
private theorem box30657_12_gram0_right_eq : splitChild? row30657Orientation.signs box30657_12_gram0_run0 0 0 6 7 (80735492289545) true = box30657_12_gram0_right := by decide +kernel

private def box30657_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram0_left.bind (run row30657Orientation.signs 1 0x7386))).map Grid.toRows)
private def box30657_12_gram1_run0 : Option (Grid 12) := box30657_12_gram1_run0Rows.map Grid.ofRows
private theorem box30657_12_gram1_run0_eq : (box30657_12_gram0_left.bind (run row30657Orientation.signs 1 0x7386)) = box30657_12_gram1_run0 := by decide +kernel

private theorem box30657_12_gram1_run : box30657_12_gram0_left.bind (run row30657Orientation.signs 1 0x7386) = box30657_12_gram1_run0 :=
  box30657_12_gram1_run0_eq

private def box30657_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram1_run0 0 0 6 7 (53661826887001) false).map Grid.toRows)
private def box30657_12_gram1_left : Option (Grid 12) := box30657_12_gram1_leftRows.map Grid.ofRows
private theorem box30657_12_gram1_left_eq : splitChild? row30657Orientation.signs box30657_12_gram1_run0 0 0 6 7 (53661826887001) false = box30657_12_gram1_left := by decide +kernel

private def box30657_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram1_run0 0 0 6 7 (53661826887001) true).map Grid.toRows)
private def box30657_12_gram1_right : Option (Grid 12) := box30657_12_gram1_rightRows.map Grid.ofRows
private theorem box30657_12_gram1_right_eq : splitChild? row30657Orientation.signs box30657_12_gram1_run0 0 0 6 7 (53661826887001) true = box30657_12_gram1_right := by decide +kernel

private def box30657_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram1_left.bind (run row30657Orientation.signs 11 0x639797b673967693976373b863b7639797b67386b376))).map Grid.toRows)
private def box30657_12_gram2_run0 : Option (Grid 12) := box30657_12_gram2_run0Rows.map Grid.ofRows
private theorem box30657_12_gram2_run0_eq : (box30657_12_gram1_left.bind (run row30657Orientation.signs 11 0x639797b673967693976373b863b7639797b67386b376)) = box30657_12_gram2_run0 := by decide +kernel

private theorem box30657_12_gram2_run : box30657_12_gram1_left.bind (run row30657Orientation.signs 11 0x639797b673967693976373b863b7639797b67386b376) = box30657_12_gram2_run0 :=
  box30657_12_gram2_run0_eq

def box30657_12_gram2 : Tree 12 := .close 11 0x639797b673967693976373b863b7639797b67386b376
private theorem box30657_12_gram2_checked : box30657_12_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_12_gram2_run (by decide +kernel)

private def box30657_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram1_right.bind (run row30657Orientation.signs 3 0x73b886b7b376))).map Grid.toRows)
private def box30657_12_gram3_run0 : Option (Grid 12) := box30657_12_gram3_run0Rows.map Grid.ofRows
private theorem box30657_12_gram3_run0_eq : (box30657_12_gram1_right.bind (run row30657Orientation.signs 3 0x73b886b7b376)) = box30657_12_gram3_run0 := by decide +kernel

private theorem box30657_12_gram3_run : box30657_12_gram1_right.bind (run row30657Orientation.signs 3 0x73b886b7b376) = box30657_12_gram3_run0 :=
  box30657_12_gram3_run0_eq

private def box30657_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram3_run0 0 0 6 7 (67198659588273) false).map Grid.toRows)
private def box30657_12_gram3_left : Option (Grid 12) := box30657_12_gram3_leftRows.map Grid.ofRows
private theorem box30657_12_gram3_left_eq : splitChild? row30657Orientation.signs box30657_12_gram3_run0 0 0 6 7 (67198659588273) false = box30657_12_gram3_left := by decide +kernel

private def box30657_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram3_run0 0 0 6 7 (67198659588273) true).map Grid.toRows)
private def box30657_12_gram3_right : Option (Grid 12) := box30657_12_gram3_rightRows.map Grid.ofRows
private theorem box30657_12_gram3_right_eq : splitChild? row30657Orientation.signs box30657_12_gram3_run0 0 0 6 7 (67198659588273) true = box30657_12_gram3_right := by decide +kernel

private def box30657_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram3_left.bind (run row30657Orientation.signs 32 0x907490a3a07370b240515041a087b296548692a3b073507370b275ba85a953a932b76497a9b695b6b5a6b296927697a392a3b07398637082a3b873b898b7a6b786b782b732b7b39797b67386b276))).map Grid.toRows)
private def box30657_12_gram4_run0 : Option (Grid 12) := box30657_12_gram4_run0Rows.map Grid.ofRows
private theorem box30657_12_gram4_run0_eq : (box30657_12_gram3_left.bind (run row30657Orientation.signs 32 0x907490a3a07370b240515041a087b296548692a3b073507370b275ba85a953a932b76497a9b695b6b5a6b296927697a392a3b07398637082a3b873b898b7a6b786b782b732b7b39797b67386b276)) = box30657_12_gram4_run0 := by decide +kernel

private def box30657_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram4_run0.bind (run row30657Orientation.signs 7 0x907490a3a07370b240515041a087))).map Grid.toRows)
private def box30657_12_gram4_run32 : Option (Grid 12) := box30657_12_gram4_run32Rows.map Grid.ofRows
private theorem box30657_12_gram4_run32_eq : (box30657_12_gram4_run0.bind (run row30657Orientation.signs 7 0x907490a3a07370b240515041a087)) = box30657_12_gram4_run32 := by decide +kernel

private theorem box30657_12_gram4_run : box30657_12_gram3_left.bind (run row30657Orientation.signs 39 0x907490a3a07370b240515041a087b296548692a3b073507370b275ba85a953a932b76497a9b695b6b5a6b296927697a392a3b07398637082a3b873b898b7a6b786b782b732b7b39797b67386b276) = box30657_12_gram4_run32 :=
  run_from_eq row30657Orientation.signs 32 7 0x907490a3a07370b240515041a087b296548692a3b073507370b275ba85a953a932b76497a9b695b6b5a6b296927697a392a3b07398637082a3b873b898b7a6b786b782b732b7b39797b67386b276 box30657_12_gram4_run0_eq (box30657_12_gram4_run32_eq)

def box30657_12_gram4 : Tree 12 := .close 39 0x907490a3a07370b240515041a087b296548692a3b073507370b275ba85a953a932b76497a9b695b6b5a6b296927697a392a3b07398637082a3b873b898b7a6b786b782b732b7b39797b67386b276
private theorem box30657_12_gram4_checked : box30657_12_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box30657_12_gram4_run (by decide +kernel)

private def box30657_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram3_right.bind (run row30657Orientation.signs 32 0x7632327073207094907490a370b240b240515486a065b0736073507370b285ba75ba53a96497a9b695b6b5a67386538697a36083b073708263b9a3b873b8a6b786b782b742b732b7b39797b67386b2768073))).map Grid.toRows)
private def box30657_12_gram5_run0 : Option (Grid 12) := box30657_12_gram5_run0Rows.map Grid.ofRows
private theorem box30657_12_gram5_run0_eq : (box30657_12_gram3_right.bind (run row30657Orientation.signs 32 0x7632327073207094907490a370b240b240515486a065b0736073507370b285ba75ba53a96497a9b695b6b5a67386538697a36083b073708263b9a3b873b8a6b786b782b742b732b7b39797b67386b2768073)) = box30657_12_gram5_run0 := by decide +kernel

private def box30657_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram5_run0.bind (run row30657Orientation.signs 9 0x7632327073207094907490a370b240b24051))).map Grid.toRows)
private def box30657_12_gram5_run32 : Option (Grid 12) := box30657_12_gram5_run32Rows.map Grid.ofRows
private theorem box30657_12_gram5_run32_eq : (box30657_12_gram5_run0.bind (run row30657Orientation.signs 9 0x7632327073207094907490a370b240b24051)) = box30657_12_gram5_run32 := by decide +kernel

private theorem box30657_12_gram5_run : box30657_12_gram3_right.bind (run row30657Orientation.signs 41 0x7632327073207094907490a370b240b240515486a065b0736073507370b285ba75ba53a96497a9b695b6b5a67386538697a36083b073708263b9a3b873b8a6b786b782b742b732b7b39797b67386b2768073) = box30657_12_gram5_run32 :=
  run_from_eq row30657Orientation.signs 32 9 0x7632327073207094907490a370b240b240515486a065b0736073507370b285ba75ba53a96497a9b695b6b5a67386538697a36083b073708263b9a3b873b8a6b786b782b742b732b7b39797b67386b2768073 box30657_12_gram5_run0_eq (box30657_12_gram5_run32_eq)

def box30657_12_gram5 : Tree 12 := .close 41 0x7632327073207094907490a370b240b240515486a065b0736073507370b285ba75ba53a96497a9b695b6b5a67386538697a36083b073708263b9a3b873b8a6b786b782b742b732b7b39797b67386b2768073
private theorem box30657_12_gram5_checked : box30657_12_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box30657_12_gram5_run (by decide +kernel)

def box30657_12_gram3 : Tree 12 := .split 3 0x73b886b7b376 6 7 (67198659588273) box30657_12_gram4 box30657_12_gram5
private theorem box30657_12_gram3_checked : box30657_12_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30657_12_gram3_run box30657_12_gram3_left_eq box30657_12_gram3_right_eq box30657_12_gram4_checked box30657_12_gram5_checked

def box30657_12_gram1 : Tree 12 := .split 1 0x7386 6 7 (53661826887001) box30657_12_gram2 box30657_12_gram3
private theorem box30657_12_gram1_checked : box30657_12_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_12_gram1_run box30657_12_gram1_left_eq box30657_12_gram1_right_eq box30657_12_gram2_checked box30657_12_gram3_checked

private def box30657_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram0_right.bind (run row30657Orientation.signs 2 0x64857586))).map Grid.toRows)
private def box30657_12_gram6_run0 : Option (Grid 12) := box30657_12_gram6_run0Rows.map Grid.ofRows
private theorem box30657_12_gram6_run0_eq : (box30657_12_gram0_right.bind (run row30657Orientation.signs 2 0x64857586)) = box30657_12_gram6_run0 := by decide +kernel

private theorem box30657_12_gram6_run : box30657_12_gram0_right.bind (run row30657Orientation.signs 2 0x64857586) = box30657_12_gram6_run0 :=
  box30657_12_gram6_run0_eq

private def box30657_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram6_run0 0 0 6 7 (107809157692088) false).map Grid.toRows)
private def box30657_12_gram6_left : Option (Grid 12) := box30657_12_gram6_leftRows.map Grid.ofRows
private theorem box30657_12_gram6_left_eq : splitChild? row30657Orientation.signs box30657_12_gram6_run0 0 0 6 7 (107809157692088) false = box30657_12_gram6_left := by decide +kernel

private def box30657_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram6_run0 0 0 6 7 (107809157692088) true).map Grid.toRows)
private def box30657_12_gram6_right : Option (Grid 12) := box30657_12_gram6_rightRows.map Grid.ofRows
private theorem box30657_12_gram6_right_eq : splitChild? row30657Orientation.signs box30657_12_gram6_run0 0 0 6 7 (107809157692088) true = box30657_12_gram6_right := by decide +kernel

private def box30657_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram6_left.bind (run row30657Orientation.signs 10 0x8073b072a287a9b673867082a6b786b782b7b276))).map Grid.toRows)
private def box30657_12_gram7_run0 : Option (Grid 12) := box30657_12_gram7_run0Rows.map Grid.ofRows
private theorem box30657_12_gram7_run0_eq : (box30657_12_gram6_left.bind (run row30657Orientation.signs 10 0x8073b072a287a9b673867082a6b786b782b7b276)) = box30657_12_gram7_run0 := by decide +kernel

private theorem box30657_12_gram7_run : box30657_12_gram6_left.bind (run row30657Orientation.signs 10 0x8073b072a287a9b673867082a6b786b782b7b276) = box30657_12_gram7_run0 :=
  box30657_12_gram7_run0_eq

private def box30657_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram7_run0 0 0 6 7 (94272324990816) false).map Grid.toRows)
private def box30657_12_gram7_left : Option (Grid 12) := box30657_12_gram7_leftRows.map Grid.ofRows
private theorem box30657_12_gram7_left_eq : splitChild? row30657Orientation.signs box30657_12_gram7_run0 0 0 6 7 (94272324990816) false = box30657_12_gram7_left := by decide +kernel

private def box30657_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram7_run0 0 0 6 7 (94272324990816) true).map Grid.toRows)
private def box30657_12_gram7_right : Option (Grid 12) := box30657_12_gram7_rightRows.map Grid.ofRows
private theorem box30657_12_gram7_right_eq : splitChild? row30657Orientation.signs box30657_12_gram7_run0 0 0 6 7 (94272324990816) true = box30657_12_gram7_right := by decide +kernel

private def box30657_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram7_left.bind (run row30657Orientation.signs 32 0x70636072709490749083608370b280724051709490a3b073507370b2405154865386a065b0736073507370b285ba75ba53a995b698a6b5a67386538690766083b073708263b9a6b786b782b76497b39797b6b276))).map Grid.toRows)
private def box30657_12_gram8_run0 : Option (Grid 12) := box30657_12_gram8_run0Rows.map Grid.ofRows
private theorem box30657_12_gram8_run0_eq : (box30657_12_gram7_left.bind (run row30657Orientation.signs 32 0x70636072709490749083608370b280724051709490a3b073507370b2405154865386a065b0736073507370b285ba75ba53a995b698a6b5a67386538690766083b073708263b9a6b786b782b76497b39797b6b276)) = box30657_12_gram8_run0 := by decide +kernel

private def box30657_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram8_run0.bind (run row30657Orientation.signs 10 0x70636072709490749083608370b2807240517094))).map Grid.toRows)
private def box30657_12_gram8_run32 : Option (Grid 12) := box30657_12_gram8_run32Rows.map Grid.ofRows
private theorem box30657_12_gram8_run32_eq : (box30657_12_gram8_run0.bind (run row30657Orientation.signs 10 0x70636072709490749083608370b2807240517094)) = box30657_12_gram8_run32 := by decide +kernel

private theorem box30657_12_gram8_run : box30657_12_gram7_left.bind (run row30657Orientation.signs 42 0x70636072709490749083608370b280724051709490a3b073507370b2405154865386a065b0736073507370b285ba75ba53a995b698a6b5a67386538690766083b073708263b9a6b786b782b76497b39797b6b276) = box30657_12_gram8_run32 :=
  run_from_eq row30657Orientation.signs 32 10 0x70636072709490749083608370b280724051709490a3b073507370b2405154865386a065b0736073507370b285ba75ba53a995b698a6b5a67386538690766083b073708263b9a6b786b782b76497b39797b6b276 box30657_12_gram8_run0_eq (box30657_12_gram8_run32_eq)

def box30657_12_gram8 : Tree 12 := .close 42 0x70636072709490749083608370b280724051709490a3b073507370b2405154865386a065b0736073507370b285ba75ba53a995b698a6b5a67386538690766083b073708263b9a6b786b782b76497b39797b6b276
private theorem box30657_12_gram8_checked : box30657_12_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box30657_12_gram8_run (by decide +kernel)

private def box30657_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram7_right.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a85287a38673865386b1a591a5a175b07370b285ba75ba63a9b3a8a9b695b6b5a692a652a6a38673869276b073708263a9a9b7a6b786b782b7b397528797b6b276))).map Grid.toRows)
private def box30657_12_gram9_run0 : Option (Grid 12) := box30657_12_gram9_run0Rows.map Grid.ofRows
private theorem box30657_12_gram9_run0_eq : (box30657_12_gram7_right.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a85287a38673865386b1a591a5a175b07370b285ba75ba63a9b3a8a9b695b6b5a692a652a6a38673869276b073708263a9a9b7a6b786b782b7b397528797b6b276)) = box30657_12_gram9_run0 := by decide +kernel

private def box30657_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram9_run0.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a8))).map Grid.toRows)
private def box30657_12_gram9_run32 : Option (Grid 12) := box30657_12_gram9_run32Rows.map Grid.ofRows
private theorem box30657_12_gram9_run32_eq : (box30657_12_gram9_run0.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a8)) = box30657_12_gram9_run32 := by decide +kernel

private def box30657_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram9_run32.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130))).map Grid.toRows)
private def box30657_12_gram9_run64 : Option (Grid 12) := box30657_12_gram9_run64Rows.map Grid.ofRows
private theorem box30657_12_gram9_run64_eq : (box30657_12_gram9_run32.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130)) = box30657_12_gram9_run64 := by decide +kernel

private def box30657_12_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram9_run64.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a17561753175))).map Grid.toRows)
private def box30657_12_gram9_run96 : Option (Grid 12) := box30657_12_gram9_run96Rows.map Grid.ofRows
private theorem box30657_12_gram9_run96_eq : (box30657_12_gram9_run64.bind (run row30657Orientation.signs 32 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a17561753175)) = box30657_12_gram9_run96 := by decide +kernel

private def box30657_12_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram9_run96.bind (run row30657Orientation.signs 14 0x7195917471622130312021b73186817691a561a581757194a1b2b192))).map Grid.toRows)
private def box30657_12_gram9_run128 : Option (Grid 12) := box30657_12_gram9_run128Rows.map Grid.ofRows
private theorem box30657_12_gram9_run128_eq : (box30657_12_gram9_run96.bind (run row30657Orientation.signs 14 0x7195917471622130312021b73186817691a561a581757194a1b2b192)) = box30657_12_gram9_run128 := by decide +kernel

private theorem box30657_12_gram9_run : box30657_12_gram7_right.bind (run row30657Orientation.signs 142 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a85287a38673865386b1a591a5a175b07370b285ba75ba63a9b3a8a9b695b6b5a692a652a6a38673869276b073708263a9a9b7a6b786b782b7b397528797b6b276) = box30657_12_gram9_run128 :=
  run_from_eq row30657Orientation.signs 32 110 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a85287a38673865386b1a591a5a175b07370b285ba75ba63a9b3a8a9b695b6b5a692a652a6a38673869276b073708263a9a9b7a6b786b782b7b397528797b6b276 box30657_12_gram9_run0_eq (run_from_eq row30657Orientation.signs 32 78 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a8 box30657_12_gram9_run32_eq (run_from_eq row30657Orientation.signs 32 46 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130 box30657_12_gram9_run64_eq (run_from_eq row30657Orientation.signs 32 14 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a17561753175 box30657_12_gram9_run96_eq (box30657_12_gram9_run128_eq))))

def box30657_12_gram9 : Tree 12 := .close 142 0x7195917471622130312021b73186817691a561a581757194a1b2b1927162213091a5b175a175617531757194917471622130532063a991a5a17561753175719450738163716270622130532032a9a3867386538691a5a1756175317571946073507370627130532063a9a3867386538691a5a175317571946073507370b27130532063a932a9a3867386538691a531757194b0735073a1b270b22130532063a932a9b3a8a3867386538691a561a53175b0735073a1b270b22130532063a932a9b3a8a38673865386b17531757194b073507370b2532063a932a9b3a85287a38673865386b1a591a5a175b07370b285ba75ba63a9b3a8a9b695b6b5a692a652a6a38673869276b073708263a9a9b7a6b786b782b7b397528797b6b276
private theorem box30657_12_gram9_checked : box30657_12_gram9.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30657_12_gram9_run (by decide +kernel)

def box30657_12_gram7 : Tree 12 := .split 10 0x8073b072a287a9b673867082a6b786b782b7b276 6 7 (94272324990816) box30657_12_gram8 box30657_12_gram9
private theorem box30657_12_gram7_checked : box30657_12_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30657_12_gram7_run box30657_12_gram7_left_eq box30657_12_gram7_right_eq box30657_12_gram8_checked box30657_12_gram9_checked

private def box30657_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram6_right.bind (run row30657Orientation.signs 32 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a932a931a6a3866185a175816363a931a6a3866185816363a9a9b692a631a6a3866185817571b463a9a6b7a68576858675b175618485ba75ba64b795b6b5768675))).map Grid.toRows)
private def box30657_12_gram10_run0 : Option (Grid 12) := box30657_12_gram10_run0Rows.map Grid.ofRows
private theorem box30657_12_gram10_run0_eq : (box30657_12_gram6_right.bind (run row30657Orientation.signs 32 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a932a931a6a3866185a175816363a931a6a3866185816363a9a9b692a631a6a3866185817571b463a9a6b7a68576858675b175618485ba75ba64b795b6b5768675)) = box30657_12_gram10_run0 := by decide +kernel

private def box30657_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram10_run0.bind (run row30657Orientation.signs 32 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a9))).map Grid.toRows)
private def box30657_12_gram10_run32 : Option (Grid 12) := box30657_12_gram10_run32Rows.map Grid.ofRows
private theorem box30657_12_gram10_run32_eq : (box30657_12_gram10_run0.bind (run row30657Orientation.signs 32 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a9)) = box30657_12_gram10_run32 := by decide +kernel

private def box30657_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram10_run32.bind (run row30657Orientation.signs 24 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a9))).map Grid.toRows)
private def box30657_12_gram10_run64 : Option (Grid 12) := box30657_12_gram10_run64Rows.map Grid.ofRows
private theorem box30657_12_gram10_run64_eq : (box30657_12_gram10_run32.bind (run row30657Orientation.signs 24 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a9)) = box30657_12_gram10_run64 := by decide +kernel

private theorem box30657_12_gram10_run : box30657_12_gram6_right.bind (run row30657Orientation.signs 88 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a932a931a6a3866185a175816363a931a6a3866185816363a9a9b692a631a6a3866185817571b463a9a6b7a68576858675b175618485ba75ba64b795b6b5768675) = box30657_12_gram10_run64 :=
  run_from_eq row30657Orientation.signs 32 56 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a932a931a6a3866185a175816363a931a6a3866185816363a9a9b692a631a6a3866185817571b463a9a6b7a68576858675b175618485ba75ba64b795b6b5768675 box30657_12_gram10_run0_eq (run_from_eq row30657Orientation.signs 32 24 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a9 box30657_12_gram10_run32_eq (box30657_12_gram10_run64_eq))

private def box30657_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram10_run64 0 0 6 7 (119808380362098) false).map Grid.toRows)
private def box30657_12_gram10_left : Option (Grid 12) := box30657_12_gram10_leftRows.map Grid.ofRows
private theorem box30657_12_gram10_left_eq : splitChild? row30657Orientation.signs box30657_12_gram10_run64 0 0 6 7 (119808380362098) false = box30657_12_gram10_left := by decide +kernel

private def box30657_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_12_gram10_run64 0 0 6 7 (119808380362098) true).map Grid.toRows)
private def box30657_12_gram10_right : Option (Grid 12) := box30657_12_gram10_rightRows.map Grid.ofRows
private theorem box30657_12_gram10_right_eq : splitChild? row30657Orientation.signs box30657_12_gram10_run64 0 0 6 7 (119808380362098) true = box30657_12_gram10_right := by decide +kernel

private def box30657_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram10_left.bind (run row30657Orientation.signs 32 0x7195719491747162213032a9a287a9b6a38631869276817691a5618581757194a9b27162213063a932a9a9b7a6b786b7a2b782b797b63186b2768176618571622130))).map Grid.toRows)
private def box30657_12_gram11_run0 : Option (Grid 12) := box30657_12_gram11_run0Rows.map Grid.ofRows
private theorem box30657_12_gram11_run0_eq : (box30657_12_gram10_left.bind (run row30657Orientation.signs 32 0x7195719491747162213032a9a287a9b6a38631869276817691a5618581757194a9b27162213063a932a9a9b7a6b786b7a2b782b797b63186b2768176618571622130)) = box30657_12_gram11_run0 := by decide +kernel

private def box30657_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram11_run0.bind (run row30657Orientation.signs 1 0x7195))).map Grid.toRows)
private def box30657_12_gram11_run32 : Option (Grid 12) := box30657_12_gram11_run32Rows.map Grid.ofRows
private theorem box30657_12_gram11_run32_eq : (box30657_12_gram11_run0.bind (run row30657Orientation.signs 1 0x7195)) = box30657_12_gram11_run32 := by decide +kernel

private theorem box30657_12_gram11_run : box30657_12_gram10_left.bind (run row30657Orientation.signs 33 0x7195719491747162213032a9a287a9b6a38631869276817691a5618581757194a9b27162213063a932a9a9b7a6b786b7a2b782b797b63186b2768176618571622130) = box30657_12_gram11_run32 :=
  run_from_eq row30657Orientation.signs 32 1 0x7195719491747162213032a9a287a9b6a38631869276817691a5618581757194a9b27162213063a932a9a9b7a6b786b7a2b782b797b63186b2768176618571622130 box30657_12_gram11_run0_eq (box30657_12_gram11_run32_eq)

def box30657_12_gram11 : Tree 12 := .close 33 0x7195719491747162213032a9a287a9b6a38631869276817691a5618581757194a9b27162213063a932a9a9b7a6b786b7a2b782b797b63186b2768176618571622130
private theorem box30657_12_gram11_checked : box30657_12_gram11.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box30657_12_gram11_run (by decide +kernel)

private def box30657_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_12_gram10_right.bind (run row30657Orientation.signs 14 0x91759765719491747162213075ba32a9a9b797b63186b57686759765))).map Grid.toRows)
private def box30657_12_gram12_run0 : Option (Grid 12) := box30657_12_gram12_run0Rows.map Grid.ofRows
private theorem box30657_12_gram12_run0_eq : (box30657_12_gram10_right.bind (run row30657Orientation.signs 14 0x91759765719491747162213075ba32a9a9b797b63186b57686759765)) = box30657_12_gram12_run0 := by decide +kernel

private theorem box30657_12_gram12_run : box30657_12_gram10_right.bind (run row30657Orientation.signs 14 0x91759765719491747162213075ba32a9a9b797b63186b57686759765) = box30657_12_gram12_run0 :=
  box30657_12_gram12_run0_eq

def box30657_12_gram12 : Tree 12 := .close 14 0x91759765719491747162213075ba32a9a9b797b63186b57686759765
private theorem box30657_12_gram12_checked : box30657_12_gram12.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box30657_12_gram12_run (by decide +kernel)

def box30657_12_gram10 : Tree 12 := .split 88 0x81a6318681766185a1747162213081a6318681766185a1747162213081a6a3863186817661858175a1747162213063a981a6318661858175a1747162213032a981a631a66185a17581757162213031a6a3866185a17581757162213063a931a6a38691a56185a17581757162213063a932a931a6a3866185a175816363a931a6a3866185816363a9a9b692a631a6a3866185817571b463a9a6b7a68576858675b175618485ba75ba64b795b6b5768675 6 7 (119808380362098) box30657_12_gram11 box30657_12_gram12
private theorem box30657_12_gram10_checked : box30657_12_gram10.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box30657_12_gram10_run box30657_12_gram10_left_eq box30657_12_gram10_right_eq box30657_12_gram11_checked box30657_12_gram12_checked

def box30657_12_gram6 : Tree 12 := .split 2 0x64857586 6 7 (107809157692088) box30657_12_gram7 box30657_12_gram10
private theorem box30657_12_gram6_checked : box30657_12_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_12_gram6_run box30657_12_gram6_left_eq box30657_12_gram6_right_eq box30657_12_gram7_checked box30657_12_gram10_checked

def box30657_12_gram0 : Tree 12 := .split 9 0x84a7a287a4b782b782ba73a9a4b85396a685 6 7 (80735492289545) box30657_12_gram1 box30657_12_gram6
private theorem box30657_12_gram0_checked : box30657_12_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_12_start = true :=
  Tree.checkToFrom_split_eq box30657_12_gram0_run box30657_12_gram0_left_eq box30657_12_gram0_right_eq box30657_12_gram1_checked box30657_12_gram6_checked

def box30657_12 : CoherenceTree 12 := .box box30657_12_gram0

theorem box30657_12_checked : box30657_12.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30657_12_gram0)
    box30657_12_start_eq box30657_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
