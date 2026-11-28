module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30612_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram0_left.bind (run row30612Orientation.signs 1 0x82a7))).map Grid.toRows)
private def box30612_8_gram1_run0 : Option (Grid 12) := box30612_8_gram1_run0Rows.map Grid.ofRows
private theorem box30612_8_gram1_run0_eq : (box30612_8_gram0_left.bind (run row30612Orientation.signs 1 0x82a7)) = box30612_8_gram1_run0 := by decide +kernel

private theorem box30612_8_gram1_run : box30612_8_gram0_left.bind (run row30612Orientation.signs 1 0x82a7) = box30612_8_gram1_run0 :=
  box30612_8_gram1_run0_eq

private def box30612_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram1_run0 0 0 8 9 (83574453553263) false).map Grid.toRows)
private def box30612_8_gram1_left : Option (Grid 12) := box30612_8_gram1_leftRows.map Grid.ofRows
private theorem box30612_8_gram1_left_eq : splitChild? row30612Orientation.signs box30612_8_gram1_run0 0 0 8 9 (83574453553263) false = box30612_8_gram1_left := by decide +kernel

private def box30612_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram1_run0 0 0 8 9 (83574453553263) true).map Grid.toRows)
private def box30612_8_gram1_right : Option (Grid 12) := box30612_8_gram1_rightRows.map Grid.ofRows
private theorem box30612_8_gram1_right_eq : splitChild? row30612Orientation.signs box30612_8_gram1_run0 0 0 8 9 (83574453553263) true = box30612_8_gram1_right := by decide +kernel

private def box30612_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram1_left.bind (run row30612Orientation.signs 1 0x8297))).map Grid.toRows)
private def box30612_8_gram2_run0 : Option (Grid 12) := box30612_8_gram2_run0Rows.map Grid.ofRows
private theorem box30612_8_gram2_run0_eq : (box30612_8_gram1_left.bind (run row30612Orientation.signs 1 0x8297)) = box30612_8_gram2_run0 := by decide +kernel

private theorem box30612_8_gram2_run : box30612_8_gram1_left.bind (run row30612Orientation.signs 1 0x8297) = box30612_8_gram2_run0 :=
  box30612_8_gram2_run0_eq

private def box30612_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram2_run0 0 0 8 10 (-153300994048615) false).map Grid.toRows)
private def box30612_8_gram2_left : Option (Grid 12) := box30612_8_gram2_leftRows.map Grid.ofRows
private theorem box30612_8_gram2_left_eq : splitChild? row30612Orientation.signs box30612_8_gram2_run0 0 0 8 10 (-153300994048615) false = box30612_8_gram2_left := by decide +kernel

private def box30612_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram2_run0 0 0 8 10 (-153300994048615) true).map Grid.toRows)
private def box30612_8_gram2_right : Option (Grid 12) := box30612_8_gram2_rightRows.map Grid.ofRows
private theorem box30612_8_gram2_right_eq : splitChild? row30612Orientation.signs box30612_8_gram2_run0 0 0 8 10 (-153300994048615) true = box30612_8_gram2_right := by decide +kernel

private def box30612_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8))).map Grid.toRows)
private def box30612_8_gram3_run0 : Option (Grid 12) := box30612_8_gram3_run0Rows.map Grid.ofRows
private theorem box30612_8_gram3_run0_eq : (box30612_8_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8)) = box30612_8_gram3_run0 := by decide +kernel

private theorem box30612_8_gram3_run : box30612_8_gram2_left.bind (run row30612Orientation.signs 1 0xb3a8) = box30612_8_gram3_run0 :=
  box30612_8_gram3_run0_eq

def box30612_8_gram3 : Tree 12 := .close 1 0xb3a8
private theorem box30612_8_gram3_checked : box30612_8_gram3.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram3_run (by decide +kernel)

private def box30612_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram2_right.bind (run row30612Orientation.signs 1 0x4287))).map Grid.toRows)
private def box30612_8_gram4_run0 : Option (Grid 12) := box30612_8_gram4_run0Rows.map Grid.ofRows
private theorem box30612_8_gram4_run0_eq : (box30612_8_gram2_right.bind (run row30612Orientation.signs 1 0x4287)) = box30612_8_gram4_run0 := by decide +kernel

private theorem box30612_8_gram4_run : box30612_8_gram2_right.bind (run row30612Orientation.signs 1 0x4287) = box30612_8_gram4_run0 :=
  box30612_8_gram4_run0_eq

private def box30612_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram4_run0 0 0 8 9 (63339943870924) false).map Grid.toRows)
private def box30612_8_gram4_left : Option (Grid 12) := box30612_8_gram4_leftRows.map Grid.ofRows
private theorem box30612_8_gram4_left_eq : splitChild? row30612Orientation.signs box30612_8_gram4_run0 0 0 8 9 (63339943870924) false = box30612_8_gram4_left := by decide +kernel

private def box30612_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram4_run0 0 0 8 9 (63339943870924) true).map Grid.toRows)
private def box30612_8_gram4_right : Option (Grid 12) := box30612_8_gram4_rightRows.map Grid.ofRows
private theorem box30612_8_gram4_right_eq : splitChild? row30612Orientation.signs box30612_8_gram4_run0 0 0 8 9 (63339943870924) true = box30612_8_gram4_right := by decide +kernel

private def box30612_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram4_left.bind (run row30612Orientation.signs 1 0xb983))).map Grid.toRows)
private def box30612_8_gram5_run0 : Option (Grid 12) := box30612_8_gram5_run0Rows.map Grid.ofRows
private theorem box30612_8_gram5_run0_eq : (box30612_8_gram4_left.bind (run row30612Orientation.signs 1 0xb983)) = box30612_8_gram5_run0 := by decide +kernel

private theorem box30612_8_gram5_run : box30612_8_gram4_left.bind (run row30612Orientation.signs 1 0xb983) = box30612_8_gram5_run0 :=
  box30612_8_gram5_run0_eq

def box30612_8_gram5 : Tree 12 := .close 1 0xb983
private theorem box30612_8_gram5_checked : box30612_8_gram5.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram5_run (by decide +kernel)

private def box30612_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram4_right.bind (run row30612Orientation.signs 1 0xb398))).map Grid.toRows)
private def box30612_8_gram6_run0 : Option (Grid 12) := box30612_8_gram6_run0Rows.map Grid.ofRows
private theorem box30612_8_gram6_run0_eq : (box30612_8_gram4_right.bind (run row30612Orientation.signs 1 0xb398)) = box30612_8_gram6_run0 := by decide +kernel

private theorem box30612_8_gram6_run : box30612_8_gram4_right.bind (run row30612Orientation.signs 1 0xb398) = box30612_8_gram6_run0 :=
  box30612_8_gram6_run0_eq

private def box30612_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram6_run0 0 0 8 10 (-134322567817594) false).map Grid.toRows)
private def box30612_8_gram6_left : Option (Grid 12) := box30612_8_gram6_leftRows.map Grid.ofRows
private theorem box30612_8_gram6_left_eq : splitChild? row30612Orientation.signs box30612_8_gram6_run0 0 0 8 10 (-134322567817594) false = box30612_8_gram6_left := by decide +kernel

private def box30612_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram6_run0 0 0 8 10 (-134322567817594) true).map Grid.toRows)
private def box30612_8_gram6_right : Option (Grid 12) := box30612_8_gram6_rightRows.map Grid.ofRows
private theorem box30612_8_gram6_right_eq : splitChild? row30612Orientation.signs box30612_8_gram6_run0 0 0 8 10 (-134322567817594) true = box30612_8_gram6_right := by decide +kernel

private def box30612_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram6_left.bind (run row30612Orientation.signs 24 0x61323241423121303120321031b842972186b185326581a485a3a163865353ba86a994a874a853a8ba98a39885a782a7))).map Grid.toRows)
private def box30612_8_gram7_run0 : Option (Grid 12) := box30612_8_gram7_run0Rows.map Grid.ofRows
private theorem box30612_8_gram7_run0_eq : (box30612_8_gram6_left.bind (run row30612Orientation.signs 24 0x61323241423121303120321031b842972186b185326581a485a3a163865353ba86a994a874a853a8ba98a39885a782a7)) = box30612_8_gram7_run0 := by decide +kernel

private theorem box30612_8_gram7_run : box30612_8_gram6_left.bind (run row30612Orientation.signs 24 0x61323241423121303120321031b842972186b185326581a485a3a163865353ba86a994a874a853a8ba98a39885a782a7) = box30612_8_gram7_run0 :=
  box30612_8_gram7_run0_eq

def box30612_8_gram7 : Tree 12 := .close 24 0x61323241423121303120321031b842972186b185326581a485a3a163865353ba86a994a874a853a8ba98a39885a782a7
private theorem box30612_8_gram7_checked : box30612_8_gram7.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram7_run (by decide +kernel)

private def box30612_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram6_right.bind (run row30612Orientation.signs 9 0x8063806186a786a3764374a873a8a39885a7))).map Grid.toRows)
private def box30612_8_gram8_run0 : Option (Grid 12) := box30612_8_gram8_run0Rows.map Grid.ofRows
private theorem box30612_8_gram8_run0_eq : (box30612_8_gram6_right.bind (run row30612Orientation.signs 9 0x8063806186a786a3764374a873a8a39885a7)) = box30612_8_gram8_run0 := by decide +kernel

private theorem box30612_8_gram8_run : box30612_8_gram6_right.bind (run row30612Orientation.signs 9 0x8063806186a786a3764374a873a8a39885a7) = box30612_8_gram8_run0 :=
  box30612_8_gram8_run0_eq

private def box30612_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram8_run0 0 0 8 9 (73457198712093) false).map Grid.toRows)
private def box30612_8_gram8_left : Option (Grid 12) := box30612_8_gram8_leftRows.map Grid.ofRows
private theorem box30612_8_gram8_left_eq : splitChild? row30612Orientation.signs box30612_8_gram8_run0 0 0 8 9 (73457198712093) false = box30612_8_gram8_left := by decide +kernel

private def box30612_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram8_run0 0 0 8 9 (73457198712093) true).map Grid.toRows)
private def box30612_8_gram8_right : Option (Grid 12) := box30612_8_gram8_rightRows.map Grid.ofRows
private theorem box30612_8_gram8_right_eq : splitChild? row30612Orientation.signs box30612_8_gram8_run0 0 0 8 9 (73457198712093) true = box30612_8_gram8_right := by decide +kernel

private def box30612_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398))).map Grid.toRows)
private def box30612_8_gram9_run0 : Option (Grid 12) := box30612_8_gram9_run0Rows.map Grid.ofRows
private theorem box30612_8_gram9_run0_eq : (box30612_8_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398)) = box30612_8_gram9_run0 := by decide +kernel

private theorem box30612_8_gram9_run : box30612_8_gram8_left.bind (run row30612Orientation.signs 2 0xb983b398) = box30612_8_gram9_run0 :=
  box30612_8_gram9_run0_eq

def box30612_8_gram9 : Tree 12 := .close 2 0xb983b398
private theorem box30612_8_gram9_checked : box30612_8_gram9.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram9_run (by decide +kernel)

private def box30612_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram8_right.bind (run row30612Orientation.signs 15 0xb185b6a386a3a16370b2a387b0838061739881a4a16373b9b798b398a398))).map Grid.toRows)
private def box30612_8_gram10_run0 : Option (Grid 12) := box30612_8_gram10_run0Rows.map Grid.ofRows
private theorem box30612_8_gram10_run0_eq : (box30612_8_gram8_right.bind (run row30612Orientation.signs 15 0xb185b6a386a3a16370b2a387b0838061739881a4a16373b9b798b398a398)) = box30612_8_gram10_run0 := by decide +kernel

private theorem box30612_8_gram10_run : box30612_8_gram8_right.bind (run row30612Orientation.signs 15 0xb185b6a386a3a16370b2a387b0838061739881a4a16373b9b798b398a398) = box30612_8_gram10_run0 :=
  box30612_8_gram10_run0_eq

private def box30612_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram10_run0 0 0 8 10 (-124833354702083) false).map Grid.toRows)
private def box30612_8_gram10_left : Option (Grid 12) := box30612_8_gram10_leftRows.map Grid.ofRows
private theorem box30612_8_gram10_left_eq : splitChild? row30612Orientation.signs box30612_8_gram10_run0 0 0 8 10 (-124833354702083) false = box30612_8_gram10_left := by decide +kernel

private def box30612_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram10_run0 0 0 8 10 (-124833354702083) true).map Grid.toRows)
private def box30612_8_gram10_right : Option (Grid 12) := box30612_8_gram10_rightRows.map Grid.ofRows
private theorem box30612_8_gram10_right_eq : splitChild? row30612Orientation.signs box30612_8_gram10_run0 0 0 8 10 (-124833354702083) true = box30612_8_gram10_right := by decide +kernel

private def box30612_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram10_left.bind (run row30612Orientation.signs 32 0x80969083806360525042806142514051543121b02130312053ba50ba32b94398a09886a754a74297a087a596318621865086b185b265926581a47694b6a3b0839083a16380638061316085b963b9b6a986a995b897a895a894a874a8ba98a39886a785a781a4))).map Grid.toRows)
private def box30612_8_gram11_run0 : Option (Grid 12) := box30612_8_gram11_run0Rows.map Grid.ofRows
private theorem box30612_8_gram11_run0_eq : (box30612_8_gram10_left.bind (run row30612Orientation.signs 32 0x80969083806360525042806142514051543121b02130312053ba50ba32b94398a09886a754a74297a087a596318621865086b185b265926581a47694b6a3b0839083a16380638061316085b963b9b6a986a995b897a895a894a874a8ba98a39886a785a781a4)) = box30612_8_gram11_run0 := by decide +kernel

private def box30612_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram11_run0.bind (run row30612Orientation.signs 19 0x80969083806360525042806142514051543121b02130312053ba50ba32b94398a09886a754a7))).map Grid.toRows)
private def box30612_8_gram11_run32 : Option (Grid 12) := box30612_8_gram11_run32Rows.map Grid.ofRows
private theorem box30612_8_gram11_run32_eq : (box30612_8_gram11_run0.bind (run row30612Orientation.signs 19 0x80969083806360525042806142514051543121b02130312053ba50ba32b94398a09886a754a7)) = box30612_8_gram11_run32 := by decide +kernel

private theorem box30612_8_gram11_run : box30612_8_gram10_left.bind (run row30612Orientation.signs 51 0x80969083806360525042806142514051543121b02130312053ba50ba32b94398a09886a754a74297a087a596318621865086b185b265926581a47694b6a3b0839083a16380638061316085b963b9b6a986a995b897a895a894a874a8ba98a39886a785a781a4) = box30612_8_gram11_run32 :=
  run_from_eq row30612Orientation.signs 32 19 0x80969083806360525042806142514051543121b02130312053ba50ba32b94398a09886a754a74297a087a596318621865086b185b265926581a47694b6a3b0839083a16380638061316085b963b9b6a986a995b897a895a894a874a8ba98a39886a785a781a4 box30612_8_gram11_run0_eq (box30612_8_gram11_run32_eq)

def box30612_8_gram11 : Tree 12 := .close 51 0x80969083806360525042806142514051543121b02130312053ba50ba32b94398a09886a754a74297a087a596318621865086b185b265926581a47694b6a3b0839083a16380638061316085b963b9b6a986a995b897a895a894a874a8ba98a39886a785a781a4
private theorem box30612_8_gram11_checked : box30612_8_gram11.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram11_run (by decide +kernel)

private def box30612_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram10_right.bind (run row30612Orientation.signs 12 0xb683b08370838063806186a781a4a163764374a873a8a387))).map Grid.toRows)
private def box30612_8_gram12_run0 : Option (Grid 12) := box30612_8_gram12_run0Rows.map Grid.ofRows
private theorem box30612_8_gram12_run0_eq : (box30612_8_gram10_right.bind (run row30612Orientation.signs 12 0xb683b08370838063806186a781a4a163764374a873a8a387)) = box30612_8_gram12_run0 := by decide +kernel

private theorem box30612_8_gram12_run : box30612_8_gram10_right.bind (run row30612Orientation.signs 12 0xb683b08370838063806186a781a4a163764374a873a8a387) = box30612_8_gram12_run0 :=
  box30612_8_gram12_run0_eq

private def box30612_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram12_run0 0 0 8 9 (78515826132678) false).map Grid.toRows)
private def box30612_8_gram12_left : Option (Grid 12) := box30612_8_gram12_leftRows.map Grid.ofRows
private theorem box30612_8_gram12_left_eq : splitChild? row30612Orientation.signs box30612_8_gram12_run0 0 0 8 9 (78515826132678) false = box30612_8_gram12_left := by decide +kernel

private def box30612_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram12_run0 0 0 8 9 (78515826132678) true).map Grid.toRows)
private def box30612_8_gram12_right : Option (Grid 12) := box30612_8_gram12_rightRows.map Grid.ofRows
private theorem box30612_8_gram12_right_eq : splitChild? row30612Orientation.signs box30612_8_gram12_run0 0 0 8 9 (78515826132678) true = box30612_8_gram12_right := by decide +kernel

private def box30612_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram12_left.bind (run row30612Orientation.signs 32 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073a16370b280618160318681a4a184b0838073a16370b28061816063b976a8b698a3873186b26581a4b0838073a16370b2806186b963b9b798b698b39873988693))).map Grid.toRows)
private def box30612_8_gram13_run0 : Option (Grid 12) := box30612_8_gram13_run0Rows.map Grid.ofRows
private theorem box30612_8_gram13_run0_eq : (box30612_8_gram12_left.bind (run row30612Orientation.signs 32 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073a16370b280618160318681a4a184b0838073a16370b28061816063b976a8b698a3873186b26581a4b0838073a16370b2806186b963b9b798b698b39873988693)) = box30612_8_gram13_run0 := by decide +kernel

private def box30612_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram13_run0.bind (run row30612Orientation.signs 32 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073))).map Grid.toRows)
private def box30612_8_gram13_run32 : Option (Grid 12) := box30612_8_gram13_run32Rows.map Grid.ofRows
private theorem box30612_8_gram13_run32_eq : (box30612_8_gram13_run0.bind (run row30612Orientation.signs 32 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073)) = box30612_8_gram13_run32 := by decide +kernel

private def box30612_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram13_run32.bind (run row30612Orientation.signs 32 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b29072605250718061))).map Grid.toRows)
private def box30612_8_gram13_run64 : Option (Grid 12) := box30612_8_gram13_run64Rows.map Grid.ofRows
private theorem box30612_8_gram13_run64_eq : (box30612_8_gram13_run32.bind (run row30612Orientation.signs 32 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b29072605250718061)) = box30612_8_gram13_run64 := by decide +kernel

private def box30612_8_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram13_run64.bind (run row30612Orientation.signs 11 0x702121b021707130731031b8b17581a471a4a184b083))).map Grid.toRows)
private def box30612_8_gram13_run96 : Option (Grid 12) := box30612_8_gram13_run96Rows.map Grid.ofRows
private theorem box30612_8_gram13_run96_eq : (box30612_8_gram13_run64.bind (run row30612Orientation.signs 11 0x702121b021707130731031b8b17581a471a4a184b083)) = box30612_8_gram13_run96 := by decide +kernel

private theorem box30612_8_gram13_run : box30612_8_gram12_left.bind (run row30612Orientation.signs 107 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073a16370b280618160318681a4a184b0838073a16370b28061816063b976a8b698a3873186b26581a4b0838073a16370b2806186b963b9b798b698b39873988693) = box30612_8_gram13_run96 :=
  run_from_eq row30612Orientation.signs 32 75 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073a16370b280618160318681a4a184b0838073a16370b28061816063b976a8b698a3873186b26581a4b0838073a16370b2806186b963b9b798b698b39873988693 box30612_8_gram13_run0_eq (run_from_eq row30612Orientation.signs 32 43 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073 box30612_8_gram13_run32_eq (run_from_eq row30612Orientation.signs 32 11 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b29072605250718061 box30612_8_gram13_run64_eq (box30612_8_gram13_run96_eq)))

def box30612_8_gram13 : Tree 12 := .close 107 0x702121b021707130731031b8b17581a471a4a184b0837083a163806370b26152605250718061863171b021b0b17021708160316031b821b750b78097b17581a471a4a184b09390837083a16370b2907260525071806171b0b1708160316050a850b78097a0873186b17581a471a4a184b09390837083a16370b290726072806171b0816080973186b17581a471a4b083908370838073a16370b280618160318681a4a184b0838073a16370b28061816063b976a8b698a3873186b26581a4b0838073a16370b2806186b963b9b798b698b39873988693
private theorem box30612_8_gram13_checked : box30612_8_gram13.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram13_run (by decide +kernel)

private def box30612_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram12_right.bind (run row30612Orientation.signs 32 0x71a4a184a174a163615271b021b0b1702170816021b78097b17571a4a184b09390837083a16370b2b07290726072806171b081603160b298829792a6b17581a471a4a184b093809390837083a16370b290726072806176a8b798a387a287318681a47083a1638061816082b986a997a8b398a3987398))).map Grid.toRows)
private def box30612_8_gram14_run0 : Option (Grid 12) := box30612_8_gram14_run0Rows.map Grid.ofRows
private theorem box30612_8_gram14_run0_eq : (box30612_8_gram12_right.bind (run row30612Orientation.signs 32 0x71a4a184a174a163615271b021b0b1702170816021b78097b17571a4a184b09390837083a16370b2b07290726072806171b081603160b298829792a6b17581a471a4a184b093809390837083a16370b290726072806176a8b798a387a287318681a47083a1638061816082b986a997a8b398a3987398)) = box30612_8_gram14_run0 := by decide +kernel

private def box30612_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram14_run0.bind (run row30612Orientation.signs 27 0x71a4a184a174a163615271b021b0b1702170816021b78097b17571a4a184b09390837083a16370b2b07290726072806171b081603160))).map Grid.toRows)
private def box30612_8_gram14_run32 : Option (Grid 12) := box30612_8_gram14_run32Rows.map Grid.ofRows
private theorem box30612_8_gram14_run32_eq : (box30612_8_gram14_run0.bind (run row30612Orientation.signs 27 0x71a4a184a174a163615271b021b0b1702170816021b78097b17571a4a184b09390837083a16370b2b07290726072806171b081603160)) = box30612_8_gram14_run32 := by decide +kernel

private theorem box30612_8_gram14_run : box30612_8_gram12_right.bind (run row30612Orientation.signs 59 0x71a4a184a174a163615271b021b0b1702170816021b78097b17571a4a184b09390837083a16370b2b07290726072806171b081603160b298829792a6b17581a471a4a184b093809390837083a16370b290726072806176a8b798a387a287318681a47083a1638061816082b986a997a8b398a3987398) = box30612_8_gram14_run32 :=
  run_from_eq row30612Orientation.signs 32 27 0x71a4a184a174a163615271b021b0b1702170816021b78097b17571a4a184b09390837083a16370b2b07290726072806171b081603160b298829792a6b17581a471a4a184b093809390837083a16370b290726072806176a8b798a387a287318681a47083a1638061816082b986a997a8b398a3987398 box30612_8_gram14_run0_eq (box30612_8_gram14_run32_eq)

def box30612_8_gram14 : Tree 12 := .close 59 0x71a4a184a174a163615271b021b0b1702170816021b78097b17571a4a184b09390837083a16370b2b07290726072806171b081603160b298829792a6b17581a471a4a184b093809390837083a16370b290726072806176a8b798a387a287318681a47083a1638061816082b986a997a8b398a3987398
private theorem box30612_8_gram14_checked : box30612_8_gram14.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram14_run (by decide +kernel)

def box30612_8_gram12 : Tree 12 := .split 12 0xb683b08370838063806186a781a4a163764374a873a8a387 8 9 (78515826132678) box30612_8_gram13 box30612_8_gram14
private theorem box30612_8_gram12_checked : box30612_8_gram12.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram12_run box30612_8_gram12_left_eq box30612_8_gram12_right_eq box30612_8_gram13_checked box30612_8_gram14_checked

def box30612_8_gram10 : Tree 12 := .split 15 0xb185b6a386a3a16370b2a387b0838061739881a4a16373b9b798b398a398 8 10 (-124833354702083) box30612_8_gram11 box30612_8_gram12
private theorem box30612_8_gram10_checked : box30612_8_gram10.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram10_run box30612_8_gram10_left_eq box30612_8_gram10_right_eq box30612_8_gram11_checked box30612_8_gram12_checked

def box30612_8_gram8 : Tree 12 := .split 9 0x8063806186a786a3764374a873a8a39885a7 8 9 (73457198712093) box30612_8_gram9 box30612_8_gram10
private theorem box30612_8_gram8_checked : box30612_8_gram8.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram8_run box30612_8_gram8_left_eq box30612_8_gram8_right_eq box30612_8_gram9_checked box30612_8_gram10_checked

def box30612_8_gram6 : Tree 12 := .split 1 0xb398 8 10 (-134322567817594) box30612_8_gram7 box30612_8_gram8
private theorem box30612_8_gram6_checked : box30612_8_gram6.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram6_run box30612_8_gram6_left_eq box30612_8_gram6_right_eq box30612_8_gram7_checked box30612_8_gram8_checked

def box30612_8_gram4 : Tree 12 := .split 1 0x4287 8 9 (63339943870924) box30612_8_gram5 box30612_8_gram6
private theorem box30612_8_gram4_checked : box30612_8_gram4.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram4_run box30612_8_gram4_left_eq box30612_8_gram4_right_eq box30612_8_gram5_checked box30612_8_gram6_checked

def box30612_8_gram2 : Tree 12 := .split 1 0x8297 8 10 (-153300994048615) box30612_8_gram3 box30612_8_gram4
private theorem box30612_8_gram2_checked : box30612_8_gram2.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram2_run box30612_8_gram2_left_eq box30612_8_gram2_right_eq box30612_8_gram3_checked box30612_8_gram4_checked

private theorem box30612_8_gram15_run : box30612_8_gram1_right.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram1_right :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram1_right

private def box30612_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram1_right 0 0 8 9 (110423494353093) false).map Grid.toRows)
private def box30612_8_gram15_left : Option (Grid 12) := box30612_8_gram15_leftRows.map Grid.ofRows
private theorem box30612_8_gram15_left_eq : splitChild? row30612Orientation.signs box30612_8_gram1_right 0 0 8 9 (110423494353093) false = box30612_8_gram15_left := by decide +kernel

private def box30612_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram1_right 0 0 8 9 (110423494353093) true).map Grid.toRows)
private def box30612_8_gram15_right : Option (Grid 12) := box30612_8_gram15_rightRows.map Grid.ofRows
private theorem box30612_8_gram15_right_eq : splitChild? row30612Orientation.signs box30612_8_gram1_right 0 0 8 9 (110423494353093) true = box30612_8_gram15_right := by decide +kernel

private def box30612_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram15_left.bind (run row30612Orientation.signs 2 0xa28782b9))).map Grid.toRows)
private def box30612_8_gram16_run0 : Option (Grid 12) := box30612_8_gram16_run0Rows.map Grid.ofRows
private theorem box30612_8_gram16_run0_eq : (box30612_8_gram15_left.bind (run row30612Orientation.signs 2 0xa28782b9)) = box30612_8_gram16_run0 := by decide +kernel

private theorem box30612_8_gram16_run : box30612_8_gram15_left.bind (run row30612Orientation.signs 2 0xa28782b9) = box30612_8_gram16_run0 :=
  box30612_8_gram16_run0_eq

private def box30612_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram16_run0 0 0 8 10 (-137096705179622) false).map Grid.toRows)
private def box30612_8_gram16_left : Option (Grid 12) := box30612_8_gram16_leftRows.map Grid.ofRows
private theorem box30612_8_gram16_left_eq : splitChild? row30612Orientation.signs box30612_8_gram16_run0 0 0 8 10 (-137096705179622) false = box30612_8_gram16_left := by decide +kernel

private def box30612_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram16_run0 0 0 8 10 (-137096705179622) true).map Grid.toRows)
private def box30612_8_gram16_right : Option (Grid 12) := box30612_8_gram16_rightRows.map Grid.ofRows
private theorem box30612_8_gram16_right_eq : splitChild? row30612Orientation.signs box30612_8_gram16_run0 0 0 8 10 (-137096705179622) true = box30612_8_gram16_right := by decide +kernel

private def box30612_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram16_left.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_8_gram17_run0 : Option (Grid 12) := box30612_8_gram17_run0Rows.map Grid.ofRows
private theorem box30612_8_gram17_run0_eq : (box30612_8_gram16_left.bind (run row30612Orientation.signs 1 0xa098)) = box30612_8_gram17_run0 := by decide +kernel

private theorem box30612_8_gram17_run : box30612_8_gram16_left.bind (run row30612Orientation.signs 1 0xa098) = box30612_8_gram17_run0 :=
  box30612_8_gram17_run0_eq

def box30612_8_gram17 : Tree 12 := .close 1 0xa098
private theorem box30612_8_gram17_checked : box30612_8_gram17.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram17_run (by decide +kernel)

private def box30612_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram16_right.bind (run row30612Orientation.signs 32 0xa28782b992a6a28782b992a6a287b695a29585b982b995b885b995b895a885a792a6a596a29595b895a885a7a59685b995b895a885a7a59685b995b895a885a7a59685b995b895a874a886a785a776a2))).map Grid.toRows)
private def box30612_8_gram18_run0 : Option (Grid 12) := box30612_8_gram18_run0Rows.map Grid.ofRows
private theorem box30612_8_gram18_run0_eq : (box30612_8_gram16_right.bind (run row30612Orientation.signs 32 0xa28782b992a6a28782b992a6a287b695a29585b982b995b885b995b895a885a792a6a596a29595b895a885a7a59685b995b895a885a7a59685b995b895a885a7a59685b995b895a874a886a785a776a2)) = box30612_8_gram18_run0 := by decide +kernel

private def box30612_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram18_run0.bind (run row30612Orientation.signs 8 0xa28782b992a6a28782b992a6a287b695))).map Grid.toRows)
private def box30612_8_gram18_run32 : Option (Grid 12) := box30612_8_gram18_run32Rows.map Grid.ofRows
private theorem box30612_8_gram18_run32_eq : (box30612_8_gram18_run0.bind (run row30612Orientation.signs 8 0xa28782b992a6a28782b992a6a287b695)) = box30612_8_gram18_run32 := by decide +kernel

private theorem box30612_8_gram18_run : box30612_8_gram16_right.bind (run row30612Orientation.signs 40 0xa28782b992a6a28782b992a6a287b695a29585b982b995b885b995b895a885a792a6a596a29595b895a885a7a59685b995b895a885a7a59685b995b895a885a7a59685b995b895a874a886a785a776a2) = box30612_8_gram18_run32 :=
  run_from_eq row30612Orientation.signs 32 8 0xa28782b992a6a28782b992a6a287b695a29585b982b995b885b995b895a885a792a6a596a29595b895a885a7a59685b995b895a885a7a59685b995b895a885a7a59685b995b895a874a886a785a776a2 box30612_8_gram18_run0_eq (box30612_8_gram18_run32_eq)

private def box30612_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram18_run32 0 0 8 9 (96998973953178) false).map Grid.toRows)
private def box30612_8_gram18_left : Option (Grid 12) := box30612_8_gram18_leftRows.map Grid.ofRows
private theorem box30612_8_gram18_left_eq : splitChild? row30612Orientation.signs box30612_8_gram18_run32 0 0 8 9 (96998973953178) false = box30612_8_gram18_left := by decide +kernel

private def box30612_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram18_run32 0 0 8 9 (96998973953178) true).map Grid.toRows)
private def box30612_8_gram18_right : Option (Grid 12) := box30612_8_gram18_rightRows.map Grid.ofRows
private theorem box30612_8_gram18_right_eq : splitChild? row30612Orientation.signs box30612_8_gram18_run32 0 0 8 9 (96998973953178) true = box30612_8_gram18_right := by decide +kernel

private def box30612_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram18_left.bind (run row30612Orientation.signs 32 0x982082a792a6a29580939083908280328061324082b932b995b895a8b29885a782a742a7a28792a6a596a29581a4a163316085b963b982b986a995b8b398a39892a6))).map Grid.toRows)
private def box30612_8_gram19_run0 : Option (Grid 12) := box30612_8_gram19_run0Rows.map Grid.ofRows
private theorem box30612_8_gram19_run0_eq : (box30612_8_gram18_left.bind (run row30612Orientation.signs 32 0x982082a792a6a29580939083908280328061324082b932b995b895a8b29885a782a742a7a28792a6a596a29581a4a163316085b963b982b986a995b8b398a39892a6)) = box30612_8_gram19_run0 := by decide +kernel

private def box30612_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram19_run0.bind (run row30612Orientation.signs 1 0x9820))).map Grid.toRows)
private def box30612_8_gram19_run32 : Option (Grid 12) := box30612_8_gram19_run32Rows.map Grid.ofRows
private theorem box30612_8_gram19_run32_eq : (box30612_8_gram19_run0.bind (run row30612Orientation.signs 1 0x9820)) = box30612_8_gram19_run32 := by decide +kernel

private theorem box30612_8_gram19_run : box30612_8_gram18_left.bind (run row30612Orientation.signs 33 0x982082a792a6a29580939083908280328061324082b932b995b895a8b29885a782a742a7a28792a6a596a29581a4a163316085b963b982b986a995b8b398a39892a6) = box30612_8_gram19_run32 :=
  run_from_eq row30612Orientation.signs 32 1 0x982082a792a6a29580939083908280328061324082b932b995b895a8b29885a782a742a7a28792a6a596a29581a4a163316085b963b982b986a995b8b398a39892a6 box30612_8_gram19_run0_eq (box30612_8_gram19_run32_eq)

def box30612_8_gram19 : Tree 12 := .close 33 0x982082a792a6a29580939083908280328061324082b932b995b895a8b29885a782a742a7a28792a6a596a29581a4a163316085b963b982b986a995b8b398a39892a6
private theorem box30612_8_gram19_checked : box30612_8_gram19.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram19_run (by decide +kernel)

private def box30612_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram18_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_8_gram20_run0 : Option (Grid 12) := box30612_8_gram20_run0Rows.map Grid.ofRows
private theorem box30612_8_gram20_run0_eq : (box30612_8_gram18_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_8_gram20_run0 := by decide +kernel

private theorem box30612_8_gram20_run : box30612_8_gram18_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_8_gram20_run0 :=
  box30612_8_gram20_run0_eq

def box30612_8_gram20 : Tree 12 := .close 1 0xa098
private theorem box30612_8_gram20_checked : box30612_8_gram20.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram20_run (by decide +kernel)

def box30612_8_gram18 : Tree 12 := .split 40 0xa28782b992a6a28782b992a6a287b695a29585b982b995b885b995b895a885a792a6a596a29595b895a885a7a59685b995b895a885a7a59685b995b895a885a7a59685b995b895a874a886a785a776a2 8 9 (96998973953178) box30612_8_gram19 box30612_8_gram20
private theorem box30612_8_gram18_checked : box30612_8_gram18.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram18_run box30612_8_gram18_left_eq box30612_8_gram18_right_eq box30612_8_gram19_checked box30612_8_gram20_checked

def box30612_8_gram16 : Tree 12 := .split 2 0xa28782b9 8 10 (-137096705179622) box30612_8_gram17 box30612_8_gram18
private theorem box30612_8_gram16_checked : box30612_8_gram16.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram16_run box30612_8_gram16_left_eq box30612_8_gram16_right_eq box30612_8_gram17_checked box30612_8_gram18_checked

private def box30612_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram15_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_8_gram21_run0 : Option (Grid 12) := box30612_8_gram21_run0Rows.map Grid.ofRows
private theorem box30612_8_gram21_run0_eq : (box30612_8_gram15_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_8_gram21_run0 := by decide +kernel

private theorem box30612_8_gram21_run : box30612_8_gram15_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_8_gram21_run0 :=
  box30612_8_gram21_run0_eq

def box30612_8_gram21 : Tree 12 := .close 1 0xa098
private theorem box30612_8_gram21_checked : box30612_8_gram21.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram21_run (by decide +kernel)

def box30612_8_gram15 : Tree 12 := .split 0 0x0 8 9 (110423494353093) box30612_8_gram16 box30612_8_gram21
private theorem box30612_8_gram15_checked : box30612_8_gram15.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram15_run box30612_8_gram15_left_eq box30612_8_gram15_right_eq box30612_8_gram16_checked box30612_8_gram21_checked

def box30612_8_gram1 : Tree 12 := .split 1 0x82a7 8 9 (83574453553263) box30612_8_gram2 box30612_8_gram15
theorem box30612_8_gram1_checked : box30612_8_gram1.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram1_run box30612_8_gram1_left_eq box30612_8_gram1_right_eq box30612_8_gram2_checked box30612_8_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
