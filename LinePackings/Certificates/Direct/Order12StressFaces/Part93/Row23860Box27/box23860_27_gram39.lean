module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.Bounds

/-! # Gram checks for row 23860 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_27_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram29_right.bind (run row23860Orientation.signs 2 0xa5b45310))).map Grid.toRows)
private def box23860_27_gram39_run0 : Option (Grid 12) := box23860_27_gram39_run0Rows.map Grid.ofRows
private theorem box23860_27_gram39_run0_eq : (box23860_27_gram29_right.bind (run row23860Orientation.signs 2 0xa5b45310)) = box23860_27_gram39_run0 := by decide +kernel

private theorem box23860_27_gram39_run : box23860_27_gram29_right.bind (run row23860Orientation.signs 2 0xa5b45310) = box23860_27_gram39_run0 :=
  box23860_27_gram39_run0_eq

private def box23860_27_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram39_run0 0 0 1 11 (87776071735023) false).map Grid.toRows)
private def box23860_27_gram39_left : Option (Grid 12) := box23860_27_gram39_leftRows.map Grid.ofRows
private theorem box23860_27_gram39_left_eq : splitChild? row23860Orientation.signs box23860_27_gram39_run0 0 0 1 11 (87776071735023) false = box23860_27_gram39_left := by decide +kernel

private def box23860_27_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram39_run0 0 0 1 11 (87776071735023) true).map Grid.toRows)
private def box23860_27_gram39_right : Option (Grid 12) := box23860_27_gram39_rightRows.map Grid.ofRows
private theorem box23860_27_gram39_right_eq : splitChild? row23860Orientation.signs box23860_27_gram39_run0 0 0 1 11 (87776071735023) true = box23860_27_gram39_right := by decide +kernel

private def box23860_27_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram39_left.bind (run row23860Orientation.signs 8 0x70323240738580b44253435184b154b1))).map Grid.toRows)
private def box23860_27_gram40_run0 : Option (Grid 12) := box23860_27_gram40_run0Rows.map Grid.ofRows
private theorem box23860_27_gram40_run0_eq : (box23860_27_gram39_left.bind (run row23860Orientation.signs 8 0x70323240738580b44253435184b154b1)) = box23860_27_gram40_run0 := by decide +kernel

private theorem box23860_27_gram40_run : box23860_27_gram39_left.bind (run row23860Orientation.signs 8 0x70323240738580b44253435184b154b1) = box23860_27_gram40_run0 :=
  box23860_27_gram40_run0_eq

private def box23860_27_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram40_run0 0 0 0 5 (183408999281822) false).map Grid.toRows)
private def box23860_27_gram40_left : Option (Grid 12) := box23860_27_gram40_leftRows.map Grid.ofRows
private theorem box23860_27_gram40_left_eq : splitChild? row23860Orientation.signs box23860_27_gram40_run0 0 0 0 5 (183408999281822) false = box23860_27_gram40_left := by decide +kernel

private def box23860_27_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram40_run0 0 0 0 5 (183408999281822) true).map Grid.toRows)
private def box23860_27_gram40_right : Option (Grid 12) := box23860_27_gram40_rightRows.map Grid.ofRows
private theorem box23860_27_gram40_right_eq : splitChild? row23860Orientation.signs box23860_27_gram40_run0 0 0 0 5 (183408999281822) true = box23860_27_gram40_right := by decide +kernel

private def box23860_27_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram40_left.bind (run row23860Orientation.signs 32 0xa0b9a3957385a543a0727532ba40a3957385a543a243a0727532a3957385a543a243a043a0727532a395a543a395a543a3957385a543a24385b1b960a395a543604275328132a395738582534253a54385b13240a3954253a543a394954394b064b0b96032408053605243514251b0514051215095305310))).map Grid.toRows)
private def box23860_27_gram41_run0 : Option (Grid 12) := box23860_27_gram41_run0Rows.map Grid.ofRows
private theorem box23860_27_gram41_run0_eq : (box23860_27_gram40_left.bind (run row23860Orientation.signs 32 0xa0b9a3957385a543a0727532ba40a3957385a543a243a0727532a3957385a543a243a043a0727532a395a543a395a543a3957385a543a24385b1b960a395a543604275328132a395738582534253a54385b13240a3954253a543a394954394b064b0b96032408053605243514251b0514051215095305310)) = box23860_27_gram41_run0 := by decide +kernel

private def box23860_27_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram41_run0.bind (run row23860Orientation.signs 28 0xa0b9a3957385a543a0727532ba40a3957385a543a243a0727532a3957385a543a243a043a0727532a395a543a395a543a3957385a543a243))).map Grid.toRows)
private def box23860_27_gram41_run32 : Option (Grid 12) := box23860_27_gram41_run32Rows.map Grid.ofRows
private theorem box23860_27_gram41_run32_eq : (box23860_27_gram41_run0.bind (run row23860Orientation.signs 28 0xa0b9a3957385a543a0727532ba40a3957385a543a243a0727532a3957385a543a243a043a0727532a395a543a395a543a3957385a543a243)) = box23860_27_gram41_run32 := by decide +kernel

private theorem box23860_27_gram41_run : box23860_27_gram40_left.bind (run row23860Orientation.signs 60 0xa0b9a3957385a543a0727532ba40a3957385a543a243a0727532a3957385a543a243a043a0727532a395a543a395a543a3957385a543a24385b1b960a395a543604275328132a395738582534253a54385b13240a3954253a543a394954394b064b0b96032408053605243514251b0514051215095305310) = box23860_27_gram41_run32 :=
  run_from_eq row23860Orientation.signs 32 28 0xa0b9a3957385a543a0727532ba40a3957385a543a243a0727532a3957385a543a243a043a0727532a395a543a395a543a3957385a543a24385b1b960a395a543604275328132a395738582534253a54385b13240a3954253a543a394954394b064b0b96032408053605243514251b0514051215095305310 box23860_27_gram41_run0_eq (box23860_27_gram41_run32_eq)

private def box23860_27_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram41_run32 0 0 1 11 (85069435962440) false).map Grid.toRows)
private def box23860_27_gram41_left : Option (Grid 12) := box23860_27_gram41_leftRows.map Grid.ofRows
private theorem box23860_27_gram41_left_eq : splitChild? row23860Orientation.signs box23860_27_gram41_run32 0 0 1 11 (85069435962440) false = box23860_27_gram41_left := by decide +kernel

private def box23860_27_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram41_run32 0 0 1 11 (85069435962440) true).map Grid.toRows)
private def box23860_27_gram41_right : Option (Grid 12) := box23860_27_gram41_rightRows.map Grid.ofRows
private theorem box23860_27_gram41_right_eq : splitChild? row23860Orientation.signs box23860_27_gram41_run32 0 0 1 11 (85069435962440) true = box23860_27_gram41_right := by decide +kernel

private def box23860_27_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram41_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5439543753285b194b094a0b960ba4032408130a3b8a087a895a3957385a87598b380b3a5439543a04390436042753285b14351405194b064b0b960ba4032408130b310a3b9738580b342536052753285b165b154b1b351b05161b0ba40))).map Grid.toRows)
private def box23860_27_gram42_run0 : Option (Grid 12) := box23860_27_gram42_run0Rows.map Grid.ofRows
private theorem box23860_27_gram42_run0_eq : (box23860_27_gram41_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a5439543753285b194b094a0b960ba4032408130a3b8a087a895a3957385a87598b380b3a5439543a04390436042753285b14351405194b064b0b960ba4032408130b310a3b9738580b342536052753285b165b154b1b351b05161b0ba40)) = box23860_27_gram42_run0 := by decide +kernel

private def box23860_27_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram42_run0.bind (run row23860Orientation.signs 20 0x43a9a3b8a895a87598b3a5439543753285b194b094a0b960ba4032408130a3b8a087a895a3957385))).map Grid.toRows)
private def box23860_27_gram42_run32 : Option (Grid 12) := box23860_27_gram42_run32Rows.map Grid.ofRows
private theorem box23860_27_gram42_run32_eq : (box23860_27_gram42_run0.bind (run row23860Orientation.signs 20 0x43a9a3b8a895a87598b3a5439543753285b194b094a0b960ba4032408130a3b8a087a895a3957385)) = box23860_27_gram42_run32 := by decide +kernel

private theorem box23860_27_gram42_run : box23860_27_gram41_left.bind (run row23860Orientation.signs 52 0x43a9a3b8a895a87598b3a5439543753285b194b094a0b960ba4032408130a3b8a087a895a3957385a87598b380b3a5439543a04390436042753285b14351405194b064b0b960ba4032408130b310a3b9738580b342536052753285b165b154b1b351b05161b0ba40) = box23860_27_gram42_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x43a9a3b8a895a87598b3a5439543753285b194b094a0b960ba4032408130a3b8a087a895a3957385a87598b380b3a5439543a04390436042753285b14351405194b064b0b960ba4032408130b310a3b9738580b342536052753285b165b154b1b351b05161b0ba40 box23860_27_gram42_run0_eq (box23860_27_gram42_run32_eq)

def box23860_27_gram42 : Tree 12 := .close 52 0x43a9a3b8a895a87598b3a5439543753285b194b094a0b960ba4032408130a3b8a087a895a3957385a87598b380b3a5439543a04390436042753285b14351405194b064b0b960ba4032408130b310a3b9738580b342536052753285b165b154b1b351b05161b0ba40
private theorem box23860_27_gram42_checked : box23860_27_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram41_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram42_run (by decide +kernel)

private def box23860_27_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram41_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753285b194b0b960ba408130a3b8a087a895a3957385a87598b395b380b3a5439543a0436042753285b14351405194b064b0b9608130b310a3b9738580b385b154b1b351b051))).map Grid.toRows)
private def box23860_27_gram43_run0 : Option (Grid 12) := box23860_27_gram43_run0Rows.map Grid.ofRows
private theorem box23860_27_gram43_run0_eq : (box23860_27_gram41_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753285b194b0b960ba408130a3b8a087a895a3957385a87598b395b380b3a5439543a0436042753285b14351405194b064b0b9608130b310a3b9738580b385b154b1b351b051)) = box23860_27_gram43_run0 := by decide +kernel

private def box23860_27_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram43_run0.bind (run row23860Orientation.signs 9 0x43a9a3b8a895a875a5439543753285b194b0))).map Grid.toRows)
private def box23860_27_gram43_run32 : Option (Grid 12) := box23860_27_gram43_run32Rows.map Grid.ofRows
private theorem box23860_27_gram43_run32_eq : (box23860_27_gram43_run0.bind (run row23860Orientation.signs 9 0x43a9a3b8a895a875a5439543753285b194b0)) = box23860_27_gram43_run32 := by decide +kernel

private theorem box23860_27_gram43_run : box23860_27_gram41_right.bind (run row23860Orientation.signs 41 0x43a9a3b8a895a875a5439543753285b194b0b960ba408130a3b8a087a895a3957385a87598b395b380b3a5439543a0436042753285b14351405194b064b0b9608130b310a3b9738580b385b154b1b351b051) = box23860_27_gram43_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0x43a9a3b8a895a875a5439543753285b194b0b960ba408130a3b8a087a895a3957385a87598b395b380b3a5439543a0436042753285b14351405194b064b0b9608130b310a3b9738580b385b154b1b351b051 box23860_27_gram43_run0_eq (box23860_27_gram43_run32_eq)

def box23860_27_gram43 : Tree 12 := .close 41 0x43a9a3b8a895a875a5439543753285b194b0b960ba408130a3b8a087a895a3957385a87598b395b380b3a5439543a0436042753285b14351405194b064b0b9608130b310a3b9738580b385b154b1b351b051
private theorem box23860_27_gram43_checked : box23860_27_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram41_right = true :=
  Tree.checkToFrom_close_eq box23860_27_gram43_run (by decide +kernel)

def box23860_27_gram41 : Tree 12 := .split 60 0xa0b9a3957385a543a0727532ba40a3957385a543a243a0727532a3957385a543a243a043a0727532a395a543a395a543a3957385a543a24385b1b960a395a543604275328132a395738582534253a54385b13240a3954253a543a394954394b064b0b96032408053605243514251b0514051215095305310 1 11 (85069435962440) box23860_27_gram42 box23860_27_gram43
private theorem box23860_27_gram41_checked : box23860_27_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram40_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram41_run box23860_27_gram41_left_eq box23860_27_gram41_right_eq box23860_27_gram42_checked box23860_27_gram43_checked

private def box23860_27_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram40_right.bind (run row23860Orientation.signs 32 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243a3954253a54394b064b03240a3954253a5439543904394b0b9603240a39460424253953194b064b091b0b960324042538053b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_27_gram44_run0 : Option (Grid 12) := box23860_27_gram44_run0Rows.map Grid.ofRows
private theorem box23860_27_gram44_run0_eq : (box23860_27_gram40_right.bind (run row23860Orientation.signs 32 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243a3954253a54394b064b03240a3954253a5439543904394b0b9603240a39460424253953194b064b091b0b960324042538053b3514351b0514051215095305310)) = box23860_27_gram44_run0 := by decide +kernel

private def box23860_27_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram44_run0.bind (run row23860Orientation.signs 32 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243))).map Grid.toRows)
private def box23860_27_gram44_run32 : Option (Grid 12) := box23860_27_gram44_run32Rows.map Grid.ofRows
private theorem box23860_27_gram44_run32_eq : (box23860_27_gram44_run0.bind (run row23860Orientation.signs 32 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243)) = box23860_27_gram44_run32 := by decide +kernel

private def box23860_27_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram44_run32.bind (run row23860Orientation.signs 17 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9))).map Grid.toRows)
private def box23860_27_gram44_run64 : Option (Grid 12) := box23860_27_gram44_run64Rows.map Grid.ofRows
private theorem box23860_27_gram44_run64_eq : (box23860_27_gram44_run32.bind (run row23860Orientation.signs 17 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9)) = box23860_27_gram44_run64 := by decide +kernel

private theorem box23860_27_gram44_run : box23860_27_gram40_right.bind (run row23860Orientation.signs 81 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243a3954253a54394b064b03240a3954253a5439543904394b0b9603240a39460424253953194b064b091b0b960324042538053b3514351b0514051215095305310) = box23860_27_gram44_run64 :=
  run_from_eq row23860Orientation.signs 32 49 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243a3954253a54394b064b03240a3954253a5439543904394b0b9603240a39460424253953194b064b091b0b960324042538053b3514351b0514051215095305310 box23860_27_gram44_run0_eq (run_from_eq row23860Orientation.signs 32 17 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243 box23860_27_gram44_run32_eq (box23860_27_gram44_run64_eq))

private def box23860_27_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram44_run64 0 0 1 11 (85069435962440) false).map Grid.toRows)
private def box23860_27_gram44_left : Option (Grid 12) := box23860_27_gram44_leftRows.map Grid.ofRows
private theorem box23860_27_gram44_left_eq : splitChild? row23860Orientation.signs box23860_27_gram44_run64 0 0 1 11 (85069435962440) false = box23860_27_gram44_left := by decide +kernel

private def box23860_27_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram44_run64 0 0 1 11 (85069435962440) true).map Grid.toRows)
private def box23860_27_gram44_right : Option (Grid 12) := box23860_27_gram44_rightRows.map Grid.ofRows
private theorem box23860_27_gram44_right_eq : splitChild? row23860Orientation.signs box23860_27_gram44_run64 0 0 1 11 (85069435962440) true = box23860_27_gram44_right := by decide +kernel

private def box23860_27_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram44_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a87585b4a543634275328432a6b064b0ba90b960ba4032408430a3b882a7a087a895a3957385a87598b380b382534253a5439543a243a04390436042753285b14351405194b064b0b96032408130b310a3b9738580b3425385b154b1b351b051))).map Grid.toRows)
private def box23860_27_gram45_run0 : Option (Grid 12) := box23860_27_gram45_run0Rows.map Grid.ofRows
private theorem box23860_27_gram45_run0_eq : (box23860_27_gram44_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a87585b4a543634275328432a6b064b0ba90b960ba4032408430a3b882a7a087a895a3957385a87598b380b382534253a5439543a243a04390436042753285b14351405194b064b0b96032408130b310a3b9738580b3425385b154b1b351b051)) = box23860_27_gram45_run0 := by decide +kernel

private def box23860_27_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram45_run0.bind (run row23860Orientation.signs 18 0x63a9a3b8a87585b4a543634275328432a6b064b0ba90b960ba4032408430a3b882a7a087))).map Grid.toRows)
private def box23860_27_gram45_run32 : Option (Grid 12) := box23860_27_gram45_run32Rows.map Grid.ofRows
private theorem box23860_27_gram45_run32_eq : (box23860_27_gram45_run0.bind (run row23860Orientation.signs 18 0x63a9a3b8a87585b4a543634275328432a6b064b0ba90b960ba4032408430a3b882a7a087)) = box23860_27_gram45_run32 := by decide +kernel

private theorem box23860_27_gram45_run : box23860_27_gram44_left.bind (run row23860Orientation.signs 50 0x63a9a3b8a87585b4a543634275328432a6b064b0ba90b960ba4032408430a3b882a7a087a895a3957385a87598b380b382534253a5439543a243a04390436042753285b14351405194b064b0b96032408130b310a3b9738580b3425385b154b1b351b051) = box23860_27_gram45_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x63a9a3b8a87585b4a543634275328432a6b064b0ba90b960ba4032408430a3b882a7a087a895a3957385a87598b380b382534253a5439543a243a04390436042753285b14351405194b064b0b96032408130b310a3b9738580b3425385b154b1b351b051 box23860_27_gram45_run0_eq (box23860_27_gram45_run32_eq)

def box23860_27_gram45 : Tree 12 := .close 50 0x63a9a3b8a87585b4a543634275328432a6b064b0ba90b960ba4032408430a3b882a7a087a895a3957385a87598b380b382534253a5439543a243a04390436042753285b14351405194b064b0b96032408130b310a3b9738580b3425385b154b1b351b051
private theorem box23860_27_gram45_checked : box23860_27_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram44_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram45_run (by decide +kernel)

private def box23860_27_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram44_right.bind (run row23860Orientation.signs 32 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b14351405194b064b094a0b960ba4032408130b310a3b9a3b8a8957385a87598b380b34253a543a0439043a072605285b165b154b1b351b251b05194b061b094a0b960ba40))).map Grid.toRows)
private def box23860_27_gram46_run0 : Option (Grid 12) := box23860_27_gram46_run0Rows.map Grid.ofRows
private theorem box23860_27_gram46_run0_eq : (box23860_27_gram44_right.bind (run row23860Orientation.signs 32 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b14351405194b064b094a0b960ba4032408130b310a3b9a3b8a8957385a87598b380b34253a543a0439043a072605285b165b154b1b351b251b05194b061b094a0b960ba40)) = box23860_27_gram46_run0 := by decide +kernel

private def box23860_27_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram46_run0.bind (run row23860Orientation.signs 32 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b143514051))).map Grid.toRows)
private def box23860_27_gram46_run32 : Option (Grid 12) := box23860_27_gram46_run32Rows.map Grid.ofRows
private theorem box23860_27_gram46_run32_eq : (box23860_27_gram46_run0.bind (run row23860Orientation.signs 32 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b143514051)) = box23860_27_gram46_run32 := by decide +kernel

private def box23860_27_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram46_run32.bind (run row23860Orientation.signs 4 0x32b882a7a287a895))).map Grid.toRows)
private def box23860_27_gram46_run64 : Option (Grid 12) := box23860_27_gram46_run64Rows.map Grid.ofRows
private theorem box23860_27_gram46_run64_eq : (box23860_27_gram46_run32.bind (run row23860Orientation.signs 4 0x32b882a7a287a895)) = box23860_27_gram46_run64 := by decide +kernel

private theorem box23860_27_gram46_run : box23860_27_gram44_right.bind (run row23860Orientation.signs 68 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b14351405194b064b094a0b960ba4032408130b310a3b9a3b8a8957385a87598b380b34253a543a0439043a072605285b165b154b1b351b251b05194b061b094a0b960ba40) = box23860_27_gram46_run64 :=
  run_from_eq row23860Orientation.signs 32 36 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b14351405194b064b094a0b960ba4032408130b310a3b9a3b8a8957385a87598b380b34253a543a0439043a072605285b165b154b1b351b251b05194b061b094a0b960ba40 box23860_27_gram46_run0_eq (run_from_eq row23860Orientation.signs 32 4 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b143514051 box23860_27_gram46_run32_eq (box23860_27_gram46_run64_eq))

def box23860_27_gram46 : Tree 12 := .close 68 0x32b882a7a287a89585b498b382b3a5439543a243843294b094a0b96032408430a3b882a7a287a087a895a395a87598b382b380b34253a5439543a24390436042753285b14351405194b064b094a0b960ba4032408130b310a3b9a3b8a8957385a87598b380b34253a543a0439043a072605285b165b154b1b351b251b05194b061b094a0b960ba40
private theorem box23860_27_gram46_checked : box23860_27_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram44_right = true :=
  Tree.checkToFrom_close_eq box23860_27_gram46_run (by decide +kernel)

def box23860_27_gram44 : Tree 12 := .split 81 0xa3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a07294a0b960ba40a3b9a243a0439043a072604294b064b0b960ba40a3b9a243a043604264b0b960ba40a3b99043a072604294b064b0b960ba40a243a043a0726042a395a5439543a243a3954253a54394b064b03240a3954253a5439543904394b0b9603240a39460424253953194b064b091b0b960324042538053b3514351b0514051215095305310 1 11 (85069435962440) box23860_27_gram45 box23860_27_gram46
private theorem box23860_27_gram44_checked : box23860_27_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram40_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram44_run box23860_27_gram44_left_eq box23860_27_gram44_right_eq box23860_27_gram45_checked box23860_27_gram46_checked

def box23860_27_gram40 : Tree 12 := .split 8 0x70323240738580b44253435184b154b1 0 5 (183408999281822) box23860_27_gram41 box23860_27_gram44
private theorem box23860_27_gram40_checked : box23860_27_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram39_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram40_run box23860_27_gram40_left_eq box23860_27_gram40_right_eq box23860_27_gram41_checked box23860_27_gram44_checked

private def box23860_27_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram39_right.bind (run row23860Orientation.signs 8 0x80b47053703265b1405161b5738554b1))).map Grid.toRows)
private def box23860_27_gram47_run0 : Option (Grid 12) := box23860_27_gram47_run0Rows.map Grid.ofRows
private theorem box23860_27_gram47_run0_eq : (box23860_27_gram39_right.bind (run row23860Orientation.signs 8 0x80b47053703265b1405161b5738554b1)) = box23860_27_gram47_run0 := by decide +kernel

private theorem box23860_27_gram47_run : box23860_27_gram39_right.bind (run row23860Orientation.signs 8 0x80b47053703265b1405161b5738554b1) = box23860_27_gram47_run0 :=
  box23860_27_gram47_run0_eq

private def box23860_27_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram47_run0 0 0 0 5 (183408999281822) false).map Grid.toRows)
private def box23860_27_gram47_left : Option (Grid 12) := box23860_27_gram47_leftRows.map Grid.ofRows
private theorem box23860_27_gram47_left_eq : splitChild? row23860Orientation.signs box23860_27_gram47_run0 0 0 0 5 (183408999281822) false = box23860_27_gram47_left := by decide +kernel

private def box23860_27_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram47_run0 0 0 0 5 (183408999281822) true).map Grid.toRows)
private def box23860_27_gram47_right : Option (Grid 12) := box23860_27_gram47_rightRows.map Grid.ofRows
private theorem box23860_27_gram47_right_eq : splitChild? row23860Orientation.signs box23860_27_gram47_run0 0 0 0 5 (183408999281822) true = box23860_27_gram47_right := by decide +kernel

private def box23860_27_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram47_left.bind (run row23860Orientation.signs 32 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a3957385a54360427532a3957385a54385b164b0a395a5438132a39482b382534253954394b0b9603210805360526042b3514351b2514251b0514051215095305310))).map Grid.toRows)
private def box23860_27_gram48_run0 : Option (Grid 12) := box23860_27_gram48_run0Rows.map Grid.ofRows
private theorem box23860_27_gram48_run0_eq : (box23860_27_gram47_left.bind (run row23860Orientation.signs 32 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a3957385a54360427532a3957385a54385b164b0a395a5438132a39482b382534253954394b0b9603210805360526042b3514351b2514251b0514051215095305310)) = box23860_27_gram48_run0 := by decide +kernel

private def box23860_27_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram48_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a395))).map Grid.toRows)
private def box23860_27_gram48_run32 : Option (Grid 12) := box23860_27_gram48_run32Rows.map Grid.ofRows
private theorem box23860_27_gram48_run32_eq : (box23860_27_gram48_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a395)) = box23860_27_gram48_run32 := by decide +kernel

private def box23860_27_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram48_run32.bind (run row23860Orientation.signs 11 0xa3b9a3b87385a875a853a543a243a043a0727532ba40))).map Grid.toRows)
private def box23860_27_gram48_run64 : Option (Grid 12) := box23860_27_gram48_run64Rows.map Grid.ofRows
private theorem box23860_27_gram48_run64_eq : (box23860_27_gram48_run32.bind (run row23860Orientation.signs 11 0xa3b9a3b87385a875a853a543a243a043a0727532ba40)) = box23860_27_gram48_run64 := by decide +kernel

private theorem box23860_27_gram48_run : box23860_27_gram47_left.bind (run row23860Orientation.signs 75 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a3957385a54360427532a3957385a54385b164b0a395a5438132a39482b382534253954394b0b9603210805360526042b3514351b2514251b0514051215095305310) = box23860_27_gram48_run64 :=
  run_from_eq row23860Orientation.signs 32 43 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a3957385a54360427532a3957385a54385b164b0a395a5438132a39482b382534253954394b0b9603210805360526042b3514351b2514251b0514051215095305310 box23860_27_gram48_run0_eq (run_from_eq row23860Orientation.signs 32 11 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a395 box23860_27_gram48_run32_eq (box23860_27_gram48_run64_eq))

private def box23860_27_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram48_run64 0 0 1 11 (90482707507606) false).map Grid.toRows)
private def box23860_27_gram48_left : Option (Grid 12) := box23860_27_gram48_leftRows.map Grid.ofRows
private theorem box23860_27_gram48_left_eq : splitChild? row23860Orientation.signs box23860_27_gram48_run64 0 0 1 11 (90482707507606) false = box23860_27_gram48_left := by decide +kernel

private def box23860_27_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram48_run64 0 0 1 11 (90482707507606) true).map Grid.toRows)
private def box23860_27_gram48_right : Option (Grid 12) := box23860_27_gram48_rightRows.map Grid.ofRows
private theorem box23860_27_gram48_right_eq : splitChild? row23860Orientation.signs box23860_27_gram48_run64 0 0 1 11 (90482707507606) true = box23860_27_gram48_right := by decide +kernel

private def box23860_27_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram48_left.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a895a87598b395b3a543954363426042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b87385a87580b3a8534253a54385b154b1b351b051))).map Grid.toRows)
private def box23860_27_gram49_run0 : Option (Grid 12) := box23860_27_gram49_run0Rows.map Grid.ofRows
private theorem box23860_27_gram49_run0_eq : (box23860_27_gram48_left.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a895a87598b395b3a543954363426042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b87385a87580b3a8534253a54385b154b1b351b051)) = box23860_27_gram49_run0 := by decide +kernel

private def box23860_27_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram49_run0.bind (run row23860Orientation.signs 3 0xb031b36063a9))).map Grid.toRows)
private def box23860_27_gram49_run32 : Option (Grid 12) := box23860_27_gram49_run32Rows.map Grid.ofRows
private theorem box23860_27_gram49_run32_eq : (box23860_27_gram49_run0.bind (run row23860Orientation.signs 3 0xb031b36063a9)) = box23860_27_gram49_run32 := by decide +kernel

private theorem box23860_27_gram49_run : box23860_27_gram48_left.bind (run row23860Orientation.signs 35 0xb031b36063a9a3b8a895a87598b395b3a543954363426042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b87385a87580b3a8534253a54385b154b1b351b051) = box23860_27_gram49_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0xb031b36063a9a3b8a895a87598b395b3a543954363426042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b87385a87580b3a8534253a54385b154b1b351b051 box23860_27_gram49_run0_eq (box23860_27_gram49_run32_eq)

def box23860_27_gram49 : Tree 12 := .close 35 0xb031b36063a9a3b8a895a87598b395b3a543954363426042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b87385a87580b3a8534253a54385b154b1b351b051
private theorem box23860_27_gram49_checked : box23860_27_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram48_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram49_run (by decide +kernel)

private def box23860_27_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram48_right.bind (run row23860Orientation.signs 32 0x643063a9a3b8a895a87598b395a3a54395436042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b8a8957385a87598b395b380b34253a5439543a043a072753285b154b1b351b051ba40))).map Grid.toRows)
private def box23860_27_gram50_run0 : Option (Grid 12) := box23860_27_gram50_run0Rows.map Grid.ofRows
private theorem box23860_27_gram50_run0_eq : (box23860_27_gram48_right.bind (run row23860Orientation.signs 32 0x643063a9a3b8a895a87598b395a3a54395436042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b8a8957385a87598b395b380b34253a5439543a043a072753285b154b1b351b051ba40)) = box23860_27_gram50_run0 := by decide +kernel

private def box23860_27_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram50_run0.bind (run row23860Orientation.signs 8 0x643063a9a3b8a895a87598b395a3a543))).map Grid.toRows)
private def box23860_27_gram50_run32 : Option (Grid 12) := box23860_27_gram50_run32Rows.map Grid.ofRows
private theorem box23860_27_gram50_run32_eq : (box23860_27_gram50_run0.bind (run row23860Orientation.signs 8 0x643063a9a3b8a895a87598b395a3a543)) = box23860_27_gram50_run32 := by decide +kernel

private theorem box23860_27_gram50_run : box23860_27_gram48_right.bind (run row23860Orientation.signs 40 0x643063a9a3b8a895a87598b395a3a54395436042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b8a8957385a87598b395b380b34253a5439543a043a072753285b154b1b351b051ba40) = box23860_27_gram50_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x643063a9a3b8a895a87598b395a3a54395436042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b8a8957385a87598b395b380b34253a5439543a043a072753285b154b1b351b051ba40 box23860_27_gram50_run0_eq (box23860_27_gram50_run32_eq)

def box23860_27_gram50 : Tree 12 := .close 40 0x643063a9a3b8a895a87598b395a3a54395436042753285b143514051a6b094b064b0b960ba408130b310a3b9a3b8a8957385a87598b395b380b34253a5439543a043a072753285b154b1b351b051ba40
private theorem box23860_27_gram50_checked : box23860_27_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram48_right = true :=
  Tree.checkToFrom_close_eq box23860_27_gram50_run (by decide +kernel)

def box23860_27_gram48 : Tree 12 := .split 75 0xa3b9a3b87385a875a853a543a243a043a0727532ba40a3b97385a375a543a243a0437532ba40a3b97385a0727532ba40a243a043a072a3b9a3957385a543a2437532ba40a3957385a543a043a072a2437532b960a3957385a54360427532a3957385a54385b164b0a395a5438132a39482b382534253954394b0b9603210805360526042b3514351b2514251b0514051215095305310 1 11 (90482707507606) box23860_27_gram49 box23860_27_gram50
private theorem box23860_27_gram48_checked : box23860_27_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram47_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram48_run box23860_27_gram48_left_eq box23860_27_gram48_right_eq box23860_27_gram49_checked box23860_27_gram50_checked

private def box23860_27_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram47_right.bind (run row23860Orientation.signs 32 0xa3b9ba40a072a243a043a3b9ba40a043a072a243a395a5433240a3954253a543b9603240a395a5436042a3944253954394b064b0b960324042538053b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_27_gram51_run0 : Option (Grid 12) := box23860_27_gram51_run0Rows.map Grid.ofRows
private theorem box23860_27_gram51_run0_eq : (box23860_27_gram47_right.bind (run row23860Orientation.signs 32 0xa3b9ba40a072a243a043a3b9ba40a043a072a243a395a5433240a3954253a543b9603240a395a5436042a3944253954394b064b0b960324042538053b3514351b0514051215095305310)) = box23860_27_gram51_run0 := by decide +kernel

private def box23860_27_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram51_run0.bind (run row23860Orientation.signs 5 0xa3b9ba40a072a243a043))).map Grid.toRows)
private def box23860_27_gram51_run32 : Option (Grid 12) := box23860_27_gram51_run32Rows.map Grid.ofRows
private theorem box23860_27_gram51_run32_eq : (box23860_27_gram51_run0.bind (run row23860Orientation.signs 5 0xa3b9ba40a072a243a043)) = box23860_27_gram51_run32 := by decide +kernel

private theorem box23860_27_gram51_run : box23860_27_gram47_right.bind (run row23860Orientation.signs 37 0xa3b9ba40a072a243a043a3b9ba40a043a072a243a395a5433240a3954253a543b9603240a395a5436042a3944253954394b064b0b960324042538053b3514351b0514051215095305310) = box23860_27_gram51_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0xa3b9ba40a072a243a043a3b9ba40a043a072a243a395a5433240a3954253a543b9603240a395a5436042a3944253954394b064b0b960324042538053b3514351b0514051215095305310 box23860_27_gram51_run0_eq (box23860_27_gram51_run32_eq)

private def box23860_27_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram51_run32 0 0 1 11 (90482707507606) false).map Grid.toRows)
private def box23860_27_gram51_left : Option (Grid 12) := box23860_27_gram51_leftRows.map Grid.ofRows
private theorem box23860_27_gram51_left_eq : splitChild? row23860Orientation.signs box23860_27_gram51_run32 0 0 1 11 (90482707507606) false = box23860_27_gram51_left := by decide +kernel

private def box23860_27_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram51_run32 0 0 1 11 (90482707507606) true).map Grid.toRows)
private def box23860_27_gram51_right : Option (Grid 12) := box23860_27_gram51_rightRows.map Grid.ofRows
private theorem box23860_27_gram51_right_eq : splitChild? row23860Orientation.signs box23860_27_gram51_run32 0 0 1 11 (90482707507606) true = box23860_27_gram51_right := by decide +kernel

private def box23860_27_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram51_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87585b4a5439543634275328432a6b094b064b094a0b960ba4032408430a3b882a7a087a895a3957385a87598b382b380b34253a5439543a243a0436042753285b14351405194b0b960ba4032408130b310a3b9738580b3425385b154b1b351b251b051))).map Grid.toRows)
private def box23860_27_gram52_run0 : Option (Grid 12) := box23860_27_gram52_run0Rows.map Grid.ofRows
private theorem box23860_27_gram52_run0_eq : (box23860_27_gram51_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87585b4a5439543634275328432a6b094b064b094a0b960ba4032408430a3b882a7a087a895a3957385a87598b382b380b34253a5439543a243a0436042753285b14351405194b0b960ba4032408130b310a3b9738580b3425385b154b1b351b251b051)) = box23860_27_gram52_run0 := by decide +kernel

private def box23860_27_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram52_run0.bind (run row23860Orientation.signs 21 0x63a9a3b8a895a87585b4a5439543634275328432a6b094b064b094a0b960ba4032408430a3b882a7a087))).map Grid.toRows)
private def box23860_27_gram52_run32 : Option (Grid 12) := box23860_27_gram52_run32Rows.map Grid.ofRows
private theorem box23860_27_gram52_run32_eq : (box23860_27_gram52_run0.bind (run row23860Orientation.signs 21 0x63a9a3b8a895a87585b4a5439543634275328432a6b094b064b094a0b960ba4032408430a3b882a7a087)) = box23860_27_gram52_run32 := by decide +kernel

private theorem box23860_27_gram52_run : box23860_27_gram51_left.bind (run row23860Orientation.signs 53 0x63a9a3b8a895a87585b4a5439543634275328432a6b094b064b094a0b960ba4032408430a3b882a7a087a895a3957385a87598b382b380b34253a5439543a243a0436042753285b14351405194b0b960ba4032408130b310a3b9738580b3425385b154b1b351b251b051) = box23860_27_gram52_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x63a9a3b8a895a87585b4a5439543634275328432a6b094b064b094a0b960ba4032408430a3b882a7a087a895a3957385a87598b382b380b34253a5439543a243a0436042753285b14351405194b0b960ba4032408130b310a3b9738580b3425385b154b1b351b251b051 box23860_27_gram52_run0_eq (box23860_27_gram52_run32_eq)

def box23860_27_gram52 : Tree 12 := .close 53 0x63a9a3b8a895a87585b4a5439543634275328432a6b094b064b094a0b960ba4032408430a3b882a7a087a895a3957385a87598b382b380b34253a5439543a243a0436042753285b14351405194b0b960ba4032408130b310a3b9738580b3425385b154b1b351b251b051
private theorem box23860_27_gram52_checked : box23860_27_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram51_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram52_run (by decide +kernel)

private def box23860_27_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram51_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87585b498b3a54395437532843294b094a0b960ba4032408430a3b882a7a287a087a895a3957385a87598b395b385b382b380b34253a5439543a243a043604275324351405194b064b0b960ba403240b310a3b9a3b8a8957385a87598b395b34253a5439543a04385b154b1b351b251b051))).map Grid.toRows)
private def box23860_27_gram53_run0 : Option (Grid 12) := box23860_27_gram53_run0Rows.map Grid.ofRows
private theorem box23860_27_gram53_run0_eq : (box23860_27_gram51_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87585b498b3a54395437532843294b094a0b960ba4032408430a3b882a7a287a087a895a3957385a87598b395b385b382b380b34253a5439543a243a043604275324351405194b064b0b960ba403240b310a3b9a3b8a8957385a87598b395b34253a5439543a04385b154b1b351b251b051)) = box23860_27_gram53_run0 := by decide +kernel

private def box23860_27_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram53_run0.bind (run row23860Orientation.signs 28 0x43a9a3b8a895a87585b498b3a54395437532843294b094a0b960ba4032408430a3b882a7a287a087a895a3957385a87598b395b385b382b3))).map Grid.toRows)
private def box23860_27_gram53_run32 : Option (Grid 12) := box23860_27_gram53_run32Rows.map Grid.ofRows
private theorem box23860_27_gram53_run32_eq : (box23860_27_gram53_run0.bind (run row23860Orientation.signs 28 0x43a9a3b8a895a87585b498b3a54395437532843294b094a0b960ba4032408430a3b882a7a287a087a895a3957385a87598b395b385b382b3)) = box23860_27_gram53_run32 := by decide +kernel

private theorem box23860_27_gram53_run : box23860_27_gram51_right.bind (run row23860Orientation.signs 60 0x43a9a3b8a895a87585b498b3a54395437532843294b094a0b960ba4032408430a3b882a7a287a087a895a3957385a87598b395b385b382b380b34253a5439543a243a043604275324351405194b064b0b960ba403240b310a3b9a3b8a8957385a87598b395b34253a5439543a04385b154b1b351b251b051) = box23860_27_gram53_run32 :=
  run_from_eq row23860Orientation.signs 32 28 0x43a9a3b8a895a87585b498b3a54395437532843294b094a0b960ba4032408430a3b882a7a287a087a895a3957385a87598b395b385b382b380b34253a5439543a243a043604275324351405194b064b0b960ba403240b310a3b9a3b8a8957385a87598b395b34253a5439543a04385b154b1b351b251b051 box23860_27_gram53_run0_eq (box23860_27_gram53_run32_eq)

def box23860_27_gram53 : Tree 12 := .close 60 0x43a9a3b8a895a87585b498b3a54395437532843294b094a0b960ba4032408430a3b882a7a287a087a895a3957385a87598b395b385b382b380b34253a5439543a243a043604275324351405194b064b0b960ba403240b310a3b9a3b8a8957385a87598b395b34253a5439543a04385b154b1b351b251b051
private theorem box23860_27_gram53_checked : box23860_27_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram51_right = true :=
  Tree.checkToFrom_close_eq box23860_27_gram53_run (by decide +kernel)

def box23860_27_gram51 : Tree 12 := .split 37 0xa3b9ba40a072a243a043a3b9ba40a043a072a243a395a5433240a3954253a543b9603240a395a5436042a3944253954394b064b0b960324042538053b3514351b0514051215095305310 1 11 (90482707507606) box23860_27_gram52 box23860_27_gram53
private theorem box23860_27_gram51_checked : box23860_27_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram47_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram51_run box23860_27_gram51_left_eq box23860_27_gram51_right_eq box23860_27_gram52_checked box23860_27_gram53_checked

def box23860_27_gram47 : Tree 12 := .split 8 0x80b47053703265b1405161b5738554b1 0 5 (183408999281822) box23860_27_gram48 box23860_27_gram51
private theorem box23860_27_gram47_checked : box23860_27_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram39_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram47_run box23860_27_gram47_left_eq box23860_27_gram47_right_eq box23860_27_gram48_checked box23860_27_gram51_checked

def box23860_27_gram39 : Tree 12 := .split 2 0xa5b45310 1 11 (87776071735023) box23860_27_gram40 box23860_27_gram47
theorem box23860_27_gram39_checked : box23860_27_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram29_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram39_run box23860_27_gram39_left_eq box23860_27_gram39_right_eq box23860_27_gram40_checked box23860_27_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
