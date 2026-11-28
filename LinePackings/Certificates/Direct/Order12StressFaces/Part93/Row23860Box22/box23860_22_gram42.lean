module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22.Bounds

/-! # Gram checks for row 23860 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_22_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram30_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_22_gram42_run0 : Option (Grid 12) := box23860_22_gram42_run0Rows.map Grid.ofRows
private theorem box23860_22_gram42_run0_eq : (box23860_22_gram30_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_22_gram42_run0 := by decide +kernel

private theorem box23860_22_gram42_run : box23860_22_gram30_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_22_gram42_run0 :=
  box23860_22_gram42_run0_eq

private def box23860_22_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram42_run0 0 0 0 5 (197798472811222) false).map Grid.toRows)
private def box23860_22_gram42_left : Option (Grid 12) := box23860_22_gram42_leftRows.map Grid.ofRows
private theorem box23860_22_gram42_left_eq : splitChild? row23860Orientation.signs box23860_22_gram42_run0 0 0 0 5 (197798472811222) false = box23860_22_gram42_left := by decide +kernel

private def box23860_22_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram42_run0 0 0 0 5 (197798472811222) true).map Grid.toRows)
private def box23860_22_gram42_right : Option (Grid 12) := box23860_22_gram42_rightRows.map Grid.ofRows
private theorem box23860_22_gram42_right_eq : splitChild? row23860Orientation.signs box23860_22_gram42_run0 0 0 0 5 (197798472811222) true = box23860_22_gram42_right := by decide +kernel

private def box23860_22_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram42_left.bind (run row23860Orientation.signs 13 0x6052a541654164b061b0321061b5a1434351b051405121505310))).map Grid.toRows)
private def box23860_22_gram43_run0 : Option (Grid 12) := box23860_22_gram43_run0Rows.map Grid.ofRows
private theorem box23860_22_gram43_run0_eq : (box23860_22_gram42_left.bind (run row23860Orientation.signs 13 0x6052a541654164b061b0321061b5a1434351b051405121505310)) = box23860_22_gram43_run0 := by decide +kernel

private theorem box23860_22_gram43_run : box23860_22_gram42_left.bind (run row23860Orientation.signs 13 0x6052a541654164b061b0321061b5a1434351b051405121505310) = box23860_22_gram43_run0 :=
  box23860_22_gram43_run0_eq

private def box23860_22_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram43_run0 0 0 1 11 (86791131083630) false).map Grid.toRows)
private def box23860_22_gram43_left : Option (Grid 12) := box23860_22_gram43_leftRows.map Grid.ofRows
private theorem box23860_22_gram43_left_eq : splitChild? row23860Orientation.signs box23860_22_gram43_run0 0 0 1 11 (86791131083630) false = box23860_22_gram43_left := by decide +kernel

private def box23860_22_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram43_run0 0 0 1 11 (86791131083630) true).map Grid.toRows)
private def box23860_22_gram43_right : Option (Grid 12) := box23860_22_gram43_rightRows.map Grid.ofRows
private theorem box23860_22_gram43_right_eq : splitChild? row23860Orientation.signs box23860_22_gram43_run0 0 0 1 11 (86791131083630) true = box23860_22_gram43_right := by decide +kernel

private def box23860_22_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram43_left.bind (run row23860Orientation.signs 32 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba644253a2439043a372a0726042753294b064b0b96032404253a243a043a3726042703243514051953164b091b0b96032408430738580b4425385b184b154b1b051))).map Grid.toRows)
private def box23860_22_gram44_run0 : Option (Grid 12) := box23860_22_gram44_run0Rows.map Grid.ofRows
private theorem box23860_22_gram44_run0_eq : (box23860_22_gram43_left.bind (run row23860Orientation.signs 32 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba644253a2439043a372a0726042753294b064b0b96032404253a243a043a3726042703243514051953164b091b0b96032408430738580b4425385b184b154b1b051)) = box23860_22_gram44_run0 := by decide +kernel

private def box23860_22_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram44_run0.bind (run row23860Orientation.signs 32 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba64))).map Grid.toRows)
private def box23860_22_gram44_run32 : Option (Grid 12) := box23860_22_gram44_run32Rows.map Grid.ofRows
private theorem box23860_22_gram44_run32_eq : (box23860_22_gram44_run0.bind (run row23860Orientation.signs 32 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba64)) = box23860_22_gram44_run32 := by decide +kernel

private def box23860_22_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram44_run32.bind (run row23860Orientation.signs 32 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043))).map Grid.toRows)
private def box23860_22_gram44_run64 : Option (Grid 12) := box23860_22_gram44_run64Rows.map Grid.ofRows
private theorem box23860_22_gram44_run64_eq : (box23860_22_gram44_run32.bind (run row23860Orientation.signs 32 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043)) = box23860_22_gram44_run64 := by decide +kernel

private def box23860_22_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram44_run64.bind (run row23860Orientation.signs 1 0xa094))).map Grid.toRows)
private def box23860_22_gram44_run96 : Option (Grid 12) := box23860_22_gram44_run96Rows.map Grid.ofRows
private theorem box23860_22_gram44_run96_eq : (box23860_22_gram44_run64.bind (run row23860Orientation.signs 1 0xa094)) = box23860_22_gram44_run96 := by decide +kernel

private theorem box23860_22_gram44_run : box23860_22_gram43_left.bind (run row23860Orientation.signs 97 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba644253a2439043a372a0726042753294b064b0b96032404253a243a043a3726042703243514051953164b091b0b96032408430738580b4425385b184b154b1b051) = box23860_22_gram44_run96 :=
  run_from_eq row23860Orientation.signs 32 65 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba644253a2439043a372a0726042753294b064b0b96032404253a243a043a3726042703243514051953164b091b0b96032408430738580b4425385b184b154b1b051 box23860_22_gram44_run0_eq (run_from_eq row23860Orientation.signs 32 33 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba64 box23860_22_gram44_run32_eq (run_from_eq row23860Orientation.signs 32 1 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043 box23860_22_gram44_run64_eq (box23860_22_gram44_run96_eq)))

private def box23860_22_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram44_run96 0 0 0 5 (192679511182713) false).map Grid.toRows)
private def box23860_22_gram44_left : Option (Grid 12) := box23860_22_gram44_leftRows.map Grid.ofRows
private theorem box23860_22_gram44_left_eq : splitChild? row23860Orientation.signs box23860_22_gram44_run96 0 0 0 5 (192679511182713) false = box23860_22_gram44_left := by decide +kernel

private def box23860_22_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram44_run96 0 0 0 5 (192679511182713) true).map Grid.toRows)
private def box23860_22_gram44_right : Option (Grid 12) := box23860_22_gram44_rightRows.map Grid.ofRows
private theorem box23860_22_gram44_right_eq : splitChild? row23860Orientation.signs box23860_22_gram44_run96 0 0 0 5 (192679511182713) true = box23860_22_gram44_right := by decide +kernel

private def box23860_22_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram44_left.bind (run row23860Orientation.signs 32 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3975382534253a543954390436042753294b064b0b960ba4032408430a3b9a395738580b442538053a54395439043a0726042b3514351b05140519531ba405310))).map Grid.toRows)
private def box23860_22_gram45_run0 : Option (Grid 12) := box23860_22_gram45_run0Rows.map Grid.ofRows
private theorem box23860_22_gram45_run0_eq : (box23860_22_gram44_left.bind (run row23860Orientation.signs 32 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3975382534253a543954390436042753294b064b0b960ba4032408430a3b9a395738580b442538053a54395439043a0726042b3514351b05140519531ba405310)) = box23860_22_gram45_run0 := by decide +kernel

private def box23860_22_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram45_run0.bind (run row23860Orientation.signs 32 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3))).map Grid.toRows)
private def box23860_22_gram45_run32 : Option (Grid 12) := box23860_22_gram45_run32Rows.map Grid.ofRows
private theorem box23860_22_gram45_run32_eq : (box23860_22_gram45_run0.bind (run row23860Orientation.signs 32 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3)) = box23860_22_gram45_run32 := by decide +kernel

private def box23860_22_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram45_run32.bind (run row23860Orientation.signs 15 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a7))).map Grid.toRows)
private def box23860_22_gram45_run64 : Option (Grid 12) := box23860_22_gram45_run64Rows.map Grid.ofRows
private theorem box23860_22_gram45_run64_eq : (box23860_22_gram45_run32.bind (run row23860Orientation.signs 15 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a7)) = box23860_22_gram45_run64 := by decide +kernel

private theorem box23860_22_gram45_run : box23860_22_gram44_left.bind (run row23860Orientation.signs 79 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3975382534253a543954390436042753294b064b0b960ba4032408430a3b9a395738580b442538053a54395439043a0726042b3514351b05140519531ba405310) = box23860_22_gram45_run64 :=
  run_from_eq row23860Orientation.signs 32 47 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3975382534253a543954390436042753294b064b0b960ba4032408430a3b9a395738580b442538053a54395439043a0726042b3514351b05140519531ba405310 box23860_22_gram45_run0_eq (run_from_eq row23860Orientation.signs 32 15 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3 box23860_22_gram45_run32_eq (box23860_22_gram45_run64_eq))

def box23860_22_gram45 : Tree 12 := .close 79 0x738585b473a4a364a6936342753284323240a3b974a963a943a9a3b894a782a7a28797a5a8957385a87598b39753a5439543a2437532a6b094b064b0ba90b960ba4032407420a0b974a9a3b8a08797a573a5a895a3957385a87580b498b3975382534253a543954390436042753294b064b0b960ba4032408430a3b9a395738580b442538053a54395439043a0726042b3514351b05140519531ba405310
private theorem box23860_22_gram45_checked : box23860_22_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram44_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram45_run (by decide +kernel)

private def box23860_22_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram44_right.bind (run row23860Orientation.signs 32 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043604285b1953194b064b0b960ba4032408430a3b9a0b9a39580b4425381538053a54395439043a07260428432b3514351b051405194b064b0b9602150ba405310))).map Grid.toRows)
private def box23860_22_gram46_run0 : Option (Grid 12) := box23860_22_gram46_run0Rows.map Grid.ofRows
private theorem box23860_22_gram46_run0_eq : (box23860_22_gram44_right.bind (run row23860Orientation.signs 32 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043604285b1953194b064b0b960ba4032408430a3b9a0b9a39580b4425381538053a54395439043a07260428432b3514351b051405194b064b0b9602150ba405310)) = box23860_22_gram46_run0 := by decide +kernel

private def box23860_22_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram46_run0.bind (run row23860Orientation.signs 32 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043))).map Grid.toRows)
private def box23860_22_gram46_run32 : Option (Grid 12) := box23860_22_gram46_run32Rows.map Grid.ofRows
private theorem box23860_22_gram46_run32_eq : (box23860_22_gram46_run0.bind (run row23860Orientation.signs 32 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043)) = box23860_22_gram46_run32 := by decide +kernel

private def box23860_22_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram46_run32.bind (run row23860Orientation.signs 22 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895))).map Grid.toRows)
private def box23860_22_gram46_run64 : Option (Grid 12) := box23860_22_gram46_run64Rows.map Grid.ofRows
private theorem box23860_22_gram46_run64_eq : (box23860_22_gram46_run32.bind (run row23860Orientation.signs 22 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895)) = box23860_22_gram46_run64 := by decide +kernel

private theorem box23860_22_gram46_run : box23860_22_gram44_right.bind (run row23860Orientation.signs 86 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043604285b1953194b064b0b960ba4032408430a3b9a0b9a39580b4425381538053a54395439043a07260428432b3514351b051405194b064b0b9602150ba405310) = box23860_22_gram46_run64 :=
  run_from_eq row23860Orientation.signs 32 54 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043604285b1953194b064b0b960ba4032408430a3b9a0b9a39580b4425381538053a54395439043a07260428432b3514351b051405194b064b0b9602150ba405310 box23860_22_gram46_run0_eq (run_from_eq row23860Orientation.signs 32 22 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043 box23860_22_gram46_run32_eq (box23860_22_gram46_run64_eq))

def box23860_22_gram46 : Tree 12 := .close 86 0xa16464a3a693a1936193916391436342435153415431423164b061b094a03240a3b963a943a9a3b8a087a895a87580b498b34253a54395436042843285b1a6b094b064b0ba90b960ba4032408430a0b982a7a087a895a395a87580b498b3825342538153a5439543a2439043604285b1953194b064b0b960ba4032408430a3b9a0b9a39580b4425381538053a54395439043a07260428432b3514351b051405194b064b0b9602150ba405310
private theorem box23860_22_gram46_checked : box23860_22_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram44_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram46_run (by decide +kernel)

def box23860_22_gram44 : Tree 12 := .split 97 0xa094a2439043a072604294b064b0b960a395a543a243a395a543a395a543a395a5438430a39580b48253a5439543604294b064b0b96032408430a395a54395439043604294b064b0b960a395a54395439043a3726042a0b194b064b0b9607385a1b480b44253a2439043a372a07270526042753294b064b0b960ba4032407385ba644253a2439043a372a0726042753294b064b0b96032404253a243a043a3726042703243514051953164b091b0b96032408430738580b4425385b184b154b1b051 0 5 (192679511182713) box23860_22_gram45 box23860_22_gram46
private theorem box23860_22_gram44_checked : box23860_22_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram43_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram44_run box23860_22_gram44_left_eq box23860_22_gram44_right_eq box23860_22_gram45_checked box23860_22_gram46_checked

private def box23860_22_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram43_right.bind (run row23860Orientation.signs 28 0xa1b4a372a0727052753294b0ba40a243a372a07270323240ba644253a243a043a3724351405164b091b0b96032407385425385b154b1b051))).map Grid.toRows)
private def box23860_22_gram47_run0 : Option (Grid 12) := box23860_22_gram47_run0Rows.map Grid.ofRows
private theorem box23860_22_gram47_run0_eq : (box23860_22_gram43_right.bind (run row23860Orientation.signs 28 0xa1b4a372a0727052753294b0ba40a243a372a07270323240ba644253a243a043a3724351405164b091b0b96032407385425385b154b1b051)) = box23860_22_gram47_run0 := by decide +kernel

private theorem box23860_22_gram47_run : box23860_22_gram43_right.bind (run row23860Orientation.signs 28 0xa1b4a372a0727052753294b0ba40a243a372a07270323240ba644253a243a043a3724351405164b091b0b96032407385425385b154b1b051) = box23860_22_gram47_run0 :=
  box23860_22_gram47_run0_eq

private def box23860_22_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram47_run0 0 0 0 5 (192679511182713) false).map Grid.toRows)
private def box23860_22_gram47_left : Option (Grid 12) := box23860_22_gram47_leftRows.map Grid.ofRows
private theorem box23860_22_gram47_left_eq : splitChild? row23860Orientation.signs box23860_22_gram47_run0 0 0 0 5 (192679511182713) false = box23860_22_gram47_left := by decide +kernel

private def box23860_22_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram47_run0 0 0 0 5 (192679511182713) true).map Grid.toRows)
private def box23860_22_gram47_right : Option (Grid 12) := box23860_22_gram47_rightRows.map Grid.ofRows
private theorem box23860_22_gram47_right_eq : splitChild? row23860Orientation.signs box23860_22_gram47_run0 0 0 0 5 (192679511182713) true = box23860_22_gram47_right := by decide +kernel

private def box23860_22_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram47_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a5437532ba40a3b9a0b9a3b8a087a895a875a543ba40a087a895a3957385a87580b498b3a5439543a0727532843294b0b9603240a3957385a5439543a24390436042753294b064b0b960a3957385825342538053a54395436052b3514351b051405195315310))).map Grid.toRows)
private def box23860_22_gram48_run0 : Option (Grid 12) := box23860_22_gram48_run0Rows.map Grid.ofRows
private theorem box23860_22_gram48_run0_eq : (box23860_22_gram47_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a5437532ba40a3b9a0b9a3b8a087a895a875a543ba40a087a895a3957385a87580b498b3a5439543a0727532843294b0b9603240a3957385a5439543a24390436042753294b064b0b960a3957385825342538053a54395436052b3514351b051405195315310)) = box23860_22_gram48_run0 := by decide +kernel

private def box23860_22_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram48_run0.bind (run row23860Orientation.signs 22 0x43a9a3b8a875a5437532ba40a3b9a0b9a3b8a087a895a875a543ba40a087a895a3957385a87580b498b3a543))).map Grid.toRows)
private def box23860_22_gram48_run32 : Option (Grid 12) := box23860_22_gram48_run32Rows.map Grid.ofRows
private theorem box23860_22_gram48_run32_eq : (box23860_22_gram48_run0.bind (run row23860Orientation.signs 22 0x43a9a3b8a875a5437532ba40a3b9a0b9a3b8a087a895a875a543ba40a087a895a3957385a87580b498b3a543)) = box23860_22_gram48_run32 := by decide +kernel

private theorem box23860_22_gram48_run : box23860_22_gram47_left.bind (run row23860Orientation.signs 54 0x43a9a3b8a875a5437532ba40a3b9a0b9a3b8a087a895a875a543ba40a087a895a3957385a87580b498b3a5439543a0727532843294b0b9603240a3957385a5439543a24390436042753294b064b0b960a3957385825342538053a54395436052b3514351b051405195315310) = box23860_22_gram48_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x43a9a3b8a875a5437532ba40a3b9a0b9a3b8a087a895a875a543ba40a087a895a3957385a87580b498b3a5439543a0727532843294b0b9603240a3957385a5439543a24390436042753294b064b0b960a3957385825342538053a54395436052b3514351b051405195315310 box23860_22_gram48_run0_eq (box23860_22_gram48_run32_eq)

def box23860_22_gram48 : Tree 12 := .close 54 0x43a9a3b8a875a5437532ba40a3b9a0b9a3b8a087a895a875a543ba40a087a895a3957385a87580b498b3a5439543a0727532843294b0b9603240a3957385a5439543a24390436042753294b064b0b960a3957385825342538053a54395436052b3514351b051405195315310
private theorem box23860_22_gram48_checked : box23860_22_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram47_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram48_run (by decide +kernel)

private def box23860_22_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram47_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a543ba90b960ba40a3b8a087a895a395a87580b498b3a5439543604285b194b064b0b9608430a3b9a39580b48153a5439543604285b194b064b0b960ba408430a39580b4a094425381538053a5439543a043904360428432a0b1b3514351b051405195315310))).map Grid.toRows)
private def box23860_22_gram49_run0 : Option (Grid 12) := box23860_22_gram49_run0Rows.map Grid.ofRows
private theorem box23860_22_gram49_run0_eq : (box23860_22_gram47_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a543ba90b960ba40a3b8a087a895a395a87580b498b3a5439543604285b194b064b0b9608430a3b9a39580b48153a5439543604285b194b064b0b960ba408430a39580b4a094425381538053a5439543a043904360428432a0b1b3514351b051405195315310)) = box23860_22_gram49_run0 := by decide +kernel

private def box23860_22_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram49_run0.bind (run row23860Orientation.signs 22 0x43a9a3b8a875a543ba90b960ba40a3b8a087a895a395a87580b498b3a5439543604285b194b064b0b9608430))).map Grid.toRows)
private def box23860_22_gram49_run32 : Option (Grid 12) := box23860_22_gram49_run32Rows.map Grid.ofRows
private theorem box23860_22_gram49_run32_eq : (box23860_22_gram49_run0.bind (run row23860Orientation.signs 22 0x43a9a3b8a875a543ba90b960ba40a3b8a087a895a395a87580b498b3a5439543604285b194b064b0b9608430)) = box23860_22_gram49_run32 := by decide +kernel

private theorem box23860_22_gram49_run : box23860_22_gram47_right.bind (run row23860Orientation.signs 54 0x43a9a3b8a875a543ba90b960ba40a3b8a087a895a395a87580b498b3a5439543604285b194b064b0b9608430a3b9a39580b48153a5439543604285b194b064b0b960ba408430a39580b4a094425381538053a5439543a043904360428432a0b1b3514351b051405195315310) = box23860_22_gram49_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x43a9a3b8a875a543ba90b960ba40a3b8a087a895a395a87580b498b3a5439543604285b194b064b0b9608430a3b9a39580b48153a5439543604285b194b064b0b960ba408430a39580b4a094425381538053a5439543a043904360428432a0b1b3514351b051405195315310 box23860_22_gram49_run0_eq (box23860_22_gram49_run32_eq)

def box23860_22_gram49 : Tree 12 := .close 54 0x43a9a3b8a875a543ba90b960ba40a3b8a087a895a395a87580b498b3a5439543604285b194b064b0b9608430a3b9a39580b48153a5439543604285b194b064b0b960ba408430a39580b4a094425381538053a5439543a043904360428432a0b1b3514351b051405195315310
private theorem box23860_22_gram49_checked : box23860_22_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram47_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram49_run (by decide +kernel)

def box23860_22_gram47 : Tree 12 := .split 28 0xa1b4a372a0727052753294b0ba40a243a372a07270323240ba644253a243a043a3724351405164b091b0b96032407385425385b154b1b051 0 5 (192679511182713) box23860_22_gram48 box23860_22_gram49
private theorem box23860_22_gram47_checked : box23860_22_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram43_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram47_run box23860_22_gram47_left_eq box23860_22_gram47_right_eq box23860_22_gram48_checked box23860_22_gram49_checked

def box23860_22_gram43 : Tree 12 := .split 13 0x6052a541654164b061b0321061b5a1434351b051405121505310 1 11 (86791131083630) box23860_22_gram44 box23860_22_gram47
private theorem box23860_22_gram43_checked : box23860_22_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram42_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram43_run box23860_22_gram43_left_eq box23860_22_gram43_right_eq box23860_22_gram44_checked box23860_22_gram47_checked

private def box23860_22_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram42_right.bind (run row23860Orientation.signs 4 0xa541a14343515310))).map Grid.toRows)
private def box23860_22_gram50_run0 : Option (Grid 12) := box23860_22_gram50_run0Rows.map Grid.ofRows
private theorem box23860_22_gram50_run0_eq : (box23860_22_gram42_right.bind (run row23860Orientation.signs 4 0xa541a14343515310)) = box23860_22_gram50_run0 := by decide +kernel

private theorem box23860_22_gram50_run : box23860_22_gram42_right.bind (run row23860Orientation.signs 4 0xa541a14343515310) = box23860_22_gram50_run0 :=
  box23860_22_gram50_run0_eq

private def box23860_22_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram50_run0 0 0 1 11 (86791131083630) false).map Grid.toRows)
private def box23860_22_gram50_left : Option (Grid 12) := box23860_22_gram50_leftRows.map Grid.ofRows
private theorem box23860_22_gram50_left_eq : splitChild? row23860Orientation.signs box23860_22_gram50_run0 0 0 1 11 (86791131083630) false = box23860_22_gram50_left := by decide +kernel

private def box23860_22_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram50_run0 0 0 1 11 (86791131083630) true).map Grid.toRows)
private def box23860_22_gram50_right : Option (Grid 12) := box23860_22_gram50_rightRows.map Grid.ofRows
private theorem box23860_22_gram50_right_eq : splitChild? row23860Orientation.signs box23860_22_gram50_run0 0 0 1 11 (86791131083630) true = box23860_22_gram50_right := by decide +kernel

private def box23860_22_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram50_left.bind (run row23860Orientation.signs 32 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b9603240a39542538153a54395439043604285b194b064b0b960324042539043a3726042953194b064b091b0b960324042534351405132407385425354b1b351b051))).map Grid.toRows)
private def box23860_22_gram51_run0 : Option (Grid 12) := box23860_22_gram51_run0Rows.map Grid.ofRows
private theorem box23860_22_gram51_run0_eq : (box23860_22_gram50_left.bind (run row23860Orientation.signs 32 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b9603240a39542538153a54395439043604285b194b064b0b960324042539043a3726042953194b064b091b0b960324042534351405132407385425354b1b351b051)) = box23860_22_gram51_run0 := by decide +kernel

private def box23860_22_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram51_run0.bind (run row23860Orientation.signs 32 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b960))).map Grid.toRows)
private def box23860_22_gram51_run32 : Option (Grid 12) := box23860_22_gram51_run32Rows.map Grid.ofRows
private theorem box23860_22_gram51_run32_eq : (box23860_22_gram51_run0.bind (run row23860Orientation.signs 32 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b960)) = box23860_22_gram51_run32 := by decide +kernel

private def box23860_22_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram51_run32.bind (run row23860Orientation.signs 14 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960))).map Grid.toRows)
private def box23860_22_gram51_run64 : Option (Grid 12) := box23860_22_gram51_run64Rows.map Grid.ofRows
private theorem box23860_22_gram51_run64_eq : (box23860_22_gram51_run32.bind (run row23860Orientation.signs 14 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960)) = box23860_22_gram51_run64 := by decide +kernel

private theorem box23860_22_gram51_run : box23860_22_gram50_left.bind (run row23860Orientation.signs 78 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b9603240a39542538153a54395439043604285b194b064b0b960324042539043a3726042953194b064b091b0b960324042534351405132407385425354b1b351b051) = box23860_22_gram51_run64 :=
  run_from_eq row23860Orientation.signs 32 46 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b9603240a39542538153a54395439043604285b194b064b0b960324042539043a3726042953194b064b091b0b960324042534351405132407385425354b1b351b051 box23860_22_gram51_run0_eq (run_from_eq row23860Orientation.signs 32 14 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b960 box23860_22_gram51_run32_eq (box23860_22_gram51_run64_eq))

private def box23860_22_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram51_run64 0 0 0 5 (202917434439731) false).map Grid.toRows)
private def box23860_22_gram51_left : Option (Grid 12) := box23860_22_gram51_leftRows.map Grid.ofRows
private theorem box23860_22_gram51_left_eq : splitChild? row23860Orientation.signs box23860_22_gram51_run64 0 0 0 5 (202917434439731) false = box23860_22_gram51_left := by decide +kernel

private def box23860_22_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram51_run64 0 0 0 5 (202917434439731) true).map Grid.toRows)
private def box23860_22_gram51_right : Option (Grid 12) := box23860_22_gram51_rightRows.map Grid.ofRows
private theorem box23860_22_gram51_right_eq : splitChild? row23860Orientation.signs box23860_22_gram51_run64 0 0 0 5 (202917434439731) true = box23860_22_gram51_right := by decide +kernel

private def box23860_22_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram51_left.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a875a543954385b194b0ba90b960a3b8a087a895a395a87580b498b395b38053a5439043604284328132b3514351b0514051953164b02150ba405310))).map Grid.toRows)
private def box23860_22_gram52_run0 : Option (Grid 12) := box23860_22_gram52_run0Rows.map Grid.ofRows
private theorem box23860_22_gram52_run0_eq : (box23860_22_gram51_left.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a875a543954385b194b0ba90b960a3b8a087a895a395a87580b498b395b38053a5439043604284328132b3514351b0514051953164b02150ba405310)) = box23860_22_gram52_run0 := by decide +kernel

private def box23860_22_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram52_run0.bind (run row23860Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box23860_22_gram52_run32 : Option (Grid 12) := box23860_22_gram52_run32Rows.map Grid.ofRows
private theorem box23860_22_gram52_run32_eq : (box23860_22_gram52_run0.bind (run row23860Orientation.signs 2 0x403143a9)) = box23860_22_gram52_run32 := by decide +kernel

private theorem box23860_22_gram52_run : box23860_22_gram51_left.bind (run row23860Orientation.signs 34 0x403143a9a3b8a895a875a543954385b194b0ba90b960a3b8a087a895a395a87580b498b395b38053a5439043604284328132b3514351b0514051953164b02150ba405310) = box23860_22_gram52_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x403143a9a3b8a895a875a543954385b194b0ba90b960a3b8a087a895a395a87580b498b395b38053a5439043604284328132b3514351b0514051953164b02150ba405310 box23860_22_gram52_run0_eq (box23860_22_gram52_run32_eq)

def box23860_22_gram52 : Tree 12 := .close 34 0x403143a9a3b8a895a875a543954385b194b0ba90b960a3b8a087a895a395a87580b498b395b38053a5439043604284328132b3514351b0514051953164b02150ba405310
private theorem box23860_22_gram52_checked : box23860_22_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram51_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram52_run (by decide +kernel)

private def box23860_22_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram51_right.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a54385b194b0ba90a087a895a39580b498b395b3815380538432b3514351b051ba405310))).map Grid.toRows)
private def box23860_22_gram53_run0 : Option (Grid 12) := box23860_22_gram53_run0Rows.map Grid.ofRows
private theorem box23860_22_gram53_run0_eq : (box23860_22_gram51_right.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a54385b194b0ba90a087a895a39580b498b395b3815380538432b3514351b051ba405310)) = box23860_22_gram53_run0 := by decide +kernel

private theorem box23860_22_gram53_run : box23860_22_gram51_right.bind (run row23860Orientation.signs 21 0x43a9a3b8a875a54385b194b0ba90a087a895a39580b498b395b3815380538432b3514351b051ba405310) = box23860_22_gram53_run0 :=
  box23860_22_gram53_run0_eq

def box23860_22_gram53 : Tree 12 := .close 21 0x43a9a3b8a875a54385b194b0ba90a087a895a39580b498b395b3815380538432b3514351b051ba405310
private theorem box23860_22_gram53_checked : box23860_22_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram51_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram53_run (by decide +kernel)

def box23860_22_gram51 : Tree 12 := .split 78 0x82a7a895a395a87598b3a543a243a043a395a543954385b194b0b960a395a54395439043a0726042703294b064b0b960a395a5439543a2439043604294b064b0b960a3958153a54390436042a3954253a543954385b194b064b0b9603240a39542538153a54395439043604285b194b064b0b960324042539043a3726042953194b064b091b0b960324042534351405132407385425354b1b351b051 0 5 (202917434439731) box23860_22_gram52 box23860_22_gram53
private theorem box23860_22_gram51_checked : box23860_22_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram50_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram51_run box23860_22_gram51_left_eq box23860_22_gram51_right_eq box23860_22_gram52_checked box23860_22_gram53_checked

private def box23860_22_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram50_right.bind (run row23860Orientation.signs 32 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a39582534253a54395439043604294b064b0b9609043a3726042ba4194b064b032404253a2439043a37243514051953194b091b0b96032407385425354b140b1b351b051))).map Grid.toRows)
private def box23860_22_gram54_run0 : Option (Grid 12) := box23860_22_gram54_run0Rows.map Grid.ofRows
private theorem box23860_22_gram54_run0_eq : (box23860_22_gram50_right.bind (run row23860Orientation.signs 32 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a39582534253a54395439043604294b064b0b9609043a3726042ba4194b064b032404253a2439043a37243514051953194b091b0b96032407385425354b140b1b351b051)) = box23860_22_gram54_run0 := by decide +kernel

private def box23860_22_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram54_run0.bind (run row23860Orientation.signs 32 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a3958253))).map Grid.toRows)
private def box23860_22_gram54_run32 : Option (Grid 12) := box23860_22_gram54_run32Rows.map Grid.ofRows
private theorem box23860_22_gram54_run32_eq : (box23860_22_gram54_run0.bind (run row23860Orientation.signs 32 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a3958253)) = box23860_22_gram54_run32 := by decide +kernel

private def box23860_22_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram54_run32.bind (run row23860Orientation.signs 14 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a543))).map Grid.toRows)
private def box23860_22_gram54_run64 : Option (Grid 12) := box23860_22_gram54_run64Rows.map Grid.ofRows
private theorem box23860_22_gram54_run64_eq : (box23860_22_gram54_run32.bind (run row23860Orientation.signs 14 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a543)) = box23860_22_gram54_run64 := by decide +kernel

private theorem box23860_22_gram54_run : box23860_22_gram50_right.bind (run row23860Orientation.signs 78 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a39582534253a54395439043604294b064b0b9609043a3726042ba4194b064b032404253a2439043a37243514051953194b091b0b96032407385425354b140b1b351b051) = box23860_22_gram54_run64 :=
  run_from_eq row23860Orientation.signs 32 46 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a39582534253a54395439043604294b064b0b9609043a3726042ba4194b064b032404253a2439043a37243514051953194b091b0b96032407385425354b140b1b351b051 box23860_22_gram54_run0_eq (run_from_eq row23860Orientation.signs 32 14 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a3958253 box23860_22_gram54_run32_eq (box23860_22_gram54_run64_eq))

private def box23860_22_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram54_run64 0 0 0 5 (202917434439731) false).map Grid.toRows)
private def box23860_22_gram54_left : Option (Grid 12) := box23860_22_gram54_leftRows.map Grid.ofRows
private theorem box23860_22_gram54_left_eq : splitChild? row23860Orientation.signs box23860_22_gram54_run64 0 0 0 5 (202917434439731) false = box23860_22_gram54_left := by decide +kernel

private def box23860_22_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram54_run64 0 0 0 5 (202917434439731) true).map Grid.toRows)
private def box23860_22_gram54_right : Option (Grid 12) := box23860_22_gram54_rightRows.map Grid.ofRows
private theorem box23860_22_gram54_right_eq : splitChild? row23860Orientation.signs box23860_22_gram54_run64 0 0 0 5 (202917434439731) true = box23860_22_gram54_right := by decide +kernel

private def box23860_22_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram54_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54394b0ba90b960a3b8a087a895a395a87580b498b3a54395439043604285b194b064b0b96084304253815380536042b3514351b051405195315310))).map Grid.toRows)
private def box23860_22_gram55_run0 : Option (Grid 12) := box23860_22_gram55_run0Rows.map Grid.ofRows
private theorem box23860_22_gram55_run0_eq : (box23860_22_gram54_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54394b0ba90b960a3b8a087a895a395a87580b498b3a54395439043604285b194b064b0b96084304253815380536042b3514351b051405195315310)) = box23860_22_gram55_run0 := by decide +kernel

private def box23860_22_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram55_run0.bind (run row23860Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box23860_22_gram55_run32 : Option (Grid 12) := box23860_22_gram55_run32Rows.map Grid.ofRows
private theorem box23860_22_gram55_run32_eq : (box23860_22_gram55_run0.bind (run row23860Orientation.signs 1 0x43a9)) = box23860_22_gram55_run32 := by decide +kernel

private theorem box23860_22_gram55_run : box23860_22_gram54_left.bind (run row23860Orientation.signs 33 0x43a9a3b8a875a54394b0ba90b960a3b8a087a895a395a87580b498b3a54395439043604285b194b064b0b96084304253815380536042b3514351b051405195315310) = box23860_22_gram55_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x43a9a3b8a875a54394b0ba90b960a3b8a087a895a395a87580b498b3a54395439043604285b194b064b0b96084304253815380536042b3514351b051405195315310 box23860_22_gram55_run0_eq (box23860_22_gram55_run32_eq)

def box23860_22_gram55 : Tree 12 := .close 33 0x43a9a3b8a875a54394b0ba90b960a3b8a087a895a395a87580b498b3a54395439043604285b194b064b0b96084304253815380536042b3514351b051405195315310
private theorem box23860_22_gram55_checked : box23860_22_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram54_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram55_run (by decide +kernel)

private def box23860_22_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram54_right.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b395b381538053a54390438432b3514351b051405195315310))).map Grid.toRows)
private def box23860_22_gram56_run0 : Option (Grid 12) := box23860_22_gram56_run0Rows.map Grid.ofRows
private theorem box23860_22_gram56_run0_eq : (box23860_22_gram54_right.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b395b381538053a54390438432b3514351b051405195315310)) = box23860_22_gram56_run0 := by decide +kernel

private theorem box23860_22_gram56_run : box23860_22_gram54_right.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b395b381538053a54390438432b3514351b051405195315310) = box23860_22_gram56_run0 :=
  box23860_22_gram56_run0_eq

def box23860_22_gram56 : Tree 12 := .close 27 0x43a9a3b8a875a54385b194b0ba90b960a3b8a087a895a395a87580b498b395b381538053a54390438432b3514351b051405195315310
private theorem box23860_22_gram56_checked : box23860_22_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram54_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram56_run (by decide +kernel)

def box23860_22_gram54 : Tree 12 := .split 78 0xa3b9ba40a072a243a043a3b9a395a543b960ba408430a39580b4a5439543a043a0726042a24385b194b064b0b960a395a54395439043604294b064b0b960a39542538153a543954360428432703285b194b064b0b9603240a39582534253a54395439043604294b064b0b9609043a3726042ba4194b064b032404253a2439043a37243514051953194b091b0b96032407385425354b140b1b351b051 0 5 (202917434439731) box23860_22_gram55 box23860_22_gram56
private theorem box23860_22_gram54_checked : box23860_22_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram50_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram54_run box23860_22_gram54_left_eq box23860_22_gram54_right_eq box23860_22_gram55_checked box23860_22_gram56_checked

def box23860_22_gram50 : Tree 12 := .split 4 0xa541a14343515310 1 11 (86791131083630) box23860_22_gram51 box23860_22_gram54
private theorem box23860_22_gram50_checked : box23860_22_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram42_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram50_run box23860_22_gram50_left_eq box23860_22_gram50_right_eq box23860_22_gram51_checked box23860_22_gram54_checked

def box23860_22_gram42 : Tree 12 := .split 1 0x54b1 0 5 (197798472811222) box23860_22_gram43 box23860_22_gram50
theorem box23860_22_gram42_checked : box23860_22_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram30_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram42_run box23860_22_gram42_left_eq box23860_22_gram42_right_eq box23860_22_gram43_checked box23860_22_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
