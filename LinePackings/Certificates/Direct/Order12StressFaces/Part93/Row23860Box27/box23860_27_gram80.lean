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
private def box23860_27_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram79_left.bind (run row23860Orientation.signs 12 0x4253a3723240425370324351405132407385425354b1b051))).map Grid.toRows)
private def box23860_27_gram80_run0 : Option (Grid 12) := box23860_27_gram80_run0Rows.map Grid.ofRows
private theorem box23860_27_gram80_run0_eq : (box23860_27_gram79_left.bind (run row23860Orientation.signs 12 0x4253a3723240425370324351405132407385425354b1b051)) = box23860_27_gram80_run0 := by decide +kernel

private theorem box23860_27_gram80_run : box23860_27_gram79_left.bind (run row23860Orientation.signs 12 0x4253a3723240425370324351405132407385425354b1b051) = box23860_27_gram80_run0 :=
  box23860_27_gram80_run0_eq

private def box23860_27_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram80_run0 0 0 0 5 (193629393903322) false).map Grid.toRows)
private def box23860_27_gram80_left : Option (Grid 12) := box23860_27_gram80_leftRows.map Grid.ofRows
private theorem box23860_27_gram80_left_eq : splitChild? row23860Orientation.signs box23860_27_gram80_run0 0 0 0 5 (193629393903322) false = box23860_27_gram80_left := by decide +kernel

private def box23860_27_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram80_run0 0 0 0 5 (193629393903322) true).map Grid.toRows)
private def box23860_27_gram80_right : Option (Grid 12) := box23860_27_gram80_rightRows.map Grid.ofRows
private theorem box23860_27_gram80_right_eq : splitChild? row23860Orientation.signs box23860_27_gram80_run0 0 0 0 5 (193629393903322) true = box23860_27_gram80_right := by decide +kernel

private def box23860_27_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram80_left.bind (run row23860Orientation.signs 32 0xa3b9ba40a0439043a07294b0a2439043604294b064b0a3b9b960ba4080b49043a0727052604275324253a2433240a39542538153a543a3957385a543954385b194b064b0b9603240a3949043604294b064b0b9604253805360427532b3514351b0514051953164b091b0b96021505310))).map Grid.toRows)
private def box23860_27_gram81_run0 : Option (Grid 12) := box23860_27_gram81_run0Rows.map Grid.ofRows
private theorem box23860_27_gram81_run0_eq : (box23860_27_gram80_left.bind (run row23860Orientation.signs 32 0xa3b9ba40a0439043a07294b0a2439043604294b064b0a3b9b960ba4080b49043a0727052604275324253a2433240a39542538153a543a3957385a543954385b194b064b0b9603240a3949043604294b064b0b9604253805360427532b3514351b0514051953164b091b0b96021505310)) = box23860_27_gram81_run0 := by decide +kernel

private def box23860_27_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram81_run0.bind (run row23860Orientation.signs 24 0xa3b9ba40a0439043a07294b0a2439043604294b064b0a3b9b960ba4080b49043a0727052604275324253a2433240a395))).map Grid.toRows)
private def box23860_27_gram81_run32 : Option (Grid 12) := box23860_27_gram81_run32Rows.map Grid.ofRows
private theorem box23860_27_gram81_run32_eq : (box23860_27_gram81_run0.bind (run row23860Orientation.signs 24 0xa3b9ba40a0439043a07294b0a2439043604294b064b0a3b9b960ba4080b49043a0727052604275324253a2433240a395)) = box23860_27_gram81_run32 := by decide +kernel

private theorem box23860_27_gram81_run : box23860_27_gram80_left.bind (run row23860Orientation.signs 56 0xa3b9ba40a0439043a07294b0a2439043604294b064b0a3b9b960ba4080b49043a0727052604275324253a2433240a39542538153a543a3957385a543954385b194b064b0b9603240a3949043604294b064b0b9604253805360427532b3514351b0514051953164b091b0b96021505310) = box23860_27_gram81_run32 :=
  run_from_eq row23860Orientation.signs 32 24 0xa3b9ba40a0439043a07294b0a2439043604294b064b0a3b9b960ba4080b49043a0727052604275324253a2433240a39542538153a543a3957385a543954385b194b064b0b9603240a3949043604294b064b0b9604253805360427532b3514351b0514051953164b091b0b96021505310 box23860_27_gram81_run0_eq (box23860_27_gram81_run32_eq)

private def box23860_27_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram81_run32 0 0 1 11 (85069435962440) false).map Grid.toRows)
private def box23860_27_gram81_left : Option (Grid 12) := box23860_27_gram81_leftRows.map Grid.ofRows
private theorem box23860_27_gram81_left_eq : splitChild? row23860Orientation.signs box23860_27_gram81_run32 0 0 1 11 (85069435962440) false = box23860_27_gram81_left := by decide +kernel

private def box23860_27_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram81_run32 0 0 1 11 (85069435962440) true).map Grid.toRows)
private def box23860_27_gram81_right : Option (Grid 12) := box23860_27_gram81_rightRows.map Grid.ofRows
private theorem box23860_27_gram81_right_eq : splitChild? row23860Orientation.signs box23860_27_gram81_run32 0 0 1 11 (85069435962440) true = box23860_27_gram81_right := by decide +kernel

private def box23860_27_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram81_left.bind (run row23860Orientation.signs 32 0x32b882a7a287a89585b498b382b3a5439543a243843294b0b9a094a0b960ba40324082a7a087a895a395a87585b480b498b34253a5439543a2439043604284324351405194b064b0b9603240b31082a7a895a39598b382b34253a5439543a24385b154b1b351b251b051))).map Grid.toRows)
private def box23860_27_gram82_run0 : Option (Grid 12) := box23860_27_gram82_run0Rows.map Grid.ofRows
private theorem box23860_27_gram82_run0_eq : (box23860_27_gram81_left.bind (run row23860Orientation.signs 32 0x32b882a7a287a89585b498b382b3a5439543a243843294b0b9a094a0b960ba40324082a7a087a895a395a87585b480b498b34253a5439543a2439043604284324351405194b064b0b9603240b31082a7a895a39598b382b34253a5439543a24385b154b1b351b251b051)) = box23860_27_gram82_run0 := by decide +kernel

private def box23860_27_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram82_run0.bind (run row23860Orientation.signs 21 0x32b882a7a287a89585b498b382b3a5439543a243843294b0b9a094a0b960ba40324082a7a087a895a395))).map Grid.toRows)
private def box23860_27_gram82_run32 : Option (Grid 12) := box23860_27_gram82_run32Rows.map Grid.ofRows
private theorem box23860_27_gram82_run32_eq : (box23860_27_gram82_run0.bind (run row23860Orientation.signs 21 0x32b882a7a287a89585b498b382b3a5439543a243843294b0b9a094a0b960ba40324082a7a087a895a395)) = box23860_27_gram82_run32 := by decide +kernel

private theorem box23860_27_gram82_run : box23860_27_gram81_left.bind (run row23860Orientation.signs 53 0x32b882a7a287a89585b498b382b3a5439543a243843294b0b9a094a0b960ba40324082a7a087a895a395a87585b480b498b34253a5439543a2439043604284324351405194b064b0b9603240b31082a7a895a39598b382b34253a5439543a24385b154b1b351b251b051) = box23860_27_gram82_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x32b882a7a287a89585b498b382b3a5439543a243843294b0b9a094a0b960ba40324082a7a087a895a395a87585b480b498b34253a5439543a2439043604284324351405194b064b0b9603240b31082a7a895a39598b382b34253a5439543a24385b154b1b351b251b051 box23860_27_gram82_run0_eq (box23860_27_gram82_run32_eq)

def box23860_27_gram82 : Tree 12 := .close 53 0x32b882a7a287a89585b498b382b3a5439543a243843294b0b9a094a0b960ba40324082a7a087a895a395a87585b480b498b34253a5439543a2439043604284324351405194b064b0b9603240b31082a7a895a39598b382b34253a5439543a24385b154b1b351b251b051
private theorem box23860_27_gram82_checked : box23860_27_gram82.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram81_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram82_run (by decide +kernel)

private def box23860_27_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram81_right.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a5439543a243a0439043604284324351405194b064b0b960ba403240b31082a7a087a895a395a87598b382b380b34253a5439543a243a04385b154b1b351b251b051))).map Grid.toRows)
private def box23860_27_gram83_run0 : Option (Grid 12) := box23860_27_gram83_run0Rows.map Grid.ofRows
private theorem box23860_27_gram83_run0_eq : (box23860_27_gram81_right.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a5439543a243a0439043604284324351405194b064b0b960ba403240b31082a7a087a895a395a87598b382b380b34253a5439543a243a04385b154b1b351b251b051)) = box23860_27_gram83_run0 := by decide +kernel

private def box23860_27_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram83_run0.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a543))).map Grid.toRows)
private def box23860_27_gram83_run32 : Option (Grid 12) := box23860_27_gram83_run32Rows.map Grid.ofRows
private theorem box23860_27_gram83_run32_eq : (box23860_27_gram83_run0.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a543)) = box23860_27_gram83_run32 := by decide +kernel

private def box23860_27_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram83_run32.bind (run row23860Orientation.signs 2 0x21b882a7))).map Grid.toRows)
private def box23860_27_gram83_run64 : Option (Grid 12) := box23860_27_gram83_run64Rows.map Grid.ofRows
private theorem box23860_27_gram83_run64_eq : (box23860_27_gram83_run32.bind (run row23860Orientation.signs 2 0x21b882a7)) = box23860_27_gram83_run64 := by decide +kernel

private theorem box23860_27_gram83_run : box23860_27_gram81_right.bind (run row23860Orientation.signs 66 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a5439543a243a0439043604284324351405194b064b0b960ba403240b31082a7a087a895a395a87598b382b380b34253a5439543a243a04385b154b1b351b251b051) = box23860_27_gram83_run64 :=
  run_from_eq row23860Orientation.signs 32 34 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a5439543a243a0439043604284324351405194b064b0b960ba403240b31082a7a087a895a395a87598b382b380b34253a5439543a243a04385b154b1b351b251b051 box23860_27_gram83_run0_eq (run_from_eq row23860Orientation.signs 32 2 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a543 box23860_27_gram83_run32_eq (box23860_27_gram83_run64_eq))

def box23860_27_gram83 : Tree 12 := .close 66 0x21b882a7a28781b5a89585b498b382b3a5439543a24385328432813294b0b9a094a0b960ba4032408430a3b882a7a287a087a895a395a87585b480b498b382b34253a5439543a243a0439043604284324351405194b064b0b960ba403240b31082a7a087a895a395a87598b382b380b34253a5439543a243a04385b154b1b351b251b051
private theorem box23860_27_gram83_checked : box23860_27_gram83.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram81_right = true :=
  Tree.checkToFrom_close_eq box23860_27_gram83_run (by decide +kernel)

def box23860_27_gram81 : Tree 12 := .split 56 0xa3b9ba40a0439043a07294b0a2439043604294b064b0a3b9b960ba4080b49043a0727052604275324253a2433240a39542538153a543a3957385a543954385b194b064b0b9603240a3949043604294b064b0b9604253805360427532b3514351b0514051953164b091b0b96021505310 1 11 (85069435962440) box23860_27_gram82 box23860_27_gram83
private theorem box23860_27_gram81_checked : box23860_27_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram80_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram81_run box23860_27_gram81_left_eq box23860_27_gram81_right_eq box23860_27_gram82_checked box23860_27_gram83_checked

private def box23860_27_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram80_right.bind (run row23860Orientation.signs 32 0xa0b9a39580b4a543a072a395a5439543a243904394b064b0b960ba40a395a54395439043a0727052604294b064b0b960a395a5439543a243a0439043604294b064b0b960a3958153a543904360427532a395a543954385b194b064b0b96032404253324042538153805360424351b0514051953164b091b0b96021505310))).map Grid.toRows)
private def box23860_27_gram84_run0 : Option (Grid 12) := box23860_27_gram84_run0Rows.map Grid.ofRows
private theorem box23860_27_gram84_run0_eq : (box23860_27_gram80_right.bind (run row23860Orientation.signs 32 0xa0b9a39580b4a543a072a395a5439543a243904394b064b0b960ba40a395a54395439043a0727052604294b064b0b960a395a5439543a243a0439043604294b064b0b960a3958153a543904360427532a395a543954385b194b064b0b96032404253324042538153805360424351b0514051953164b091b0b96021505310)) = box23860_27_gram84_run0 := by decide +kernel

private def box23860_27_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram84_run0.bind (run row23860Orientation.signs 31 0xa0b9a39580b4a543a072a395a5439543a243904394b064b0b960ba40a395a54395439043a0727052604294b064b0b960a395a5439543a243a04390436042))).map Grid.toRows)
private def box23860_27_gram84_run32 : Option (Grid 12) := box23860_27_gram84_run32Rows.map Grid.ofRows
private theorem box23860_27_gram84_run32_eq : (box23860_27_gram84_run0.bind (run row23860Orientation.signs 31 0xa0b9a39580b4a543a072a395a5439543a243904394b064b0b960ba40a395a54395439043a0727052604294b064b0b960a395a5439543a243a04390436042)) = box23860_27_gram84_run32 := by decide +kernel

private theorem box23860_27_gram84_run : box23860_27_gram80_right.bind (run row23860Orientation.signs 63 0xa0b9a39580b4a543a072a395a5439543a243904394b064b0b960ba40a395a54395439043a0727052604294b064b0b960a395a5439543a243a0439043604294b064b0b960a3958153a543904360427532a395a543954385b194b064b0b96032404253324042538153805360424351b0514051953164b091b0b96021505310) = box23860_27_gram84_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0xa0b9a39580b4a543a072a395a5439543a243904394b064b0b960ba40a395a54395439043a0727052604294b064b0b960a395a5439543a243a0439043604294b064b0b960a3958153a543904360427532a395a543954385b194b064b0b96032404253324042538153805360424351b0514051953164b091b0b96021505310 box23860_27_gram84_run0_eq (box23860_27_gram84_run32_eq)

private def box23860_27_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram84_run32 0 0 1 11 (85069435962440) false).map Grid.toRows)
private def box23860_27_gram84_left : Option (Grid 12) := box23860_27_gram84_leftRows.map Grid.ofRows
private theorem box23860_27_gram84_left_eq : splitChild? row23860Orientation.signs box23860_27_gram84_run32 0 0 1 11 (85069435962440) false = box23860_27_gram84_left := by decide +kernel

private def box23860_27_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram84_run32 0 0 1 11 (85069435962440) true).map Grid.toRows)
private def box23860_27_gram84_right : Option (Grid 12) := box23860_27_gram84_rightRows.map Grid.ofRows
private theorem box23860_27_gram84_right_eq : splitChild? row23860Orientation.signs box23860_27_gram84_run32 0 0 1 11 (85069435962440) true = box23860_27_gram84_right := by decide +kernel

private def box23860_27_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram84_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4a543843294b0ba90b960ba40324082a7a087a895a395a87580b498b382b34253a5439543a2439043705260427532843285b14351405194b064b0b9603240b31073a5a395825342538153a543954385b154b1b251b051))).map Grid.toRows)
private def box23860_27_gram85_run0 : Option (Grid 12) := box23860_27_gram85_run0Rows.map Grid.ofRows
private theorem box23860_27_gram85_run0_eq : (box23860_27_gram84_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4a543843294b0ba90b960ba40324082a7a087a895a395a87580b498b382b34253a5439543a2439043705260427532843285b14351405194b064b0b9603240b31073a5a395825342538153a543954385b154b1b251b051)) = box23860_27_gram85_run0 := by decide +kernel

private def box23860_27_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram85_run0.bind (run row23860Orientation.signs 15 0x43a9a3b8a87585b4a543843294b0ba90b960ba40324082a7a087a895a395))).map Grid.toRows)
private def box23860_27_gram85_run32 : Option (Grid 12) := box23860_27_gram85_run32Rows.map Grid.ofRows
private theorem box23860_27_gram85_run32_eq : (box23860_27_gram85_run0.bind (run row23860Orientation.signs 15 0x43a9a3b8a87585b4a543843294b0ba90b960ba40324082a7a087a895a395)) = box23860_27_gram85_run32 := by decide +kernel

private theorem box23860_27_gram85_run : box23860_27_gram84_left.bind (run row23860Orientation.signs 47 0x43a9a3b8a87585b4a543843294b0ba90b960ba40324082a7a087a895a395a87580b498b382b34253a5439543a2439043705260427532843285b14351405194b064b0b9603240b31073a5a395825342538153a543954385b154b1b251b051) = box23860_27_gram85_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0x43a9a3b8a87585b4a543843294b0ba90b960ba40324082a7a087a895a395a87580b498b382b34253a5439543a2439043705260427532843285b14351405194b064b0b9603240b31073a5a395825342538153a543954385b154b1b251b051 box23860_27_gram85_run0_eq (box23860_27_gram85_run32_eq)

def box23860_27_gram85 : Tree 12 := .close 47 0x43a9a3b8a87585b4a543843294b0ba90b960ba40324082a7a087a895a395a87580b498b382b34253a5439543a2439043705260427532843285b14351405194b064b0b9603240b31073a5a395825342538153a543954385b154b1b251b051
private theorem box23860_27_gram85_checked : box23860_27_gram85.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram84_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram85_run (by decide +kernel)

private def box23860_27_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram84_right.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a04390436042843281324351405194b064b0b960ba403240b310a0b982a7a087a895a395a87598b380b382534253a5439543a243604285b154b140b1b351b251b051ba40))).map Grid.toRows)
private def box23860_27_gram86_run0 : Option (Grid 12) := box23860_27_gram86_run0Rows.map Grid.ofRows
private theorem box23860_27_gram86_run0_eq : (box23860_27_gram84_right.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a04390436042843281324351405194b064b0b960ba403240b310a0b982a7a087a895a395a87598b380b382534253a5439543a243604285b154b140b1b351b251b051ba40)) = box23860_27_gram86_run0 := by decide +kernel

private def box23860_27_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram86_run0.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a0439043))).map Grid.toRows)
private def box23860_27_gram86_run32 : Option (Grid 12) := box23860_27_gram86_run32Rows.map Grid.ofRows
private theorem box23860_27_gram86_run32_eq : (box23860_27_gram86_run0.bind (run row23860Orientation.signs 32 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a0439043)) = box23860_27_gram86_run32 := by decide +kernel

private def box23860_27_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram86_run32.bind (run row23860Orientation.signs 5 0x21b882a7a28781b5a895))).map Grid.toRows)
private def box23860_27_gram86_run64 : Option (Grid 12) := box23860_27_gram86_run64Rows.map Grid.ofRows
private theorem box23860_27_gram86_run64_eq : (box23860_27_gram86_run32.bind (run row23860Orientation.signs 5 0x21b882a7a28781b5a895)) = box23860_27_gram86_run64 := by decide +kernel

private theorem box23860_27_gram86_run : box23860_27_gram84_right.bind (run row23860Orientation.signs 69 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a04390436042843281324351405194b064b0b960ba403240b310a0b982a7a087a895a395a87598b380b382534253a5439543a243604285b154b140b1b351b251b051ba40) = box23860_27_gram86_run64 :=
  run_from_eq row23860Orientation.signs 32 37 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a04390436042843281324351405194b064b0b960ba403240b310a0b982a7a087a895a395a87598b380b382534253a5439543a243604285b154b140b1b351b251b051ba40 box23860_27_gram86_run0_eq (run_from_eq row23860Orientation.signs 32 5 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a0439043 box23860_27_gram86_run32_eq (box23860_27_gram86_run64_eq))

def box23860_27_gram86 : Tree 12 := .close 69 0x21b882a7a28781b5a89585b498b38253a5439543a2438532843285b194b0b9a094a0b960ba4032408430a3b882a7a087a895a395a87585b480b498b382b34253a5439543a243a04390436042843281324351405194b064b0b960ba403240b310a0b982a7a087a895a395a87598b380b382534253a5439543a243604285b154b140b1b351b251b051ba40
private theorem box23860_27_gram86_checked : box23860_27_gram86.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram84_right = true :=
  Tree.checkToFrom_close_eq box23860_27_gram86_run (by decide +kernel)

def box23860_27_gram84 : Tree 12 := .split 63 0xa0b9a39580b4a543a072a395a5439543a243904394b064b0b960ba40a395a54395439043a0727052604294b064b0b960a395a5439543a243a0439043604294b064b0b960a3958153a543904360427532a395a543954385b194b064b0b96032404253324042538153805360424351b0514051953164b091b0b96021505310 1 11 (85069435962440) box23860_27_gram85 box23860_27_gram86
private theorem box23860_27_gram84_checked : box23860_27_gram84.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram80_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram84_run box23860_27_gram84_left_eq box23860_27_gram84_right_eq box23860_27_gram85_checked box23860_27_gram86_checked

def box23860_27_gram80 : Tree 12 := .split 12 0x4253a3723240425370324351405132407385425354b1b051 0 5 (193629393903322) box23860_27_gram81 box23860_27_gram84
theorem box23860_27_gram80_checked : box23860_27_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram79_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram80_run box23860_27_gram80_left_eq box23860_27_gram80_right_eq box23860_27_gram81_checked box23860_27_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
