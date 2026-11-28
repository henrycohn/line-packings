module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram83_right.bind (run row27702Orientation.signs 2 0xb386b041))).map Grid.toRows)
private def box27702_15_gram89_run0 : Option (Grid 12) := box27702_15_gram89_run0Rows.map Grid.ofRows
private theorem box27702_15_gram89_run0_eq : (box27702_15_gram83_right.bind (run row27702Orientation.signs 2 0xb386b041)) = box27702_15_gram89_run0 := by decide +kernel

private theorem box27702_15_gram89_run : box27702_15_gram83_right.bind (run row27702Orientation.signs 2 0xb386b041) = box27702_15_gram89_run0 :=
  box27702_15_gram89_run0_eq

private def box27702_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram89_run0 0 0 1 11 (87837195815569) false).map Grid.toRows)
private def box27702_15_gram89_left : Option (Grid 12) := box27702_15_gram89_leftRows.map Grid.ofRows
private theorem box27702_15_gram89_left_eq : splitChild? row27702Orientation.signs box27702_15_gram89_run0 0 0 1 11 (87837195815569) false = box27702_15_gram89_left := by decide +kernel

private def box27702_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram89_run0 0 0 1 11 (87837195815569) true).map Grid.toRows)
private def box27702_15_gram89_right : Option (Grid 12) := box27702_15_gram89_rightRows.map Grid.ofRows
private theorem box27702_15_gram89_right_eq : splitChild? row27702Orientation.signs box27702_15_gram89_run0 0 0 1 11 (87837195815569) true = box27702_15_gram89_right := by decide +kernel

private def box27702_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram89_left.bind (run row27702Orientation.signs 2 0x403143b1))).map Grid.toRows)
private def box27702_15_gram90_run0 : Option (Grid 12) := box27702_15_gram90_run0Rows.map Grid.ofRows
private theorem box27702_15_gram90_run0_eq : (box27702_15_gram89_left.bind (run row27702Orientation.signs 2 0x403143b1)) = box27702_15_gram90_run0 := by decide +kernel

private theorem box27702_15_gram90_run : box27702_15_gram89_left.bind (run row27702Orientation.signs 2 0x403143b1) = box27702_15_gram90_run0 :=
  box27702_15_gram90_run0_eq

private def box27702_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram90_run0 0 0 3 11 (-73949667240830) false).map Grid.toRows)
private def box27702_15_gram90_left : Option (Grid 12) := box27702_15_gram90_leftRows.map Grid.ofRows
private theorem box27702_15_gram90_left_eq : splitChild? row27702Orientation.signs box27702_15_gram90_run0 0 0 3 11 (-73949667240830) false = box27702_15_gram90_left := by decide +kernel

private def box27702_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram90_run0 0 0 3 11 (-73949667240830) true).map Grid.toRows)
private def box27702_15_gram90_right : Option (Grid 12) := box27702_15_gram90_rightRows.map Grid.ofRows
private theorem box27702_15_gram90_right_eq : splitChild? row27702Orientation.signs box27702_15_gram90_run0 0 0 3 11 (-73949667240830) true = box27702_15_gram90_right := by decide +kernel

private def box27702_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram90_left.bind (run row27702Orientation.signs 32 0xb26381636132326121303210613232612130321061323261213032106132326121303210613232612130321061323261213032106132326121303210613232612130321061b88163326121b091b861b882b68563b2638163b26152613261321086b361b321b063b961b598b365b353b1b031))).map Grid.toRows)
private def box27702_15_gram91_run0 : Option (Grid 12) := box27702_15_gram91_run0Rows.map Grid.ofRows
private theorem box27702_15_gram91_run0_eq : (box27702_15_gram90_left.bind (run row27702Orientation.signs 32 0xb26381636132326121303210613232612130321061323261213032106132326121303210613232612130321061323261213032106132326121303210613232612130321061b88163326121b091b861b882b68563b2638163b26152613261321086b361b321b063b961b598b365b353b1b031)) = box27702_15_gram91_run0 := by decide +kernel

private def box27702_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram91_run0.bind (run row27702Orientation.signs 25 0xb263816361323261213032106132326121303210613232612130321061323261213032106132326121303210613232612130))).map Grid.toRows)
private def box27702_15_gram91_run32 : Option (Grid 12) := box27702_15_gram91_run32Rows.map Grid.ofRows
private theorem box27702_15_gram91_run32_eq : (box27702_15_gram91_run0.bind (run row27702Orientation.signs 25 0xb263816361323261213032106132326121303210613232612130321061323261213032106132326121303210613232612130)) = box27702_15_gram91_run32 := by decide +kernel

private theorem box27702_15_gram91_run : box27702_15_gram90_left.bind (run row27702Orientation.signs 57 0xb26381636132326121303210613232612130321061323261213032106132326121303210613232612130321061323261213032106132326121303210613232612130321061b88163326121b091b861b882b68563b2638163b26152613261321086b361b321b063b961b598b365b353b1b031) = box27702_15_gram91_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0xb26381636132326121303210613232612130321061323261213032106132326121303210613232612130321061323261213032106132326121303210613232612130321061b88163326121b091b861b882b68563b2638163b26152613261321086b361b321b063b961b598b365b353b1b031 box27702_15_gram91_run0_eq (box27702_15_gram91_run32_eq)

private def box27702_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram91_run32 0 0 1 11 (78177058505241) false).map Grid.toRows)
private def box27702_15_gram91_left : Option (Grid 12) := box27702_15_gram91_leftRows.map Grid.ofRows
private theorem box27702_15_gram91_left_eq : splitChild? row27702Orientation.signs box27702_15_gram91_run32 0 0 1 11 (78177058505241) false = box27702_15_gram91_left := by decide +kernel

private def box27702_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram91_run32 0 0 1 11 (78177058505241) true).map Grid.toRows)
private def box27702_15_gram91_right : Option (Grid 12) := box27702_15_gram91_rightRows.map Grid.ofRows
private theorem box27702_15_gram91_right_eq : splitChild? row27702Orientation.signs box27702_15_gram91_run32 0 0 1 11 (78177058505241) true = box27702_15_gram91_right := by decide +kernel

private def box27702_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram91_left.bind (run row27702Orientation.signs 32 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210a9b8a1b5ba8552638163613286b185b1ba813261903140312130b21052103210a1b5ba8595b365b391b361b38163613285b153b143b132b150b1b03121303210))).map Grid.toRows)
private def box27702_15_gram92_run0 : Option (Grid 12) := box27702_15_gram92_run0Rows.map Grid.ofRows
private theorem box27702_15_gram92_run0_eq : (box27702_15_gram91_left.bind (run row27702Orientation.signs 32 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210a9b8a1b5ba8552638163613286b185b1ba813261903140312130b21052103210a1b5ba8595b365b391b361b38163613285b153b143b132b150b1b03121303210)) = box27702_15_gram92_run0 := by decide +kernel

private def box27702_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram92_run0.bind (run row27702Orientation.signs 32 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210))).map Grid.toRows)
private def box27702_15_gram92_run32 : Option (Grid 12) := box27702_15_gram92_run32Rows.map Grid.ofRows
private theorem box27702_15_gram92_run32_eq : (box27702_15_gram92_run0.bind (run row27702Orientation.signs 32 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210)) = box27702_15_gram92_run32 := by decide +kernel

private def box27702_15_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram92_run32.bind (run row27702Orientation.signs 31 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132))).map Grid.toRows)
private def box27702_15_gram92_run64 : Option (Grid 12) := box27702_15_gram92_run64Rows.map Grid.ofRows
private theorem box27702_15_gram92_run64_eq : (box27702_15_gram92_run32.bind (run row27702Orientation.signs 31 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132)) = box27702_15_gram92_run64 := by decide +kernel

private theorem box27702_15_gram92_run : box27702_15_gram91_left.bind (run row27702Orientation.signs 95 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210a9b8a1b5ba8552638163613286b185b1ba813261903140312130b21052103210a1b5ba8595b365b391b361b38163613285b153b143b132b150b1b03121303210) = box27702_15_gram92_run64 :=
  run_from_eq row27702Orientation.signs 32 63 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210a9b8a1b5ba8552638163613286b185b1ba813261903140312130b21052103210a1b5ba8595b365b391b361b38163613285b153b143b132b150b1b03121303210 box27702_15_gram92_run0_eq (run_from_eq row27702Orientation.signs 32 31 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210 box27702_15_gram92_run32_eq (box27702_15_gram92_run64_eq))

def box27702_15_gram92 : Tree 12 := .close 95 0xa094a074a082a4727062764280326032a2b132b180b1ba81b261826164314231603140314321a49021303210a9b842a7a1b5a0b5a295ba858163a0826132803286b185b1a2b152b132b180b1ba81b26182615021a49021303210a9b892b6a1b5a0b5a095ba85b2638163613286b185b152b1ba81b2613261502121303210a9b8a1b5ba8552638163613286b185b1ba813261903140312130b21052103210a1b5ba8595b365b391b361b38163613285b153b143b132b150b1b03121303210
private theorem box27702_15_gram92_checked : box27702_15_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram92_run (by decide +kernel)

private def box27702_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram91_right.bind (run row27702Orientation.signs 29 0xb263326121303210a9b8a3b8ba81326121303210a1b5a0b5ba8585b132612130816332612130321061b88163326121b061b895b384b153b1b031))).map Grid.toRows)
private def box27702_15_gram93_run0 : Option (Grid 12) := box27702_15_gram93_run0Rows.map Grid.ofRows
private theorem box27702_15_gram93_run0_eq : (box27702_15_gram91_right.bind (run row27702Orientation.signs 29 0xb263326121303210a9b8a3b8ba81326121303210a1b5a0b5ba8585b132612130816332612130321061b88163326121b061b895b384b153b1b031)) = box27702_15_gram93_run0 := by decide +kernel

private theorem box27702_15_gram93_run : box27702_15_gram91_right.bind (run row27702Orientation.signs 29 0xb263326121303210a9b8a3b8ba81326121303210a1b5a0b5ba8585b132612130816332612130321061b88163326121b061b895b384b153b1b031) = box27702_15_gram93_run0 :=
  box27702_15_gram93_run0_eq

private def box27702_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram93_run0 0 0 3 11 (-82751335836985) false).map Grid.toRows)
private def box27702_15_gram93_left : Option (Grid 12) := box27702_15_gram93_leftRows.map Grid.ofRows
private theorem box27702_15_gram93_left_eq : splitChild? row27702Orientation.signs box27702_15_gram93_run0 0 0 3 11 (-82751335836985) false = box27702_15_gram93_left := by decide +kernel

private def box27702_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram93_run0 0 0 3 11 (-82751335836985) true).map Grid.toRows)
private def box27702_15_gram93_right : Option (Grid 12) := box27702_15_gram93_rightRows.map Grid.ofRows
private theorem box27702_15_gram93_right_eq : splitChild? row27702Orientation.signs box27702_15_gram93_run0 0 0 3 11 (-82751335836985) true = box27702_15_gram93_right := by decide +kernel

private def box27702_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram93_left.bind (run row27702Orientation.signs 32 0xa095a074a09270924092a972a4729742904292414231a4902130321042a7a2955263a4723261924140314321a49021303210a9b842a7a295a09561b35263ba534391926132614231903121b0a490321063b9a9b8a3b8a095ba8598b395b385b365b391b361b3ba53905353b152b150b1b031))).map Grid.toRows)
private def box27702_15_gram94_run0 : Option (Grid 12) := box27702_15_gram94_run0Rows.map Grid.ofRows
private theorem box27702_15_gram94_run0_eq : (box27702_15_gram93_left.bind (run row27702Orientation.signs 32 0xa095a074a09270924092a972a4729742904292414231a4902130321042a7a2955263a4723261924140314321a49021303210a9b842a7a295a09561b35263ba534391926132614231903121b0a490321063b9a9b8a3b8a095ba8598b395b385b365b391b361b3ba53905353b152b150b1b031)) = box27702_15_gram94_run0 := by decide +kernel

private def box27702_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram94_run0.bind (run row27702Orientation.signs 25 0xa095a074a09270924092a972a4729742904292414231a4902130321042a7a2955263a4723261924140314321a49021303210))).map Grid.toRows)
private def box27702_15_gram94_run32 : Option (Grid 12) := box27702_15_gram94_run32Rows.map Grid.ofRows
private theorem box27702_15_gram94_run32_eq : (box27702_15_gram94_run0.bind (run row27702Orientation.signs 25 0xa095a074a09270924092a972a4729742904292414231a4902130321042a7a2955263a4723261924140314321a49021303210)) = box27702_15_gram94_run32 := by decide +kernel

private theorem box27702_15_gram94_run : box27702_15_gram93_left.bind (run row27702Orientation.signs 57 0xa095a074a09270924092a972a4729742904292414231a4902130321042a7a2955263a4723261924140314321a49021303210a9b842a7a295a09561b35263ba534391926132614231903121b0a490321063b9a9b8a3b8a095ba8598b395b385b365b391b361b3ba53905353b152b150b1b031) = box27702_15_gram94_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0xa095a074a09270924092a972a4729742904292414231a4902130321042a7a2955263a4723261924140314321a49021303210a9b842a7a295a09561b35263ba534391926132614231903121b0a490321063b9a9b8a3b8a095ba8598b395b385b365b391b361b3ba53905353b152b150b1b031 box27702_15_gram94_run0_eq (box27702_15_gram94_run32_eq)

def box27702_15_gram94 : Tree 12 := .close 57 0xa095a074a09270924092a972a4729742904292414231a4902130321042a7a2955263a4723261924140314321a49021303210a9b842a7a295a09561b35263ba534391926132614231903121b0a490321063b9a9b8a3b8a095ba8598b395b385b365b391b361b3ba53905353b152b150b1b031
private theorem box27702_15_gram94_checked : box27702_15_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram94_run (by decide +kernel)

private def box27702_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram93_right.bind (run row27702Orientation.signs 32 0xa97297429241423121303210a9b842a7a295ba8585635263a4724391ba81a28142819261826132614231a49021305210321086b963b9a9b861b8a1b5a0b5a295a095ba8598b395b385b365b391b381b361b3905353b143b152b132b150b1b03121303210))).map Grid.toRows)
private def box27702_15_gram95_run0 : Option (Grid 12) := box27702_15_gram95_run0Rows.map Grid.ofRows
private theorem box27702_15_gram95_run0_eq : (box27702_15_gram93_right.bind (run row27702Orientation.signs 32 0xa97297429241423121303210a9b842a7a295ba8585635263a4724391ba81a28142819261826132614231a49021305210321086b963b9a9b861b8a1b5a0b5a295a095ba8598b395b385b365b391b381b361b3905353b143b152b132b150b1b03121303210)) = box27702_15_gram95_run0 := by decide +kernel

private def box27702_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram95_run0.bind (run row27702Orientation.signs 18 0xa97297429241423121303210a9b842a7a295ba8585635263a4724391ba81a28142819261))).map Grid.toRows)
private def box27702_15_gram95_run32 : Option (Grid 12) := box27702_15_gram95_run32Rows.map Grid.ofRows
private theorem box27702_15_gram95_run32_eq : (box27702_15_gram95_run0.bind (run row27702Orientation.signs 18 0xa97297429241423121303210a9b842a7a295ba8585635263a4724391ba81a28142819261)) = box27702_15_gram95_run32 := by decide +kernel

private theorem box27702_15_gram95_run : box27702_15_gram93_right.bind (run row27702Orientation.signs 50 0xa97297429241423121303210a9b842a7a295ba8585635263a4724391ba81a28142819261826132614231a49021305210321086b963b9a9b861b8a1b5a0b5a295a095ba8598b395b385b365b391b381b361b3905353b143b152b132b150b1b03121303210) = box27702_15_gram95_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0xa97297429241423121303210a9b842a7a295ba8585635263a4724391ba81a28142819261826132614231a49021305210321086b963b9a9b861b8a1b5a0b5a295a095ba8598b395b385b365b391b381b361b3905353b143b152b132b150b1b03121303210 box27702_15_gram95_run0_eq (box27702_15_gram95_run32_eq)

def box27702_15_gram95 : Tree 12 := .close 50 0xa97297429241423121303210a9b842a7a295ba8585635263a4724391ba81a28142819261826132614231a49021305210321086b963b9a9b861b8a1b5a0b5a295a095ba8598b395b385b365b391b381b361b3905353b143b152b132b150b1b03121303210
private theorem box27702_15_gram95_checked : box27702_15_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram95_run (by decide +kernel)

def box27702_15_gram93 : Tree 12 := .split 29 0xb263326121303210a9b8a3b8ba81326121303210a1b5a0b5ba8585b132612130816332612130321061b88163326121b061b895b384b153b1b031 3 11 (-82751335836985) box27702_15_gram94 box27702_15_gram95
private theorem box27702_15_gram93_checked : box27702_15_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram93_run box27702_15_gram93_left_eq box27702_15_gram93_right_eq box27702_15_gram94_checked box27702_15_gram95_checked

def box27702_15_gram91 : Tree 12 := .split 57 0xb26381636132326121303210613232612130321061323261213032106132326121303210613232612130321061323261213032106132326121303210613232612130321061b88163326121b091b861b882b68563b2638163b26152613261321086b361b321b063b961b598b365b353b1b031 1 11 (78177058505241) box27702_15_gram92 box27702_15_gram93
private theorem box27702_15_gram91_checked : box27702_15_gram91.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram91_run box27702_15_gram91_left_eq box27702_15_gram91_right_eq box27702_15_gram92_checked box27702_15_gram93_checked

private def box27702_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram90_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3))).map Grid.toRows)
private def box27702_15_gram96_run0 : Option (Grid 12) := box27702_15_gram96_run0Rows.map Grid.ofRows
private theorem box27702_15_gram96_run0_eq : (box27702_15_gram90_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3)) = box27702_15_gram96_run0 := by decide +kernel

private theorem box27702_15_gram96_run : box27702_15_gram90_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3) = box27702_15_gram96_run0 :=
  box27702_15_gram96_run0_eq

def box27702_15_gram96 : Tree 12 := .close 5 0xb96363b963b8b39898b3
private theorem box27702_15_gram96_checked : box27702_15_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram96_run (by decide +kernel)

def box27702_15_gram90 : Tree 12 := .split 2 0x403143b1 3 11 (-73949667240830) box27702_15_gram91 box27702_15_gram96
private theorem box27702_15_gram90_checked : box27702_15_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram90_run box27702_15_gram90_left_eq box27702_15_gram90_right_eq box27702_15_gram91_checked box27702_15_gram96_checked

private theorem box27702_15_gram97_run : box27702_15_gram89_right.bind (run row27702Orientation.signs 0 0x0) = box27702_15_gram89_right :=
  run_from_zero row27702Orientation.signs 0 box27702_15_gram89_right

private def box27702_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram89_right 0 0 3 11 (-73949667240830) false).map Grid.toRows)
private def box27702_15_gram97_left : Option (Grid 12) := box27702_15_gram97_leftRows.map Grid.ofRows
private theorem box27702_15_gram97_left_eq : splitChild? row27702Orientation.signs box27702_15_gram89_right 0 0 3 11 (-73949667240830) false = box27702_15_gram97_left := by decide +kernel

private def box27702_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram89_right 0 0 3 11 (-73949667240830) true).map Grid.toRows)
private def box27702_15_gram97_right : Option (Grid 12) := box27702_15_gram97_rightRows.map Grid.ofRows
private theorem box27702_15_gram97_right_eq : splitChild? row27702Orientation.signs box27702_15_gram89_right 0 0 3 11 (-73949667240830) true = box27702_15_gram97_right := by decide +kernel

private def box27702_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram97_left.bind (run row27702Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27702_15_gram98_run0 : Option (Grid 12) := box27702_15_gram98_run0Rows.map Grid.ofRows
private theorem box27702_15_gram98_run0_eq : (box27702_15_gram97_left.bind (run row27702Orientation.signs 1 0x63b9)) = box27702_15_gram98_run0 := by decide +kernel

private theorem box27702_15_gram98_run : box27702_15_gram97_left.bind (run row27702Orientation.signs 1 0x63b9) = box27702_15_gram98_run0 :=
  box27702_15_gram98_run0_eq

private def box27702_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram98_run0 0 0 1 11 (97497333125897) false).map Grid.toRows)
private def box27702_15_gram98_left : Option (Grid 12) := box27702_15_gram98_leftRows.map Grid.ofRows
private theorem box27702_15_gram98_left_eq : splitChild? row27702Orientation.signs box27702_15_gram98_run0 0 0 1 11 (97497333125897) false = box27702_15_gram98_left := by decide +kernel

private def box27702_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram98_run0 0 0 1 11 (97497333125897) true).map Grid.toRows)
private def box27702_15_gram98_right : Option (Grid 12) := box27702_15_gram98_rightRows.map Grid.ofRows
private theorem box27702_15_gram98_right_eq : splitChild? row27702Orientation.signs box27702_15_gram98_run0 0 0 1 11 (97497333125897) true = box27702_15_gram98_right := by decide +kernel

private def box27702_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram98_left.bind (run row27702Orientation.signs 19 0xa295a9b892b6a0b552b1ba81b261526121b0b26121b09140823061b361b595b365b353b1b031))).map Grid.toRows)
private def box27702_15_gram99_run0 : Option (Grid 12) := box27702_15_gram99_run0Rows.map Grid.ofRows
private theorem box27702_15_gram99_run0_eq : (box27702_15_gram98_left.bind (run row27702Orientation.signs 19 0xa295a9b892b6a0b552b1ba81b261526121b0b26121b09140823061b361b595b365b353b1b031)) = box27702_15_gram99_run0 := by decide +kernel

private theorem box27702_15_gram99_run : box27702_15_gram98_left.bind (run row27702Orientation.signs 19 0xa295a9b892b6a0b552b1ba81b261526121b0b26121b09140823061b361b595b365b353b1b031) = box27702_15_gram99_run0 :=
  box27702_15_gram99_run0_eq

private def box27702_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram99_run0 0 0 3 11 (-82751335836985) false).map Grid.toRows)
private def box27702_15_gram99_left : Option (Grid 12) := box27702_15_gram99_leftRows.map Grid.ofRows
private theorem box27702_15_gram99_left_eq : splitChild? row27702Orientation.signs box27702_15_gram99_run0 0 0 3 11 (-82751335836985) false = box27702_15_gram99_left := by decide +kernel

private def box27702_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram99_run0 0 0 3 11 (-82751335836985) true).map Grid.toRows)
private def box27702_15_gram99_right : Option (Grid 12) := box27702_15_gram99_rightRows.map Grid.ofRows
private theorem box27702_15_gram99_right_eq : splitChild? row27702Orientation.signs box27702_15_gram99_run0 0 0 3 11 (-82751335836985) true = box27702_15_gram99_right := by decide +kernel

private def box27702_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram99_left.bind (run row27702Orientation.signs 14 0x3261423121b063b9a9b8ba8598b395b385b381b361b3856353b143b1))).map Grid.toRows)
private def box27702_15_gram100_run0 : Option (Grid 12) := box27702_15_gram100_run0Rows.map Grid.ofRows
private theorem box27702_15_gram100_run0_eq : (box27702_15_gram99_left.bind (run row27702Orientation.signs 14 0x3261423121b063b9a9b8ba8598b395b385b381b361b3856353b143b1)) = box27702_15_gram100_run0 := by decide +kernel

private theorem box27702_15_gram100_run : box27702_15_gram99_left.bind (run row27702Orientation.signs 14 0x3261423121b063b9a9b8ba8598b395b385b381b361b3856353b143b1) = box27702_15_gram100_run0 :=
  box27702_15_gram100_run0_eq

private def box27702_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram100_run0 0 0 1 11 (92667264470733) false).map Grid.toRows)
private def box27702_15_gram100_left : Option (Grid 12) := box27702_15_gram100_leftRows.map Grid.ofRows
private theorem box27702_15_gram100_left_eq : splitChild? row27702Orientation.signs box27702_15_gram100_run0 0 0 1 11 (92667264470733) false = box27702_15_gram100_left := by decide +kernel

private def box27702_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram100_run0 0 0 1 11 (92667264470733) true).map Grid.toRows)
private def box27702_15_gram100_right : Option (Grid 12) := box27702_15_gram100_rightRows.map Grid.ofRows
private theorem box27702_15_gram100_right_eq : splitChild? row27702Orientation.signs box27702_15_gram100_run0 0 0 1 11 (92667264470733) true = box27702_15_gram100_right := by decide +kernel

private def box27702_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram100_left.bind (run row27702Orientation.signs 25 0x4290924042a7a472a2b1ba81b2619261403142b021b0a490a9b8a1b5a095ba8585b391b361b3905385b153b150b1b261b031))).map Grid.toRows)
private def box27702_15_gram101_run0 : Option (Grid 12) := box27702_15_gram101_run0Rows.map Grid.ofRows
private theorem box27702_15_gram101_run0_eq : (box27702_15_gram100_left.bind (run row27702Orientation.signs 25 0x4290924042a7a472a2b1ba81b2619261403142b021b0a490a9b8a1b5a095ba8585b391b361b3905385b153b150b1b261b031)) = box27702_15_gram101_run0 := by decide +kernel

private theorem box27702_15_gram101_run : box27702_15_gram100_left.bind (run row27702Orientation.signs 25 0x4290924042a7a472a2b1ba81b2619261403142b021b0a490a9b8a1b5a095ba8585b391b361b3905385b153b150b1b261b031) = box27702_15_gram101_run0 :=
  box27702_15_gram101_run0_eq

def box27702_15_gram101 : Tree 12 := .close 25 0x4290924042a7a472a2b1ba81b2619261403142b021b0a490a9b8a1b5a095ba8585b391b361b3905385b153b150b1b261b031
private theorem box27702_15_gram101_checked : box27702_15_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram101_run (by decide +kernel)

private def box27702_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram100_right.bind (run row27702Orientation.signs 32 0xa07440b2b492a0927092a47297429042924121b0a490b240a9b842a7a095ba859053a47285b1a2b1ba81b261403142b021b0a490a9b8a1b5a095ba8595b385b391b381b361b3b263905385b153b150b1ba81b0313210))).map Grid.toRows)
private def box27702_15_gram102_run0 : Option (Grid 12) := box27702_15_gram102_run0Rows.map Grid.ofRows
private theorem box27702_15_gram102_run0_eq : (box27702_15_gram100_right.bind (run row27702Orientation.signs 32 0xa07440b2b492a0927092a47297429042924121b0a490b240a9b842a7a095ba859053a47285b1a2b1ba81b261403142b021b0a490a9b8a1b5a095ba8595b385b391b381b361b3b263905385b153b150b1ba81b0313210)) = box27702_15_gram102_run0 := by decide +kernel

private def box27702_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram102_run0.bind (run row27702Orientation.signs 11 0xa07440b2b492a0927092a47297429042924121b0a490))).map Grid.toRows)
private def box27702_15_gram102_run32 : Option (Grid 12) := box27702_15_gram102_run32Rows.map Grid.ofRows
private theorem box27702_15_gram102_run32_eq : (box27702_15_gram102_run0.bind (run row27702Orientation.signs 11 0xa07440b2b492a0927092a47297429042924121b0a490)) = box27702_15_gram102_run32 := by decide +kernel

private theorem box27702_15_gram102_run : box27702_15_gram100_right.bind (run row27702Orientation.signs 43 0xa07440b2b492a0927092a47297429042924121b0a490b240a9b842a7a095ba859053a47285b1a2b1ba81b261403142b021b0a490a9b8a1b5a095ba8595b385b391b381b361b3b263905385b153b150b1ba81b0313210) = box27702_15_gram102_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0xa07440b2b492a0927092a47297429042924121b0a490b240a9b842a7a095ba859053a47285b1a2b1ba81b261403142b021b0a490a9b8a1b5a095ba8595b385b391b381b361b3b263905385b153b150b1ba81b0313210 box27702_15_gram102_run0_eq (box27702_15_gram102_run32_eq)

def box27702_15_gram102 : Tree 12 := .close 43 0xa07440b2b492a0927092a47297429042924121b0a490b240a9b842a7a095ba859053a47285b1a2b1ba81b261403142b021b0a490a9b8a1b5a095ba8595b385b391b381b361b3b263905385b153b150b1ba81b0313210
private theorem box27702_15_gram102_checked : box27702_15_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram102_run (by decide +kernel)

def box27702_15_gram100 : Tree 12 := .split 14 0x3261423121b063b9a9b8ba8598b395b385b381b361b3856353b143b1 1 11 (92667264470733) box27702_15_gram101 box27702_15_gram102
private theorem box27702_15_gram100_checked : box27702_15_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram100_run box27702_15_gram100_left_eq box27702_15_gram100_right_eq box27702_15_gram101_checked box27702_15_gram102_checked

private def box27702_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram99_right.bind (run row27702Orientation.signs 32 0x321032b92194b26392412130321042a7a472a281826132614231a49021303210a9b861b842a7a1b5a095ba8586b385638163a0828091ba81a28182613261903121b0a49086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b150b13261b0313210))).map Grid.toRows)
private def box27702_15_gram103_run0 : Option (Grid 12) := box27702_15_gram103_run0Rows.map Grid.ofRows
private theorem box27702_15_gram103_run0_eq : (box27702_15_gram99_right.bind (run row27702Orientation.signs 32 0x321032b92194b26392412130321042a7a472a281826132614231a49021303210a9b861b842a7a1b5a095ba8586b385638163a0828091ba81a28182613261903121b0a49086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b150b13261b0313210)) = box27702_15_gram103_run0 := by decide +kernel

private def box27702_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram103_run0.bind (run row27702Orientation.signs 26 0x321032b92194b26392412130321042a7a472a281826132614231a49021303210a9b861b842a7a1b5a095ba8586b385638163a082))).map Grid.toRows)
private def box27702_15_gram103_run32 : Option (Grid 12) := box27702_15_gram103_run32Rows.map Grid.ofRows
private theorem box27702_15_gram103_run32_eq : (box27702_15_gram103_run0.bind (run row27702Orientation.signs 26 0x321032b92194b26392412130321042a7a472a281826132614231a49021303210a9b861b842a7a1b5a095ba8586b385638163a082)) = box27702_15_gram103_run32 := by decide +kernel

private theorem box27702_15_gram103_run : box27702_15_gram99_right.bind (run row27702Orientation.signs 58 0x321032b92194b26392412130321042a7a472a281826132614231a49021303210a9b861b842a7a1b5a095ba8586b385638163a0828091ba81a28182613261903121b0a49086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b150b13261b0313210) = box27702_15_gram103_run32 :=
  run_from_eq row27702Orientation.signs 32 26 0x321032b92194b26392412130321042a7a472a281826132614231a49021303210a9b861b842a7a1b5a095ba8586b385638163a0828091ba81a28182613261903121b0a49086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b150b13261b0313210 box27702_15_gram103_run0_eq (box27702_15_gram103_run32_eq)

def box27702_15_gram103 : Tree 12 := .close 58 0x321032b92194b26392412130321042a7a472a281826132614231a49021303210a9b861b842a7a1b5a095ba8586b385638163a0828091ba81a28182613261903121b0a49086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b150b13261b0313210
private theorem box27702_15_gram103_checked : box27702_15_gram103.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram103_run (by decide +kernel)

def box27702_15_gram99 : Tree 12 := .split 19 0xa295a9b892b6a0b552b1ba81b261526121b0b26121b09140823061b361b595b365b353b1b031 3 11 (-82751335836985) box27702_15_gram100 box27702_15_gram103
private theorem box27702_15_gram99_checked : box27702_15_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram99_run box27702_15_gram99_left_eq box27702_15_gram99_right_eq box27702_15_gram100_checked box27702_15_gram103_checked

private def box27702_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram98_right.bind (run row27702Orientation.signs 11 0x534154b140315410849384b143b150b1ba81b041b031))).map Grid.toRows)
private def box27702_15_gram104_run0 : Option (Grid 12) := box27702_15_gram104_run0Rows.map Grid.ofRows
private theorem box27702_15_gram104_run0_eq : (box27702_15_gram98_right.bind (run row27702Orientation.signs 11 0x534154b140315410849384b143b150b1ba81b041b031)) = box27702_15_gram104_run0 := by decide +kernel

private theorem box27702_15_gram104_run : box27702_15_gram98_right.bind (run row27702Orientation.signs 11 0x534154b140315410849384b143b150b1ba81b041b031) = box27702_15_gram104_run0 :=
  box27702_15_gram104_run0_eq

private def box27702_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram104_run0 0 0 3 11 (-82751335836985) false).map Grid.toRows)
private def box27702_15_gram104_left : Option (Grid 12) := box27702_15_gram104_leftRows.map Grid.ofRows
private theorem box27702_15_gram104_left_eq : splitChild? row27702Orientation.signs box27702_15_gram104_run0 0 0 3 11 (-82751335836985) false = box27702_15_gram104_left := by decide +kernel

private def box27702_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram104_run0 0 0 3 11 (-82751335836985) true).map Grid.toRows)
private def box27702_15_gram104_right : Option (Grid 12) := box27702_15_gram104_rightRows.map Grid.ofRows
private theorem box27702_15_gram104_right_eq : splitChild? row27702Orientation.signs box27702_15_gram104_run0 0 0 3 11 (-82751335836985) true = box27702_15_gram104_right := by decide +kernel

private def box27702_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram104_left.bind (run row27702Orientation.signs 25 0x21b0b26332b0b263321021b0b26121b0b2618230a4b8618486b361b38493ba53403121b063b9a3b898b364b3b49343b1b031))).map Grid.toRows)
private def box27702_15_gram105_run0 : Option (Grid 12) := box27702_15_gram105_run0Rows.map Grid.ofRows
private theorem box27702_15_gram105_run0_eq : (box27702_15_gram104_left.bind (run row27702Orientation.signs 25 0x21b0b26332b0b263321021b0b26121b0b2618230a4b8618486b361b38493ba53403121b063b9a3b898b364b3b49343b1b031)) = box27702_15_gram105_run0 := by decide +kernel

private theorem box27702_15_gram105_run : box27702_15_gram104_left.bind (run row27702Orientation.signs 25 0x21b0b26332b0b263321021b0b26121b0b2618230a4b8618486b361b38493ba53403121b063b9a3b898b364b3b49343b1b031) = box27702_15_gram105_run0 :=
  box27702_15_gram105_run0_eq

private def box27702_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram105_run0 0 0 1 11 (102327401781061) false).map Grid.toRows)
private def box27702_15_gram105_left : Option (Grid 12) := box27702_15_gram105_leftRows.map Grid.ofRows
private theorem box27702_15_gram105_left_eq : splitChild? row27702Orientation.signs box27702_15_gram105_run0 0 0 1 11 (102327401781061) false = box27702_15_gram105_left := by decide +kernel

private def box27702_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram105_run0 0 0 1 11 (102327401781061) true).map Grid.toRows)
private def box27702_15_gram105_right : Option (Grid 12) := box27702_15_gram105_rightRows.map Grid.ofRows
private theorem box27702_15_gram105_right_eq : splitChild? row27702Orientation.signs box27702_15_gram105_run0 0 0 1 11 (102327401781061) true = box27702_15_gram105_right := by decide +kernel

private def box27702_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram105_left.bind (run row27702Orientation.signs 32 0x5240542052a842a7a274a47285b182b152b1a281b261826142b021b0a4b842a7a1b581b3a2b1ba81b26152b021b0a1b581b585b361b38563b263ba5354b153b150b1b0313210))).map Grid.toRows)
private def box27702_15_gram106_run0 : Option (Grid 12) := box27702_15_gram106_run0Rows.map Grid.ofRows
private theorem box27702_15_gram106_run0_eq : (box27702_15_gram105_left.bind (run row27702Orientation.signs 32 0x5240542052a842a7a274a47285b182b152b1a281b261826142b021b0a4b842a7a1b581b3a2b1ba81b26152b021b0a1b581b585b361b38563b263ba5354b153b150b1b0313210)) = box27702_15_gram106_run0 := by decide +kernel

private def box27702_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram106_run0.bind (run row27702Orientation.signs 3 0x5240542052a8))).map Grid.toRows)
private def box27702_15_gram106_run32 : Option (Grid 12) := box27702_15_gram106_run32Rows.map Grid.ofRows
private theorem box27702_15_gram106_run32_eq : (box27702_15_gram106_run0.bind (run row27702Orientation.signs 3 0x5240542052a8)) = box27702_15_gram106_run32 := by decide +kernel

private theorem box27702_15_gram106_run : box27702_15_gram105_left.bind (run row27702Orientation.signs 35 0x5240542052a842a7a274a47285b182b152b1a281b261826142b021b0a4b842a7a1b581b3a2b1ba81b26152b021b0a1b581b585b361b38563b263ba5354b153b150b1b0313210) = box27702_15_gram106_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0x5240542052a842a7a274a47285b182b152b1a281b261826142b021b0a4b842a7a1b581b3a2b1ba81b26152b021b0a1b581b585b361b38563b263ba5354b153b150b1b0313210 box27702_15_gram106_run0_eq (box27702_15_gram106_run32_eq)

def box27702_15_gram106 : Tree 12 := .close 35 0x5240542052a842a7a274a47285b182b152b1a281b261826142b021b0a4b842a7a1b581b3a2b1ba81b26152b021b0a1b581b585b361b38563b263ba5354b153b150b1b0313210
private theorem box27702_15_gram106_checked : box27702_15_gram106.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram106_run (by decide +kernel)

private def box27702_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram105_right.bind (run row27702Orientation.signs 32 0xb42042a7a274a472a2b1b26142b021b042a761b3b263ba53a2b1b261534132b021b0a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031))).map Grid.toRows)
private def box27702_15_gram107_run0 : Option (Grid 12) := box27702_15_gram107_run0Rows.map Grid.ofRows
private theorem box27702_15_gram107_run0_eq : (box27702_15_gram105_right.bind (run row27702Orientation.signs 32 0xb42042a7a274a472a2b1b26142b021b042a761b3b263ba53a2b1b261534132b021b0a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031)) = box27702_15_gram107_run0 := by decide +kernel

private theorem box27702_15_gram107_run : box27702_15_gram105_right.bind (run row27702Orientation.signs 32 0xb42042a7a274a472a2b1b26142b021b042a761b3b263ba53a2b1b261534132b021b0a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031) = box27702_15_gram107_run0 :=
  box27702_15_gram107_run0_eq

def box27702_15_gram107 : Tree 12 := .close 32 0xb42042a7a274a472a2b1b26142b021b042a761b3b263ba53a2b1b261534132b021b0a4b8a3b8a1b5618464b361b3b493849384b154b143b1ba81b041b431b031
private theorem box27702_15_gram107_checked : box27702_15_gram107.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram107_run (by decide +kernel)

def box27702_15_gram105 : Tree 12 := .split 25 0x21b0b26332b0b263321021b0b26121b0b2618230a4b8618486b361b38493ba53403121b063b9a3b898b364b3b49343b1b031 1 11 (102327401781061) box27702_15_gram106 box27702_15_gram107
private theorem box27702_15_gram105_checked : box27702_15_gram105.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram105_run box27702_15_gram105_left_eq box27702_15_gram105_right_eq box27702_15_gram106_checked box27702_15_gram107_checked

private def box27702_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram104_right.bind (run row27702Orientation.signs 32 0xa9b8a4b842a7a1b5ba81a1b5ba81a281b261826121b0a4b8a1b5ba81b26121b0a1b5ba81b261a1b542b021b061b886b381b361b38163b26121b0823063b961b861b5a0b598b395b365b353b1b031))).map Grid.toRows)
private def box27702_15_gram108_run0 : Option (Grid 12) := box27702_15_gram108_run0Rows.map Grid.ofRows
private theorem box27702_15_gram108_run0_eq : (box27702_15_gram104_right.bind (run row27702Orientation.signs 32 0xa9b8a4b842a7a1b5ba81a1b5ba81a281b261826121b0a4b8a1b5ba81b26121b0a1b5ba81b261a1b542b021b061b886b381b361b38163b26121b0823063b961b861b5a0b598b395b365b353b1b031)) = box27702_15_gram108_run0 := by decide +kernel

private def box27702_15_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram108_run0.bind (run row27702Orientation.signs 7 0xa9b8a4b842a7a1b5ba81a1b5ba81))).map Grid.toRows)
private def box27702_15_gram108_run32 : Option (Grid 12) := box27702_15_gram108_run32Rows.map Grid.ofRows
private theorem box27702_15_gram108_run32_eq : (box27702_15_gram108_run0.bind (run row27702Orientation.signs 7 0xa9b8a4b842a7a1b5ba81a1b5ba81)) = box27702_15_gram108_run32 := by decide +kernel

private theorem box27702_15_gram108_run : box27702_15_gram104_right.bind (run row27702Orientation.signs 39 0xa9b8a4b842a7a1b5ba81a1b5ba81a281b261826121b0a4b8a1b5ba81b26121b0a1b5ba81b261a1b542b021b061b886b381b361b38163b26121b0823063b961b861b5a0b598b395b365b353b1b031) = box27702_15_gram108_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0xa9b8a4b842a7a1b5ba81a1b5ba81a281b261826121b0a4b8a1b5ba81b26121b0a1b5ba81b261a1b542b021b061b886b381b361b38163b26121b0823063b961b861b5a0b598b395b365b353b1b031 box27702_15_gram108_run0_eq (box27702_15_gram108_run32_eq)

private def box27702_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram108_run32 0 0 1 11 (102327401781061) false).map Grid.toRows)
private def box27702_15_gram108_left : Option (Grid 12) := box27702_15_gram108_leftRows.map Grid.ofRows
private theorem box27702_15_gram108_left_eq : splitChild? row27702Orientation.signs box27702_15_gram108_run32 0 0 1 11 (102327401781061) false = box27702_15_gram108_left := by decide +kernel

private def box27702_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram108_run32 0 0 1 11 (102327401781061) true).map Grid.toRows)
private def box27702_15_gram108_right : Option (Grid 12) := box27702_15_gram108_rightRows.map Grid.ofRows
private theorem box27702_15_gram108_right_eq : splitChild? row27702Orientation.signs box27702_15_gram108_run32 0 0 1 11 (102327401781061) true = box27702_15_gram108_right := by decide +kernel

private def box27702_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram108_left.bind (run row27702Orientation.signs 32 0x542052a842a7a274a47285b152b1a281b261826152614031432142b021b0a4903210a9b861b842a7a1b5a095ba8595b385b381b361b385639053a47285b154b153b150b1a281b2618261b03121b0))).map Grid.toRows)
private def box27702_15_gram109_run0 : Option (Grid 12) := box27702_15_gram109_run0Rows.map Grid.ofRows
private theorem box27702_15_gram109_run0_eq : (box27702_15_gram108_left.bind (run row27702Orientation.signs 32 0x542052a842a7a274a47285b152b1a281b261826152614031432142b021b0a4903210a9b861b842a7a1b5a095ba8595b385b381b361b385639053a47285b154b153b150b1a281b2618261b03121b0)) = box27702_15_gram109_run0 := by decide +kernel

private def box27702_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram109_run0.bind (run row27702Orientation.signs 7 0x542052a842a7a274a47285b152b1))).map Grid.toRows)
private def box27702_15_gram109_run32 : Option (Grid 12) := box27702_15_gram109_run32Rows.map Grid.ofRows
private theorem box27702_15_gram109_run32_eq : (box27702_15_gram109_run0.bind (run row27702Orientation.signs 7 0x542052a842a7a274a47285b152b1)) = box27702_15_gram109_run32 := by decide +kernel

private theorem box27702_15_gram109_run : box27702_15_gram108_left.bind (run row27702Orientation.signs 39 0x542052a842a7a274a47285b152b1a281b261826152614031432142b021b0a4903210a9b861b842a7a1b5a095ba8595b385b381b361b385639053a47285b154b153b150b1a281b2618261b03121b0) = box27702_15_gram109_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0x542052a842a7a274a47285b152b1a281b261826152614031432142b021b0a4903210a9b861b842a7a1b5a095ba8595b385b381b361b385639053a47285b154b153b150b1a281b2618261b03121b0 box27702_15_gram109_run0_eq (box27702_15_gram109_run32_eq)

def box27702_15_gram109 : Tree 12 := .close 39 0x542052a842a7a274a47285b152b1a281b261826152614031432142b021b0a4903210a9b861b842a7a1b5a095ba8595b385b381b361b385639053a47285b154b153b150b1a281b2618261b03121b0
private theorem box27702_15_gram109_checked : box27702_15_gram109.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram109_run (by decide +kernel)

private def box27702_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram108_right.bind (run row27702Orientation.signs 27 0x542052a842a7a274a47285b152b182a1a281b2618261526142b021b0a4b861b842a7a1b581b384938563a47284b143b150b1ba81b031))).map Grid.toRows)
private def box27702_15_gram110_run0 : Option (Grid 12) := box27702_15_gram110_run0Rows.map Grid.ofRows
private theorem box27702_15_gram110_run0_eq : (box27702_15_gram108_right.bind (run row27702Orientation.signs 27 0x542052a842a7a274a47285b152b182a1a281b2618261526142b021b0a4b861b842a7a1b581b384938563a47284b143b150b1ba81b031)) = box27702_15_gram110_run0 := by decide +kernel

private theorem box27702_15_gram110_run : box27702_15_gram108_right.bind (run row27702Orientation.signs 27 0x542052a842a7a274a47285b152b182a1a281b2618261526142b021b0a4b861b842a7a1b581b384938563a47284b143b150b1ba81b031) = box27702_15_gram110_run0 :=
  box27702_15_gram110_run0_eq

def box27702_15_gram110 : Tree 12 := .close 27 0x542052a842a7a274a47285b152b182a1a281b2618261526142b021b0a4b861b842a7a1b581b384938563a47284b143b150b1ba81b031
private theorem box27702_15_gram110_checked : box27702_15_gram110.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram110_run (by decide +kernel)

def box27702_15_gram108 : Tree 12 := .split 39 0xa9b8a4b842a7a1b5ba81a1b5ba81a281b261826121b0a4b8a1b5ba81b26121b0a1b5ba81b261a1b542b021b061b886b381b361b38163b26121b0823063b961b861b5a0b598b395b365b353b1b031 1 11 (102327401781061) box27702_15_gram109 box27702_15_gram110
private theorem box27702_15_gram108_checked : box27702_15_gram108.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram104_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram108_run box27702_15_gram108_left_eq box27702_15_gram108_right_eq box27702_15_gram109_checked box27702_15_gram110_checked

def box27702_15_gram104 : Tree 12 := .split 11 0x534154b140315410849384b143b150b1ba81b041b031 3 11 (-82751335836985) box27702_15_gram105 box27702_15_gram108
private theorem box27702_15_gram104_checked : box27702_15_gram104.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram104_run box27702_15_gram104_left_eq box27702_15_gram104_right_eq box27702_15_gram105_checked box27702_15_gram108_checked

def box27702_15_gram98 : Tree 12 := .split 1 0x63b9 1 11 (97497333125897) box27702_15_gram99 box27702_15_gram104
private theorem box27702_15_gram98_checked : box27702_15_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram98_run box27702_15_gram98_left_eq box27702_15_gram98_right_eq box27702_15_gram99_checked box27702_15_gram104_checked

private def box27702_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram97_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3))).map Grid.toRows)
private def box27702_15_gram111_run0 : Option (Grid 12) := box27702_15_gram111_run0Rows.map Grid.ofRows
private theorem box27702_15_gram111_run0_eq : (box27702_15_gram97_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3)) = box27702_15_gram111_run0 := by decide +kernel

private theorem box27702_15_gram111_run : box27702_15_gram97_right.bind (run row27702Orientation.signs 5 0xb96363b963b8b39898b3) = box27702_15_gram111_run0 :=
  box27702_15_gram111_run0_eq

def box27702_15_gram111 : Tree 12 := .close 5 0xb96363b963b8b39898b3
private theorem box27702_15_gram111_checked : box27702_15_gram111.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram111_run (by decide +kernel)

def box27702_15_gram97 : Tree 12 := .split 0 0x0 3 11 (-73949667240830) box27702_15_gram98 box27702_15_gram111
private theorem box27702_15_gram97_checked : box27702_15_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram97_run box27702_15_gram97_left_eq box27702_15_gram97_right_eq box27702_15_gram98_checked box27702_15_gram111_checked

def box27702_15_gram89 : Tree 12 := .split 2 0xb386b041 1 11 (87837195815569) box27702_15_gram90 box27702_15_gram97
theorem box27702_15_gram89_checked : box27702_15_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram89_run box27702_15_gram89_left_eq box27702_15_gram89_right_eq box27702_15_gram90_checked box27702_15_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
