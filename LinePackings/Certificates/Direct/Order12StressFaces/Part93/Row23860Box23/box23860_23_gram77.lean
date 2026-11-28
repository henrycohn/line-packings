module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

/-! # Gram checks for row 23860 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_23_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram76_left.bind (run row23860Orientation.signs 7 0xa541a14360524351405165405310))).map Grid.toRows)
private def box23860_23_gram77_run0 : Option (Grid 12) := box23860_23_gram77_run0Rows.map Grid.ofRows
private theorem box23860_23_gram77_run0_eq : (box23860_23_gram76_left.bind (run row23860Orientation.signs 7 0xa541a14360524351405165405310)) = box23860_23_gram77_run0 := by decide +kernel

private theorem box23860_23_gram77_run : box23860_23_gram76_left.bind (run row23860Orientation.signs 7 0xa541a14360524351405165405310) = box23860_23_gram77_run0 :=
  box23860_23_gram77_run0_eq

private def box23860_23_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram77_run0 0 0 1 11 (98071234689219) false).map Grid.toRows)
private def box23860_23_gram77_left : Option (Grid 12) := box23860_23_gram77_leftRows.map Grid.ofRows
private theorem box23860_23_gram77_left_eq : splitChild? row23860Orientation.signs box23860_23_gram77_run0 0 0 1 11 (98071234689219) false = box23860_23_gram77_left := by decide +kernel

private def box23860_23_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram77_run0 0 0 1 11 (98071234689219) true).map Grid.toRows)
private def box23860_23_gram77_right : Option (Grid 12) := box23860_23_gram77_rightRows.map Grid.ofRows
private theorem box23860_23_gram77_right_eq : splitChild? row23860Orientation.signs box23860_23_gram77_run0 0 0 1 11 (98071234689219) true = box23860_23_gram77_right := by decide +kernel

private def box23860_23_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram77_left.bind (run row23860Orientation.signs 32 0xa372a0b194b07385a1b480b4a243a372a07270527532ba4032404253a243a372a0723240ba644253a243a043a372703243514051954194b064b091b0b96032407385425354b1b051))).map Grid.toRows)
private def box23860_23_gram78_run0 : Option (Grid 12) := box23860_23_gram78_run0Rows.map Grid.ofRows
private theorem box23860_23_gram78_run0_eq : (box23860_23_gram77_left.bind (run row23860Orientation.signs 32 0xa372a0b194b07385a1b480b4a243a372a07270527532ba4032404253a243a372a0723240ba644253a243a043a372703243514051954194b064b091b0b96032407385425354b1b051)) = box23860_23_gram78_run0 := by decide +kernel

private def box23860_23_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram78_run0.bind (run row23860Orientation.signs 4 0xa372a0b194b07385))).map Grid.toRows)
private def box23860_23_gram78_run32 : Option (Grid 12) := box23860_23_gram78_run32Rows.map Grid.ofRows
private theorem box23860_23_gram78_run32_eq : (box23860_23_gram78_run0.bind (run row23860Orientation.signs 4 0xa372a0b194b07385)) = box23860_23_gram78_run32 := by decide +kernel

private theorem box23860_23_gram78_run : box23860_23_gram77_left.bind (run row23860Orientation.signs 36 0xa372a0b194b07385a1b480b4a243a372a07270527532ba4032404253a243a372a0723240ba644253a243a043a372703243514051954194b064b091b0b96032407385425354b1b051) = box23860_23_gram78_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0xa372a0b194b07385a1b480b4a243a372a07270527532ba4032404253a243a372a0723240ba644253a243a043a372703243514051954194b064b091b0b96032407385425354b1b051 box23860_23_gram78_run0_eq (box23860_23_gram78_run32_eq)

private def box23860_23_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram78_run32 0 0 0 5 (192870064049099) false).map Grid.toRows)
private def box23860_23_gram78_left : Option (Grid 12) := box23860_23_gram78_leftRows.map Grid.ofRows
private theorem box23860_23_gram78_left_eq : splitChild? row23860Orientation.signs box23860_23_gram78_run32 0 0 0 5 (192870064049099) false = box23860_23_gram78_left := by decide +kernel

private def box23860_23_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram78_run32 0 0 0 5 (192870064049099) true).map Grid.toRows)
private def box23860_23_gram78_right : Option (Grid 12) := box23860_23_gram78_rightRows.map Grid.ofRows
private theorem box23860_23_gram78_right_eq : splitChild? row23860Orientation.signs box23860_23_gram78_run32 0 0 0 5 (192870064049099) true = box23860_23_gram78_right := by decide +kernel

private def box23860_23_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram78_left.bind (run row23860Orientation.signs 32 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420a39580b482b382534253a5439543a243a0726042953194b064b0b960843071203210a39580b342538053a5439543a2436052b3514351b251b051405121505310))).map Grid.toRows)
private def box23860_23_gram79_run0 : Option (Grid 12) := box23860_23_gram79_run0Rows.map Grid.ofRows
private theorem box23860_23_gram79_run0_eq : (box23860_23_gram78_left.bind (run row23860Orientation.signs 32 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420a39580b482b382534253a5439543a243a0726042953194b064b0b960843071203210a39580b342538053a5439543a2436052b3514351b251b051405121505310)) = box23860_23_gram79_run0 := by decide +kernel

private def box23860_23_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram79_run0.bind (run row23860Orientation.signs 32 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420))).map Grid.toRows)
private def box23860_23_gram79_run32 : Option (Grid 12) := box23860_23_gram79_run32Rows.map Grid.ofRows
private theorem box23860_23_gram79_run32_eq : (box23860_23_gram79_run0.bind (run row23860Orientation.signs 32 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420)) = box23860_23_gram79_run32 := by decide +kernel

private def box23860_23_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram79_run32.bind (run row23860Orientation.signs 19 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0))).map Grid.toRows)
private def box23860_23_gram79_run64 : Option (Grid 12) := box23860_23_gram79_run64Rows.map Grid.ofRows
private theorem box23860_23_gram79_run64_eq : (box23860_23_gram79_run32.bind (run row23860Orientation.signs 19 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0)) = box23860_23_gram79_run64 := by decide +kernel

private theorem box23860_23_gram79_run : box23860_23_gram78_left.bind (run row23860Orientation.signs 83 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420a39580b482b382534253a5439543a243a0726042953194b064b0b960843071203210a39580b342538053a5439543a2436052b3514351b251b051405121505310) = box23860_23_gram79_run64 :=
  run_from_eq row23860Orientation.signs 32 51 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420a39580b482b382534253a5439543a243a0726042953194b064b0b960843071203210a39580b342538053a5439543a2436052b3514351b251b051405121505310 box23860_23_gram79_run0_eq (run_from_eq row23860Orientation.signs 32 19 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420 box23860_23_gram79_run32_eq (box23860_23_gram79_run64_eq))

def box23860_23_gram79 : Tree 12 := .close 83 0x76a464a3a693a6437432a3b963a943a9a3b873a5a895a875a5439543753285b17621a6b094a0ba408130a3b9a3b8a8957385a87580b498b3a543a043a072713285b1b960ba40634084308130a3b9a0b980b4a243a0726042843264b061b0b960ba4084307420a39580b482b382534253a5439543a243a0726042953194b064b0b960843071203210a39580b342538053a5439543a2436052b3514351b251b051405121505310
private theorem box23860_23_gram79_checked : box23860_23_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram78_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram79_run (by decide +kernel)

private def box23860_23_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram78_right.bind (run row23860Orientation.signs 32 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430a3b9a39580b442538153a543954385b194b064b0b960ba4032408430a395a09480b3425381538053a5439543a0436042b3514351b251b0514051953121505310))).map Grid.toRows)
private def box23860_23_gram80_run0 : Option (Grid 12) := box23860_23_gram80_run0Rows.map Grid.ofRows
private theorem box23860_23_gram80_run0_eq : (box23860_23_gram78_right.bind (run row23860Orientation.signs 32 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430a3b9a39580b442538153a543954385b194b064b0b960ba4032408430a395a09480b3425381538053a5439543a0436042b3514351b251b0514051953121505310)) = box23860_23_gram80_run0 := by decide +kernel

private def box23860_23_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram80_run0.bind (run row23860Orientation.signs 32 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430))).map Grid.toRows)
private def box23860_23_gram80_run32 : Option (Grid 12) := box23860_23_gram80_run32Rows.map Grid.ofRows
private theorem box23860_23_gram80_run32_eq : (box23860_23_gram80_run0.bind (run row23860Orientation.signs 32 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430)) = box23860_23_gram80_run32 := by decide +kernel

private def box23860_23_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram80_run32.bind (run row23860Orientation.signs 10 0x10b3b362324063a943a9a3b8a87585b4a5438432))).map Grid.toRows)
private def box23860_23_gram80_run64 : Option (Grid 12) := box23860_23_gram80_run64Rows.map Grid.ofRows
private theorem box23860_23_gram80_run64_eq : (box23860_23_gram80_run32.bind (run row23860Orientation.signs 10 0x10b3b362324063a943a9a3b8a87585b4a5438432)) = box23860_23_gram80_run64 := by decide +kernel

private theorem box23860_23_gram80_run : box23860_23_gram78_right.bind (run row23860Orientation.signs 74 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430a3b9a39580b442538153a543954385b194b064b0b960ba4032408430a395a09480b3425381538053a5439543a0436042b3514351b251b0514051953121505310) = box23860_23_gram80_run64 :=
  run_from_eq row23860Orientation.signs 32 42 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430a3b9a39580b442538153a543954385b194b064b0b960ba4032408430a395a09480b3425381538053a5439543a0436042b3514351b251b0514051953121505310 box23860_23_gram80_run0_eq (run_from_eq row23860Orientation.signs 32 10 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430 box23860_23_gram80_run32_eq (box23860_23_gram80_run64_eq))

def box23860_23_gram80 : Tree 12 := .close 74 0x10b3b362324063a943a9a3b8a87585b4a5438432a6b0ba4063408430a3b9a0b9a3b882a7a895a87598b382b34253a543a243a072b960ba40a3b8a087a895a395a87580b498b3a543a243a043604285b132408430a3b9a39580b442538153a543954385b194b064b0b960ba4032408430a395a09480b3425381538053a5439543a0436042b3514351b251b0514051953121505310
private theorem box23860_23_gram80_checked : box23860_23_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram78_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram80_run (by decide +kernel)

def box23860_23_gram78 : Tree 12 := .split 36 0xa372a0b194b07385a1b480b4a243a372a07270527532ba4032404253a243a372a0723240ba644253a243a043a372703243514051954194b064b091b0b96032407385425354b1b051 0 5 (192870064049099) box23860_23_gram79 box23860_23_gram80
private theorem box23860_23_gram78_checked : box23860_23_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram77_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram78_run box23860_23_gram78_left_eq box23860_23_gram78_right_eq box23860_23_gram79_checked box23860_23_gram80_checked

private def box23860_23_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram77_right.bind (run row23860Orientation.signs 32 0xa0b9ba40a072a243a394a0b194b0b960ba40a1b480b4a07260424253a243a3727032954194b0ba403240ba644253a243a043a372a07270324351405164b091b0b96032407385425354b1b051))).map Grid.toRows)
private def box23860_23_gram81_run0 : Option (Grid 12) := box23860_23_gram81_run0Rows.map Grid.ofRows
private theorem box23860_23_gram81_run0_eq : (box23860_23_gram77_right.bind (run row23860Orientation.signs 32 0xa0b9ba40a072a243a394a0b194b0b960ba40a1b480b4a07260424253a243a3727032954194b0ba403240ba644253a243a043a372a07270324351405164b091b0b96032407385425354b1b051)) = box23860_23_gram81_run0 := by decide +kernel

private def box23860_23_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram81_run0.bind (run row23860Orientation.signs 6 0xa0b9ba40a072a243a394a0b1))).map Grid.toRows)
private def box23860_23_gram81_run32 : Option (Grid 12) := box23860_23_gram81_run32Rows.map Grid.ofRows
private theorem box23860_23_gram81_run32_eq : (box23860_23_gram81_run0.bind (run row23860Orientation.signs 6 0xa0b9ba40a072a243a394a0b1)) = box23860_23_gram81_run32 := by decide +kernel

private theorem box23860_23_gram81_run : box23860_23_gram77_right.bind (run row23860Orientation.signs 38 0xa0b9ba40a072a243a394a0b194b0b960ba40a1b480b4a07260424253a243a3727032954194b0ba403240ba644253a243a043a372a07270324351405164b091b0b96032407385425354b1b051) = box23860_23_gram81_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0xa0b9ba40a072a243a394a0b194b0b960ba40a1b480b4a07260424253a243a3727032954194b0ba403240ba644253a243a043a372a07270324351405164b091b0b96032407385425354b1b051 box23860_23_gram81_run0_eq (box23860_23_gram81_run32_eq)

private def box23860_23_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram81_run32 0 0 0 5 (192870064049099) false).map Grid.toRows)
private def box23860_23_gram81_left : Option (Grid 12) := box23860_23_gram81_leftRows.map Grid.ofRows
private theorem box23860_23_gram81_left_eq : splitChild? row23860Orientation.signs box23860_23_gram81_run32 0 0 0 5 (192870064049099) false = box23860_23_gram81_left := by decide +kernel

private def box23860_23_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram81_run32 0 0 0 5 (192870064049099) true).map Grid.toRows)
private def box23860_23_gram81_right : Option (Grid 12) := box23860_23_gram81_rightRows.map Grid.ofRows
private theorem box23860_23_gram81_right_eq : splitChild? row23860Orientation.signs box23860_23_gram81_run32 0 0 0 5 (192870064049099) true = box23860_23_gram81_right := by decide +kernel

private def box23860_23_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram81_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87595a3a5437532ba40a3b9a3b8957697a5a8957385a87598b395b3a543a043a07275326541762161b0b960ba40a3b9a0b9a39573859543a243a07260427532713294b064b0b960ba4071203210a395738585b34253a5439543a2436052b35143514251b0514051325021505310))).map Grid.toRows)
private def box23860_23_gram82_run0 : Option (Grid 12) := box23860_23_gram82_run0Rows.map Grid.ofRows
private theorem box23860_23_gram82_run0_eq : (box23860_23_gram81_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87595a3a5437532ba40a3b9a3b8957697a5a8957385a87598b395b3a543a043a07275326541762161b0b960ba40a3b9a0b9a39573859543a243a07260427532713294b064b0b960ba4071203210a395738585b34253a5439543a2436052b35143514251b0514051325021505310)) = box23860_23_gram82_run0 := by decide +kernel

private def box23860_23_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram82_run0.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a87595a3a5437532ba40a3b9a3b8957697a5a8957385a87598b395b3a543a043a07275326541762161b0b960ba40))).map Grid.toRows)
private def box23860_23_gram82_run32 : Option (Grid 12) := box23860_23_gram82_run32Rows.map Grid.ofRows
private theorem box23860_23_gram82_run32_eq : (box23860_23_gram82_run0.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a87595a3a5437532ba40a3b9a3b8957697a5a8957385a87598b395b3a543a043a07275326541762161b0b960ba40)) = box23860_23_gram82_run32 := by decide +kernel

private theorem box23860_23_gram82_run : box23860_23_gram81_left.bind (run row23860Orientation.signs 58 0x43a9a3b8a895a87595a3a5437532ba40a3b9a3b8957697a5a8957385a87598b395b3a543a043a07275326541762161b0b960ba40a3b9a0b9a39573859543a243a07260427532713294b064b0b960ba4071203210a395738585b34253a5439543a2436052b35143514251b0514051325021505310) = box23860_23_gram82_run32 :=
  run_from_eq row23860Orientation.signs 32 26 0x43a9a3b8a895a87595a3a5437532ba40a3b9a3b8957697a5a8957385a87598b395b3a543a043a07275326541762161b0b960ba40a3b9a0b9a39573859543a243a07260427532713294b064b0b960ba4071203210a395738585b34253a5439543a2436052b35143514251b0514051325021505310 box23860_23_gram82_run0_eq (box23860_23_gram82_run32_eq)

def box23860_23_gram82 : Tree 12 := .close 58 0x43a9a3b8a895a87595a3a5437532ba40a3b9a3b8957697a5a8957385a87598b395b3a543a043a07275326541762161b0b960ba40a3b9a0b9a39573859543a243a07260427532713294b064b0b960ba4071203210a395738585b34253a5439543a2436052b35143514251b0514051325021505310
private theorem box23860_23_gram82_checked : box23860_23_gram82.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram81_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram82_run (by decide +kernel)

private def box23860_23_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram81_right.bind (run row23860Orientation.signs 32 0xa364a6936340a3b963a9a3b8a895a875a543954385b1a6b094b064b0b960ba408130a3b9a3b8a895a87585b480b498b38153a543a043a072604285b1ba4084308130a3b9a0b9a39580b48153a543a243a072b960ba4084303210a39585b380b342538053a5439543a243b3514351b05140519531215095405310))).map Grid.toRows)
private def box23860_23_gram83_run0 : Option (Grid 12) := box23860_23_gram83_run0Rows.map Grid.ofRows
private theorem box23860_23_gram83_run0_eq : (box23860_23_gram81_right.bind (run row23860Orientation.signs 32 0xa364a6936340a3b963a9a3b8a895a875a543954385b1a6b094b064b0b960ba408130a3b9a3b8a895a87585b480b498b38153a543a043a072604285b1ba4084308130a3b9a0b9a39580b48153a543a243a072b960ba4084303210a39585b380b342538053a5439543a243b3514351b05140519531215095405310)) = box23860_23_gram83_run0 := by decide +kernel

private def box23860_23_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram83_run0.bind (run row23860Orientation.signs 29 0xa364a6936340a3b963a9a3b8a895a875a543954385b1a6b094b064b0b960ba408130a3b9a3b8a895a87585b480b498b38153a543a043a0726042))).map Grid.toRows)
private def box23860_23_gram83_run32 : Option (Grid 12) := box23860_23_gram83_run32Rows.map Grid.ofRows
private theorem box23860_23_gram83_run32_eq : (box23860_23_gram83_run0.bind (run row23860Orientation.signs 29 0xa364a6936340a3b963a9a3b8a895a875a543954385b1a6b094b064b0b960ba408130a3b9a3b8a895a87585b480b498b38153a543a043a0726042)) = box23860_23_gram83_run32 := by decide +kernel

private theorem box23860_23_gram83_run : box23860_23_gram81_right.bind (run row23860Orientation.signs 61 0xa364a6936340a3b963a9a3b8a895a875a543954385b1a6b094b064b0b960ba408130a3b9a3b8a895a87585b480b498b38153a543a043a072604285b1ba4084308130a3b9a0b9a39580b48153a543a243a072b960ba4084303210a39585b380b342538053a5439543a243b3514351b05140519531215095405310) = box23860_23_gram83_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0xa364a6936340a3b963a9a3b8a895a875a543954385b1a6b094b064b0b960ba408130a3b9a3b8a895a87585b480b498b38153a543a043a072604285b1ba4084308130a3b9a0b9a39580b48153a543a243a072b960ba4084303210a39585b380b342538053a5439543a243b3514351b05140519531215095405310 box23860_23_gram83_run0_eq (box23860_23_gram83_run32_eq)

def box23860_23_gram83 : Tree 12 := .close 61 0xa364a6936340a3b963a9a3b8a895a875a543954385b1a6b094b064b0b960ba408130a3b9a3b8a895a87585b480b498b38153a543a043a072604285b1ba4084308130a3b9a0b9a39580b48153a543a243a072b960ba4084303210a39585b380b342538053a5439543a243b3514351b05140519531215095405310
private theorem box23860_23_gram83_checked : box23860_23_gram83.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram81_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram83_run (by decide +kernel)

def box23860_23_gram81 : Tree 12 := .split 38 0xa0b9ba40a072a243a394a0b194b0b960ba40a1b480b4a07260424253a243a3727032954194b0ba403240ba644253a243a043a372a07270324351405164b091b0b96032407385425354b1b051 0 5 (192870064049099) box23860_23_gram82 box23860_23_gram83
private theorem box23860_23_gram81_checked : box23860_23_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram77_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram81_run box23860_23_gram81_left_eq box23860_23_gram81_right_eq box23860_23_gram82_checked box23860_23_gram83_checked

def box23860_23_gram77 : Tree 12 := .split 7 0xa541a14360524351405165405310 1 11 (98071234689219) box23860_23_gram78 box23860_23_gram81
theorem box23860_23_gram77_checked : box23860_23_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram76_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram77_run box23860_23_gram77_left_eq box23860_23_gram77_right_eq box23860_23_gram78_checked box23860_23_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
