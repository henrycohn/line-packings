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
private def box23860_22_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram73_left.bind (run row23860Orientation.signs 2 0x845154b1))).map Grid.toRows)
private def box23860_22_gram74_run0 : Option (Grid 12) := box23860_22_gram74_run0Rows.map Grid.ofRows
private theorem box23860_22_gram74_run0_eq : (box23860_22_gram73_left.bind (run row23860Orientation.signs 2 0x845154b1)) = box23860_22_gram74_run0 := by decide +kernel

private theorem box23860_22_gram74_run : box23860_22_gram73_left.bind (run row23860Orientation.signs 2 0x845154b1) = box23860_22_gram74_run0 :=
  box23860_22_gram74_run0_eq

private def box23860_22_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram74_run0 0 0 0 5 (197798472811222) false).map Grid.toRows)
private def box23860_22_gram74_left : Option (Grid 12) := box23860_22_gram74_leftRows.map Grid.ofRows
private theorem box23860_22_gram74_left_eq : splitChild? row23860Orientation.signs box23860_22_gram74_run0 0 0 0 5 (197798472811222) false = box23860_22_gram74_left := by decide +kernel

private def box23860_22_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram74_run0 0 0 0 5 (197798472811222) true).map Grid.toRows)
private def box23860_22_gram74_right : Option (Grid 12) := box23860_22_gram74_rightRows.map Grid.ofRows
private theorem box23860_22_gram74_right_eq : splitChild? row23860Orientation.signs box23860_22_gram74_run0 0 0 0 5 (197798472811222) true = box23860_22_gram74_right := by decide +kernel

private def box23860_22_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram74_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310))).map Grid.toRows)
private def box23860_22_gram75_run0 : Option (Grid 12) := box23860_22_gram75_run0Rows.map Grid.ofRows
private theorem box23860_22_gram75_run0_eq : (box23860_22_gram74_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310)) = box23860_22_gram75_run0 := by decide +kernel

private theorem box23860_22_gram75_run : box23860_22_gram74_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310) = box23860_22_gram75_run0 :=
  box23860_22_gram75_run0_eq

private def box23860_22_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram75_run0 0 0 1 11 (97935705752454) false).map Grid.toRows)
private def box23860_22_gram75_left : Option (Grid 12) := box23860_22_gram75_leftRows.map Grid.ofRows
private theorem box23860_22_gram75_left_eq : splitChild? row23860Orientation.signs box23860_22_gram75_run0 0 0 1 11 (97935705752454) false = box23860_22_gram75_left := by decide +kernel

private def box23860_22_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram75_run0 0 0 1 11 (97935705752454) true).map Grid.toRows)
private def box23860_22_gram75_right : Option (Grid 12) := box23860_22_gram75_rightRows.map Grid.ofRows
private theorem box23860_22_gram75_right_eq : splitChild? row23860Orientation.signs box23860_22_gram75_run0 0 0 1 11 (97935705752454) true = box23860_22_gram75_right := by decide +kernel

private def box23860_22_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram75_left.bind (run row23860Orientation.signs 32 0xa072a0b1ba40a1b4a243a372a0727052ba4073854253a243a372a07275327032324080b4ba644253a243a043a3724351405194b064b091b0b96032407385425385b154b1b051))).map Grid.toRows)
private def box23860_22_gram76_run0 : Option (Grid 12) := box23860_22_gram76_run0Rows.map Grid.ofRows
private theorem box23860_22_gram76_run0_eq : (box23860_22_gram75_left.bind (run row23860Orientation.signs 32 0xa072a0b1ba40a1b4a243a372a0727052ba4073854253a243a372a07275327032324080b4ba644253a243a043a3724351405194b064b091b0b96032407385425385b154b1b051)) = box23860_22_gram76_run0 := by decide +kernel

private def box23860_22_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram76_run0.bind (run row23860Orientation.signs 3 0xa072a0b1ba40))).map Grid.toRows)
private def box23860_22_gram76_run32 : Option (Grid 12) := box23860_22_gram76_run32Rows.map Grid.ofRows
private theorem box23860_22_gram76_run32_eq : (box23860_22_gram76_run0.bind (run row23860Orientation.signs 3 0xa072a0b1ba40)) = box23860_22_gram76_run32 := by decide +kernel

private theorem box23860_22_gram76_run : box23860_22_gram75_left.bind (run row23860Orientation.signs 35 0xa072a0b1ba40a1b4a243a372a0727052ba4073854253a243a372a07275327032324080b4ba644253a243a043a3724351405194b064b091b0b96032407385425385b154b1b051) = box23860_22_gram76_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0xa072a0b1ba40a1b4a243a372a0727052ba4073854253a243a372a07275327032324080b4ba644253a243a043a3724351405194b064b091b0b96032407385425385b154b1b051 box23860_22_gram76_run0_eq (box23860_22_gram76_run32_eq)

private def box23860_22_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram76_run32 0 0 0 5 (192679511182713) false).map Grid.toRows)
private def box23860_22_gram76_left : Option (Grid 12) := box23860_22_gram76_leftRows.map Grid.ofRows
private theorem box23860_22_gram76_left_eq : splitChild? row23860Orientation.signs box23860_22_gram76_run32 0 0 0 5 (192679511182713) false = box23860_22_gram76_left := by decide +kernel

private def box23860_22_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram76_run32 0 0 0 5 (192679511182713) true).map Grid.toRows)
private def box23860_22_gram76_right : Option (Grid 12) := box23860_22_gram76_rightRows.map Grid.ofRows
private theorem box23860_22_gram76_right_eq : splitChild? row23860Orientation.signs box23860_22_gram76_run32 0 0 0 5 (192679511182713) true = box23860_22_gram76_right := by decide +kernel

private def box23860_22_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram76_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753285b194a0ba408130a3b8a087a895a3957385a87580b498b3a543a0437532843285b1b960ba4084308130a3b9a395738580b482534253a5439543a0726042753294b0b960ba4084303210a395738580b38053a5439543a2436052b3514351b0514051953121505310))).map Grid.toRows)
private def box23860_22_gram77_run0 : Option (Grid 12) := box23860_22_gram77_run0Rows.map Grid.ofRows
private theorem box23860_22_gram77_run0_eq : (box23860_22_gram76_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753285b194a0ba408130a3b8a087a895a3957385a87580b498b3a543a0437532843285b1b960ba4084308130a3b9a395738580b482534253a5439543a0726042753294b0b960ba4084303210a395738580b38053a5439543a2436052b3514351b0514051953121505310)) = box23860_22_gram77_run0 := by decide +kernel

private def box23860_22_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram77_run0.bind (run row23860Orientation.signs 27 0x43a9a3b8a895a875a5439543753285b194a0ba408130a3b8a087a895a3957385a87580b498b3a543a0437532843285b1b960ba408430))).map Grid.toRows)
private def box23860_22_gram77_run32 : Option (Grid 12) := box23860_22_gram77_run32Rows.map Grid.ofRows
private theorem box23860_22_gram77_run32_eq : (box23860_22_gram77_run0.bind (run row23860Orientation.signs 27 0x43a9a3b8a895a875a5439543753285b194a0ba408130a3b8a087a895a3957385a87580b498b3a543a0437532843285b1b960ba408430)) = box23860_22_gram77_run32 := by decide +kernel

private theorem box23860_22_gram77_run : box23860_22_gram76_left.bind (run row23860Orientation.signs 59 0x43a9a3b8a895a875a5439543753285b194a0ba408130a3b8a087a895a3957385a87580b498b3a543a0437532843285b1b960ba4084308130a3b9a395738580b482534253a5439543a0726042753294b0b960ba4084303210a395738580b38053a5439543a2436052b3514351b0514051953121505310) = box23860_22_gram77_run32 :=
  run_from_eq row23860Orientation.signs 32 27 0x43a9a3b8a895a875a5439543753285b194a0ba408130a3b8a087a895a3957385a87580b498b3a543a0437532843285b1b960ba4084308130a3b9a395738580b482534253a5439543a0726042753294b0b960ba4084303210a395738580b38053a5439543a2436052b3514351b0514051953121505310 box23860_22_gram77_run0_eq (box23860_22_gram77_run32_eq)

def box23860_22_gram77 : Tree 12 := .close 59 0x43a9a3b8a895a875a5439543753285b194a0ba408130a3b8a087a895a3957385a87580b498b3a543a0437532843285b1b960ba4084308130a3b9a395738580b482534253a5439543a0726042753294b0b960ba4084303210a395738580b38053a5439543a2436052b3514351b0514051953121505310
private theorem box23860_22_gram77_checked : box23860_22_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram76_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram77_run (by decide +kernel)

private def box23860_22_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram76_right.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9a39580b442538153a5439543a07285b194b064b0b960ba4084303210a395a09480b381538053a5439543a243a0436042b3514351b251b0514051953121505310))).map Grid.toRows)
private def box23860_22_gram78_run0 : Option (Grid 12) := box23860_22_gram78_run0Rows.map Grid.ofRows
private theorem box23860_22_gram78_run0_eq : (box23860_22_gram76_right.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9a39580b442538153a5439543a07285b194b064b0b960ba4084303210a395a09480b381538053a5439543a243a0436042b3514351b251b0514051953121505310)) = box23860_22_gram78_run0 := by decide +kernel

private def box23860_22_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram78_run0.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9))).map Grid.toRows)
private def box23860_22_gram78_run32 : Option (Grid 12) := box23860_22_gram78_run32Rows.map Grid.ofRows
private theorem box23860_22_gram78_run32_eq : (box23860_22_gram78_run0.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9)) = box23860_22_gram78_run32 := by decide +kernel

private def box23860_22_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram78_run32.bind (run row23860Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23860_22_gram78_run64 : Option (Grid 12) := box23860_22_gram78_run64Rows.map Grid.ofRows
private theorem box23860_22_gram78_run64_eq : (box23860_22_gram78_run32.bind (run row23860Orientation.signs 1 0xb031)) = box23860_22_gram78_run64 := by decide +kernel

private theorem box23860_22_gram78_run : box23860_22_gram76_right.bind (run row23860Orientation.signs 65 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9a39580b442538153a5439543a07285b194b064b0b960ba4084303210a395a09480b381538053a5439543a243a0436042b3514351b251b0514051953121505310) = box23860_22_gram78_run64 :=
  run_from_eq row23860Orientation.signs 32 33 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9a39580b442538153a5439543a07285b194b064b0b960ba4084303210a395a09480b381538053a5439543a243a0436042b3514351b251b0514051953121505310 box23860_22_gram78_run0_eq (run_from_eq row23860Orientation.signs 32 1 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9 box23860_22_gram78_run32_eq (box23860_22_gram78_run64_eq))

def box23860_22_gram78 : Tree 12 := .close 65 0xb031b36063a9a3b8a87585b4a54360428432a6b064b0ba408430a3b882a7a087a895a395a87580b498b382b34253a543a243a0436342604285b1ba4032408430a3b9a39580b442538153a5439543a07285b194b064b0b960ba4084303210a395a09480b381538053a5439543a243a0436042b3514351b251b0514051953121505310
private theorem box23860_22_gram78_checked : box23860_22_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram76_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram78_run (by decide +kernel)

def box23860_22_gram76 : Tree 12 := .split 35 0xa072a0b1ba40a1b4a243a372a0727052ba4073854253a243a372a07275327032324080b4ba644253a243a043a3724351405194b064b091b0b96032407385425385b154b1b051 0 5 (192679511182713) box23860_22_gram77 box23860_22_gram78
private theorem box23860_22_gram76_checked : box23860_22_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram75_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram76_run box23860_22_gram76_left_eq box23860_22_gram76_right_eq box23860_22_gram77_checked box23860_22_gram78_checked

private def box23860_22_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram75_right.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a0726342604294b064b0b960ba40a3944253a243a04260427032954194b03240a394ba644253a0434351405194b064b091b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_22_gram79_run0 : Option (Grid 12) := box23860_22_gram79_run0Rows.map Grid.ofRows
private theorem box23860_22_gram79_run0_eq : (box23860_22_gram75_right.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a0726342604294b064b0b960ba40a3944253a243a04260427032954194b03240a394ba644253a0434351405194b064b091b0b9603240b3107385425385b154b1b051)) = box23860_22_gram79_run0 := by decide +kernel

private def box23860_22_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram79_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a072))).map Grid.toRows)
private def box23860_22_gram79_run32 : Option (Grid 12) := box23860_22_gram79_run32Rows.map Grid.ofRows
private theorem box23860_22_gram79_run32_eq : (box23860_22_gram79_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a072)) = box23860_22_gram79_run32 := by decide +kernel

private def box23860_22_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram79_run32.bind (run row23860Orientation.signs 31 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396))).map Grid.toRows)
private def box23860_22_gram79_run64 : Option (Grid 12) := box23860_22_gram79_run64Rows.map Grid.ofRows
private theorem box23860_22_gram79_run64_eq : (box23860_22_gram79_run32.bind (run row23860Orientation.signs 31 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396)) = box23860_22_gram79_run64 := by decide +kernel

private theorem box23860_22_gram79_run : box23860_22_gram75_right.bind (run row23860Orientation.signs 95 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a0726342604294b064b0b960ba40a3944253a243a04260427032954194b03240a394ba644253a0434351405194b064b091b0b9603240b3107385425385b154b1b051) = box23860_22_gram79_run64 :=
  run_from_eq row23860Orientation.signs 32 63 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a0726342604294b064b0b960ba40a3944253a243a04260427032954194b03240a394ba644253a0434351405194b064b091b0b9603240b3107385425385b154b1b051 box23860_22_gram79_run0_eq (run_from_eq row23860Orientation.signs 32 31 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a072 box23860_22_gram79_run32_eq (box23860_22_gram79_run64_eq))

private def box23860_22_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram79_run64 0 0 0 5 (192679511182713) false).map Grid.toRows)
private def box23860_22_gram79_left : Option (Grid 12) := box23860_22_gram79_leftRows.map Grid.ofRows
private theorem box23860_22_gram79_left_eq : splitChild? row23860Orientation.signs box23860_22_gram79_run64 0 0 0 5 (192679511182713) false = box23860_22_gram79_left := by decide +kernel

private def box23860_22_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram79_run64 0 0 0 5 (192679511182713) true).map Grid.toRows)
private def box23860_22_gram79_right : Option (Grid 12) := box23860_22_gram79_rightRows.map Grid.ofRows
private theorem box23860_22_gram79_right_eq : splitChild? row23860Orientation.signs box23860_22_gram79_run64 0 0 0 5 (192679511182713) true = box23860_22_gram79_right := by decide +kernel

private def box23860_22_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram79_left.bind (run row23860Orientation.signs 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310))).map Grid.toRows)
private def box23860_22_gram80_run0 : Option (Grid 12) := box23860_22_gram80_run0Rows.map Grid.ofRows
private theorem box23860_22_gram80_run0_eq : (box23860_22_gram79_left.bind (run row23860Orientation.signs 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310)) = box23860_22_gram80_run0 := by decide +kernel

private theorem box23860_22_gram80_run : box23860_22_gram79_left.bind (run row23860Orientation.signs 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310) = box23860_22_gram80_run0 :=
  box23860_22_gram80_run0_eq

def box23860_22_gram80 : Tree 12 := .close 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310
private theorem box23860_22_gram80_checked : box23860_22_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram79_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram80_run (by decide +kernel)

private def box23860_22_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram79_right.bind (run row23860Orientation.signs 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310))).map Grid.toRows)
private def box23860_22_gram81_run0 : Option (Grid 12) := box23860_22_gram81_run0Rows.map Grid.ofRows
private theorem box23860_22_gram81_run0_eq : (box23860_22_gram79_right.bind (run row23860Orientation.signs 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310)) = box23860_22_gram81_run0 := by decide +kernel

private theorem box23860_22_gram81_run : box23860_22_gram79_right.bind (run row23860Orientation.signs 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310) = box23860_22_gram81_run0 :=
  box23860_22_gram81_run0_eq

def box23860_22_gram81 : Tree 12 := .close 14 0x43a9a3b8a895a87598b385b3a5439543b351435194b0b960ba405310
private theorem box23860_22_gram81_checked : box23860_22_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram79_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram81_run (by decide +kernel)

def box23860_22_gram79 : Tree 12 := .split 95 0xa3b9a0b9a3b8a895a87598b3a54395439043a072ba40b94094a0a3b9a3b8a875a543a243a043a072ba40a3b9a3b8a875a543a243a043a072ba40a3b9a396a243a072a690ba40a640a3964253a243a072a690a640a3406340a2403240a0b9a072a6b0ba40a0b94253a243a043a072a0b1b960ba403240a1b4a394a243a0726342604294b064b0b960ba40a3944253a243a04260427032954194b03240a394ba644253a0434351405194b064b091b0b9603240b3107385425385b154b1b051 0 5 (192679511182713) box23860_22_gram80 box23860_22_gram81
private theorem box23860_22_gram79_checked : box23860_22_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram75_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram79_run box23860_22_gram79_left_eq box23860_22_gram79_right_eq box23860_22_gram80_checked box23860_22_gram81_checked

def box23860_22_gram75 : Tree 12 := .split 8 0xa541a143605243514051654095305310 1 11 (97935705752454) box23860_22_gram76 box23860_22_gram79
private theorem box23860_22_gram75_checked : box23860_22_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram74_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram75_run box23860_22_gram75_left_eq box23860_22_gram75_right_eq box23860_22_gram76_checked box23860_22_gram79_checked

private def box23860_22_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram74_right.bind (run row23860Orientation.signs 6 0xa541a1434351405195305310))).map Grid.toRows)
private def box23860_22_gram82_run0 : Option (Grid 12) := box23860_22_gram82_run0Rows.map Grid.ofRows
private theorem box23860_22_gram82_run0_eq : (box23860_22_gram74_right.bind (run row23860Orientation.signs 6 0xa541a1434351405195305310)) = box23860_22_gram82_run0 := by decide +kernel

private theorem box23860_22_gram82_run : box23860_22_gram74_right.bind (run row23860Orientation.signs 6 0xa541a1434351405195305310) = box23860_22_gram82_run0 :=
  box23860_22_gram82_run0_eq

private def box23860_22_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram82_run0 0 0 1 11 (97935705752454) false).map Grid.toRows)
private def box23860_22_gram82_left : Option (Grid 12) := box23860_22_gram82_leftRows.map Grid.ofRows
private theorem box23860_22_gram82_left_eq : splitChild? row23860Orientation.signs box23860_22_gram82_run0 0 0 1 11 (97935705752454) false = box23860_22_gram82_left := by decide +kernel

private def box23860_22_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram82_run0 0 0 1 11 (97935705752454) true).map Grid.toRows)
private def box23860_22_gram82_right : Option (Grid 12) := box23860_22_gram82_rightRows.map Grid.ofRows
private theorem box23860_22_gram82_right_eq : splitChild? row23860Orientation.signs box23860_22_gram82_run0 0 0 1 11 (97935705752454) true = box23860_22_gram82_right := by decide +kernel

private def box23860_22_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram82_left.bind (run row23860Orientation.signs 32 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a543954385b194b064b0b9603240a395a5439543a372604273854253a243a372753294b0b96032407385ba644253a243a372604275324351405132407385425354b1b051))).map Grid.toRows)
private def box23860_22_gram83_run0 : Option (Grid 12) := box23860_22_gram83_run0Rows.map Grid.ofRows
private theorem box23860_22_gram83_run0_eq : (box23860_22_gram82_left.bind (run row23860Orientation.signs 32 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a543954385b194b064b0b9603240a395a5439543a372604273854253a243a372753294b0b96032407385ba644253a243a372604275324351405132407385425354b1b051)) = box23860_22_gram83_run0 := by decide +kernel

private def box23860_22_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram83_run0.bind (run row23860Orientation.signs 32 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a5439543))).map Grid.toRows)
private def box23860_22_gram83_run32 : Option (Grid 12) := box23860_22_gram83_run32Rows.map Grid.ofRows
private theorem box23860_22_gram83_run32_eq : (box23860_22_gram83_run0.bind (run row23860Orientation.signs 32 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a5439543)) = box23860_22_gram83_run32 := by decide +kernel

private def box23860_22_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram83_run32.bind (run row23860Orientation.signs 24 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b0))).map Grid.toRows)
private def box23860_22_gram83_run64 : Option (Grid 12) := box23860_22_gram83_run64Rows.map Grid.ofRows
private theorem box23860_22_gram83_run64_eq : (box23860_22_gram83_run32.bind (run row23860Orientation.signs 24 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b0)) = box23860_22_gram83_run64 := by decide +kernel

private theorem box23860_22_gram83_run : box23860_22_gram82_left.bind (run row23860Orientation.signs 88 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a543954385b194b064b0b9603240a395a5439543a372604273854253a243a372753294b0b96032407385ba644253a243a372604275324351405132407385425354b1b051) = box23860_22_gram83_run64 :=
  run_from_eq row23860Orientation.signs 32 56 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a543954385b194b064b0b9603240a395a5439543a372604273854253a243a372753294b0b96032407385ba644253a243a372604275324351405132407385425354b1b051 box23860_22_gram83_run0_eq (run_from_eq row23860Orientation.signs 32 24 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a5439543 box23860_22_gram83_run32_eq (box23860_22_gram83_run64_eq))

private def box23860_22_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram83_run64 0 0 0 5 (202917434439731) false).map Grid.toRows)
private def box23860_22_gram83_left : Option (Grid 12) := box23860_22_gram83_leftRows.map Grid.ofRows
private theorem box23860_22_gram83_left_eq : splitChild? row23860Orientation.signs box23860_22_gram83_run64 0 0 0 5 (202917434439731) false = box23860_22_gram83_left := by decide +kernel

private def box23860_22_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram83_run64 0 0 0 5 (202917434439731) true).map Grid.toRows)
private def box23860_22_gram83_right : Option (Grid 12) := box23860_22_gram83_rightRows.map Grid.ofRows
private theorem box23860_22_gram83_right_eq : splitChild? row23860Orientation.signs box23860_22_gram83_run64 0 0 0 5 (202917434439731) true = box23860_22_gram83_right := by decide +kernel

private def box23860_22_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram83_left.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9a0b980b4425381539043a072604285b194b064b0b960ba4032408430a0b980b4425381538053a2439043a07260528432b3514351b05140519531ba4065405310))).map Grid.toRows)
private def box23860_22_gram84_run0 : Option (Grid 12) := box23860_22_gram84_run0Rows.map Grid.ofRows
private theorem box23860_22_gram84_run0_eq : (box23860_22_gram83_left.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9a0b980b4425381539043a072604285b194b064b0b960ba4032408430a0b980b4425381538053a2439043a07260528432b3514351b05140519531ba4065405310)) = box23860_22_gram84_run0 := by decide +kernel

private def box23860_22_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram84_run0.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9))).map Grid.toRows)
private def box23860_22_gram84_run32 : Option (Grid 12) := box23860_22_gram84_run32Rows.map Grid.ofRows
private theorem box23860_22_gram84_run32_eq : (box23860_22_gram84_run0.bind (run row23860Orientation.signs 32 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9)) = box23860_22_gram84_run32 := by decide +kernel

private def box23860_22_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram84_run32.bind (run row23860Orientation.signs 18 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a543954375328432))).map Grid.toRows)
private def box23860_22_gram84_run64 : Option (Grid 12) := box23860_22_gram84_run64Rows.map Grid.ofRows
private theorem box23860_22_gram84_run64_eq : (box23860_22_gram84_run32.bind (run row23860Orientation.signs 18 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a543954375328432)) = box23860_22_gram84_run64 := by decide +kernel

private theorem box23860_22_gram84_run : box23860_22_gram83_left.bind (run row23860Orientation.signs 82 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9a0b980b4425381539043a072604285b194b064b0b960ba4032408430a0b980b4425381538053a2439043a07260528432b3514351b05140519531ba4065405310) = box23860_22_gram84_run64 :=
  run_from_eq row23860Orientation.signs 32 50 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9a0b980b4425381539043a072604285b194b064b0b960ba4032408430a0b980b4425381538053a2439043a07260528432b3514351b05140519531ba4065405310 box23860_22_gram84_run0_eq (run_from_eq row23860Orientation.signs 32 18 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9 box23860_22_gram84_run32_eq (box23860_22_gram84_run64_eq))

def box23860_22_gram84 : Tree 12 := .close 82 0xa59895a7a587958798a597a5a8959785a875987585b498b395a3b983a54395437532843294b0b96032408430a3b943a9a3b882a798a597a573a5a895a395a87580b498b382534253a5439543a24390436042753285b194b064b0b960ba4032408430a3b9a0b980b4425381539043a072604285b194b064b0b960ba4032408430a0b980b4425381538053a2439043a07260528432b3514351b05140519531ba4065405310
private theorem box23860_22_gram84_checked : box23860_22_gram84.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram83_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram84_run (by decide +kernel)

private def box23860_22_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram83_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54385b194b0b960ba40a3b8a087a895a395a87580b498b395b38153a543a0439043604285b194b064b0b960a3b9a39595b34253815380538432b3514351b051ba405310))).map Grid.toRows)
private def box23860_22_gram85_run0 : Option (Grid 12) := box23860_22_gram85_run0Rows.map Grid.ofRows
private theorem box23860_22_gram85_run0_eq : (box23860_22_gram83_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54385b194b0b960ba40a3b8a087a895a395a87580b498b395b38153a543a0439043604285b194b064b0b960a3b9a39595b34253815380538432b3514351b051ba405310)) = box23860_22_gram85_run0 := by decide +kernel

private def box23860_22_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram85_run0.bind (run row23860Orientation.signs 5 0x43a9a3b8a875a54385b1))).map Grid.toRows)
private def box23860_22_gram85_run32 : Option (Grid 12) := box23860_22_gram85_run32Rows.map Grid.ofRows
private theorem box23860_22_gram85_run32_eq : (box23860_22_gram85_run0.bind (run row23860Orientation.signs 5 0x43a9a3b8a875a54385b1)) = box23860_22_gram85_run32 := by decide +kernel

private theorem box23860_22_gram85_run : box23860_22_gram83_right.bind (run row23860Orientation.signs 37 0x43a9a3b8a875a54385b194b0b960ba40a3b8a087a895a395a87580b498b395b38153a543a0439043604285b194b064b0b960a3b9a39595b34253815380538432b3514351b051ba405310) = box23860_22_gram85_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0x43a9a3b8a875a54385b194b0b960ba40a3b8a087a895a395a87580b498b395b38153a543a0439043604285b194b064b0b960a3b9a39595b34253815380538432b3514351b051ba405310 box23860_22_gram85_run0_eq (box23860_22_gram85_run32_eq)

def box23860_22_gram85 : Tree 12 := .close 37 0x43a9a3b8a875a54385b194b0b960ba40a3b8a087a895a395a87580b498b395b38153a543a0439043604285b194b064b0b960a3b9a39595b34253815380538432b3514351b051ba405310
private theorem box23860_22_gram85_checked : box23860_22_gram85.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram83_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram85_run (by decide +kernel)

def box23860_22_gram83 : Tree 12 := .split 88 0xa0b9a395a543a243a072ba40a0b9a395a5439543a243a07294b0b960ba40a395a5439543a243a072604285b194b064b091b0b960a3958153a543a243a043a0726042703285b1a3958153a543a243a395a543954385b194b064b0b9603240a395a5436042a395825342538153a543954385b194b064b0b9603240a395a5439543a372604273854253a243a372753294b0b96032407385ba644253a243a372604275324351405132407385425354b1b051 0 5 (202917434439731) box23860_22_gram84 box23860_22_gram85
private theorem box23860_22_gram83_checked : box23860_22_gram83.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram82_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram83_run box23860_22_gram83_left_eq box23860_22_gram83_right_eq box23860_22_gram84_checked box23860_22_gram85_checked

private def box23860_22_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram82_right.bind (run row23860Orientation.signs 32 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395a543a043a072a395a5439543a243a37260427032324073854253a243a372753285b194b032404253a243a37243514051b96032407385425384b154b1b351b051))).map Grid.toRows)
private def box23860_22_gram86_run0 : Option (Grid 12) := box23860_22_gram86_run0Rows.map Grid.ofRows
private theorem box23860_22_gram86_run0_eq : (box23860_22_gram82_right.bind (run row23860Orientation.signs 32 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395a543a043a072a395a5439543a243a37260427032324073854253a243a372753285b194b032404253a243a37243514051b96032407385425384b154b1b351b051)) = box23860_22_gram86_run0 := by decide +kernel

private def box23860_22_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram86_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395))).map Grid.toRows)
private def box23860_22_gram86_run32 : Option (Grid 12) := box23860_22_gram86_run32Rows.map Grid.ofRows
private theorem box23860_22_gram86_run32_eq : (box23860_22_gram86_run0.bind (run row23860Orientation.signs 32 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395)) = box23860_22_gram86_run32 := by decide +kernel

private def box23860_22_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram86_run32.bind (run row23860Orientation.signs 24 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9))).map Grid.toRows)
private def box23860_22_gram86_run64 : Option (Grid 12) := box23860_22_gram86_run64Rows.map Grid.ofRows
private theorem box23860_22_gram86_run64_eq : (box23860_22_gram86_run32.bind (run row23860Orientation.signs 24 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9)) = box23860_22_gram86_run64 := by decide +kernel

private theorem box23860_22_gram86_run : box23860_22_gram82_right.bind (run row23860Orientation.signs 88 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395a543a043a072a395a5439543a243a37260427032324073854253a243a372753285b194b032404253a243a37243514051b96032407385425384b154b1b351b051) = box23860_22_gram86_run64 :=
  run_from_eq row23860Orientation.signs 32 56 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395a543a043a072a395a5439543a243a37260427032324073854253a243a372753285b194b032404253a243a37243514051b96032407385425384b154b1b351b051 box23860_22_gram86_run0_eq (run_from_eq row23860Orientation.signs 32 24 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395 box23860_22_gram86_run32_eq (box23860_22_gram86_run64_eq))

private def box23860_22_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram86_run64 0 0 0 5 (202917434439731) false).map Grid.toRows)
private def box23860_22_gram86_left : Option (Grid 12) := box23860_22_gram86_leftRows.map Grid.ofRows
private theorem box23860_22_gram86_left_eq : splitChild? row23860Orientation.signs box23860_22_gram86_run64 0 0 0 5 (202917434439731) false = box23860_22_gram86_left := by decide +kernel

private def box23860_22_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_22_gram86_run64 0 0 0 5 (202917434439731) true).map Grid.toRows)
private def box23860_22_gram86_right : Option (Grid 12) := box23860_22_gram86_rightRows.map Grid.ofRows
private theorem box23860_22_gram86_right_eq : splitChild? row23860Orientation.signs box23860_22_gram86_run64 0 0 0 5 (202917434439731) true = box23860_22_gram86_right := by decide +kernel

private def box23860_22_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram86_left.bind (run row23860Orientation.signs 31 0x63a9a3b8a87585b4a543a6b0ba4063408430a3b9a3b8a895a87580b498b385b38053a5439543a043a07260528432b3514351b05140519531ba4065405310))).map Grid.toRows)
private def box23860_22_gram87_run0 : Option (Grid 12) := box23860_22_gram87_run0Rows.map Grid.ofRows
private theorem box23860_22_gram87_run0_eq : (box23860_22_gram86_left.bind (run row23860Orientation.signs 31 0x63a9a3b8a87585b4a543a6b0ba4063408430a3b9a3b8a895a87580b498b385b38053a5439543a043a07260528432b3514351b05140519531ba4065405310)) = box23860_22_gram87_run0 := by decide +kernel

private theorem box23860_22_gram87_run : box23860_22_gram86_left.bind (run row23860Orientation.signs 31 0x63a9a3b8a87585b4a543a6b0ba4063408430a3b9a3b8a895a87580b498b385b38053a5439543a043a07260528432b3514351b05140519531ba4065405310) = box23860_22_gram87_run0 :=
  box23860_22_gram87_run0_eq

def box23860_22_gram87 : Tree 12 := .close 31 0x63a9a3b8a87585b4a543a6b0ba4063408430a3b9a3b8a895a87580b498b385b38053a5439543a043a07260528432b3514351b05140519531ba4065405310
private theorem box23860_22_gram87_checked : box23860_22_gram87.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram86_left = true :=
  Tree.checkToFrom_close_eq box23860_22_gram87_run (by decide +kernel)

private def box23860_22_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_22_gram86_right.bind (run row23860Orientation.signs 18 0xa364a69364b0634063a9a3b8a895a87598b395b385b3a543b3514351b0519531a6405310))).map Grid.toRows)
private def box23860_22_gram88_run0 : Option (Grid 12) := box23860_22_gram88_run0Rows.map Grid.ofRows
private theorem box23860_22_gram88_run0_eq : (box23860_22_gram86_right.bind (run row23860Orientation.signs 18 0xa364a69364b0634063a9a3b8a895a87598b395b385b3a543b3514351b0519531a6405310)) = box23860_22_gram88_run0 := by decide +kernel

private theorem box23860_22_gram88_run : box23860_22_gram86_right.bind (run row23860Orientation.signs 18 0xa364a69364b0634063a9a3b8a895a87598b395b385b3a543b3514351b0519531a6405310) = box23860_22_gram88_run0 :=
  box23860_22_gram88_run0_eq

def box23860_22_gram88 : Tree 12 := .close 18 0xa364a69364b0634063a9a3b8a895a87598b395b385b3a543b3514351b0519531a6405310
private theorem box23860_22_gram88_checked : box23860_22_gram88.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram86_right = true :=
  Tree.checkToFrom_close_eq box23860_22_gram88_run (by decide +kernel)

def box23860_22_gram86 : Tree 12 := .split 88 0xa3b9a3b8a875a543a243a043a072ba40a3b9a0b9a395a543a243a072ba40a0b9a395a543a243a07285b1ba408430a0b9a39580b48153a543a243a07285b1ba408430a0b9a39580b48153a543a243a0726042a395a543954394b064b091b0b960ba40a395a09482534253a543a243a395a543a043a072a395a5439543a243a37260427032324073854253a243a372753285b194b032404253a243a37243514051b96032407385425384b154b1b351b051 0 5 (202917434439731) box23860_22_gram87 box23860_22_gram88
private theorem box23860_22_gram86_checked : box23860_22_gram86.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram82_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram86_run box23860_22_gram86_left_eq box23860_22_gram86_right_eq box23860_22_gram87_checked box23860_22_gram88_checked

def box23860_22_gram82 : Tree 12 := .split 6 0xa541a1434351405195305310 1 11 (97935705752454) box23860_22_gram83 box23860_22_gram86
private theorem box23860_22_gram82_checked : box23860_22_gram82.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram74_right = true :=
  Tree.checkToFrom_split_eq box23860_22_gram82_run box23860_22_gram82_left_eq box23860_22_gram82_right_eq box23860_22_gram83_checked box23860_22_gram86_checked

def box23860_22_gram74 : Tree 12 := .split 2 0x845154b1 0 5 (197798472811222) box23860_22_gram75 box23860_22_gram82
theorem box23860_22_gram74_checked : box23860_22_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_22_gram73_left = true :=
  Tree.checkToFrom_split_eq box23860_22_gram74_run box23860_22_gram74_left_eq box23860_22_gram74_right_eq box23860_22_gram75_checked box23860_22_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
