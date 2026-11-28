module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30316_11_start : Option (Grid 12) := box30316_11_startRows.map Grid.ofRows
private theorem box30316_11_start_eq : (some (angleStart row30316Pattern row30316Cuts (207851678114774, 208221114021707))) = box30316_11_start := by decide +kernel

private def box30316_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_start.bind (run row30316Orientation.signs 32 0xa972321021baa2b33210b1a2b2a1312061ba31ba21baa3b8a6b5ba65b265a265b1a4b194b1a291a2a97265bab4a8a9b5ba65b265a26565bab5a6a2b5b1a561a521a5ba65a26565a2))).map Grid.toRows)
private def box30316_11_gram0_run0 : Option (Grid 12) := box30316_11_gram0_run0Rows.map Grid.ofRows
private theorem box30316_11_gram0_run0_eq : (box30316_11_start.bind (run row30316Orientation.signs 32 0xa972321021baa2b33210b1a2b2a1312061ba31ba21baa3b8a6b5ba65b265a265b1a4b194b1a291a2a97265bab4a8a9b5ba65b265a26565bab5a6a2b5b1a561a521a5ba65a26565a2)) = box30316_11_gram0_run0 := by decide +kernel

private def box30316_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram0_run0.bind (run row30316Orientation.signs 4 0xa972321021baa2b3))).map Grid.toRows)
private def box30316_11_gram0_run32 : Option (Grid 12) := box30316_11_gram0_run32Rows.map Grid.ofRows
private theorem box30316_11_gram0_run32_eq : (box30316_11_gram0_run0.bind (run row30316Orientation.signs 4 0xa972321021baa2b3)) = box30316_11_gram0_run32 := by decide +kernel

private theorem box30316_11_gram0_run : box30316_11_start.bind (run row30316Orientation.signs 36 0xa972321021baa2b33210b1a2b2a1312061ba31ba21baa3b8a6b5ba65b265a265b1a4b194b1a291a2a97265bab4a8a9b5ba65b265a26565bab5a6a2b5b1a561a521a5ba65a26565a2) = box30316_11_gram0_run32 :=
  run_from_eq row30316Orientation.signs 32 4 0xa972321021baa2b33210b1a2b2a1312061ba31ba21baa3b8a6b5ba65b265a265b1a4b194b1a291a2a97265bab4a8a9b5ba65b265a26565bab5a6a2b5b1a561a521a5ba65a26565a2 box30316_11_gram0_run0_eq (box30316_11_gram0_run32_eq)

private def box30316_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_11_gram0_run32 0 0 9 10 (126136741919798) false).map Grid.toRows)
private def box30316_11_gram0_left : Option (Grid 12) := box30316_11_gram0_leftRows.map Grid.ofRows
private theorem box30316_11_gram0_left_eq : splitChild? row30316Orientation.signs box30316_11_gram0_run32 0 0 9 10 (126136741919798) false = box30316_11_gram0_left := by decide +kernel

private def box30316_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_11_gram0_run32 0 0 9 10 (126136741919798) true).map Grid.toRows)
private def box30316_11_gram0_right : Option (Grid 12) := box30316_11_gram0_rightRows.map Grid.ofRows
private theorem box30316_11_gram0_right_eq : splitChild? row30316Orientation.signs box30316_11_gram0_run32 0 0 9 10 (126136741919798) true = box30316_11_gram0_right := by decide +kernel

private def box30316_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram0_left.bind (run row30316Orientation.signs 32 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4a293a392a93260323120321065ba31ba21ba63a9b4a893a7a697b5a696a592a5ba65b265a265a293a392a9723120321065ba31ba21baa69796a592a5a293a392))).map Grid.toRows)
private def box30316_11_gram1_run0 : Option (Grid 12) := box30316_11_gram1_run0Rows.map Grid.ofRows
private theorem box30316_11_gram1_run0_eq : (box30316_11_gram0_left.bind (run row30316Orientation.signs 32 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4a293a392a93260323120321065ba31ba21ba63a9b4a893a7a697b5a696a592a5ba65b265a265a293a392a9723120321065ba31ba21baa69796a592a5a293a392)) = box30316_11_gram1_run0 := by decide +kernel

private def box30316_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram1_run0.bind (run row30316Orientation.signs 32 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4))).map Grid.toRows)
private def box30316_11_gram1_run32 : Option (Grid 12) := box30316_11_gram1_run32Rows.map Grid.ofRows
private theorem box30316_11_gram1_run32_eq : (box30316_11_gram1_run0.bind (run row30316Orientation.signs 32 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4)) = box30316_11_gram1_run32 := by decide +kernel

private def box30316_11_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram1_run32.bind (run row30316Orientation.signs 20 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a93221306120))).map Grid.toRows)
private def box30316_11_gram1_run64 : Option (Grid 12) := box30316_11_gram1_run64Rows.map Grid.ofRows
private theorem box30316_11_gram1_run64_eq : (box30316_11_gram1_run32.bind (run row30316Orientation.signs 20 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a93221306120)) = box30316_11_gram1_run64 := by decide +kernel

private theorem box30316_11_gram1_run : box30316_11_gram0_left.bind (run row30316Orientation.signs 84 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4a293a392a93260323120321065ba31ba21ba63a9b4a893a7a697b5a696a592a5ba65b265a265a293a392a9723120321065ba31ba21baa69796a592a5a293a392) = box30316_11_gram1_run64 :=
  run_from_eq row30316Orientation.signs 32 52 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4a293a392a93260323120321065ba31ba21ba63a9b4a893a7a697b5a696a592a5ba65b265a265a293a392a9723120321065ba31ba21baa69796a592a5a293a392 box30316_11_gram1_run0_eq (run_from_eq row30316Orientation.signs 32 20 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4 box30316_11_gram1_run32_eq (box30316_11_gram1_run64_eq))

def box30316_11_gram1 : Tree 12 := .close 84 0xb32121303120321031ba32a993a7a195ba65b265b165b1a492a3a29393a291a2a392a932213061203120321031ba21ba32a993a7a265a165b1a4a29393a2a392a932603261203120321065ba31ba21ba63a996a793a7a697b5a661b596a592a5ba65b265a265b1a4a293a392a93260323120321065ba31ba21ba63a9b4a893a7a697b5a696a592a5ba65b265a265a293a392a9723120321065ba31ba21baa69796a592a5a293a392
private theorem box30316_11_gram1_checked : box30316_11_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box30316_11_gram1_run (by decide +kernel)

private def box30316_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram0_right.bind (run row30316Orientation.signs 24 0x31ba21bab5a6a697a9b596a5a195b1a4a697b5a6a9b5a697b5a696a5a195a697a9b5b5a6a697a2b3729396bab4a991a4))).map Grid.toRows)
private def box30316_11_gram2_run0 : Option (Grid 12) := box30316_11_gram2_run0Rows.map Grid.ofRows
private theorem box30316_11_gram2_run0_eq : (box30316_11_gram0_right.bind (run row30316Orientation.signs 24 0x31ba21bab5a6a697a9b596a5a195b1a4a697b5a6a9b5a697b5a696a5a195a697a9b5b5a6a697a2b3729396bab4a991a4)) = box30316_11_gram2_run0 := by decide +kernel

private theorem box30316_11_gram2_run : box30316_11_gram0_right.bind (run row30316Orientation.signs 24 0x31ba21bab5a6a697a9b596a5a195b1a4a697b5a6a9b5a697b5a696a5a195a697a9b5b5a6a697a2b3729396bab4a991a4) = box30316_11_gram2_run0 :=
  box30316_11_gram2_run0_eq

private def box30316_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_11_gram2_run0 0 0 8 9 (73541822873294) false).map Grid.toRows)
private def box30316_11_gram2_left : Option (Grid 12) := box30316_11_gram2_leftRows.map Grid.ofRows
private theorem box30316_11_gram2_left_eq : splitChild? row30316Orientation.signs box30316_11_gram2_run0 0 0 8 9 (73541822873294) false = box30316_11_gram2_left := by decide +kernel

private def box30316_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_11_gram2_run0 0 0 8 9 (73541822873294) true).map Grid.toRows)
private def box30316_11_gram2_right : Option (Grid 12) := box30316_11_gram2_rightRows.map Grid.ofRows
private theorem box30316_11_gram2_right_eq : splitChild? row30316Orientation.signs box30316_11_gram2_run0 0 0 8 9 (73541822873294) true = box30316_11_gram2_right := by decide +kernel

private def box30316_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram2_left.bind (run row30316Orientation.signs 32 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062b032a03270326032b2a13120321064ba54ba63ba31ba21bab498a3984398a69761b596a5a195a9b498b4b1a4a2b33120321021bab498b265a2b3b2a131203210))).map Grid.toRows)
private def box30316_11_gram3_run0 : Option (Grid 12) := box30316_11_gram3_run0Rows.map Grid.ofRows
private theorem box30316_11_gram3_run0_eq : (box30316_11_gram2_left.bind (run row30316Orientation.signs 32 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062b032a03270326032b2a13120321064ba54ba63ba31ba21bab498a3984398a69761b596a5a195a9b498b4b1a4a2b33120321021bab498b265a2b3b2a131203210)) = box30316_11_gram3_run0 := by decide +kernel

private def box30316_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram3_run0.bind (run row30316Orientation.signs 32 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062))).map Grid.toRows)
private def box30316_11_gram3_run32 : Option (Grid 12) := box30316_11_gram3_run32Rows.map Grid.ofRows
private theorem box30316_11_gram3_run32_eq : (box30316_11_gram3_run0.bind (run row30316Orientation.signs 32 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062)) = box30316_11_gram3_run32 := by decide +kernel

private def box30316_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram3_run32.bind (run row30316Orientation.signs 32 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21ba))).map Grid.toRows)
private def box30316_11_gram3_run64 : Option (Grid 12) := box30316_11_gram3_run64Rows.map Grid.ofRows
private theorem box30316_11_gram3_run64_eq : (box30316_11_gram3_run32.bind (run row30316Orientation.signs 32 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21ba)) = box30316_11_gram3_run64 := by decide +kernel

private def box30316_11_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram3_run64.bind (run row30316Orientation.signs 3 0xa631a3b031b0))).map Grid.toRows)
private def box30316_11_gram3_run96 : Option (Grid 12) := box30316_11_gram3_run96Rows.map Grid.ofRows
private theorem box30316_11_gram3_run96_eq : (box30316_11_gram3_run64.bind (run row30316Orientation.signs 3 0xa631a3b031b0)) = box30316_11_gram3_run96 := by decide +kernel

private theorem box30316_11_gram3_run : box30316_11_gram2_left.bind (run row30316Orientation.signs 99 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062b032a03270326032b2a13120321064ba54ba63ba31ba21bab498a3984398a69761b596a5a195a9b498b4b1a4a2b33120321021bab498b265a2b3b2a131203210) = box30316_11_gram3_run96 :=
  run_from_eq row30316Orientation.signs 32 67 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062b032a03270326032b2a13120321064ba54ba63ba31ba21bab498a3984398a69761b596a5a195a9b498b4b1a4a2b33120321021bab498b265a2b3b2a131203210 box30316_11_gram3_run0_eq (run_from_eq row30316Orientation.signs 32 35 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062 box30316_11_gram3_run32_eq (run_from_eq row30316Orientation.signs 32 3 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21ba box30316_11_gram3_run64_eq (box30316_11_gram3_run96_eq)))

def box30316_11_gram3 : Tree 12 := .close 99 0xa631a3b031b061a0631063ba31bab39893a7a697b0a663b561b5a195a06598b460a49154a0b3b06253b1a0b150b1b2a1b0a140a154614031a021502121306120312031ba21bab498a195b165a9b498b4b1a4a2b3a0b3b062a062b032b2a160a121306120321053ba31ba21bab498a398a697b5a654a6a195a9b498b4b1a4a2b3a0b3a073b062b032a03270326032b2a13120321064ba54ba63ba31ba21bab498a3984398a69761b596a5a195a9b498b4b1a4a2b33120321021bab498b265a2b3b2a131203210
private theorem box30316_11_gram3_checked : box30316_11_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box30316_11_gram3_run (by decide +kernel)

private def box30316_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram2_right.bind (run row30316Orientation.signs 32 0xa63131b0631031bab0a663b561b5a195a0659154a0b350b1b0a160a15461a061a04150416120312021bab5a654a640a661b5b165b1a4a0b3a293a983a073b0626152b0326032b2a12130321064ba63ba53ba31ba21baa39893a7a69761b596a5a195b1a4a98364a13120))).map Grid.toRows)
private def box30316_11_gram4_run0 : Option (Grid 12) := box30316_11_gram4_run0Rows.map Grid.ofRows
private theorem box30316_11_gram4_run0_eq : (box30316_11_gram2_right.bind (run row30316Orientation.signs 32 0xa63131b0631031bab0a663b561b5a195a0659154a0b350b1b0a160a15461a061a04150416120312021bab5a654a640a661b5b165b1a4a0b3a293a983a073b0626152b0326032b2a12130321064ba63ba53ba31ba21baa39893a7a69761b596a5a195b1a4a98364a13120)) = box30316_11_gram4_run0 := by decide +kernel

private def box30316_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_11_gram4_run0.bind (run row30316Orientation.signs 21 0xa63131b0631031bab0a663b561b5a195a0659154a0b350b1b0a160a15461a061a04150416120312021ba))).map Grid.toRows)
private def box30316_11_gram4_run32 : Option (Grid 12) := box30316_11_gram4_run32Rows.map Grid.ofRows
private theorem box30316_11_gram4_run32_eq : (box30316_11_gram4_run0.bind (run row30316Orientation.signs 21 0xa63131b0631031bab0a663b561b5a195a0659154a0b350b1b0a160a15461a061a04150416120312021ba)) = box30316_11_gram4_run32 := by decide +kernel

private theorem box30316_11_gram4_run : box30316_11_gram2_right.bind (run row30316Orientation.signs 53 0xa63131b0631031bab0a663b561b5a195a0659154a0b350b1b0a160a15461a061a04150416120312021bab5a654a640a661b5b165b1a4a0b3a293a983a073b0626152b0326032b2a12130321064ba63ba53ba31ba21baa39893a7a69761b596a5a195b1a4a98364a13120) = box30316_11_gram4_run32 :=
  run_from_eq row30316Orientation.signs 32 21 0xa63131b0631031bab0a663b561b5a195a0659154a0b350b1b0a160a15461a061a04150416120312021bab5a654a640a661b5b165b1a4a0b3a293a983a073b0626152b0326032b2a12130321064ba63ba53ba31ba21baa39893a7a69761b596a5a195b1a4a98364a13120 box30316_11_gram4_run0_eq (box30316_11_gram4_run32_eq)

def box30316_11_gram4 : Tree 12 := .close 53 0xa63131b0631031bab0a663b561b5a195a0659154a0b350b1b0a160a15461a061a04150416120312021bab5a654a640a661b5b165b1a4a0b3a293a983a073b0626152b0326032b2a12130321064ba63ba53ba31ba21baa39893a7a69761b596a5a195b1a4a98364a13120
private theorem box30316_11_gram4_checked : box30316_11_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box30316_11_gram4_run (by decide +kernel)

def box30316_11_gram2 : Tree 12 := .split 24 0x31ba21bab5a6a697a9b596a5a195b1a4a697b5a6a9b5a697b5a696a5a195a697a9b5b5a6a697a2b3729396bab4a991a4 8 9 (73541822873294) box30316_11_gram3 box30316_11_gram4
private theorem box30316_11_gram2_checked : box30316_11_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_11_gram2_run box30316_11_gram2_left_eq box30316_11_gram2_right_eq box30316_11_gram3_checked box30316_11_gram4_checked

def box30316_11_gram0 : Tree 12 := .split 36 0xa972321021baa2b33210b1a2b2a1312061ba31ba21baa3b8a6b5ba65b265a265b1a4b194b1a291a2a97265bab4a8a9b5ba65b265a26565bab5a6a2b5b1a561a521a5ba65a26565a2 9 10 (126136741919798) box30316_11_gram1 box30316_11_gram2
private theorem box30316_11_gram0_checked : box30316_11_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_11_start = true :=
  Tree.checkToFrom_split_eq box30316_11_gram0_run box30316_11_gram0_left_eq box30316_11_gram0_right_eq box30316_11_gram1_checked box30316_11_gram2_checked

def box30316_11 : CoherenceTree 12 := .box box30316_11_gram0

theorem box30316_11_checked : box30316_11.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30316_11_gram0)
    box30316_11_start_eq box30316_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
