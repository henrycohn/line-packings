module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram80_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_14_gram98_run0 : Option (Grid 12) := box5620_14_gram98_run0Rows.map Grid.ofRows
private theorem box5620_14_gram98_run0_eq : (box5620_14_gram80_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_14_gram98_run0 := by decide +kernel

private theorem box5620_14_gram98_run : box5620_14_gram80_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_14_gram98_run0 :=
  box5620_14_gram98_run0_eq

private def box5620_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram98_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram98_left : Option (Grid 12) := box5620_14_gram98_leftRows.map Grid.ofRows
private theorem box5620_14_gram98_left_eq : splitChild? row5620Orientation.signs box5620_14_gram98_run0 0 0 3 9 (-149939572190111) false = box5620_14_gram98_left := by decide +kernel

private def box5620_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram98_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram98_right : Option (Grid 12) := box5620_14_gram98_rightRows.map Grid.ofRows
private theorem box5620_14_gram98_right_eq : splitChild? row5620Orientation.signs box5620_14_gram98_run0 0 0 3 9 (-149939572190111) true = box5620_14_gram98_right := by decide +kernel

private def box5620_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram98_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_14_gram99_run0 : Option (Grid 12) := box5620_14_gram99_run0Rows.map Grid.ofRows
private theorem box5620_14_gram99_run0_eq : (box5620_14_gram98_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_14_gram99_run0 := by decide +kernel

private theorem box5620_14_gram99_run : box5620_14_gram98_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_14_gram99_run0 :=
  box5620_14_gram99_run0_eq

def box5620_14_gram99 : Tree 12 := .close 1 0x9031
private theorem box5620_14_gram99_checked : box5620_14_gram99.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram99_run (by decide +kernel)

private def box5620_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram98_right.bind (run row5620Orientation.signs 8 0x803132102130321021303210a873a173716342902130a397329676939063))).map Grid.toRows)
private def box5620_14_gram100_run0 : Option (Grid 12) := box5620_14_gram100_run0Rows.map Grid.ofRows
private theorem box5620_14_gram100_run0_eq : (box5620_14_gram98_right.bind (run row5620Orientation.signs 8 0x803132102130321021303210a873a173716342902130a397329676939063)) = box5620_14_gram100_run0 := by decide +kernel

private def box5620_14_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram100_run0.bind (run row5620Orientation.signs 7 0x803132102130321021303210a873))).map Grid.toRows)
private def box5620_14_gram100_run8 : Option (Grid 12) := box5620_14_gram100_run8Rows.map Grid.ofRows
private theorem box5620_14_gram100_run8_eq : (box5620_14_gram100_run0.bind (run row5620Orientation.signs 7 0x803132102130321021303210a873)) = box5620_14_gram100_run8 := by decide +kernel

private theorem box5620_14_gram100_run : box5620_14_gram98_right.bind (run row5620Orientation.signs 15 0x803132102130321021303210a873a173716342902130a397329676939063) = box5620_14_gram100_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x803132102130321021303210a873a173716342902130a397329676939063 box5620_14_gram100_run0_eq (box5620_14_gram100_run8_eq)

private def box5620_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram100_run8 0 0 7 9 (-130338333218346) false).map Grid.toRows)
private def box5620_14_gram100_left : Option (Grid 12) := box5620_14_gram100_leftRows.map Grid.ofRows
private theorem box5620_14_gram100_left_eq : splitChild? row5620Orientation.signs box5620_14_gram100_run8 0 0 7 9 (-130338333218346) false = box5620_14_gram100_left := by decide +kernel

private def box5620_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram100_run8 0 0 7 9 (-130338333218346) true).map Grid.toRows)
private def box5620_14_gram100_right : Option (Grid 12) := box5620_14_gram100_rightRows.map Grid.ofRows
private theorem box5620_14_gram100_right_eq : splitChild? row5620Orientation.signs box5620_14_gram100_run8 0 0 7 9 (-130338333218346) true = box5620_14_gram100_right := by decide +kernel

private def box5620_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram100_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693))).map Grid.toRows)
private def box5620_14_gram101_run0 : Option (Grid 12) := box5620_14_gram101_run0Rows.map Grid.ofRows
private theorem box5620_14_gram101_run0_eq : (box5620_14_gram100_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693)) = box5620_14_gram101_run0 := by decide +kernel

private theorem box5620_14_gram101_run : box5620_14_gram100_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693) = box5620_14_gram101_run0 :=
  box5620_14_gram101_run0_eq

private def box5620_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram101_run0 0 0 1 9 (58962108073530) false).map Grid.toRows)
private def box5620_14_gram101_left : Option (Grid 12) := box5620_14_gram101_leftRows.map Grid.ofRows
private theorem box5620_14_gram101_left_eq : splitChild? row5620Orientation.signs box5620_14_gram101_run0 0 0 1 9 (58962108073530) false = box5620_14_gram101_left := by decide +kernel

private def box5620_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram101_run0 0 0 1 9 (58962108073530) true).map Grid.toRows)
private def box5620_14_gram101_right : Option (Grid 12) := box5620_14_gram101_rightRows.map Grid.ofRows
private theorem box5620_14_gram101_right_eq : splitChild? row5620Orientation.signs box5620_14_gram101_run0 0 0 1 9 (58962108073530) true = box5620_14_gram101_right := by decide +kernel

private def box5620_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram101_left.bind (run row5620Orientation.signs 8 0xa29595a2a291a29595a2a132a291a29595a2a132a291a29595a2a132))).map Grid.toRows)
private def box5620_14_gram102_run0 : Option (Grid 12) := box5620_14_gram102_run0Rows.map Grid.ofRows
private theorem box5620_14_gram102_run0_eq : (box5620_14_gram101_left.bind (run row5620Orientation.signs 8 0xa29595a2a291a29595a2a132a291a29595a2a132a291a29595a2a132)) = box5620_14_gram102_run0 := by decide +kernel

private def box5620_14_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram102_run0.bind (run row5620Orientation.signs 6 0xa29595a2a291a29595a2a132))).map Grid.toRows)
private def box5620_14_gram102_run8 : Option (Grid 12) := box5620_14_gram102_run8Rows.map Grid.ofRows
private theorem box5620_14_gram102_run8_eq : (box5620_14_gram102_run0.bind (run row5620Orientation.signs 6 0xa29595a2a291a29595a2a132)) = box5620_14_gram102_run8 := by decide +kernel

private theorem box5620_14_gram102_run : box5620_14_gram101_left.bind (run row5620Orientation.signs 14 0xa29595a2a291a29595a2a132a291a29595a2a132a291a29595a2a132) = box5620_14_gram102_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0xa29595a2a291a29595a2a132a291a29595a2a132a291a29595a2a132 box5620_14_gram102_run0_eq (box5620_14_gram102_run8_eq)

private def box5620_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram102_run8 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram102_left : Option (Grid 12) := box5620_14_gram102_leftRows.map Grid.ofRows
private theorem box5620_14_gram102_left_eq : splitChild? row5620Orientation.signs box5620_14_gram102_run8 0 0 3 9 (-140041263931378) false = box5620_14_gram102_left := by decide +kernel

private def box5620_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram102_run8 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram102_right : Option (Grid 12) := box5620_14_gram102_rightRows.map Grid.ofRows
private theorem box5620_14_gram102_right_eq : splitChild? row5620Orientation.signs box5620_14_gram102_run8 0 0 3 9 (-140041263931378) true = box5620_14_gram102_right := by decide +kernel

private def box5620_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram102_left.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a3978396819476937293a193609390639843439140919031))).map Grid.toRows)
private def box5620_14_gram103_run0 : Option (Grid 12) := box5620_14_gram103_run0Rows.map Grid.ofRows
private theorem box5620_14_gram103_run0_eq : (box5620_14_gram102_left.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a3978396819476937293a193609390639843439140919031)) = box5620_14_gram103_run0 := by decide +kernel

private def box5620_14_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram103_run0.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a397839681947693))).map Grid.toRows)
private def box5620_14_gram103_run8 : Option (Grid 12) := box5620_14_gram103_run8Rows.map Grid.ofRows
private theorem box5620_14_gram103_run8_eq : (box5620_14_gram103_run0.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a397839681947693)) = box5620_14_gram103_run8 := by decide +kernel

private def box5620_14_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram103_run8.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a29182914291))).map Grid.toRows)
private def box5620_14_gram103_run16 : Option (Grid 12) := box5620_14_gram103_run16Rows.map Grid.ofRows
private theorem box5620_14_gram103_run16_eq : (box5620_14_gram103_run8.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a29182914291)) = box5620_14_gram103_run16 := by decide +kernel

private def box5620_14_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram103_run16.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a063))).map Grid.toRows)
private def box5620_14_gram103_run24 : Option (Grid 12) := box5620_14_gram103_run24Rows.map Grid.ofRows
private theorem box5620_14_gram103_run24_eq : (box5620_14_gram103_run16.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a063)) = box5620_14_gram103_run24 := by decide +kernel

private def box5620_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram103_run24.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841))).map Grid.toRows)
private def box5620_14_gram103_run32 : Option (Grid 12) := box5620_14_gram103_run32Rows.map Grid.ofRows
private theorem box5620_14_gram103_run32_eq : (box5620_14_gram103_run24.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841)) = box5620_14_gram103_run32 := by decide +kernel

private def box5620_14_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram103_run32.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a2978396))).map Grid.toRows)
private def box5620_14_gram103_run40 : Option (Grid 12) := box5620_14_gram103_run40Rows.map Grid.ofRows
private theorem box5620_14_gram103_run40_eq : (box5620_14_gram103_run32.bind (run row5620Orientation.signs 8 0x9732328182308130213072a932a9a2978396)) = box5620_14_gram103_run40 := by decide +kernel

private def box5620_14_gram103_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram103_run40.bind (run row5620Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5620_14_gram103_run48 : Option (Grid 12) := box5620_14_gram103_run48Rows.map Grid.ofRows
private theorem box5620_14_gram103_run48_eq : (box5620_14_gram103_run40.bind (run row5620Orientation.signs 1 0x9732)) = box5620_14_gram103_run48 := by decide +kernel

private theorem box5620_14_gram103_run : box5620_14_gram102_left.bind (run row5620Orientation.signs 49 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a3978396819476937293a193609390639843439140919031) = box5620_14_gram103_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a3978396819476937293a193609390639843439140919031 box5620_14_gram103_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a397839681947693 box5620_14_gram103_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a29182914291 box5620_14_gram103_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a063 box5620_14_gram103_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841 box5620_14_gram103_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x9732328182308130213072a932a9a2978396 box5620_14_gram103_run40_eq (box5620_14_gram103_run48_eq))))))

def box5620_14_gram103 : Tree 12 := .close 49 0x9732328182308130213072a932a9a297839692a572a5a295819495a28062a2919841952151a0759081303210a1767163a0638243804395a280625062a291829142912190423051a9a697a3978396819476937293a193609390639843439140919031
private theorem box5620_14_gram103_checked : box5620_14_gram103.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram103_run (by decide +kernel)

private def box5620_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram102_right.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a83260322130a3973296a8937693a2938293))).map Grid.toRows)
private def box5620_14_gram104_run0 : Option (Grid 12) := box5620_14_gram104_run0Rows.map Grid.ofRows
private theorem box5620_14_gram104_run0_eq : (box5620_14_gram102_right.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a83260322130a3973296a8937693a2938293)) = box5620_14_gram104_run0 := by decide +kernel

private def box5620_14_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram104_run0.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a832))).map Grid.toRows)
private def box5620_14_gram104_run8 : Option (Grid 12) := box5620_14_gram104_run8Rows.map Grid.ofRows
private theorem box5620_14_gram104_run8_eq : (box5620_14_gram104_run0.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a832)) = box5620_14_gram104_run8 := by decide +kernel

private def box5620_14_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram104_run8.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3))).map Grid.toRows)
private def box5620_14_gram104_run16 : Option (Grid 12) := box5620_14_gram104_run16Rows.map Grid.ofRows
private theorem box5620_14_gram104_run16_eq : (box5620_14_gram104_run8.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3)) = box5620_14_gram104_run16 := by decide +kernel

private def box5620_14_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram104_run16.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a132))).map Grid.toRows)
private def box5620_14_gram104_run24 : Option (Grid 12) := box5620_14_gram104_run24Rows.map Grid.ofRows
private theorem box5620_14_gram104_run24_eq : (box5620_14_gram104_run16.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a132)) = box5620_14_gram104_run24 := by decide +kernel

private def box5620_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram104_run24.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a29195217590213051203210))).map Grid.toRows)
private def box5620_14_gram104_run32 : Option (Grid 12) := box5620_14_gram104_run32Rows.map Grid.ofRows
private theorem box5620_14_gram104_run32_eq : (box5620_14_gram104_run24.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a29195217590213051203210)) = box5620_14_gram104_run32 := by decide +kernel

private def box5620_14_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram104_run32.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a2))).map Grid.toRows)
private def box5620_14_gram104_run40 : Option (Grid 12) := box5620_14_gram104_run40Rows.map Grid.ofRows
private theorem box5620_14_gram104_run40_eq : (box5620_14_gram104_run32.bind (run row5620Orientation.signs 8 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a2)) = box5620_14_gram104_run40 := by decide +kernel

private def box5620_14_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram104_run40.bind (run row5620Orientation.signs 8 0x72a5a2957593a293536295216521213051203210))).map Grid.toRows)
private def box5620_14_gram104_run48 : Option (Grid 12) := box5620_14_gram104_run48Rows.map Grid.ofRows
private theorem box5620_14_gram104_run48_eq : (box5620_14_gram104_run40.bind (run row5620Orientation.signs 8 0x72a5a2957593a293536295216521213051203210)) = box5620_14_gram104_run48 := by decide +kernel

private def box5620_14_gram104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram104_run48.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_14_gram104_run56 : Option (Grid 12) := box5620_14_gram104_run56Rows.map Grid.ofRows
private theorem box5620_14_gram104_run56_eq : (box5620_14_gram104_run48.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_14_gram104_run56 := by decide +kernel

private theorem box5620_14_gram104_run : box5620_14_gram102_right.bind (run row5620Orientation.signs 58 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a83260322130a3973296a8937693a2938293) = box5620_14_gram104_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a83260322130a3973296a8937693a2938293 box5620_14_gram104_run0_eq (run_from_eq row5620Orientation.signs 8 42 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a832 box5620_14_gram104_run8_eq (run_from_eq row5620Orientation.signs 8 34 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3 box5620_14_gram104_run16_eq (run_from_eq row5620Orientation.signs 8 26 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a132 box5620_14_gram104_run24_eq (run_from_eq row5620Orientation.signs 8 18 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a29195217590213051203210 box5620_14_gram104_run32_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a2 box5620_14_gram104_run40_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a2957593a293536295216521213051203210 box5620_14_gram104_run48_eq (box5620_14_gram104_run56_eq)))))))

def box5620_14_gram104 : Tree 12 := .close 58 0x72a5a2957593a29353629521652121305120321051a9329792a572a5a295a293729395a26592a132a2919521759021305120321053a951a932969286a295906395a2a1326032984121303210a176a295819498a3a893a693a293716395a281625062a83260322130a3973296a8937693a2938293
private theorem box5620_14_gram104_checked : box5620_14_gram104.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram104_run (by decide +kernel)

def box5620_14_gram102 : Tree 12 := .split 14 0xa29595a2a291a29595a2a132a291a29595a2a132a291a29595a2a132 3 9 (-140041263931378) box5620_14_gram103 box5620_14_gram104
private theorem box5620_14_gram102_checked : box5620_14_gram102.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram102_run box5620_14_gram102_left_eq box5620_14_gram102_right_eq box5620_14_gram103_checked box5620_14_gram104_checked

private def box5620_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram101_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031))).map Grid.toRows)
private def box5620_14_gram105_run0 : Option (Grid 12) := box5620_14_gram105_run0Rows.map Grid.ofRows
private theorem box5620_14_gram105_run0_eq : (box5620_14_gram101_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031)) = box5620_14_gram105_run0 := by decide +kernel

private def box5620_14_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram105_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130))).map Grid.toRows)
private def box5620_14_gram105_run8 : Option (Grid 12) := box5620_14_gram105_run8Rows.map Grid.ofRows
private theorem box5620_14_gram105_run8_eq : (box5620_14_gram105_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130)) = box5620_14_gram105_run8 := by decide +kernel

private def box5620_14_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram105_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294))).map Grid.toRows)
private def box5620_14_gram105_run16 : Option (Grid 12) := box5620_14_gram105_run16Rows.map Grid.ofRows
private theorem box5620_14_gram105_run16_eq : (box5620_14_gram105_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294)) = box5620_14_gram105_run16 := by decide +kernel

private def box5620_14_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram105_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291))).map Grid.toRows)
private def box5620_14_gram105_run24 : Option (Grid 12) := box5620_14_gram105_run24Rows.map Grid.ofRows
private theorem box5620_14_gram105_run24_eq : (box5620_14_gram105_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291)) = box5620_14_gram105_run24 := by decide +kernel

private theorem box5620_14_gram105_run : box5620_14_gram101_right.bind (run row5620Orientation.signs 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031) = box5620_14_gram105_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031 box5620_14_gram105_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130 box5620_14_gram105_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x3210219492844283429198419821813021308396329692868294 box5620_14_gram105_run16_eq (box5620_14_gram105_run24_eq)))

def box5620_14_gram105 : Tree 12 := .close 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031
private theorem box5620_14_gram105_checked : box5620_14_gram105.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram105_run (by decide +kernel)

def box5620_14_gram101 : Tree 12 := .split 4 0xa163a697a3977693 1 9 (58962108073530) box5620_14_gram102 box5620_14_gram105
private theorem box5620_14_gram101_checked : box5620_14_gram101.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram101_run box5620_14_gram101_left_eq box5620_14_gram101_right_eq box5620_14_gram102_checked box5620_14_gram105_checked

private def box5620_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram100_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693))).map Grid.toRows)
private def box5620_14_gram106_run0 : Option (Grid 12) := box5620_14_gram106_run0Rows.map Grid.ofRows
private theorem box5620_14_gram106_run0_eq : (box5620_14_gram100_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693)) = box5620_14_gram106_run0 := by decide +kernel

private theorem box5620_14_gram106_run : box5620_14_gram100_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693) = box5620_14_gram106_run0 :=
  box5620_14_gram106_run0_eq

private def box5620_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram106_run0 0 0 1 9 (58962108073530) false).map Grid.toRows)
private def box5620_14_gram106_left : Option (Grid 12) := box5620_14_gram106_leftRows.map Grid.ofRows
private theorem box5620_14_gram106_left_eq : splitChild? row5620Orientation.signs box5620_14_gram106_run0 0 0 1 9 (58962108073530) false = box5620_14_gram106_left := by decide +kernel

private def box5620_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram106_run0 0 0 1 9 (58962108073530) true).map Grid.toRows)
private def box5620_14_gram106_right : Option (Grid 12) := box5620_14_gram106_rightRows.map Grid.ofRows
private theorem box5620_14_gram106_right_eq : splitChild? row5620Orientation.signs box5620_14_gram106_run0 0 0 1 9 (58962108073530) true = box5620_14_gram106_right := by decide +kernel

private def box5620_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram106_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a132))).map Grid.toRows)
private def box5620_14_gram107_run0 : Option (Grid 12) := box5620_14_gram107_run0Rows.map Grid.ofRows
private theorem box5620_14_gram107_run0_eq : (box5620_14_gram106_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a132)) = box5620_14_gram107_run0 := by decide +kernel

private def box5620_14_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram107_run0.bind (run row5620Orientation.signs 5 0xa29595a2a132a291a295))).map Grid.toRows)
private def box5620_14_gram107_run8 : Option (Grid 12) := box5620_14_gram107_run8Rows.map Grid.ofRows
private theorem box5620_14_gram107_run8_eq : (box5620_14_gram107_run0.bind (run row5620Orientation.signs 5 0xa29595a2a132a291a295)) = box5620_14_gram107_run8 := by decide +kernel

private theorem box5620_14_gram107_run : box5620_14_gram106_left.bind (run row5620Orientation.signs 13 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a132) = box5620_14_gram107_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a132 box5620_14_gram107_run0_eq (box5620_14_gram107_run8_eq)

private def box5620_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram107_run8 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram107_left : Option (Grid 12) := box5620_14_gram107_leftRows.map Grid.ofRows
private theorem box5620_14_gram107_left_eq : splitChild? row5620Orientation.signs box5620_14_gram107_run8 0 0 3 9 (-140041263931378) false = box5620_14_gram107_left := by decide +kernel

private def box5620_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram107_run8 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram107_right : Option (Grid 12) := box5620_14_gram107_rightRows.map Grid.ofRows
private theorem box5620_14_gram107_right_eq : splitChild? row5620Orientation.signs box5620_14_gram107_run8 0 0 3 9 (-140041263931378) true = box5620_14_gram107_right := by decide +kernel

private def box5620_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram107_left.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a19360939063984395a24391a29140919031))).map Grid.toRows)
private def box5620_14_gram108_run0 : Option (Grid 12) := box5620_14_gram108_run0Rows.map Grid.ofRows
private theorem box5620_14_gram108_run0_eq : (box5620_14_gram107_left.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a19360939063984395a24391a29140919031)) = box5620_14_gram108_run0 := by decide +kernel

private def box5620_14_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram108_run0.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a193))).map Grid.toRows)
private def box5620_14_gram108_run8 : Option (Grid 12) := box5620_14_gram108_run8Rows.map Grid.ofRows
private theorem box5620_14_gram108_run8_eq : (box5620_14_gram108_run0.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a193)) = box5620_14_gram108_run8 := by decide +kernel

private def box5620_14_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram108_run8.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230))).map Grid.toRows)
private def box5620_14_gram108_run16 : Option (Grid 12) := box5620_14_gram108_run16Rows.map Grid.ofRows
private theorem box5620_14_gram108_run16_eq : (box5620_14_gram108_run8.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230)) = box5620_14_gram108_run16 := by decide +kernel

private def box5620_14_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram108_run16.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a2))).map Grid.toRows)
private def box5620_14_gram108_run24 : Option (Grid 12) := box5620_14_gram108_run24Rows.map Grid.ofRows
private theorem box5620_14_gram108_run24_eq : (box5620_14_gram108_run16.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a2)) = box5620_14_gram108_run24 := by decide +kernel

private def box5620_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram108_run24.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a291984175908130))).map Grid.toRows)
private def box5620_14_gram108_run32 : Option (Grid 12) := box5620_14_gram108_run32Rows.map Grid.ofRows
private theorem box5620_14_gram108_run32_eq : (box5620_14_gram108_run24.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a291984175908130)) = box5620_14_gram108_run32 := by decide +kernel

private def box5620_14_gram108_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram108_run32.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a29582948194))).map Grid.toRows)
private def box5620_14_gram108_run40 : Option (Grid 12) := box5620_14_gram108_run40Rows.map Grid.ofRows
private theorem box5620_14_gram108_run40_eq : (box5620_14_gram108_run32.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130213032978396928672a5a29582948194)) = box5620_14_gram108_run40 := by decide +kernel

private def box5620_14_gram108_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram108_run40.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130))).map Grid.toRows)
private def box5620_14_gram108_run48 : Option (Grid 12) := box5620_14_gram108_run48Rows.map Grid.ofRows
private theorem box5620_14_gram108_run48_eq : (box5620_14_gram108_run40.bind (run row5620Orientation.signs 8 0x2143438283428291429198419241982143218130)) = box5620_14_gram108_run48 := by decide +kernel

private def box5620_14_gram108_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram108_run48.bind (run row5620Orientation.signs 2 0x21434382))).map Grid.toRows)
private def box5620_14_gram108_run56 : Option (Grid 12) := box5620_14_gram108_run56Rows.map Grid.ofRows
private theorem box5620_14_gram108_run56_eq : (box5620_14_gram108_run48.bind (run row5620Orientation.signs 2 0x21434382)) = box5620_14_gram108_run56 := by decide +kernel

private theorem box5620_14_gram108_run : box5620_14_gram107_left.bind (run row5620Orientation.signs 58 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a19360939063984395a24391a29140919031) = box5620_14_gram108_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a19360939063984395a24391a29140919031 box5620_14_gram108_run0_eq (run_from_eq row5620Orientation.signs 8 42 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a193 box5620_14_gram108_run8_eq (run_from_eq row5620Orientation.signs 8 34 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230 box5620_14_gram108_run16_eq (run_from_eq row5620Orientation.signs 8 26 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a2 box5620_14_gram108_run24_eq (run_from_eq row5620Orientation.signs 8 18 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a291984175908130 box5620_14_gram108_run32_eq (run_from_eq row5620Orientation.signs 8 10 0x2143438283428291429198419241982143218130213032978396928672a5a29582948194 box5620_14_gram108_run40_eq (run_from_eq row5620Orientation.signs 8 2 0x2143438283428291429198419241982143218130 box5620_14_gram108_run48_eq (box5620_14_gram108_run56_eq)))))))

def box5620_14_gram108 : Tree 12 := .close 58 0x2143438283428291429198419241982143218130213032978396928672a5a295829481947293428395a28062a2919841759081303210a29582944283a1737163804395a280625062a29182914291409121904230a3978396a176a2958194a6937693a19360939063984395a24391a29140919031
private theorem box5620_14_gram108_checked : box5620_14_gram108.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram108_run (by decide +kernel)

private def box5620_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram107_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a13260322130a697a39732967693a2938293))).map Grid.toRows)
private def box5620_14_gram109_run0 : Option (Grid 12) := box5620_14_gram109_run0Rows.map Grid.ofRows
private theorem box5620_14_gram109_run0_eq : (box5620_14_gram107_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a13260322130a697a39732967693a2938293)) = box5620_14_gram109_run0 := by decide +kernel

private def box5620_14_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram109_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a132))).map Grid.toRows)
private def box5620_14_gram109_run8 : Option (Grid 12) := box5620_14_gram109_run8Rows.map Grid.ofRows
private theorem box5620_14_gram109_run8_eq : (box5620_14_gram109_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a132)) = box5620_14_gram109_run8 := by decide +kernel

private def box5620_14_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram109_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194))).map Grid.toRows)
private def box5620_14_gram109_run16 : Option (Grid 12) := box5620_14_gram109_run16Rows.map Grid.ofRows
private theorem box5620_14_gram109_run16_eq : (box5620_14_gram109_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194)) = box5620_14_gram109_run16 := by decide +kernel

private def box5620_14_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram109_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a132))).map Grid.toRows)
private def box5620_14_gram109_run24 : Option (Grid 12) := box5620_14_gram109_run24Rows.map Grid.ofRows
private theorem box5620_14_gram109_run24_eq : (box5620_14_gram109_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a132)) = box5620_14_gram109_run24 := by decide +kernel

private def box5620_14_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram109_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130))).map Grid.toRows)
private def box5620_14_gram109_run32 : Option (Grid 12) := box5620_14_gram109_run32Rows.map Grid.ofRows
private theorem box5620_14_gram109_run32_eq : (box5620_14_gram109_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130)) = box5620_14_gram109_run32 := by decide +kernel

private def box5620_14_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram109_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a29572939063))).map Grid.toRows)
private def box5620_14_gram109_run40 : Option (Grid 12) := box5620_14_gram109_run40Rows.map Grid.ofRows
private theorem box5620_14_gram109_run40_eq : (box5620_14_gram109_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a29572939063)) = box5620_14_gram109_run40 := by decide +kernel

private def box5620_14_gram109_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram109_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a295217590213051203210))).map Grid.toRows)
private def box5620_14_gram109_run48 : Option (Grid 12) := box5620_14_gram109_run48Rows.map Grid.ofRows
private theorem box5620_14_gram109_run48_eq : (box5620_14_gram109_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a295217590213051203210)) = box5620_14_gram109_run48 := by decide +kernel

private def box5620_14_gram109_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram109_run48.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_14_gram109_run56 : Option (Grid 12) := box5620_14_gram109_run56Rows.map Grid.ofRows
private theorem box5620_14_gram109_run56_eq : (box5620_14_gram109_run48.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_14_gram109_run56 := by decide +kernel

private theorem box5620_14_gram109_run : box5620_14_gram107_right.bind (run row5620Orientation.signs 57 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a13260322130a697a39732967693a2938293) = box5620_14_gram109_run56 :=
  run_from_eq row5620Orientation.signs 8 49 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a13260322130a697a39732967693a2938293 box5620_14_gram109_run0_eq (run_from_eq row5620Orientation.signs 8 41 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a132 box5620_14_gram109_run8_eq (run_from_eq row5620Orientation.signs 8 33 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194 box5620_14_gram109_run16_eq (run_from_eq row5620Orientation.signs 8 25 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a132 box5620_14_gram109_run24_eq (run_from_eq row5620Orientation.signs 8 17 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130 box5620_14_gram109_run32_eq (run_from_eq row5620Orientation.signs 8 9 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a29572939063 box5620_14_gram109_run40_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a295729395a295217590213051203210 box5620_14_gram109_run48_eq (box5620_14_gram109_run56_eq)))))))

def box5620_14_gram109 : Tree 12 := .close 57 0x72a5a295729395a29521759021305120321051a9a2973297928672a5a2957293906395a250a2a1326032a291984175902130321032969286a295906395a28162a1326032a2918291984121303210a2958194a1737163a06395a2816250629832a13260322130a697a39732967693a2938293
private theorem box5620_14_gram109_checked : box5620_14_gram109.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram109_run (by decide +kernel)

def box5620_14_gram107 : Tree 12 := .split 13 0xa29595a2a132a291a29595a2a132a291a29595a2a132a291a132 3 9 (-140041263931378) box5620_14_gram108 box5620_14_gram109
private theorem box5620_14_gram107_checked : box5620_14_gram107.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram107_run box5620_14_gram107_left_eq box5620_14_gram107_right_eq box5620_14_gram108_checked box5620_14_gram109_checked

private def box5620_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram106_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031))).map Grid.toRows)
private def box5620_14_gram110_run0 : Option (Grid 12) := box5620_14_gram110_run0Rows.map Grid.ofRows
private theorem box5620_14_gram110_run0_eq : (box5620_14_gram106_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031)) = box5620_14_gram110_run0 := by decide +kernel

private def box5620_14_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram110_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130))).map Grid.toRows)
private def box5620_14_gram110_run8 : Option (Grid 12) := box5620_14_gram110_run8Rows.map Grid.ofRows
private theorem box5620_14_gram110_run8_eq : (box5620_14_gram110_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130)) = box5620_14_gram110_run8 := by decide +kernel

private def box5620_14_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram110_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294))).map Grid.toRows)
private def box5620_14_gram110_run16 : Option (Grid 12) := box5620_14_gram110_run16Rows.map Grid.ofRows
private theorem box5620_14_gram110_run16_eq : (box5620_14_gram110_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294)) = box5620_14_gram110_run16 := by decide +kernel

private def box5620_14_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram110_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291))).map Grid.toRows)
private def box5620_14_gram110_run24 : Option (Grid 12) := box5620_14_gram110_run24Rows.map Grid.ofRows
private theorem box5620_14_gram110_run24_eq : (box5620_14_gram110_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291)) = box5620_14_gram110_run24 := by decide +kernel

private theorem box5620_14_gram110_run : box5620_14_gram106_right.bind (run row5620Orientation.signs 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031) = box5620_14_gram110_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031 box5620_14_gram110_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130 box5620_14_gram110_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x3210219492844283429198419821813021308396329692868294 box5620_14_gram110_run16_eq (box5620_14_gram110_run24_eq)))

def box5620_14_gram110 : Tree 12 := .close 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031
private theorem box5620_14_gram110_checked : box5620_14_gram110.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram110_run (by decide +kernel)

def box5620_14_gram106 : Tree 12 := .split 4 0xa1737163a3977693 1 9 (58962108073530) box5620_14_gram107 box5620_14_gram110
private theorem box5620_14_gram106_checked : box5620_14_gram106.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram106_run box5620_14_gram106_left_eq box5620_14_gram106_right_eq box5620_14_gram107_checked box5620_14_gram110_checked

def box5620_14_gram100 : Tree 12 := .split 15 0x803132102130321021303210a873a173716342902130a397329676939063 7 9 (-130338333218346) box5620_14_gram101 box5620_14_gram106
private theorem box5620_14_gram100_checked : box5620_14_gram100.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram100_run box5620_14_gram100_left_eq box5620_14_gram100_right_eq box5620_14_gram101_checked box5620_14_gram106_checked

def box5620_14_gram98 : Tree 12 := .split 3 0x403181944391 3 9 (-149939572190111) box5620_14_gram99 box5620_14_gram100
theorem box5620_14_gram98_checked : box5620_14_gram98.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram98_run box5620_14_gram98_left_eq box5620_14_gram98_right_eq box5620_14_gram99_checked box5620_14_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
