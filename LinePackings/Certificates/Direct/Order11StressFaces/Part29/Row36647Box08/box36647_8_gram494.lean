module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram462_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_8_gram494_run0 : Option (Grid 11) := box36647_8_gram494_run0Rows.map Grid.ofRows
private theorem box36647_8_gram494_run0_eq : (box36647_8_gram462_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_8_gram494_run0 := by decide +kernel

private theorem box36647_8_gram494_run : box36647_8_gram462_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_8_gram494_run0 :=
  box36647_8_gram494_run0_eq

private def box36647_8_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram494_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram494_left : Option (Grid 11) := box36647_8_gram494_leftRows.map Grid.ofRows
private theorem box36647_8_gram494_left_eq : splitChild? row36647Orientation.signs box36647_8_gram494_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram494_left := by decide +kernel

private def box36647_8_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram494_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram494_right : Option (Grid 11) := box36647_8_gram494_rightRows.map Grid.ofRows
private theorem box36647_8_gram494_right_eq : splitChild? row36647Orientation.signs box36647_8_gram494_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram494_right := by decide +kernel

private def box36647_8_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram494_left.bind (run row36647Orientation.signs 6 0x618481a9a964a49698648654))).map Grid.toRows)
private def box36647_8_gram495_run0 : Option (Grid 11) := box36647_8_gram495_run0Rows.map Grid.ofRows
private theorem box36647_8_gram495_run0_eq : (box36647_8_gram494_left.bind (run row36647Orientation.signs 6 0x618481a9a964a49698648654)) = box36647_8_gram495_run0 := by decide +kernel

private theorem box36647_8_gram495_run : box36647_8_gram494_left.bind (run row36647Orientation.signs 6 0x618481a9a964a49698648654) = box36647_8_gram495_run0 :=
  box36647_8_gram495_run0_eq

private def box36647_8_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram495_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram495_left : Option (Grid 11) := box36647_8_gram495_leftRows.map Grid.ofRows
private theorem box36647_8_gram495_left_eq : splitChild? row36647Orientation.signs box36647_8_gram495_run0 0 0 5 6 (71858036567557) false = box36647_8_gram495_left := by decide +kernel

private def box36647_8_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram495_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram495_right : Option (Grid 11) := box36647_8_gram495_rightRows.map Grid.ofRows
private theorem box36647_8_gram495_right_eq : splitChild? row36647Orientation.signs box36647_8_gram495_run0 0 0 5 6 (71858036567557) true = box36647_8_gram495_right := by decide +kernel

private def box36647_8_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram495_left.bind (run row36647Orientation.signs 3 0x615221a6a265))).map Grid.toRows)
private def box36647_8_gram496_run0 : Option (Grid 11) := box36647_8_gram496_run0Rows.map Grid.ofRows
private theorem box36647_8_gram496_run0_eq : (box36647_8_gram495_left.bind (run row36647Orientation.signs 3 0x615221a6a265)) = box36647_8_gram496_run0 := by decide +kernel

private theorem box36647_8_gram496_run : box36647_8_gram495_left.bind (run row36647Orientation.signs 3 0x615221a6a265) = box36647_8_gram496_run0 :=
  box36647_8_gram496_run0_eq

private def box36647_8_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram496_run0 0 0 4 5 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram496_left : Option (Grid 11) := box36647_8_gram496_leftRows.map Grid.ofRows
private theorem box36647_8_gram496_left_eq : splitChild? row36647Orientation.signs box36647_8_gram496_run0 0 0 4 5 (134972278045933) false = box36647_8_gram496_left := by decide +kernel

private def box36647_8_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram496_run0 0 0 4 5 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram496_right : Option (Grid 11) := box36647_8_gram496_rightRows.map Grid.ofRows
private theorem box36647_8_gram496_right_eq : splitChild? row36647Orientation.signs box36647_8_gram496_run0 0 0 4 5 (134972278045933) true = box36647_8_gram496_right := by decide +kernel

private def box36647_8_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram496_left.bind (run row36647Orientation.signs 8 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184615281a942a621a66184986486549154))).map Grid.toRows)
private def box36647_8_gram497_run0 : Option (Grid 11) := box36647_8_gram497_run0Rows.map Grid.ofRows
private theorem box36647_8_gram497_run0_eq : (box36647_8_gram496_left.bind (run row36647Orientation.signs 8 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184615281a942a621a66184986486549154)) = box36647_8_gram497_run0 := by decide +kernel

private def box36647_8_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram497_run0.bind (run row36647Orientation.signs 8 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184))).map Grid.toRows)
private def box36647_8_gram497_run8 : Option (Grid 11) := box36647_8_gram497_run8Rows.map Grid.ofRows
private theorem box36647_8_gram497_run8_eq : (box36647_8_gram497_run0.bind (run row36647Orientation.signs 8 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184)) = box36647_8_gram497_run8 := by decide +kernel

private def box36647_8_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram497_run8.bind (run row36647Orientation.signs 8 0x4251215421a66184904181a9a961425121a66184))).map Grid.toRows)
private def box36647_8_gram497_run16 : Option (Grid 11) := box36647_8_gram497_run16Rows.map Grid.ofRows
private theorem box36647_8_gram497_run16_eq : (box36647_8_gram497_run8.bind (run row36647Orientation.signs 8 0x4251215421a66184904181a9a961425121a66184)) = box36647_8_gram497_run16 := by decide +kernel

private def box36647_8_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram497_run16.bind (run row36647Orientation.signs 2 0x42512154))).map Grid.toRows)
private def box36647_8_gram497_run24 : Option (Grid 11) := box36647_8_gram497_run24Rows.map Grid.ofRows
private theorem box36647_8_gram497_run24_eq : (box36647_8_gram497_run16.bind (run row36647Orientation.signs 2 0x42512154)) = box36647_8_gram497_run24 := by decide +kernel

private theorem box36647_8_gram497_run : box36647_8_gram496_left.bind (run row36647Orientation.signs 26 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184615281a942a621a66184986486549154) = box36647_8_gram497_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184615281a942a621a66184986486549154 box36647_8_gram497_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184 box36647_8_gram497_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x4251215421a66184904181a9a961425121a66184 box36647_8_gram497_run16_eq (box36647_8_gram497_run24_eq)))

private def box36647_8_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram497_run24 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram497_left : Option (Grid 11) := box36647_8_gram497_leftRows.map Grid.ofRows
private theorem box36647_8_gram497_left_eq : splitChild? row36647Orientation.signs box36647_8_gram497_run24 0 0 4 6 (-185463671228635) false = box36647_8_gram497_left := by decide +kernel

private def box36647_8_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram497_run24 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram497_right : Option (Grid 11) := box36647_8_gram497_rightRows.map Grid.ofRows
private theorem box36647_8_gram497_right_eq : splitChild? row36647Orientation.signs box36647_8_gram497_run24 0 0 4 6 (-185463671228635) true = box36647_8_gram497_right := by decide +kernel

private def box36647_8_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram497_left.bind (run row36647Orientation.signs 8 0xa0525042a961615442a6a496618495648654))).map Grid.toRows)
private def box36647_8_gram498_run0 : Option (Grid 11) := box36647_8_gram498_run0Rows.map Grid.ofRows
private theorem box36647_8_gram498_run0_eq : (box36647_8_gram497_left.bind (run row36647Orientation.signs 8 0xa0525042a961615442a6a496618495648654)) = box36647_8_gram498_run0 := by decide +kernel

private def box36647_8_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram498_run0.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_8_gram498_run8 : Option (Grid 11) := box36647_8_gram498_run8Rows.map Grid.ofRows
private theorem box36647_8_gram498_run8_eq : (box36647_8_gram498_run0.bind (run row36647Orientation.signs 1 0xa052)) = box36647_8_gram498_run8 := by decide +kernel

private theorem box36647_8_gram498_run : box36647_8_gram497_left.bind (run row36647Orientation.signs 9 0xa0525042a961615442a6a496618495648654) = box36647_8_gram498_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa0525042a961615442a6a496618495648654 box36647_8_gram498_run0_eq (box36647_8_gram498_run8_eq)

private def box36647_8_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram498_run8 0 0 5 6 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram498_left : Option (Grid 11) := box36647_8_gram498_leftRows.map Grid.ofRows
private theorem box36647_8_gram498_left_eq : splitChild? row36647Orientation.signs box36647_8_gram498_run8 0 0 5 6 (59235188271882) false = box36647_8_gram498_left := by decide +kernel

private def box36647_8_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram498_run8 0 0 5 6 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram498_right : Option (Grid 11) := box36647_8_gram498_rightRows.map Grid.ofRows
private theorem box36647_8_gram498_right_eq : splitChild? row36647Orientation.signs box36647_8_gram498_run8 0 0 5 6 (59235188271882) true = box36647_8_gram498_right := by decide +kernel

private def box36647_8_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram498_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a67495a2654265a1652165986495646154))).map Grid.toRows)
private def box36647_8_gram499_run0 : Option (Grid 11) := box36647_8_gram499_run0Rows.map Grid.ofRows
private theorem box36647_8_gram499_run0_eq : (box36647_8_gram498_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a67495a2654265a1652165986495646154)) = box36647_8_gram499_run0 := by decide +kernel

private def box36647_8_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram499_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a6))).map Grid.toRows)
private def box36647_8_gram499_run8 : Option (Grid 11) := box36647_8_gram499_run8Rows.map Grid.ofRows
private theorem box36647_8_gram499_run8_eq : (box36647_8_gram499_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a6)) = box36647_8_gram499_run8 := by decide +kernel

private def box36647_8_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram499_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a992a6))).map Grid.toRows)
private def box36647_8_gram499_run16 : Option (Grid 11) := box36647_8_gram499_run16Rows.map Grid.ofRows
private theorem box36647_8_gram499_run16_eq : (box36647_8_gram499_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a992a6)) = box36647_8_gram499_run16 := by decide +kernel

private theorem box36647_8_gram499_run : box36647_8_gram498_left.bind (run row36647Orientation.signs 24 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a67495a2654265a1652165986495646154) = box36647_8_gram499_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a67495a2654265a1652165986495646154 box36647_8_gram499_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a6 box36647_8_gram499_run8_eq (box36647_8_gram499_run16_eq))

def box36647_8_gram499 : Tree 11 := .close 24 0x8073874280427042405182a980a992a67492a06260525042a9614051502192a67495a2654265a1652165986495646154
private theorem box36647_8_gram499_checked : box36647_8_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram498_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram499_run (by decide +kernel)

private def box36647_8_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram498_right.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465a2652165956486549154615461529561))).map Grid.toRows)
private def box36647_8_gram500_run0 : Option (Grid 11) := box36647_8_gram500_run0Rows.map Grid.ofRows
private theorem box36647_8_gram500_run0_eq : (box36647_8_gram498_right.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465a2652165956486549154615461529561)) = box36647_8_gram500_run0 := by decide +kernel

private def box36647_8_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram500_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465))).map Grid.toRows)
private def box36647_8_gram500_run8 : Option (Grid 11) := box36647_8_gram500_run8Rows.map Grid.ofRows
private theorem box36647_8_gram500_run8_eq : (box36647_8_gram500_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465)) = box36647_8_gram500_run8 := by decide +kernel

private def box36647_8_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram500_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a97694986491547154))).map Grid.toRows)
private def box36647_8_gram500_run16 : Option (Grid 11) := box36647_8_gram500_run16Rows.map Grid.ofRows
private theorem box36647_8_gram500_run16_eq : (box36647_8_gram500_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a97694986491547154)) = box36647_8_gram500_run16 := by decide +kernel

private def box36647_8_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram500_run16.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165))).map Grid.toRows)
private def box36647_8_gram500_run24 : Option (Grid 11) := box36647_8_gram500_run24Rows.map Grid.ofRows
private theorem box36647_8_gram500_run24_eq : (box36647_8_gram500_run16.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165)) = box36647_8_gram500_run24 := by decide +kernel

private def box36647_8_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram500_run24.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a598647083879274928042))).map Grid.toRows)
private def box36647_8_gram500_run32 : Option (Grid 11) := box36647_8_gram500_run32Rows.map Grid.ofRows
private theorem box36647_8_gram500_run32_eq : (box36647_8_gram500_run24.bind (run row36647Orientation.signs 8 0x8073874280427042405182a972a598647083879274928042)) = box36647_8_gram500_run32 := by decide +kernel

private def box36647_8_gram500_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram500_run32.bind (run row36647Orientation.signs 4 0x8073874280427042))).map Grid.toRows)
private def box36647_8_gram500_run40 : Option (Grid 11) := box36647_8_gram500_run40Rows.map Grid.ofRows
private theorem box36647_8_gram500_run40_eq : (box36647_8_gram500_run32.bind (run row36647Orientation.signs 4 0x8073874280427042)) = box36647_8_gram500_run40 := by decide +kernel

private theorem box36647_8_gram500_run : box36647_8_gram498_right.bind (run row36647Orientation.signs 44 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465a2652165956486549154615461529561) = box36647_8_gram500_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465a2652165956486549154615461529561 box36647_8_gram500_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465 box36647_8_gram500_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a97694986491547154 box36647_8_gram500_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165 box36647_8_gram500_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x8073874280427042405182a972a598647083879274928042 box36647_8_gram500_run32_eq (box36647_8_gram500_run40_eq)))))

def box36647_8_gram500 : Tree 11 := .close 44 0x8073874280427042405182a972a5986470838792749280425042a79186a982a992a6749672a57165a7917691a96180a976949864915471549054a042a9614051502142a6a4657465a2652165956486549154615461529561
private theorem box36647_8_gram500_checked : box36647_8_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram498_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram500_run (by decide +kernel)

def box36647_8_gram498 : Tree 11 := .split 9 0xa0525042a961615442a6a496618495648654 5 6 (59235188271882) box36647_8_gram499 box36647_8_gram500
private theorem box36647_8_gram498_checked : box36647_8_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram497_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram498_run box36647_8_gram498_left_eq box36647_8_gram498_right_eq box36647_8_gram499_checked box36647_8_gram500_checked

private def box36647_8_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram497_right.bind (run row36647Orientation.signs 2 0x426542a6))).map Grid.toRows)
private def box36647_8_gram501_run0 : Option (Grid 11) := box36647_8_gram501_run0Rows.map Grid.ofRows
private theorem box36647_8_gram501_run0_eq : (box36647_8_gram497_right.bind (run row36647Orientation.signs 2 0x426542a6)) = box36647_8_gram501_run0 := by decide +kernel

private theorem box36647_8_gram501_run : box36647_8_gram497_right.bind (run row36647Orientation.signs 2 0x426542a6) = box36647_8_gram501_run0 :=
  box36647_8_gram501_run0_eq

private def box36647_8_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram501_run0 0 0 5 6 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram501_left : Option (Grid 11) := box36647_8_gram501_leftRows.map Grid.ofRows
private theorem box36647_8_gram501_left_eq : splitChild? row36647Orientation.signs box36647_8_gram501_run0 0 0 5 6 (59235188271882) false = box36647_8_gram501_left := by decide +kernel

private def box36647_8_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram501_run0 0 0 5 6 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram501_right : Option (Grid 11) := box36647_8_gram501_rightRows.map Grid.ofRows
private theorem box36647_8_gram501_right_eq : splitChild? row36647Orientation.signs box36647_8_gram501_run0 0 0 5 6 (59235188271882) true = box36647_8_gram501_right := by decide +kernel

private def box36647_8_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram501_left.bind (run row36647Orientation.signs 4 0x6154546261526542))).map Grid.toRows)
private def box36647_8_gram502_run0 : Option (Grid 11) := box36647_8_gram502_run0Rows.map Grid.ofRows
private theorem box36647_8_gram502_run0_eq : (box36647_8_gram501_left.bind (run row36647Orientation.signs 4 0x6154546261526542)) = box36647_8_gram502_run0 := by decide +kernel

private theorem box36647_8_gram502_run : box36647_8_gram501_left.bind (run row36647Orientation.signs 4 0x6154546261526542) = box36647_8_gram502_run0 :=
  box36647_8_gram502_run0_eq

def box36647_8_gram502 : Tree 11 := .close 4 0x6154546261526542
private theorem box36647_8_gram502_checked : box36647_8_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram501_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram502_run (by decide +kernel)

private def box36647_8_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram501_right.bind (run row36647Orientation.signs 3 0x516461546152))).map Grid.toRows)
private def box36647_8_gram503_run0 : Option (Grid 11) := box36647_8_gram503_run0Rows.map Grid.ofRows
private theorem box36647_8_gram503_run0_eq : (box36647_8_gram501_right.bind (run row36647Orientation.signs 3 0x516461546152)) = box36647_8_gram503_run0 := by decide +kernel

private theorem box36647_8_gram503_run : box36647_8_gram501_right.bind (run row36647Orientation.signs 3 0x516461546152) = box36647_8_gram503_run0 :=
  box36647_8_gram503_run0_eq

def box36647_8_gram503 : Tree 11 := .close 3 0x516461546152
private theorem box36647_8_gram503_checked : box36647_8_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram501_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram503_run (by decide +kernel)

def box36647_8_gram501 : Tree 11 := .split 2 0x426542a6 5 6 (59235188271882) box36647_8_gram502 box36647_8_gram503
private theorem box36647_8_gram501_checked : box36647_8_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram497_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram501_run box36647_8_gram501_left_eq box36647_8_gram501_right_eq box36647_8_gram502_checked box36647_8_gram503_checked

def box36647_8_gram497 : Tree 11 := .split 26 0x4251215421a66184904181a9a961425121a6618481a96152a961405121a6615221a66184615281a942a621a66184986486549154 4 6 (-185463671228635) box36647_8_gram498 box36647_8_gram501
private theorem box36647_8_gram497_checked : box36647_8_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram496_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram497_run box36647_8_gram497_left_eq box36647_8_gram497_right_eq box36647_8_gram498_checked box36647_8_gram501_checked

private def box36647_8_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram496_right.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a476946184a964986486547154a4517451))).map Grid.toRows)
private def box36647_8_gram504_run0 : Option (Grid 11) := box36647_8_gram504_run0Rows.map Grid.ofRows
private theorem box36647_8_gram504_run0_eq : (box36647_8_gram496_right.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a476946184a964986486547154a4517451)) = box36647_8_gram504_run0 := by decide +kernel

private def box36647_8_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_run0.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a4))).map Grid.toRows)
private def box36647_8_gram504_run8 : Option (Grid 11) := box36647_8_gram504_run8Rows.map Grid.ofRows
private theorem box36647_8_gram504_run8_eq : (box36647_8_gram504_run0.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a4)) = box36647_8_gram504_run8 := by decide +kernel

private def box36647_8_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_run8.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a961425121656184915421546152))).map Grid.toRows)
private def box36647_8_gram504_run16 : Option (Grid 11) := box36647_8_gram504_run16Rows.map Grid.ofRows
private theorem box36647_8_gram504_run16_eq : (box36647_8_gram504_run8.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a961425121656184915421546152)) = box36647_8_gram504_run16 := by decide +kernel

private def box36647_8_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_run16.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a1))).map Grid.toRows)
private def box36647_8_gram504_run24 : Option (Grid 11) := box36647_8_gram504_run24Rows.map Grid.ofRows
private theorem box36647_8_gram504_run24_eq : (box36647_8_gram504_run16.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a1)) = box36647_8_gram504_run24 := by decide +kernel

private def box36647_8_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_run24.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a14051))).map Grid.toRows)
private def box36647_8_gram504_run32 : Option (Grid 11) := box36647_8_gram504_run32Rows.map Grid.ofRows
private theorem box36647_8_gram504_run32_eq : (box36647_8_gram504_run24.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a14051)) = box36647_8_gram504_run32 := by decide +kernel

private def box36647_8_gram504_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_run32.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a1))).map Grid.toRows)
private def box36647_8_gram504_run40 : Option (Grid 11) := box36647_8_gram504_run40Rows.map Grid.ofRows
private theorem box36647_8_gram504_run40_eq : (box36647_8_gram504_run32.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a1)) = box36647_8_gram504_run40 := by decide +kernel

private def box36647_8_gram504_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_run40.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a791769191547154))).map Grid.toRows)
private def box36647_8_gram504_run48 : Option (Grid 11) := box36647_8_gram504_run48Rows.map Grid.ofRows
private theorem box36647_8_gram504_run48_eq : (box36647_8_gram504_run40.bind (run row36647Orientation.signs 8 0x92a6915495a1a9617496a475a7659154704295a1a791769191547154)) = box36647_8_gram504_run48 := by decide +kernel

private def box36647_8_gram504_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_run48.bind (run row36647Orientation.signs 6 0x92a6915495a1a9617496a475))).map Grid.toRows)
private def box36647_8_gram504_run56 : Option (Grid 11) := box36647_8_gram504_run56Rows.map Grid.ofRows
private theorem box36647_8_gram504_run56_eq : (box36647_8_gram504_run48.bind (run row36647Orientation.signs 6 0x92a6915495a1a9617496a475)) = box36647_8_gram504_run56 := by decide +kernel

private theorem box36647_8_gram504_run : box36647_8_gram496_right.bind (run row36647Orientation.signs 62 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a476946184a964986486547154a4517451) = box36647_8_gram504_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a476946184a964986486547154a4517451 box36647_8_gram504_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a4 box36647_8_gram504_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a961425121656184915421546152 box36647_8_gram504_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a1 box36647_8_gram504_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a14051 box36647_8_gram504_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a1 box36647_8_gram504_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x92a6915495a1a9617496a475a7659154704295a1a791769191547154 box36647_8_gram504_run48_eq (box36647_8_gram504_run56_eq)))))))

private def box36647_8_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram504_run56 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram504_left : Option (Grid 11) := box36647_8_gram504_leftRows.map Grid.ofRows
private theorem box36647_8_gram504_left_eq : splitChild? row36647Orientation.signs box36647_8_gram504_run56 0 0 4 6 (-185463671228635) false = box36647_8_gram504_left := by decide +kernel

private def box36647_8_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram504_run56 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram504_right : Option (Grid 11) := box36647_8_gram504_rightRows.map Grid.ofRows
private theorem box36647_8_gram504_right_eq : splitChild? row36647Orientation.signs box36647_8_gram504_run56 0 0 4 6 (-185463671228635) true = box36647_8_gram504_right := by decide +kernel

private def box36647_8_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_left.bind (run row36647Orientation.signs 8 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a982a642a6a49621656184986486547492))).map Grid.toRows)
private def box36647_8_gram505_run0 : Option (Grid 11) := box36647_8_gram505_run0Rows.map Grid.ofRows
private theorem box36647_8_gram505_run0_eq : (box36647_8_gram504_left.bind (run row36647Orientation.signs 8 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a982a642a6a49621656184986486547492)) = box36647_8_gram505_run0 := by decide +kernel

private def box36647_8_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram505_run0.bind (run row36647Orientation.signs 8 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a9))).map Grid.toRows)
private def box36647_8_gram505_run8 : Option (Grid 11) := box36647_8_gram505_run8Rows.map Grid.ofRows
private theorem box36647_8_gram505_run8_eq : (box36647_8_gram505_run0.bind (run row36647Orientation.signs 8 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a9)) = box36647_8_gram505_run8 := by decide +kernel

private def box36647_8_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram505_run8.bind (run row36647Orientation.signs 8 0x984393824382987293724372873282403240431040a892a682a692a4a0849864))).map Grid.toRows)
private def box36647_8_gram505_run16 : Option (Grid 11) := box36647_8_gram505_run16Rows.map Grid.ofRows
private theorem box36647_8_gram505_run16_eq : (box36647_8_gram505_run8.bind (run row36647Orientation.signs 8 0x984393824382987293724372873282403240431040a892a682a692a4a0849864)) = box36647_8_gram505_run16 := by decide +kernel

private def box36647_8_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram505_run16.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328240))).map Grid.toRows)
private def box36647_8_gram505_run24 : Option (Grid 11) := box36647_8_gram505_run24Rows.map Grid.ofRows
private theorem box36647_8_gram505_run24_eq : (box36647_8_gram505_run16.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328240)) = box36647_8_gram505_run24 := by decide +kernel

private theorem box36647_8_gram505_run : box36647_8_gram504_left.bind (run row36647Orientation.signs 32 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a982a642a6a49621656184986486547492) = box36647_8_gram505_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a982a642a6a49621656184986486547492 box36647_8_gram505_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a9 box36647_8_gram505_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x984393824382987293724372873282403240431040a892a682a692a4a0849864 box36647_8_gram505_run16_eq (box36647_8_gram505_run24_eq)))

def box36647_8_gram505 : Tree 11 := .close 32 0x984393824382987293724372873282403240431040a892a682a692a4a084986480738742a0427042a9614251312086a982a642a6a49621656184986486547492
private theorem box36647_8_gram505_checked : box36647_8_gram505.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram504_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram505_run (by decide +kernel)

private def box36647_8_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram504_right.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a642a621659864916461547492a9613270))).map Grid.toRows)
private def box36647_8_gram506_run0 : Option (Grid 11) := box36647_8_gram506_run0Rows.map Grid.ofRows
private theorem box36647_8_gram506_run0_eq : (box36647_8_gram504_right.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a642a621659864916461547492a9613270)) = box36647_8_gram506_run0 := by decide +kernel

private def box36647_8_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram506_run0.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a6))).map Grid.toRows)
private def box36647_8_gram506_run8 : Option (Grid 11) := box36647_8_gram506_run8Rows.map Grid.ofRows
private theorem box36647_8_gram506_run8_eq : (box36647_8_gram506_run0.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a6)) = box36647_8_gram506_run8 := by decide +kernel

private def box36647_8_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram506_run8.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042))).map Grid.toRows)
private def box36647_8_gram506_run16 : Option (Grid 11) := box36647_8_gram506_run16Rows.map Grid.ofRows
private theorem box36647_8_gram506_run16_eq : (box36647_8_gram506_run8.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042)) = box36647_8_gram506_run16 := by decide +kernel

private def box36647_8_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram506_run16.bind (run row36647Orientation.signs 8 0x98439382438298729372437287329271824032404310))).map Grid.toRows)
private def box36647_8_gram506_run24 : Option (Grid 11) := box36647_8_gram506_run24Rows.map Grid.ofRows
private theorem box36647_8_gram506_run24_eq : (box36647_8_gram506_run16.bind (run row36647Orientation.signs 8 0x98439382438298729372437287329271824032404310)) = box36647_8_gram506_run24 := by decide +kernel

private def box36647_8_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram506_run24.bind (run row36647Orientation.signs 3 0x984393824382))).map Grid.toRows)
private def box36647_8_gram506_run32 : Option (Grid 11) := box36647_8_gram506_run32Rows.map Grid.ofRows
private theorem box36647_8_gram506_run32_eq : (box36647_8_gram506_run24.bind (run row36647Orientation.signs 3 0x984393824382)) = box36647_8_gram506_run32 := by decide +kernel

private theorem box36647_8_gram506_run : box36647_8_gram504_right.bind (run row36647Orientation.signs 35 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a642a621659864916461547492a9613270) = box36647_8_gram506_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a642a621659864916461547492a9613270 box36647_8_gram506_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a6 box36647_8_gram506_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042 box36647_8_gram506_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x98439382438298729372437287329271824032404310 box36647_8_gram506_run24_eq (box36647_8_gram506_run32_eq))))

def box36647_8_gram506 : Tree 11 := .close 35 0x9843938243829872937243728732927182403240431082a940a892a67165807374928742a042804270427691a9614251312082a992a642a621659864916461547492a9613270
private theorem box36647_8_gram506_checked : box36647_8_gram506.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram504_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram506_run (by decide +kernel)

def box36647_8_gram504 : Tree 11 := .split 62 0x92a6915495a1a9617496a475a7659154704295a1a79176919154715495a17496915495a176919154715495a17496915495a176919154715495a1405195a67496825491546152a052504295a17691a96142512165618491542154615295a1425181a995a682a642a621a691a476946184a964986486547154a4517451 4 6 (-185463671228635) box36647_8_gram505 box36647_8_gram506
private theorem box36647_8_gram504_checked : box36647_8_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram496_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram504_run box36647_8_gram504_left_eq box36647_8_gram504_right_eq box36647_8_gram505_checked box36647_8_gram506_checked

def box36647_8_gram496 : Tree 11 := .split 3 0x615221a6a265 4 5 (134972278045933) box36647_8_gram497 box36647_8_gram504
private theorem box36647_8_gram496_checked : box36647_8_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram495_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram496_run box36647_8_gram496_left_eq box36647_8_gram496_right_eq box36647_8_gram497_checked box36647_8_gram504_checked

private def box36647_8_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram495_right.bind (run row36647Orientation.signs 8 0x95a69154a96195a69154a96195612165618481a99154a9614051615242a621a67465a2656184986495648654))).map Grid.toRows)
private def box36647_8_gram507_run0 : Option (Grid 11) := box36647_8_gram507_run0Rows.map Grid.ofRows
private theorem box36647_8_gram507_run0_eq : (box36647_8_gram495_right.bind (run row36647Orientation.signs 8 0x95a69154a96195a69154a96195612165618481a99154a9614051615242a621a67465a2656184986495648654)) = box36647_8_gram507_run0 := by decide +kernel

private def box36647_8_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram507_run0.bind (run row36647Orientation.signs 8 0x95a69154a96195a69154a96195612165618481a99154a96140516152))).map Grid.toRows)
private def box36647_8_gram507_run8 : Option (Grid 11) := box36647_8_gram507_run8Rows.map Grid.ofRows
private theorem box36647_8_gram507_run8_eq : (box36647_8_gram507_run0.bind (run row36647Orientation.signs 8 0x95a69154a96195a69154a96195612165618481a99154a96140516152)) = box36647_8_gram507_run8 := by decide +kernel

private def box36647_8_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram507_run8.bind (run row36647Orientation.signs 6 0x95a69154a96195a69154a961))).map Grid.toRows)
private def box36647_8_gram507_run16 : Option (Grid 11) := box36647_8_gram507_run16Rows.map Grid.ofRows
private theorem box36647_8_gram507_run16_eq : (box36647_8_gram507_run8.bind (run row36647Orientation.signs 6 0x95a69154a96195a69154a961)) = box36647_8_gram507_run16 := by decide +kernel

private theorem box36647_8_gram507_run : box36647_8_gram495_right.bind (run row36647Orientation.signs 22 0x95a69154a96195a69154a96195612165618481a99154a9614051615242a621a67465a2656184986495648654) = box36647_8_gram507_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x95a69154a96195a69154a96195612165618481a99154a9614051615242a621a67465a2656184986495648654 box36647_8_gram507_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x95a69154a96195a69154a96195612165618481a99154a96140516152 box36647_8_gram507_run8_eq (box36647_8_gram507_run16_eq))

private def box36647_8_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram507_run16 0 0 4 5 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram507_left : Option (Grid 11) := box36647_8_gram507_leftRows.map Grid.ofRows
private theorem box36647_8_gram507_left_eq : splitChild? row36647Orientation.signs box36647_8_gram507_run16 0 0 4 5 (134972278045933) false = box36647_8_gram507_left := by decide +kernel

private def box36647_8_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram507_run16 0 0 4 5 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram507_right : Option (Grid 11) := box36647_8_gram507_rightRows.map Grid.ofRows
private theorem box36647_8_gram507_right_eq : splitChild? row36647Orientation.signs box36647_8_gram507_run16 0 0 4 5 (134972278045933) true = box36647_8_gram507_right := by decide +kernel

private def box36647_8_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram507_left.bind (run row36647Orientation.signs 8 0x915495a6a96195619154956195a69154a961956182549154715495614251))).map Grid.toRows)
private def box36647_8_gram508_run0 : Option (Grid 11) := box36647_8_gram508_run0Rows.map Grid.ofRows
private theorem box36647_8_gram508_run0_eq : (box36647_8_gram507_left.bind (run row36647Orientation.signs 8 0x915495a6a96195619154956195a69154a961956182549154715495614251)) = box36647_8_gram508_run0 := by decide +kernel

private def box36647_8_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram508_run0.bind (run row36647Orientation.signs 7 0x915495a6a96195619154956195a6))).map Grid.toRows)
private def box36647_8_gram508_run8 : Option (Grid 11) := box36647_8_gram508_run8Rows.map Grid.ofRows
private theorem box36647_8_gram508_run8_eq : (box36647_8_gram508_run0.bind (run row36647Orientation.signs 7 0x915495a6a96195619154956195a6)) = box36647_8_gram508_run8 := by decide +kernel

private theorem box36647_8_gram508_run : box36647_8_gram507_left.bind (run row36647Orientation.signs 15 0x915495a6a96195619154956195a69154a961956182549154715495614251) = box36647_8_gram508_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x915495a6a96195619154956195a69154a961956182549154715495614251 box36647_8_gram508_run0_eq (box36647_8_gram508_run8_eq)

private def box36647_8_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram508_run8 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram508_left : Option (Grid 11) := box36647_8_gram508_leftRows.map Grid.ofRows
private theorem box36647_8_gram508_left_eq : splitChild? row36647Orientation.signs box36647_8_gram508_run8 0 0 5 6 (84480884863232) false = box36647_8_gram508_left := by decide +kernel

private def box36647_8_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram508_run8 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram508_right : Option (Grid 11) := box36647_8_gram508_rightRows.map Grid.ofRows
private theorem box36647_8_gram508_right_eq : splitChild? row36647Orientation.signs box36647_8_gram508_run8 0 0 5 6 (84480884863232) true = box36647_8_gram508_right := by decide +kernel

private def box36647_8_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram508_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a682a642a676a5a465a26571656152a791))).map Grid.toRows)
private def box36647_8_gram509_run0 : Option (Grid 11) := box36647_8_gram509_run0Rows.map Grid.ofRows
private theorem box36647_8_gram509_run0_eq : (box36647_8_gram508_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a682a642a676a5a465a26571656152a791)) = box36647_8_gram509_run0 := by decide +kernel

private def box36647_8_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram509_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a6))).map Grid.toRows)
private def box36647_8_gram509_run8 : Option (Grid 11) := box36647_8_gram509_run8Rows.map Grid.ofRows
private theorem box36647_8_gram509_run8_eq : (box36647_8_gram509_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a6)) = box36647_8_gram509_run8 := by decide +kernel

private def box36647_8_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram509_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704274924051749672a5a791769192a491547154))).map Grid.toRows)
private def box36647_8_gram509_run16 : Option (Grid 11) := box36647_8_gram509_run16Rows.map Grid.ofRows
private theorem box36647_8_gram509_run16_eq : (box36647_8_gram509_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704274924051749672a5a791769192a491547154)) = box36647_8_gram509_run16 := by decide +kernel

private def box36647_8_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram509_run16.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270427492))).map Grid.toRows)
private def box36647_8_gram509_run24 : Option (Grid 11) := box36647_8_gram509_run24Rows.map Grid.ofRows
private theorem box36647_8_gram509_run24_eq : (box36647_8_gram509_run16.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270427492)) = box36647_8_gram509_run24 := by decide +kernel

private theorem box36647_8_gram509_run : box36647_8_gram508_left.bind (run row36647Orientation.signs 31 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a682a642a676a5a465a26571656152a791) = box36647_8_gram509_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a682a642a676a5a465a26571656152a791 box36647_8_gram509_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a6 box36647_8_gram509_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742a042704274924051749672a5a791769192a491547154 box36647_8_gram509_run16_eq (box36647_8_gram509_run24_eq)))

def box36647_8_gram509 : Tree 11 := .close 31 0x40a8a08480738742a042704274924051749672a5a791769192a491547154a452a0525042a9619561745195a692a682a642a676a5a465a26571656152a791
private theorem box36647_8_gram509_checked : box36647_8_gram509.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram508_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram509_run (by decide +kernel)

private def box36647_8_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram508_right.bind (run row36647Orientation.signs 8 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276a265a165716586547654915461529561))).map Grid.toRows)
private def box36647_8_gram510_run0 : Option (Grid 11) := box36647_8_gram510_run0Rows.map Grid.ofRows
private theorem box36647_8_gram510_run0_eq : (box36647_8_gram508_right.bind (run row36647Orientation.signs 8 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276a265a165716586547654915461529561)) = box36647_8_gram510_run0 := by decide +kernel

private def box36647_8_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram510_run0.bind (run row36647Orientation.signs 8 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276))).map Grid.toRows)
private def box36647_8_gram510_run8 : Option (Grid 11) := box36647_8_gram510_run8Rows.map Grid.ofRows
private theorem box36647_8_gram510_run8_eq : (box36647_8_gram510_run0.bind (run row36647Orientation.signs 8 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276)) = box36647_8_gram510_run8 := by decide +kernel

private def box36647_8_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram510_run8.bind (run row36647Orientation.signs 8 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1))).map Grid.toRows)
private def box36647_8_gram510_run16 : Option (Grid 11) := box36647_8_gram510_run16Rows.map Grid.ofRows
private theorem box36647_8_gram510_run16_eq : (box36647_8_gram510_run8.bind (run row36647Orientation.signs 8 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1)) = box36647_8_gram510_run16 := by decide +kernel

private def box36647_8_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram510_run16.bind (run row36647Orientation.signs 8 0x8742873232407492438292a14051749642969276))).map Grid.toRows)
private def box36647_8_gram510_run24 : Option (Grid 11) := box36647_8_gram510_run24Rows.map Grid.ofRows
private theorem box36647_8_gram510_run24_eq : (box36647_8_gram510_run16.bind (run row36647Orientation.signs 8 0x8742873232407492438292a14051749642969276)) = box36647_8_gram510_run24 := by decide +kernel

private def box36647_8_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram510_run24.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_8_gram510_run32 : Option (Grid 11) := box36647_8_gram510_run32Rows.map Grid.ofRows
private theorem box36647_8_gram510_run32_eq : (box36647_8_gram510_run24.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_8_gram510_run32 := by decide +kernel

private theorem box36647_8_gram510_run : box36647_8_gram508_right.bind (run row36647Orientation.signs 34 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276a265a165716586547654915461529561) = box36647_8_gram510_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276a265a165716586547654915461529561 box36647_8_gram510_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276 box36647_8_gram510_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1 box36647_8_gram510_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8742873232407492438292a14051749642969276 box36647_8_gram510_run24_eq (box36647_8_gram510_run32_eq))))

def box36647_8_gram510 : Tree 11 := .close 34 0x8742873232407492438292a1405174964296927672a592a4915443729562a452504292a1a7917691a9619561745182a642a69276a265a165716586547654915461529561
private theorem box36647_8_gram510_checked : box36647_8_gram510.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram508_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram510_run (by decide +kernel)

def box36647_8_gram508 : Tree 11 := .split 15 0x915495a6a96195619154956195a69154a961956182549154715495614251 5 6 (84480884863232) box36647_8_gram509 box36647_8_gram510
private theorem box36647_8_gram508_checked : box36647_8_gram508.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram507_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram508_run box36647_8_gram508_left_eq box36647_8_gram508_right_eq box36647_8_gram509_checked box36647_8_gram510_checked

private def box36647_8_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram507_right.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a4769495648654825491547154a05250429561a451745142519041))).map Grid.toRows)
private def box36647_8_gram511_run0 : Option (Grid 11) := box36647_8_gram511_run0Rows.map Grid.ofRows
private theorem box36647_8_gram511_run0_eq : (box36647_8_gram507_right.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a4769495648654825491547154a05250429561a451745142519041)) = box36647_8_gram511_run0 := by decide +kernel

private def box36647_8_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram511_run0.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a476949564865482549154))).map Grid.toRows)
private def box36647_8_gram511_run8 : Option (Grid 11) := box36647_8_gram511_run8Rows.map Grid.ofRows
private theorem box36647_8_gram511_run8_eq : (box36647_8_gram511_run0.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a476949564865482549154)) = box36647_8_gram511_run8 := by decide +kernel

private def box36647_8_gram511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram511_run8.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a6))).map Grid.toRows)
private def box36647_8_gram511_run16 : Option (Grid 11) := box36647_8_gram511_run16Rows.map Grid.ofRows
private theorem box36647_8_gram511_run16_eq : (box36647_8_gram511_run8.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a6)) = box36647_8_gram511_run16 := by decide +kernel

private def box36647_8_gram511_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram511_run16.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a7917691915471549561))).map Grid.toRows)
private def box36647_8_gram511_run24 : Option (Grid 11) := box36647_8_gram511_run24Rows.map Grid.ofRows
private theorem box36647_8_gram511_run24_eq : (box36647_8_gram511_run16.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a7917691915471549561)) = box36647_8_gram511_run24 := by decide +kernel

private def box36647_8_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram511_run24.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a4749274969276))).map Grid.toRows)
private def box36647_8_gram511_run32 : Option (Grid 11) := box36647_8_gram511_run32Rows.map Grid.ofRows
private theorem box36647_8_gram511_run32_eq : (box36647_8_gram511_run24.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a08480738742a0427042429692a4749274969276)) = box36647_8_gram511_run32 := by decide +kernel

private def box36647_8_gram511_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram511_run32.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a0848073))).map Grid.toRows)
private def box36647_8_gram511_run40 : Option (Grid 11) := box36647_8_gram511_run40Rows.map Grid.ofRows
private theorem box36647_8_gram511_run40_eq : (box36647_8_gram511_run32.bind (run row36647Orientation.signs 8 0x87308720708380737082804280a990a4a0848073)) = box36647_8_gram511_run40 := by decide +kernel

private def box36647_8_gram511_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram511_run40.bind (run row36647Orientation.signs 2 0x87308720))).map Grid.toRows)
private def box36647_8_gram511_run48 : Option (Grid 11) := box36647_8_gram511_run48Rows.map Grid.ofRows
private theorem box36647_8_gram511_run48_eq : (box36647_8_gram511_run40.bind (run row36647Orientation.signs 2 0x87308720)) = box36647_8_gram511_run48 := by decide +kernel

private theorem box36647_8_gram511_run : box36647_8_gram507_right.bind (run row36647Orientation.signs 50 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a4769495648654825491547154a05250429561a451745142519041) = box36647_8_gram511_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a4769495648654825491547154a05250429561a451745142519041 box36647_8_gram511_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a476949564865482549154 box36647_8_gram511_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a6 box36647_8_gram511_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a7917691915471549561 box36647_8_gram511_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x87308720708380737082804280a990a4a08480738742a0427042429692a4749274969276 box36647_8_gram511_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x87308720708380737082804280a990a4a0848073 box36647_8_gram511_run40_eq (box36647_8_gram511_run48_eq))))))

def box36647_8_gram511 : Tree 11 := .close 50 0x87308720708380737082804280a990a4a08480738742a0427042429692a474927496927672a5a475a765a791769191547154956195a67496915495627691a961405182a69276746592a4769495648654825491547154a05250429561a451745142519041
private theorem box36647_8_gram511_checked : box36647_8_gram511.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram507_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram511_run (by decide +kernel)

def box36647_8_gram507 : Tree 11 := .split 22 0x95a69154a96195a69154a96195612165618481a99154a9614051615242a621a67465a2656184986495648654 4 5 (134972278045933) box36647_8_gram508 box36647_8_gram511
private theorem box36647_8_gram507_checked : box36647_8_gram507.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram495_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram507_run box36647_8_gram507_left_eq box36647_8_gram507_right_eq box36647_8_gram508_checked box36647_8_gram511_checked

def box36647_8_gram495 : Tree 11 := .split 6 0x618481a9a964a49698648654 5 6 (71858036567557) box36647_8_gram496 box36647_8_gram507
private theorem box36647_8_gram495_checked : box36647_8_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram494_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram495_run box36647_8_gram495_left_eq box36647_8_gram495_right_eq box36647_8_gram496_checked box36647_8_gram507_checked

private def box36647_8_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram494_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_8_gram512_run0 : Option (Grid 11) := box36647_8_gram512_run0Rows.map Grid.ofRows
private theorem box36647_8_gram512_run0_eq : (box36647_8_gram494_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_8_gram512_run0 := by decide +kernel

private theorem box36647_8_gram512_run : box36647_8_gram494_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_8_gram512_run0 :=
  box36647_8_gram512_run0_eq

private def box36647_8_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram512_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram512_left : Option (Grid 11) := box36647_8_gram512_leftRows.map Grid.ofRows
private theorem box36647_8_gram512_left_eq : splitChild? row36647Orientation.signs box36647_8_gram512_run0 0 0 5 6 (71858036567557) false = box36647_8_gram512_left := by decide +kernel

private def box36647_8_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram512_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram512_right : Option (Grid 11) := box36647_8_gram512_rightRows.map Grid.ofRows
private theorem box36647_8_gram512_right_eq : splitChild? row36647Orientation.signs box36647_8_gram512_run0 0 0 5 6 (71858036567557) true = box36647_8_gram512_right := by decide +kernel

private def box36647_8_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram512_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_8_gram513_run0 : Option (Grid 11) := box36647_8_gram513_run0Rows.map Grid.ofRows
private theorem box36647_8_gram513_run0_eq : (box36647_8_gram512_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_8_gram513_run0 := by decide +kernel

private theorem box36647_8_gram513_run : box36647_8_gram512_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_8_gram513_run0 :=
  box36647_8_gram513_run0_eq

private def box36647_8_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram513_run0 0 0 4 5 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram513_left : Option (Grid 11) := box36647_8_gram513_leftRows.map Grid.ofRows
private theorem box36647_8_gram513_left_eq : splitChild? row36647Orientation.signs box36647_8_gram513_run0 0 0 4 5 (134972278045933) false = box36647_8_gram513_left := by decide +kernel

private def box36647_8_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram513_run0 0 0 4 5 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram513_right : Option (Grid 11) := box36647_8_gram513_rightRows.map Grid.ofRows
private theorem box36647_8_gram513_right_eq : splitChild? row36647Orientation.signs box36647_8_gram513_run0 0 0 4 5 (134972278045933) true = box36647_8_gram513_right := by decide +kernel

private def box36647_8_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram513_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564))).map Grid.toRows)
private def box36647_8_gram514_run0 : Option (Grid 11) := box36647_8_gram514_run0Rows.map Grid.ofRows
private theorem box36647_8_gram514_run0_eq : (box36647_8_gram513_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564)) = box36647_8_gram514_run0 := by decide +kernel

private theorem box36647_8_gram514_run : box36647_8_gram513_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564) = box36647_8_gram514_run0 :=
  box36647_8_gram514_run0_eq

def box36647_8_gram514 : Tree 11 := .close 7 0x6542425121a66194915442659564
private theorem box36647_8_gram514_checked : box36647_8_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram513_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram514_run (by decide +kernel)

private def box36647_8_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram513_right.bind (run row36647Orientation.signs 8 0x6542425121a642656184615281a921a942a6a465a964986486549154a451))).map Grid.toRows)
private def box36647_8_gram515_run0 : Option (Grid 11) := box36647_8_gram515_run0Rows.map Grid.ofRows
private theorem box36647_8_gram515_run0_eq : (box36647_8_gram513_right.bind (run row36647Orientation.signs 8 0x6542425121a642656184615281a921a942a6a465a964986486549154a451)) = box36647_8_gram515_run0 := by decide +kernel

private def box36647_8_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram515_run0.bind (run row36647Orientation.signs 7 0x6542425121a642656184615281a9))).map Grid.toRows)
private def box36647_8_gram515_run8 : Option (Grid 11) := box36647_8_gram515_run8Rows.map Grid.ofRows
private theorem box36647_8_gram515_run8_eq : (box36647_8_gram515_run0.bind (run row36647Orientation.signs 7 0x6542425121a642656184615281a9)) = box36647_8_gram515_run8 := by decide +kernel

private theorem box36647_8_gram515_run : box36647_8_gram513_right.bind (run row36647Orientation.signs 15 0x6542425121a642656184615281a921a942a6a465a964986486549154a451) = box36647_8_gram515_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6542425121a642656184615281a921a942a6a465a964986486549154a451 box36647_8_gram515_run0_eq (box36647_8_gram515_run8_eq)

def box36647_8_gram515 : Tree 11 := .close 15 0x6542425121a642656184615281a921a942a6a465a964986486549154a451
private theorem box36647_8_gram515_checked : box36647_8_gram515.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram513_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram515_run (by decide +kernel)

def box36647_8_gram513 : Tree 11 := .split 2 0x42a6a265 4 5 (134972278045933) box36647_8_gram514 box36647_8_gram515
private theorem box36647_8_gram513_checked : box36647_8_gram513.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram512_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram513_run box36647_8_gram513_left_eq box36647_8_gram513_right_eq box36647_8_gram514_checked box36647_8_gram515_checked

private def box36647_8_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram512_right.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a66184915481a942a6a265986495648654))).map Grid.toRows)
private def box36647_8_gram516_run0 : Option (Grid 11) := box36647_8_gram516_run0Rows.map Grid.ofRows
private theorem box36647_8_gram516_run0_eq : (box36647_8_gram512_right.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a66184915481a942a6a265986495648654)) = box36647_8_gram516_run0 := by decide +kernel

private def box36647_8_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run0.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a6))).map Grid.toRows)
private def box36647_8_gram516_run8 : Option (Grid 11) := box36647_8_gram516_run8Rows.map Grid.ofRows
private theorem box36647_8_gram516_run8_eq : (box36647_8_gram516_run0.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a6)) = box36647_8_gram516_run8 := by decide +kernel

private def box36647_8_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run8.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a9614251))).map Grid.toRows)
private def box36647_8_gram516_run16 : Option (Grid 11) := box36647_8_gram516_run16Rows.map Grid.ofRows
private theorem box36647_8_gram516_run16_eq : (box36647_8_gram516_run8.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a9614251)) = box36647_8_gram516_run16 := by decide +kernel

private def box36647_8_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run16.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a961425140512165))).map Grid.toRows)
private def box36647_8_gram516_run24 : Option (Grid 11) := box36647_8_gram516_run24Rows.map Grid.ofRows
private theorem box36647_8_gram516_run24_eq : (box36647_8_gram516_run16.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a961425140512165)) = box36647_8_gram516_run24 := by decide +kernel

private def box36647_8_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run24.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184))).map Grid.toRows)
private def box36647_8_gram516_run32 : Option (Grid 11) := box36647_8_gram516_run32Rows.map Grid.ofRows
private theorem box36647_8_gram516_run32_eq : (box36647_8_gram516_run24.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184)) = box36647_8_gram516_run32 := by decide +kernel

private def box36647_8_gram516_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run32.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462))).map Grid.toRows)
private def box36647_8_gram516_run40 : Option (Grid 11) := box36647_8_gram516_run40Rows.map Grid.ofRows
private theorem box36647_8_gram516_run40_eq : (box36647_8_gram516_run32.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462)) = box36647_8_gram516_run40 := by decide +kernel

private def box36647_8_gram516_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run40.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296))).map Grid.toRows)
private def box36647_8_gram516_run48 : Option (Grid 11) := box36647_8_gram516_run48Rows.map Grid.ofRows
private theorem box36647_8_gram516_run48_eq : (box36647_8_gram516_run40.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296)) = box36647_8_gram516_run48 := by decide +kernel

private def box36647_8_gram516_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run48.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a742))).map Grid.toRows)
private def box36647_8_gram516_run56 : Option (Grid 11) := box36647_8_gram516_run56Rows.map Grid.ofRows
private theorem box36647_8_gram516_run56_eq : (box36647_8_gram516_run48.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a742)) = box36647_8_gram516_run56 := by decide +kernel

private def box36647_8_gram516_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run56.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195))).map Grid.toRows)
private def box36647_8_gram516_run64 : Option (Grid 11) := box36647_8_gram516_run64Rows.map Grid.ofRows
private theorem box36647_8_gram516_run64_eq : (box36647_8_gram516_run56.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195)) = box36647_8_gram516_run64 := by decide +kernel

private def box36647_8_gram516_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run64.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a961))).map Grid.toRows)
private def box36647_8_gram516_run72 : Option (Grid 11) := box36647_8_gram516_run72Rows.map Grid.ofRows
private theorem box36647_8_gram516_run72_eq : (box36647_8_gram516_run64.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a961)) = box36647_8_gram516_run72 := by decide +kernel

private def box36647_8_gram516_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run72.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462))).map Grid.toRows)
private def box36647_8_gram516_run80 : Option (Grid 11) := box36647_8_gram516_run80Rows.map Grid.ofRows
private theorem box36647_8_gram516_run80_eq : (box36647_8_gram516_run72.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462)) = box36647_8_gram516_run80 := by decide +kernel

private def box36647_8_gram516_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run80.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164))).map Grid.toRows)
private def box36647_8_gram516_run88 : Option (Grid 11) := box36647_8_gram516_run88Rows.map Grid.ofRows
private theorem box36647_8_gram516_run88_eq : (box36647_8_gram516_run80.bind (run row36647Orientation.signs 8 0xa391937131203210716532a491a431a47164)) = box36647_8_gram516_run88 := by decide +kernel

private def box36647_8_gram516_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram516_run88.bind (run row36647Orientation.signs 1 0xa391))).map Grid.toRows)
private def box36647_8_gram516_run96 : Option (Grid 11) := box36647_8_gram516_run96Rows.map Grid.ofRows
private theorem box36647_8_gram516_run96_eq : (box36647_8_gram516_run88.bind (run row36647Orientation.signs 1 0xa391)) = box36647_8_gram516_run96 := by decide +kernel

private theorem box36647_8_gram516_run : box36647_8_gram512_right.bind (run row36647Orientation.signs 97 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a66184915481a942a6a265986495648654) = box36647_8_gram516_run96 :=
  run_from_eq row36647Orientation.signs 8 89 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a66184915481a942a6a265986495648654 box36647_8_gram516_run0_eq (run_from_eq row36647Orientation.signs 8 81 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a6 box36647_8_gram516_run8_eq (run_from_eq row36647Orientation.signs 8 73 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a9614251 box36647_8_gram516_run16_eq (run_from_eq row36647Orientation.signs 8 65 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a961425140512165 box36647_8_gram516_run24_eq (run_from_eq row36647Orientation.signs 8 57 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184 box36647_8_gram516_run32_eq (run_from_eq row36647Orientation.signs 8 49 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462 box36647_8_gram516_run40_eq (run_from_eq row36647Orientation.signs 8 41 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296 box36647_8_gram516_run48_eq (run_from_eq row36647Orientation.signs 8 33 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a742 box36647_8_gram516_run56_eq (run_from_eq row36647Orientation.signs 8 25 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195 box36647_8_gram516_run64_eq (run_from_eq row36647Orientation.signs 8 17 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a961 box36647_8_gram516_run72_eq (run_from_eq row36647Orientation.signs 8 9 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462 box36647_8_gram516_run80_eq (run_from_eq row36647Orientation.signs 8 1 0xa391937131203210716532a491a431a47164 box36647_8_gram516_run88_eq (box36647_8_gram516_run96_eq))))))))))))

def box36647_8_gram516 : Tree 11 := .close 97 0xa391937131203210716532a491a431a47164715421547492438293724372a4627462a45274526452615265427691a391a96142513270312082a64296927672a57195a26586a491a4926421549562a462a74265427042769195614251405132704296927672a592a491a4825421547692a462a742704250424296927676a592a46184a462a452a7918691a9614251405121656184715481a9916461525042a961425121a6618481a9a9616184615281a921a66184915481a942a6a265986495648654
private theorem box36647_8_gram516_checked : box36647_8_gram516.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram512_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram516_run (by decide +kernel)

def box36647_8_gram512 : Tree 11 := .split 1 0xa964 5 6 (71858036567557) box36647_8_gram513 box36647_8_gram516
private theorem box36647_8_gram512_checked : box36647_8_gram512.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram494_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram512_run box36647_8_gram512_left_eq box36647_8_gram512_right_eq box36647_8_gram513_checked box36647_8_gram516_checked

def box36647_8_gram494 : Tree 11 := .split 2 0x9154a451 4 6 (-172840822932960) box36647_8_gram495 box36647_8_gram512
theorem box36647_8_gram494_checked : box36647_8_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram462_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram494_run box36647_8_gram494_left_eq box36647_8_gram494_right_eq box36647_8_gram495_checked box36647_8_gram512_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
