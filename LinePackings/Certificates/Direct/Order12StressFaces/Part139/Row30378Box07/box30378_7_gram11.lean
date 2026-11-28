module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.Bounds

/-! # Gram checks for row 30378 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram10_left.bind (run row30378Orientation.signs 6 0x96baa69775b9a38797837083))).map Grid.toRows)
private def box30378_7_gram11_run0 : Option (Grid 12) := box30378_7_gram11_run0Rows.map Grid.ofRows
private theorem box30378_7_gram11_run0_eq : (box30378_7_gram10_left.bind (run row30378Orientation.signs 6 0x96baa69775b9a38797837083)) = box30378_7_gram11_run0 := by decide +kernel

private theorem box30378_7_gram11_run : box30378_7_gram10_left.bind (run row30378Orientation.signs 6 0x96baa69775b9a38797837083) = box30378_7_gram11_run0 :=
  box30378_7_gram11_run0_eq

private def box30378_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram11_run0 0 0 7 11 (57801714983490) false).map Grid.toRows)
private def box30378_7_gram11_left : Option (Grid 12) := box30378_7_gram11_leftRows.map Grid.ofRows
private theorem box30378_7_gram11_left_eq : splitChild? row30378Orientation.signs box30378_7_gram11_run0 0 0 7 11 (57801714983490) false = box30378_7_gram11_left := by decide +kernel

private def box30378_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram11_run0 0 0 7 11 (57801714983490) true).map Grid.toRows)
private def box30378_7_gram11_right : Option (Grid 12) := box30378_7_gram11_rightRows.map Grid.ofRows
private theorem box30378_7_gram11_right_eq : splitChild? row30378Orientation.signs box30378_7_gram11_run0 0 0 7 11 (57801714983490) true = box30378_7_gram11_right := by decide +kernel

private def box30378_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram11_left.bind (run row30378Orientation.signs 1 0x96b7))).map Grid.toRows)
private def box30378_7_gram12_run0 : Option (Grid 12) := box30378_7_gram12_run0Rows.map Grid.ofRows
private theorem box30378_7_gram12_run0_eq : (box30378_7_gram11_left.bind (run row30378Orientation.signs 1 0x96b7)) = box30378_7_gram12_run0 := by decide +kernel

private theorem box30378_7_gram12_run : box30378_7_gram11_left.bind (run row30378Orientation.signs 1 0x96b7) = box30378_7_gram12_run0 :=
  box30378_7_gram12_run0_eq

private def box30378_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram12_run0 0 0 7 8 (144280170563667) false).map Grid.toRows)
private def box30378_7_gram12_left : Option (Grid 12) := box30378_7_gram12_leftRows.map Grid.ofRows
private theorem box30378_7_gram12_left_eq : splitChild? row30378Orientation.signs box30378_7_gram12_run0 0 0 7 8 (144280170563667) false = box30378_7_gram12_left := by decide +kernel

private def box30378_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram12_run0 0 0 7 8 (144280170563667) true).map Grid.toRows)
private def box30378_7_gram12_right : Option (Grid 12) := box30378_7_gram12_rightRows.map Grid.ofRows
private theorem box30378_7_gram12_right_eq : splitChild? row30378Orientation.signs box30378_7_gram12_run0 0 0 7 8 (144280170563667) true = box30378_7_gram12_right := by decide +kernel

private def box30378_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram12_left.bind (run row30378Orientation.signs 4 0x9086a07398a7a387))).map Grid.toRows)
private def box30378_7_gram13_run0 : Option (Grid 12) := box30378_7_gram13_run0Rows.map Grid.ofRows
private theorem box30378_7_gram13_run0_eq : (box30378_7_gram12_left.bind (run row30378Orientation.signs 4 0x9086a07398a7a387)) = box30378_7_gram13_run0 := by decide +kernel

private theorem box30378_7_gram13_run : box30378_7_gram12_left.bind (run row30378Orientation.signs 4 0x9086a07398a7a387) = box30378_7_gram13_run0 :=
  box30378_7_gram13_run0_eq

private def box30378_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram13_run0 0 0 7 11 (39474158228135) false).map Grid.toRows)
private def box30378_7_gram13_left : Option (Grid 12) := box30378_7_gram13_leftRows.map Grid.ofRows
private theorem box30378_7_gram13_left_eq : splitChild? row30378Orientation.signs box30378_7_gram13_run0 0 0 7 11 (39474158228135) false = box30378_7_gram13_left := by decide +kernel

private def box30378_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram13_run0 0 0 7 11 (39474158228135) true).map Grid.toRows)
private def box30378_7_gram13_right : Option (Grid 12) := box30378_7_gram13_rightRows.map Grid.ofRows
private theorem box30378_7_gram13_right_eq : splitChild? row30378Orientation.signs box30378_7_gram13_run0 0 0 7 11 (39474158228135) true = box30378_7_gram13_right := by decide +kernel

private def box30378_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram13_left.bind (run row30378Orientation.signs 18 0x809390866082b09380935093715353b895b763b7b387908675b8759898b7a6b796b7b3a7))).map Grid.toRows)
private def box30378_7_gram14_run0 : Option (Grid 12) := box30378_7_gram14_run0Rows.map Grid.ofRows
private theorem box30378_7_gram14_run0_eq : (box30378_7_gram13_left.bind (run row30378Orientation.signs 18 0x809390866082b09380935093715353b895b763b7b387908675b8759898b7a6b796b7b3a7)) = box30378_7_gram14_run0 := by decide +kernel

private theorem box30378_7_gram14_run : box30378_7_gram13_left.bind (run row30378Orientation.signs 18 0x809390866082b09380935093715353b895b763b7b387908675b8759898b7a6b796b7b3a7) = box30378_7_gram14_run0 :=
  box30378_7_gram14_run0_eq

private def box30378_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram14_run0 0 0 7 8 (133869637258615) false).map Grid.toRows)
private def box30378_7_gram14_left : Option (Grid 12) := box30378_7_gram14_leftRows.map Grid.ofRows
private theorem box30378_7_gram14_left_eq : splitChild? row30378Orientation.signs box30378_7_gram14_run0 0 0 7 8 (133869637258615) false = box30378_7_gram14_left := by decide +kernel

private def box30378_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram14_run0 0 0 7 8 (133869637258615) true).map Grid.toRows)
private def box30378_7_gram14_right : Option (Grid 12) := box30378_7_gram14_rightRows.map Grid.ofRows
private theorem box30378_7_gram14_right_eq : splitChild? row30378Orientation.signs box30378_7_gram14_run0 0 0 7 8 (133869637258615) true = box30378_7_gram14_right := by decide +kernel

private def box30378_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram14_left.bind (run row30378Orientation.signs 32 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b0879286908672b5b093809350939783a0737063985321539680b2803260923071ba75b853b898b763b7b3a763a7ba87b387a387b0879086b0767083a06370636082))).map Grid.toRows)
private def box30378_7_gram15_run0 : Option (Grid 12) := box30378_7_gram15_run0Rows.map Grid.ofRows
private theorem box30378_7_gram15_run0_eq : (box30378_7_gram14_left.bind (run row30378Orientation.signs 32 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b0879286908672b5b093809350939783a0737063985321539680b2803260923071ba75b853b898b763b7b3a763a7ba87b387a387b0879086b0767083a06370636082)) = box30378_7_gram15_run0 := by decide +kernel

private def box30378_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram15_run0.bind (run row30378Orientation.signs 32 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b087))).map Grid.toRows)
private def box30378_7_gram15_run32 : Option (Grid 12) := box30378_7_gram15_run32Rows.map Grid.ofRows
private theorem box30378_7_gram15_run32_eq : (box30378_7_gram15_run0.bind (run row30378Orientation.signs 32 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b087)) = box30378_7_gram15_run32 := by decide +kernel

private def box30378_7_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram15_run32.bind (run row30378Orientation.signs 32 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b8))).map Grid.toRows)
private def box30378_7_gram15_run64 : Option (Grid 12) := box30378_7_gram15_run64Rows.map Grid.ofRows
private theorem box30378_7_gram15_run64_eq : (box30378_7_gram15_run32.bind (run row30378Orientation.signs 32 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b8)) = box30378_7_gram15_run64 := by decide +kernel

private def box30378_7_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram15_run64.bind (run row30378Orientation.signs 13 0xa194a9839873a1636153659297523120921065b832a898b796b7))).map Grid.toRows)
private def box30378_7_gram15_run96 : Option (Grid 12) := box30378_7_gram15_run96Rows.map Grid.ofRows
private theorem box30378_7_gram15_run96_eq : (box30378_7_gram15_run64.bind (run row30378Orientation.signs 13 0xa194a9839873a1636153659297523120921065b832a898b796b7)) = box30378_7_gram15_run96 := by decide +kernel

private theorem box30378_7_gram15_run : box30378_7_gram14_left.bind (run row30378Orientation.signs 109 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b0879286908672b5b093809350939783a0737063985321539680b2803260923071ba75b853b898b763b7b3a763a7ba87b387a387b0879086b0767083a06370636082) = box30378_7_gram15_run96 :=
  run_from_eq row30378Orientation.signs 32 77 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b0879286908672b5b093809350939783a0737063985321539680b2803260923071ba75b853b898b763b7b3a763a7ba87b387a387b0879086b0767083a06370636082 box30378_7_gram15_run0_eq (run_from_eq row30378Orientation.signs 32 45 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b087 box30378_7_gram15_run32_eq (run_from_eq row30378Orientation.signs 32 13 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b8 box30378_7_gram15_run64_eq (box30378_7_gram15_run96_eq)))

def box30378_7_gram15 : Tree 12 := .close 109 0xa194a9839873a1636153659297523120921065b832a898b796b795b7a2b791b721b786a763a7a6879086b276a27682b57295b2759275b17591a480939783975375926052a6b086b0a1b071b09680b28092809860215071ba50b898b796b795b765b79086b276b07672959275b175809350939783a0637063975375926052a0b1a1b071b092809230712070b832a898b796b795b765b7a2b7b0879286908672b5b093809350939783a0737063985321539680b2803260923071ba75b853b898b763b7b3a763a7ba87b387a387b0879086b0767083a06370636082
private theorem box30378_7_gram15_checked : box30378_7_gram15.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30378_7_gram15_run (by decide +kernel)

private def box30378_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram14_right.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052a0b1a1b096803260923098b796b7a5b795b765979086b076b093809350939783a073a063705375b853b898b796b795b763b7b3a763a7a597ba87b387a3879783))).map Grid.toRows)
private def box30378_7_gram16_run0 : Option (Grid 12) := box30378_7_gram16_run0Rows.map Grid.ofRows
private theorem box30378_7_gram16_run0_eq : (box30378_7_gram14_right.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052a0b1a1b096803260923098b796b7a5b795b765979086b076b093809350939783a073a063705375b853b898b796b795b763b7b3a763a7a597ba87b387a3879783)) = box30378_7_gram16_run0 := by decide +kernel

private def box30378_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram16_run0.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052))).map Grid.toRows)
private def box30378_7_gram16_run32 : Option (Grid 12) := box30378_7_gram16_run32Rows.map Grid.ofRows
private theorem box30378_7_gram16_run32_eq : (box30378_7_gram16_run0.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052)) = box30378_7_gram16_run32 := by decide +kernel

private def box30378_7_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram16_run32.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b497))).map Grid.toRows)
private def box30378_7_gram16_run64 : Option (Grid 12) := box30378_7_gram16_run64Rows.map Grid.ofRows
private theorem box30378_7_gram16_run64_eq : (box30378_7_gram16_run32.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b497)) = box30378_7_gram16_run64 := by decide +kernel

private def box30378_7_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram16_run64.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b54395))).map Grid.toRows)
private def box30378_7_gram16_run96 : Option (Grid 12) := box30378_7_gram16_run96Rows.map Grid.ofRows
private theorem box30378_7_gram16_run96_eq : (box30378_7_gram16_run64.bind (run row30378Orientation.signs 32 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b54395)) = box30378_7_gram16_run96 := by decide +kernel

private def box30378_7_gram16_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram16_run96.bind (run row30378Orientation.signs 7 0xa194a953a143a531316061a996b7))).map Grid.toRows)
private def box30378_7_gram16_run128 : Option (Grid 12) := box30378_7_gram16_run128Rows.map Grid.ofRows
private theorem box30378_7_gram16_run128_eq : (box30378_7_gram16_run96.bind (run row30378Orientation.signs 7 0xa194a953a143a531316061a996b7)) = box30378_7_gram16_run128 := by decide +kernel

private theorem box30378_7_gram16_run : box30378_7_gram14_right.bind (run row30378Orientation.signs 135 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052a0b1a1b096803260923098b796b7a5b795b765979086b076b093809350939783a073a063705375b853b898b796b795b763b7b3a763a7a597ba87b387a3879783) = box30378_7_gram16_run128 :=
  run_from_eq row30378Orientation.signs 32 103 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052a0b1a1b096803260923098b796b7a5b795b765979086b076b093809350939783a073a063705375b853b898b796b795b763b7b3a763a7a597ba87b387a3879783 box30378_7_gram16_run0_eq (run_from_eq row30378Orientation.signs 32 71 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052 box30378_7_gram16_run32_eq (run_from_eq row30378Orientation.signs 32 39 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b497 box30378_7_gram16_run64_eq (run_from_eq row30378Orientation.signs 32 7 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b54395 box30378_7_gram16_run96_eq (box30378_7_gram16_run128_eq))))

def box30378_7_gram16 : Tree 12 := .close 135 0xa194a953a143a531316061a996b795b791b763a74395b17591a4a194978375926082543186b0a1b071b061b096a0a680a96098603160921071ba61a991b721b763a792869086b276b07682b543957295b17591a4a19480939783a06375926052a0b170515431a6b086b0a1b071b061b09680b2809280986031606130312071ba43b995b791b721b763a76597b49792869086b276b0767295b1758093a063706361537592605254a17051a6b0a1b071b096809280923074ba71ba659792869086b07680935093a063706370536052a0b1a1b096803260923098b796b7a5b795b765979086b076b093809350939783a073a063705375b853b898b796b795b763b7b3a763a7a597ba87b387a3879783
private theorem box30378_7_gram16_checked : box30378_7_gram16.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram16_run (by decide +kernel)

def box30378_7_gram14 : Tree 12 := .split 18 0x809390866082b09380935093715353b895b763b7b387908675b8759898b7a6b796b7b3a7 7 8 (133869637258615) box30378_7_gram15 box30378_7_gram16
private theorem box30378_7_gram14_checked : box30378_7_gram14.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram14_run box30378_7_gram14_left_eq box30378_7_gram14_right_eq box30378_7_gram15_checked box30378_7_gram16_checked

private def box30378_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram13_right.bind (run row30378Orientation.signs 32 0x70b67096b076978370836052986070ba90b850b896b798a76597b097609775b670a6a096b0768093978370836082986065b975a870a896b798a7a596a096a0869086b09380939783986065a9b3a9a9b7a6b796b7))).map Grid.toRows)
private def box30378_7_gram17_run0 : Option (Grid 12) := box30378_7_gram17_run0Rows.map Grid.ofRows
private theorem box30378_7_gram17_run0_eq : (box30378_7_gram13_right.bind (run row30378Orientation.signs 32 0x70b67096b076978370836052986070ba90b850b896b798a76597b097609775b670a6a096b0768093978370836082986065b975a870a896b798a7a596a096a0869086b09380939783986065a9b3a9a9b7a6b796b7)) = box30378_7_gram17_run0 := by decide +kernel

private def box30378_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram17_run0.bind (run row30378Orientation.signs 10 0x70b67096b076978370836052986070ba90b850b8))).map Grid.toRows)
private def box30378_7_gram17_run32 : Option (Grid 12) := box30378_7_gram17_run32Rows.map Grid.ofRows
private theorem box30378_7_gram17_run32_eq : (box30378_7_gram17_run0.bind (run row30378Orientation.signs 10 0x70b67096b076978370836052986070ba90b850b8)) = box30378_7_gram17_run32 := by decide +kernel

private theorem box30378_7_gram17_run : box30378_7_gram13_right.bind (run row30378Orientation.signs 42 0x70b67096b076978370836052986070ba90b850b896b798a76597b097609775b670a6a096b0768093978370836082986065b975a870a896b798a7a596a096a0869086b09380939783986065a9b3a9a9b7a6b796b7) = box30378_7_gram17_run32 :=
  run_from_eq row30378Orientation.signs 32 10 0x70b67096b076978370836052986070ba90b850b896b798a76597b097609775b670a6a096b0768093978370836082986065b975a870a896b798a7a596a096a0869086b09380939783986065a9b3a9a9b7a6b796b7 box30378_7_gram17_run0_eq (box30378_7_gram17_run32_eq)

def box30378_7_gram17 : Tree 12 := .close 42 0x70b67096b076978370836052986070ba90b850b896b798a76597b097609775b670a6a096b0768093978370836082986065b975a870a896b798a7a596a096a0869086b09380939783986065a9b3a9a9b7a6b796b7
private theorem box30378_7_gram17_checked : box30378_7_gram17.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram17_run (by decide +kernel)

def box30378_7_gram13 : Tree 12 := .split 4 0x9086a07398a7a387 7 11 (39474158228135) box30378_7_gram14 box30378_7_gram17
private theorem box30378_7_gram13_checked : box30378_7_gram13.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram13_run box30378_7_gram13_left_eq box30378_7_gram13_right_eq box30378_7_gram14_checked box30378_7_gram17_checked

private def box30378_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram12_right.bind (run row30378Orientation.signs 23 0x6130312070832153638032606082809398a7a697908660828093978396b798a790869783a07398b798a7a3879783))).map Grid.toRows)
private def box30378_7_gram18_run0 : Option (Grid 12) := box30378_7_gram18_run0Rows.map Grid.ofRows
private theorem box30378_7_gram18_run0_eq : (box30378_7_gram12_right.bind (run row30378Orientation.signs 23 0x6130312070832153638032606082809398a7a697908660828093978396b798a790869783a07398b798a7a3879783)) = box30378_7_gram18_run0 := by decide +kernel

private theorem box30378_7_gram18_run : box30378_7_gram12_right.bind (run row30378Orientation.signs 23 0x6130312070832153638032606082809398a7a697908660828093978396b798a790869783a07398b798a7a3879783) = box30378_7_gram18_run0 :=
  box30378_7_gram18_run0_eq

private def box30378_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram18_run0 0 0 7 11 (39474158228135) false).map Grid.toRows)
private def box30378_7_gram18_left : Option (Grid 12) := box30378_7_gram18_leftRows.map Grid.ofRows
private theorem box30378_7_gram18_left_eq : splitChild? row30378Orientation.signs box30378_7_gram18_run0 0 0 7 11 (39474158228135) false = box30378_7_gram18_left := by decide +kernel

private def box30378_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram18_run0 0 0 7 11 (39474158228135) true).map Grid.toRows)
private def box30378_7_gram18_right : Option (Grid 12) := box30378_7_gram18_rightRows.map Grid.ofRows
private theorem box30378_7_gram18_right_eq : splitChild? row30378Orientation.signs box30378_7_gram18_run0 0 0 7 11 (39474158228135) true = box30378_7_gram18_right := by decide +kernel

private def box30378_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram18_left.bind (run row30378Orientation.signs 7 0xa5b775a8a597908675b8a9b7a6b7))).map Grid.toRows)
private def box30378_7_gram19_run0 : Option (Grid 12) := box30378_7_gram19_run0Rows.map Grid.ofRows
private theorem box30378_7_gram19_run0_eq : (box30378_7_gram18_left.bind (run row30378Orientation.signs 7 0xa5b775a8a597908675b8a9b7a6b7)) = box30378_7_gram19_run0 := by decide +kernel

private theorem box30378_7_gram19_run : box30378_7_gram18_left.bind (run row30378Orientation.signs 7 0xa5b775a8a597908675b8a9b7a6b7) = box30378_7_gram19_run0 :=
  box30378_7_gram19_run0_eq

private def box30378_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram19_run0 0 0 7 8 (154690703868718) false).map Grid.toRows)
private def box30378_7_gram19_left : Option (Grid 12) := box30378_7_gram19_leftRows.map Grid.ofRows
private theorem box30378_7_gram19_left_eq : splitChild? row30378Orientation.signs box30378_7_gram19_run0 0 0 7 8 (154690703868718) false = box30378_7_gram19_left := by decide +kernel

private def box30378_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram19_run0 0 0 7 8 (154690703868718) true).map Grid.toRows)
private def box30378_7_gram19_right : Option (Grid 12) := box30378_7_gram19_rightRows.map Grid.ofRows
private theorem box30378_7_gram19_right_eq : splitChild? row30378Orientation.signs box30378_7_gram19_run0 0 0 7 8 (154690703868718) true = box30378_7_gram19_right := by decide +kernel

private def box30378_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram19_left.bind (run row30378Orientation.signs 32 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a09481b0613031b89086b0767083a0637063715361536052405181b06597b076b09380935093708353b895b763b7b3879086809375b898b796b7b3a763a7a3879783))).map Grid.toRows)
private def box30378_7_gram20_run0 : Option (Grid 12) := box30378_7_gram20_run0Rows.map Grid.ofRows
private theorem box30378_7_gram20_run0_eq : (box30378_7_gram19_left.bind (run row30378Orientation.signs 32 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a09481b0613031b89086b0767083a0637063715361536052405181b06597b076b09380935093708353b895b763b7b3879086809375b898b796b7b3a763a7a3879783)) = box30378_7_gram20_run0 := by decide +kernel

private def box30378_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram20_run0.bind (run row30378Orientation.signs 32 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a094))).map Grid.toRows)
private def box30378_7_gram20_run32 : Option (Grid 12) := box30378_7_gram20_run32Rows.map Grid.ofRows
private theorem box30378_7_gram20_run32_eq : (box30378_7_gram20_run0.bind (run row30378Orientation.signs 32 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a094)) = box30378_7_gram20_run32 := by decide +kernel

private def box30378_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram20_run32.bind (run row30378Orientation.signs 32 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175))).map Grid.toRows)
private def box30378_7_gram20_run64 : Option (Grid 12) := box30378_7_gram20_run64Rows.map Grid.ofRows
private theorem box30378_7_gram20_run64_eq : (box30378_7_gram20_run32.bind (run row30378Orientation.signs 32 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175)) = box30378_7_gram20_run64 := by decide +kernel

private def box30378_7_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram20_run64.bind (run row30378Orientation.signs 29 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a0637153))).map Grid.toRows)
private def box30378_7_gram20_run96 : Option (Grid 12) := box30378_7_gram20_run96Rows.map Grid.ofRows
private theorem box30378_7_gram20_run96_eq : (box30378_7_gram20_run64.bind (run row30378Orientation.signs 29 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a0637153)) = box30378_7_gram20_run96 := by decide +kernel

private theorem box30378_7_gram20_run : box30378_7_gram19_left.bind (run row30378Orientation.signs 125 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a09481b0613031b89086b0767083a0637063715361536052405181b06597b076b09380935093708353b895b763b7b3879086809375b898b796b7b3a763a7a3879783) = box30378_7_gram20_run96 :=
  run_from_eq row30378Orientation.signs 32 93 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a09481b0613031b89086b0767083a0637063715361536052405181b06597b076b09380935093708353b895b763b7b3879086809375b898b796b7b3a763a7a3879783 box30378_7_gram20_run0_eq (run_from_eq row30378Orientation.signs 32 61 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a094 box30378_7_gram20_run32_eq (run_from_eq row30378Orientation.signs 32 29 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175 box30378_7_gram20_run64_eq (box30378_7_gram20_run96_eq)))

private def box30378_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram20_run96 0 0 7 11 (30310379850457) false).map Grid.toRows)
private def box30378_7_gram20_left : Option (Grid 12) := box30378_7_gram20_leftRows.map Grid.ofRows
private theorem box30378_7_gram20_left_eq : splitChild? row30378Orientation.signs box30378_7_gram20_run96 0 0 7 11 (30310379850457) false = box30378_7_gram20_left := by decide +kernel

private def box30378_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram20_run96 0 0 7 11 (30310379850457) true).map Grid.toRows)
private def box30378_7_gram20_right : Option (Grid 12) := box30378_7_gram20_rightRows.map Grid.ofRows
private theorem box30378_7_gram20_right_eq : splitChild? row30378Orientation.signs box30378_7_gram20_run96 0 0 7 11 (30310379850457) true = box30378_7_gram20_right := by decide +kernel

private def box30378_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram20_left.bind (run row30378Orientation.signs 1 0x6310))).map Grid.toRows)
private def box30378_7_gram21_run0 : Option (Grid 12) := box30378_7_gram21_run0Rows.map Grid.ofRows
private theorem box30378_7_gram21_run0_eq : (box30378_7_gram20_left.bind (run row30378Orientation.signs 1 0x6310)) = box30378_7_gram21_run0 := by decide +kernel

private theorem box30378_7_gram21_run : box30378_7_gram20_left.bind (run row30378Orientation.signs 1 0x6310) = box30378_7_gram21_run0 :=
  box30378_7_gram21_run0_eq

def box30378_7_gram21 : Tree 12 := .close 1 0x6310
private theorem box30378_7_gram21_checked : box30378_7_gram21.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box30378_7_gram21_run (by decide +kernel)

private def box30378_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram20_right.bind (run row30378Orientation.signs 1 0x6310))).map Grid.toRows)
private def box30378_7_gram22_run0 : Option (Grid 12) := box30378_7_gram22_run0Rows.map Grid.ofRows
private theorem box30378_7_gram22_run0_eq : (box30378_7_gram20_right.bind (run row30378Orientation.signs 1 0x6310)) = box30378_7_gram22_run0 := by decide +kernel

private theorem box30378_7_gram22_run : box30378_7_gram20_right.bind (run row30378Orientation.signs 1 0x6310) = box30378_7_gram22_run0 :=
  box30378_7_gram22_run0_eq

def box30378_7_gram22 : Tree 12 := .close 1 0x6310
private theorem box30378_7_gram22_checked : box30378_7_gram22.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram22_run (by decide +kernel)

def box30378_7_gram20 : Tree 12 := .split 125 0x61ba31bab197b17591a4a19460a371536082a0b1a1b061b086a063a0ba80a6803160613071ba61a991b763a7b076b17591a4a1948073a06371536052a0b17051a1b096a0ba80a680316071ba61a963a76597b076b175917591a4a19480737153a0b17051a1b096a0ba80a6803160613071ba61b7b076b1759175a1948073a06371536052a0b17051a1b03160613071ba63a765979175a194a063a1b096a0a680638071ba91758073a0b17051a1b071baa1b771b031b87186a09481b0613031b89086b0767083a0637063715361536052405181b06597b076b09380935093708353b895b763b7b3879086809375b898b796b7b3a763a7a3879783 7 11 (30310379850457) box30378_7_gram21 box30378_7_gram22
private theorem box30378_7_gram20_checked : box30378_7_gram20.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram20_run box30378_7_gram20_left_eq box30378_7_gram20_right_eq box30378_7_gram21_checked box30378_7_gram22_checked

private def box30378_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram19_right.bind (run row30378Orientation.signs 29 0x71866130312071532153638032609086708360824051a69780935093978396b795b798a7978375a8a5b775b853b875a8b3a898b7b3a763a7a387))).map Grid.toRows)
private def box30378_7_gram23_run0 : Option (Grid 12) := box30378_7_gram23_run0Rows.map Grid.ofRows
private theorem box30378_7_gram23_run0_eq : (box30378_7_gram19_right.bind (run row30378Orientation.signs 29 0x71866130312071532153638032609086708360824051a69780935093978396b795b798a7978375a8a5b775b853b875a8b3a898b7b3a763a7a387)) = box30378_7_gram23_run0 := by decide +kernel

private theorem box30378_7_gram23_run : box30378_7_gram19_right.bind (run row30378Orientation.signs 29 0x71866130312071532153638032609086708360824051a69780935093978396b795b798a7978375a8a5b775b853b875a8b3a898b7b3a763a7a387) = box30378_7_gram23_run0 :=
  box30378_7_gram23_run0_eq

private def box30378_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram23_run0 0 0 7 11 (30310379850457) false).map Grid.toRows)
private def box30378_7_gram23_left : Option (Grid 12) := box30378_7_gram23_leftRows.map Grid.ofRows
private theorem box30378_7_gram23_left_eq : splitChild? row30378Orientation.signs box30378_7_gram23_run0 0 0 7 11 (30310379850457) false = box30378_7_gram23_left := by decide +kernel

private def box30378_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram23_run0 0 0 7 11 (30310379850457) true).map Grid.toRows)
private def box30378_7_gram23_right : Option (Grid 12) := box30378_7_gram23_rightRows.map Grid.ofRows
private theorem box30378_7_gram23_right_eq : splitChild? row30378Orientation.signs box30378_7_gram23_run0 0 0 7 11 (30310379850457) true = box30378_7_gram23_right := by decide +kernel

private def box30378_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram23_left.bind (run row30378Orientation.signs 32 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b03190928074a953b898b796b795b763b791b763a764975497b3879086b0767194b093809350939783608274a975b853b8a9b798b7a6b796b786b795b791b7b3a7))).map Grid.toRows)
private def box30378_7_gram24_run0 : Option (Grid 12) := box30378_7_gram24_run0Rows.map Grid.ofRows
private theorem box30378_7_gram24_run0_eq : (box30378_7_gram23_left.bind (run row30378Orientation.signs 32 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b03190928074a953b898b796b795b763b791b763a764975497b3879086b0767194b093809350939783608274a975b853b8a9b798b7a6b796b786b795b791b7b3a7)) = box30378_7_gram24_run0 := by decide +kernel

private def box30378_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram24_run0.bind (run row30378Orientation.signs 32 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b0))).map Grid.toRows)
private def box30378_7_gram24_run32 : Option (Grid 12) := box30378_7_gram24_run32Rows.map Grid.ofRows
private theorem box30378_7_gram24_run32_eq : (box30378_7_gram24_run0.bind (run row30378Orientation.signs 32 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b0)) = box30378_7_gram24_run32 := by decide +kernel

private def box30378_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram24_run32.bind (run row30378Orientation.signs 32 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b0))).map Grid.toRows)
private def box30378_7_gram24_run64 : Option (Grid 12) := box30378_7_gram24_run64Rows.map Grid.ofRows
private theorem box30378_7_gram24_run64_eq : (box30378_7_gram24_run32.bind (run row30378Orientation.signs 32 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b0)) = box30378_7_gram24_run64 := by decide +kernel

private def box30378_7_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram24_run64.bind (run row30378Orientation.signs 3 0xa0848073a063))).map Grid.toRows)
private def box30378_7_gram24_run96 : Option (Grid 12) := box30378_7_gram24_run96Rows.map Grid.ofRows
private theorem box30378_7_gram24_run96_eq : (box30378_7_gram24_run64.bind (run row30378Orientation.signs 3 0xa0848073a063)) = box30378_7_gram24_run96 := by decide +kernel

private theorem box30378_7_gram24_run : box30378_7_gram23_left.bind (run row30378Orientation.signs 99 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b03190928074a953b898b796b795b763b791b763a764975497b3879086b0767194b093809350939783608274a975b853b8a9b798b7a6b796b786b795b791b7b3a7) = box30378_7_gram24_run96 :=
  run_from_eq row30378Orientation.signs 32 67 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b03190928074a953b898b796b795b763b791b763a764975497b3879086b0767194b093809350939783608274a975b853b8a9b798b7a6b796b786b795b791b7b3a7 box30378_7_gram24_run0_eq (run_from_eq row30378Orientation.signs 32 35 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b0 box30378_7_gram24_run32_eq (run_from_eq row30378Orientation.signs 32 3 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b0 box30378_7_gram24_run64_eq (box30378_7_gram24_run96_eq)))

def box30378_7_gram24 : Tree 12 := .close 99 0xa0848073a06370636082408270514051a04171b084a063a0a6804280846071ba649754974286708640864295b175a094509397838073a06370637153605270514051a1b071b084a06480316071ba74a998b796b795b7a1b740b76597b4978497649754979286718690867086b07671946194a094b0938093509397837083a0636082405181b03190928074a953b898b796b795b763b791b763a764975497b3879086b0767194b093809350939783608274a975b853b8a9b798b7a6b796b786b795b791b7b3a7
private theorem box30378_7_gram24_checked : box30378_7_gram24.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box30378_7_gram24_run (by decide +kernel)

private def box30378_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram23_right.bind (run row30378Orientation.signs 32 0x80648073605240a1a051705140515041a1b071b0648071ba70ba65b7a0b740b7a5976597b49764975497b09770a68496a196a096a0869086b07671946194b09380935093978370636082648074ba84b964b9b4a974a975b853b8a9b798b7a6b796b786b791b7b497b387))).map Grid.toRows)
private def box30378_7_gram25_run0 : Option (Grid 12) := box30378_7_gram25_run0Rows.map Grid.ofRows
private theorem box30378_7_gram25_run0_eq : (box30378_7_gram23_right.bind (run row30378Orientation.signs 32 0x80648073605240a1a051705140515041a1b071b0648071ba70ba65b7a0b740b7a5976597b49764975497b09770a68496a196a096a0869086b07671946194b09380935093978370636082648074ba84b964b9b4a974a975b853b8a9b798b7a6b796b786b791b7b497b387)) = box30378_7_gram25_run0 := by decide +kernel

private def box30378_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram25_run0.bind (run row30378Orientation.signs 21 0x80648073605240a1a051705140515041a1b071b0648071ba70ba65b7a0b740b7a5976597b49764975497))).map Grid.toRows)
private def box30378_7_gram25_run32 : Option (Grid 12) := box30378_7_gram25_run32Rows.map Grid.ofRows
private theorem box30378_7_gram25_run32_eq : (box30378_7_gram25_run0.bind (run row30378Orientation.signs 21 0x80648073605240a1a051705140515041a1b071b0648071ba70ba65b7a0b740b7a5976597b49764975497)) = box30378_7_gram25_run32 := by decide +kernel

private theorem box30378_7_gram25_run : box30378_7_gram23_right.bind (run row30378Orientation.signs 53 0x80648073605240a1a051705140515041a1b071b0648071ba70ba65b7a0b740b7a5976597b49764975497b09770a68496a196a096a0869086b07671946194b09380935093978370636082648074ba84b964b9b4a974a975b853b8a9b798b7a6b796b786b791b7b497b387) = box30378_7_gram25_run32 :=
  run_from_eq row30378Orientation.signs 32 21 0x80648073605240a1a051705140515041a1b071b0648071ba70ba65b7a0b740b7a5976597b49764975497b09770a68496a196a096a0869086b07671946194b09380935093978370636082648074ba84b964b9b4a974a975b853b8a9b798b7a6b796b786b791b7b497b387 box30378_7_gram25_run0_eq (box30378_7_gram25_run32_eq)

def box30378_7_gram25 : Tree 12 := .close 53 0x80648073605240a1a051705140515041a1b071b0648071ba70ba65b7a0b740b7a5976597b49764975497b09770a68496a196a096a0869086b07671946194b09380935093978370636082648074ba84b964b9b4a974a975b853b8a9b798b7a6b796b786b791b7b497b387
private theorem box30378_7_gram25_checked : box30378_7_gram25.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram25_run (by decide +kernel)

def box30378_7_gram23 : Tree 12 := .split 29 0x71866130312071532153638032609086708360824051a69780935093978396b795b798a7978375a8a5b775b853b875a8b3a898b7b3a763a7a387 7 11 (30310379850457) box30378_7_gram24 box30378_7_gram25
private theorem box30378_7_gram23_checked : box30378_7_gram23.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box30378_7_gram23_run box30378_7_gram23_left_eq box30378_7_gram23_right_eq box30378_7_gram24_checked box30378_7_gram25_checked

def box30378_7_gram19 : Tree 12 := .split 7 0xa5b775a8a597908675b8a9b7a6b7 7 8 (154690703868718) box30378_7_gram20 box30378_7_gram23
private theorem box30378_7_gram19_checked : box30378_7_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram19_run box30378_7_gram19_left_eq box30378_7_gram19_right_eq box30378_7_gram20_checked box30378_7_gram23_checked

private def box30378_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram18_right.bind (run row30378Orientation.signs 31 0x70b970b670a6b076978370836082a0b170a8a6b798a7ba97a697b097609770a6a196a096a0869086b09380939783615365b9b3a8a9b798b7a6b796b7ba97))).map Grid.toRows)
private def box30378_7_gram26_run0 : Option (Grid 12) := box30378_7_gram26_run0Rows.map Grid.ofRows
private theorem box30378_7_gram26_run0_eq : (box30378_7_gram18_right.bind (run row30378Orientation.signs 31 0x70b970b670a6b076978370836082a0b170a8a6b798a7ba97a697b097609770a6a196a096a0869086b09380939783615365b9b3a8a9b798b7a6b796b7ba97)) = box30378_7_gram26_run0 := by decide +kernel

private theorem box30378_7_gram26_run : box30378_7_gram18_right.bind (run row30378Orientation.signs 31 0x70b970b670a6b076978370836082a0b170a8a6b798a7ba97a697b097609770a6a196a096a0869086b09380939783615365b9b3a8a9b798b7a6b796b7ba97) = box30378_7_gram26_run0 :=
  box30378_7_gram26_run0_eq

def box30378_7_gram26 : Tree 12 := .close 31 0x70b970b670a6b076978370836082a0b170a8a6b798a7ba97a697b097609770a6a196a096a0869086b09380939783615365b9b3a8a9b798b7a6b796b7ba97
private theorem box30378_7_gram26_checked : box30378_7_gram26.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram26_run (by decide +kernel)

def box30378_7_gram18 : Tree 12 := .split 23 0x6130312070832153638032606082809398a7a697908660828093978396b798a790869783a07398b798a7a3879783 7 11 (39474158228135) box30378_7_gram19 box30378_7_gram26
private theorem box30378_7_gram18_checked : box30378_7_gram18.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box30378_7_gram18_run box30378_7_gram18_left_eq box30378_7_gram18_right_eq box30378_7_gram19_checked box30378_7_gram26_checked

def box30378_7_gram12 : Tree 12 := .split 1 0x96b7 7 8 (144280170563667) box30378_7_gram13 box30378_7_gram18
private theorem box30378_7_gram12_checked : box30378_7_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram12_run box30378_7_gram12_left_eq box30378_7_gram12_right_eq box30378_7_gram13_checked box30378_7_gram18_checked

private def box30378_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram11_right.bind (run row30378Orientation.signs 32 0xba10a0b990b8a0b798a7ba97b097a1b670a6a0969086b0766194b093809397837083648087ba96ba91ba70ba84b964b9b7a9b4a9b3a8a9b7a6b796b798a7ba97a697b497a096a0869086b0769783a073706298ba87ba74bab7a9a9b798b7a6b796b7ba97b49772b6))).map Grid.toRows)
private def box30378_7_gram27_run0 : Option (Grid 12) := box30378_7_gram27_run0Rows.map Grid.ofRows
private theorem box30378_7_gram27_run0_eq : (box30378_7_gram11_right.bind (run row30378Orientation.signs 32 0xba10a0b990b8a0b798a7ba97b097a1b670a6a0969086b0766194b093809397837083648087ba96ba91ba70ba84b964b9b7a9b4a9b3a8a9b7a6b796b798a7ba97a697b497a096a0869086b0769783a073706298ba87ba74bab7a9a9b798b7a6b796b7ba97b49772b6)) = box30378_7_gram27_run0 := by decide +kernel

private def box30378_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram27_run0.bind (run row30378Orientation.signs 20 0xba10a0b990b8a0b798a7ba97b097a1b670a6a0969086b0766194b093809397837083648087ba96ba))).map Grid.toRows)
private def box30378_7_gram27_run32 : Option (Grid 12) := box30378_7_gram27_run32Rows.map Grid.ofRows
private theorem box30378_7_gram27_run32_eq : (box30378_7_gram27_run0.bind (run row30378Orientation.signs 20 0xba10a0b990b8a0b798a7ba97b097a1b670a6a0969086b0766194b093809397837083648087ba96ba)) = box30378_7_gram27_run32 := by decide +kernel

private theorem box30378_7_gram27_run : box30378_7_gram11_right.bind (run row30378Orientation.signs 52 0xba10a0b990b8a0b798a7ba97b097a1b670a6a0969086b0766194b093809397837083648087ba96ba91ba70ba84b964b9b7a9b4a9b3a8a9b7a6b796b798a7ba97a697b497a096a0869086b0769783a073706298ba87ba74bab7a9a9b798b7a6b796b7ba97b49772b6) = box30378_7_gram27_run32 :=
  run_from_eq row30378Orientation.signs 32 20 0xba10a0b990b8a0b798a7ba97b097a1b670a6a0969086b0766194b093809397837083648087ba96ba91ba70ba84b964b9b7a9b4a9b3a8a9b7a6b796b798a7ba97a697b497a096a0869086b0769783a073706298ba87ba74bab7a9a9b798b7a6b796b7ba97b49772b6 box30378_7_gram27_run0_eq (box30378_7_gram27_run32_eq)

def box30378_7_gram27 : Tree 12 := .close 52 0xba10a0b990b8a0b798a7ba97b097a1b670a6a0969086b0766194b093809397837083648087ba96ba91ba70ba84b964b9b7a9b4a9b3a8a9b7a6b796b798a7ba97a697b497a096a0869086b0769783a073706298ba87ba74bab7a9a9b798b7a6b796b7ba97b49772b6
private theorem box30378_7_gram27_checked : box30378_7_gram27.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram27_run (by decide +kernel)

def box30378_7_gram11 : Tree 12 := .split 6 0x96baa69775b9a38797837083 7 11 (57801714983490) box30378_7_gram12 box30378_7_gram27
theorem box30378_7_gram11_checked : box30378_7_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram11_run box30378_7_gram11_left_eq box30378_7_gram11_right_eq box30378_7_gram12_checked box30378_7_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
