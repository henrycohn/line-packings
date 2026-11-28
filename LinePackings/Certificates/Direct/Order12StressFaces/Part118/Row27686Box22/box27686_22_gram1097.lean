module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1083_right.bind (run row27686Orientation.signs 15 0x98319183817387a1a081983092308173807387a13270a073914343717031))).map Grid.toRows)
private def box27686_22_gram1097_run0 : Option (Grid 12) := box27686_22_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1097_run0_eq : (box27686_22_gram1083_right.bind (run row27686Orientation.signs 15 0x98319183817387a1a081983092308173807387a13270a073914343717031)) = box27686_22_gram1097_run0 := by decide +kernel

private theorem box27686_22_gram1097_run : box27686_22_gram1083_right.bind (run row27686Orientation.signs 15 0x98319183817387a1a081983092308173807387a13270a073914343717031) = box27686_22_gram1097_run0 :=
  box27686_22_gram1097_run0_eq

private def box27686_22_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1097_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1097_left : Option (Grid 12) := box27686_22_gram1097_leftRows.map Grid.ofRows
private theorem box27686_22_gram1097_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1097_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1097_left := by decide +kernel

private def box27686_22_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1097_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1097_right : Option (Grid 12) := box27686_22_gram1097_rightRows.map Grid.ofRows
private theorem box27686_22_gram1097_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1097_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1097_right := by decide +kernel

private def box27686_22_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1097_left.bind (run row27686Orientation.signs 20 0x8174817387a1849098408193408184719031849084a79174978391838173807387a1a47187317031))).map Grid.toRows)
private def box27686_22_gram1098_run0 : Option (Grid 12) := box27686_22_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1098_run0_eq : (box27686_22_gram1097_left.bind (run row27686Orientation.signs 20 0x8174817387a1849098408193408184719031849084a79174978391838173807387a1a47187317031)) = box27686_22_gram1098_run0 := by decide +kernel

private theorem box27686_22_gram1098_run : box27686_22_gram1097_left.bind (run row27686Orientation.signs 20 0x8174817387a1849098408193408184719031849084a79174978391838173807387a1a47187317031) = box27686_22_gram1098_run0 :=
  box27686_22_gram1098_run0_eq

def box27686_22_gram1098 : Tree 12 := .close 20 0x8174817387a1849098408193408184719031849084a79174978391838173807387a1a47187317031
private theorem box27686_22_gram1098_checked : box27686_22_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1097_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1098_run (by decide +kernel)

private def box27686_22_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1097_right.bind (run row27686Orientation.signs 9 0xb7832173765363723270b0a875a176517031))).map Grid.toRows)
private def box27686_22_gram1099_run0 : Option (Grid 12) := box27686_22_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1099_run0_eq : (box27686_22_gram1097_right.bind (run row27686Orientation.signs 9 0xb7832173765363723270b0a875a176517031)) = box27686_22_gram1099_run0 := by decide +kernel

private theorem box27686_22_gram1099_run : box27686_22_gram1097_right.bind (run row27686Orientation.signs 9 0xb7832173765363723270b0a875a176517031) = box27686_22_gram1099_run0 :=
  box27686_22_gram1099_run0_eq

private def box27686_22_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1099_run0 0 0 1 10 (59722300216936) false).map Grid.toRows)
private def box27686_22_gram1099_left : Option (Grid 12) := box27686_22_gram1099_leftRows.map Grid.ofRows
private theorem box27686_22_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1099_run0 0 0 1 10 (59722300216936) false = box27686_22_gram1099_left := by decide +kernel

private def box27686_22_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1099_run0 0 0 1 10 (59722300216936) true).map Grid.toRows)
private def box27686_22_gram1099_right : Option (Grid 12) := box27686_22_gram1099_rightRows.map Grid.ofRows
private theorem box27686_22_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1099_run0 0 0 1 10 (59722300216936) true = box27686_22_gram1099_right := by decide +kernel

private def box27686_22_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1099_left.bind (run row27686Orientation.signs 32 0xb297b78163b996b88640b19764a5b183a653b781408192a084906370b398b197a6857653607285a184a1b781a0817081a97164519831973190318490b1806370b098b197978391838573817380737653607287a1b781708154715371405198316175a983817380735073637287a175a154a150a1a081a471a371a271))).map Grid.toRows)
private def box27686_22_gram1100_run0 : Option (Grid 12) := box27686_22_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1100_run0_eq : (box27686_22_gram1099_left.bind (run row27686Orientation.signs 32 0xb297b78163b996b88640b19764a5b183a653b781408192a084906370b398b197a6857653607285a184a1b781a0817081a97164519831973190318490b1806370b098b197978391838573817380737653607287a1b781708154715371405198316175a983817380735073637287a175a154a150a1a081a471a371a271)) = box27686_22_gram1100_run0 := by decide +kernel

private def box27686_22_gram1100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1100_run0.bind (run row27686Orientation.signs 30 0xb297b78163b996b88640b19764a5b183a653b781408192a084906370b398b197a6857653607285a184a1b781a0817081a97164519831973190318490))).map Grid.toRows)
private def box27686_22_gram1100_run32 : Option (Grid 12) := box27686_22_gram1100_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1100_run32_eq : (box27686_22_gram1100_run0.bind (run row27686Orientation.signs 30 0xb297b78163b996b88640b19764a5b183a653b781408192a084906370b398b197a6857653607285a184a1b781a0817081a97164519831973190318490)) = box27686_22_gram1100_run32 := by decide +kernel

private theorem box27686_22_gram1100_run : box27686_22_gram1099_left.bind (run row27686Orientation.signs 62 0xb297b78163b996b88640b19764a5b183a653b781408192a084906370b398b197a6857653607285a184a1b781a0817081a97164519831973190318490b1806370b098b197978391838573817380737653607287a1b781708154715371405198316175a983817380735073637287a175a154a150a1a081a471a371a271) = box27686_22_gram1100_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb297b78163b996b88640b19764a5b183a653b781408192a084906370b398b197a6857653607285a184a1b781a0817081a97164519831973190318490b1806370b098b197978391838573817380737653607287a1b781708154715371405198316175a983817380735073637287a175a154a150a1a081a471a371a271 box27686_22_gram1100_run0_eq (box27686_22_gram1100_run32_eq)

private def box27686_22_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1100_run32 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1100_left : Option (Grid 12) := box27686_22_gram1100_leftRows.map Grid.ofRows
private theorem box27686_22_gram1100_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1100_run32 0 0 3 7 (107304197672051) false = box27686_22_gram1100_left := by decide +kernel

private def box27686_22_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1100_run32 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1100_right : Option (Grid 12) := box27686_22_gram1100_rightRows.map Grid.ofRows
private theorem box27686_22_gram1100_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1100_run32 0 0 3 7 (107304197672051) true = box27686_22_gram1100_right := by decide +kernel

private def box27686_22_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1100_left.bind (run row27686Orientation.signs 28 0x90b8b062b2819831218060b8608782b68073b06287a1b2818640b098b197608782b660849783918382738173217380736072763270313270))).map Grid.toRows)
private def box27686_22_gram1101_run0 : Option (Grid 12) := box27686_22_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1101_run0_eq : (box27686_22_gram1100_left.bind (run row27686Orientation.signs 28 0x90b8b062b2819831218060b8608782b68073b06287a1b2818640b098b197608782b660849783918382738173217380736072763270313270)) = box27686_22_gram1101_run0 := by decide +kernel

private theorem box27686_22_gram1101_run : box27686_22_gram1100_left.bind (run row27686Orientation.signs 28 0x90b8b062b2819831218060b8608782b68073b06287a1b2818640b098b197608782b660849783918382738173217380736072763270313270) = box27686_22_gram1101_run0 :=
  box27686_22_gram1101_run0_eq

def box27686_22_gram1101 : Tree 12 := .close 28 0x90b8b062b2819831218060b8608782b68073b06287a1b2818640b098b197608782b660849783918382738173217380736072763270313270
private theorem box27686_22_gram1101_checked : box27686_22_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1100_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1101_run (by decide +kernel)

private def box27686_22_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1100_right.bind (run row27686Orientation.signs 32 0x8760762086b976b996b860b8b0988073b79296726072b06287a1b781b281708198319731903192a0b18021808640b098b197609782b664a5a685a98397839183857382738173a0738073a65364536072b0627632a3716371537143719731703163703270))).map Grid.toRows)
private def box27686_22_gram1102_run0 : Option (Grid 12) := box27686_22_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1102_run0_eq : (box27686_22_gram1100_right.bind (run row27686Orientation.signs 32 0x8760762086b976b996b860b8b0988073b79296726072b06287a1b781b281708198319731903192a0b18021808640b098b197609782b664a5a685a98397839183857382738173a0738073a65364536072b0627632a3716371537143719731703163703270)) = box27686_22_gram1102_run0 := by decide +kernel

private def box27686_22_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1102_run0.bind (run row27686Orientation.signs 18 0x8760762086b976b996b860b8b0988073b79296726072b06287a1b781b281708198319731))).map Grid.toRows)
private def box27686_22_gram1102_run32 : Option (Grid 12) := box27686_22_gram1102_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1102_run32_eq : (box27686_22_gram1102_run0.bind (run row27686Orientation.signs 18 0x8760762086b976b996b860b8b0988073b79296726072b06287a1b781b281708198319731)) = box27686_22_gram1102_run32 := by decide +kernel

private theorem box27686_22_gram1102_run : box27686_22_gram1100_right.bind (run row27686Orientation.signs 50 0x8760762086b976b996b860b8b0988073b79296726072b06287a1b781b281708198319731903192a0b18021808640b098b197609782b664a5a685a98397839183857382738173a0738073a65364536072b0627632a3716371537143719731703163703270) = box27686_22_gram1102_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8760762086b976b996b860b8b0988073b79296726072b06287a1b781b281708198319731903192a0b18021808640b098b197609782b664a5a685a98397839183857382738173a0738073a65364536072b0627632a3716371537143719731703163703270 box27686_22_gram1102_run0_eq (box27686_22_gram1102_run32_eq)

def box27686_22_gram1102 : Tree 12 := .close 50 0x8760762086b976b996b860b8b0988073b79296726072b06287a1b781b281708198319731903192a0b18021808640b098b197609782b664a5a685a98397839183857382738173a0738073a65364536072b0627632a3716371537143719731703163703270
private theorem box27686_22_gram1102_checked : box27686_22_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1100_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1102_run (by decide +kernel)

def box27686_22_gram1100 : Tree 12 := .split 62 0xb297b78163b996b88640b19764a5b183a653b781408192a084906370b398b197a6857653607285a184a1b781a0817081a97164519831973190318490b1806370b098b197978391838573817380737653607287a1b781708154715371405198316175a983817380735073637287a175a154a150a1a081a471a371a271 3 7 (107304197672051) box27686_22_gram1101 box27686_22_gram1102
private theorem box27686_22_gram1100_checked : box27686_22_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1099_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1100_run box27686_22_gram1100_left_eq box27686_22_gram1100_right_eq box27686_22_gram1101_checked box27686_22_gram1102_checked

private def box27686_22_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1099_right.bind (run row27686Orientation.signs 17 0xb781a08154716371983190316175a9839783918381738073637287a175a1a471a271))).map Grid.toRows)
private def box27686_22_gram1103_run0 : Option (Grid 12) := box27686_22_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1103_run0_eq : (box27686_22_gram1099_right.bind (run row27686Orientation.signs 17 0xb781a08154716371983190316175a9839783918381738073637287a175a1a471a271)) = box27686_22_gram1103_run0 := by decide +kernel

private theorem box27686_22_gram1103_run : box27686_22_gram1099_right.bind (run row27686Orientation.signs 17 0xb781a08154716371983190316175a9839783918381738073637287a175a1a471a271) = box27686_22_gram1103_run0 :=
  box27686_22_gram1103_run0_eq

private def box27686_22_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1103_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1103_left : Option (Grid 12) := box27686_22_gram1103_leftRows.map Grid.ofRows
private theorem box27686_22_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1103_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1103_left := by decide +kernel

private def box27686_22_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1103_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1103_right : Option (Grid 12) := box27686_22_gram1103_rightRows.map Grid.ofRows
private theorem box27686_22_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1103_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1103_right := by decide +kernel

private def box27686_22_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1103_left.bind (run row27686Orientation.signs 32 0xb297b19760977632b781637096b8b19764a58673a653b0627632b7816370b1977632b78192a084904390b180b098b197a6859783918381737653a0814081a971903163708073765387a185a184a1a27184906370857321737653983163703270a9839783918381737653b0726072a37153717031))).map Grid.toRows)
private def box27686_22_gram1104_run0 : Option (Grid 12) := box27686_22_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1104_run0_eq : (box27686_22_gram1103_left.bind (run row27686Orientation.signs 32 0xb297b19760977632b781637096b8b19764a58673a653b0627632b7816370b1977632b78192a084904390b180b098b197a6859783918381737653a0814081a971903163708073765387a185a184a1a27184906370857321737653983163703270a9839783918381737653b0726072a37153717031)) = box27686_22_gram1104_run0 := by decide +kernel

private def box27686_22_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1104_run0.bind (run row27686Orientation.signs 26 0xb297b19760977632b781637096b8b19764a58673a653b0627632b7816370b1977632b78192a084904390b180b098b197a6859783))).map Grid.toRows)
private def box27686_22_gram1104_run32 : Option (Grid 12) := box27686_22_gram1104_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1104_run32_eq : (box27686_22_gram1104_run0.bind (run row27686Orientation.signs 26 0xb297b19760977632b781637096b8b19764a58673a653b0627632b7816370b1977632b78192a084904390b180b098b197a6859783)) = box27686_22_gram1104_run32 := by decide +kernel

private theorem box27686_22_gram1104_run : box27686_22_gram1103_left.bind (run row27686Orientation.signs 58 0xb297b19760977632b781637096b8b19764a58673a653b0627632b7816370b1977632b78192a084904390b180b098b197a6859783918381737653a0814081a971903163708073765387a185a184a1a27184906370857321737653983163703270a9839783918381737653b0726072a37153717031) = box27686_22_gram1104_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb297b19760977632b781637096b8b19764a58673a653b0627632b7816370b1977632b78192a084904390b180b098b197a6859783918381737653a0814081a971903163708073765387a185a184a1a27184906370857321737653983163703270a9839783918381737653b0726072a37153717031 box27686_22_gram1104_run0_eq (box27686_22_gram1104_run32_eq)

private def box27686_22_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1104_run32 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1104_left : Option (Grid 12) := box27686_22_gram1104_leftRows.map Grid.ofRows
private theorem box27686_22_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1104_run32 0 0 1 7 (-31200358707072) false = box27686_22_gram1104_left := by decide +kernel

private def box27686_22_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1104_run32 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1104_right : Option (Grid 12) := box27686_22_gram1104_rightRows.map Grid.ofRows
private theorem box27686_22_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1104_run32 0 0 1 7 (-31200358707072) true = box27686_22_gram1104_right := by decide +kernel

private def box27686_22_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1104_left.bind (run row27686Orientation.signs 32 0x409898b6867396539672763287a140818471637153719741954192a06370327096b86175608491749783918386738173a073807364726072763287a175a184a142a1a4715471637170316370))).map Grid.toRows)
private def box27686_22_gram1105_run0 : Option (Grid 12) := box27686_22_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1105_run0_eq : (box27686_22_gram1104_left.bind (run row27686Orientation.signs 32 0x409898b6867396539672763287a140818471637153719741954192a06370327096b86175608491749783918386738173a073807364726072763287a175a184a142a1a4715471637170316370)) = box27686_22_gram1105_run0 := by decide +kernel

private def box27686_22_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1105_run0.bind (run row27686Orientation.signs 6 0x409898b68673965396727632))).map Grid.toRows)
private def box27686_22_gram1105_run32 : Option (Grid 12) := box27686_22_gram1105_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1105_run32_eq : (box27686_22_gram1105_run0.bind (run row27686Orientation.signs 6 0x409898b68673965396727632)) = box27686_22_gram1105_run32 := by decide +kernel

private theorem box27686_22_gram1105_run : box27686_22_gram1104_left.bind (run row27686Orientation.signs 38 0x409898b6867396539672763287a140818471637153719741954192a06370327096b86175608491749783918386738173a073807364726072763287a175a184a142a1a4715471637170316370) = box27686_22_gram1105_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b6867396539672763287a140818471637153719741954192a06370327096b86175608491749783918386738173a073807364726072763287a175a184a142a1a4715471637170316370 box27686_22_gram1105_run0_eq (box27686_22_gram1105_run32_eq)

def box27686_22_gram1105 : Tree 12 := .close 38 0x409898b6867396539672763287a140818471637153719741954192a06370327096b86175608491749783918386738173a073807364726072763287a175a184a142a1a4715471637170316370
private theorem box27686_22_gram1105_checked : box27686_22_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1104_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1105_run (by decide +kernel)

private def box27686_22_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1104_right.bind (run row27686Orientation.signs 32 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b19782b6a67561756084a98397839183867382738173a073807364536072b06287a175a184a1b781a971a4715471a371637153714371a271407197317031b1806370))).map Grid.toRows)
private def box27686_22_gram1106_run0 : Option (Grid 12) := box27686_22_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1106_run0_eq : (box27686_22_gram1104_right.bind (run row27686Orientation.signs 32 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b19782b6a67561756084a98397839183867382738173a073807364536072b06287a175a184a1b781a971a4715471a371637153714371a271407197317031b1806370)) = box27686_22_gram1106_run0 := by decide +kernel

private def box27686_22_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1106_run0.bind (run row27686Orientation.signs 32 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b197))).map Grid.toRows)
private def box27686_22_gram1106_run32 : Option (Grid 12) := box27686_22_gram1106_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1106_run32_eq : (box27686_22_gram1106_run0.bind (run row27686Orientation.signs 32 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b197)) = box27686_22_gram1106_run32 := by decide +kernel

private def box27686_22_gram1106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1106_run32.bind (run row27686Orientation.signs 13 0x98b6967597838673985385628671954176212180637086b996b8))).map Grid.toRows)
private def box27686_22_gram1106_run64 : Option (Grid 12) := box27686_22_gram1106_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1106_run64_eq : (box27686_22_gram1106_run32.bind (run row27686Orientation.signs 13 0x98b6967597838673985385628671954176212180637086b996b8)) = box27686_22_gram1106_run64 := by decide +kernel

private theorem box27686_22_gram1106_run : box27686_22_gram1104_right.bind (run row27686Orientation.signs 77 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b19782b6a67561756084a98397839183867382738173a073807364536072b06287a175a184a1b781a971a4715471a371637153714371a271407197317031b1806370) = box27686_22_gram1106_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b19782b6a67561756084a98397839183867382738173a073807364536072b06287a175a184a1b781a971a4715471a371637153714371a271407197317031b1806370 box27686_22_gram1106_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b197 box27686_22_gram1106_run32_eq (box27686_22_gram1106_run64_eq))

def box27686_22_gram1106 : Tree 12 := .close 77 0x98b6967597838673985385628671954176212180637086b996b863a8608782b65286617591838673857382735273817361738073a6539672763287a185a1b2815471637153719831973192a021a0b18063703270b098b297b19782b6a67561756084a98397839183867382738173a073807364536072b06287a175a184a1b781a971a4715471a371637153714371a271407197317031b1806370
private theorem box27686_22_gram1106_checked : box27686_22_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1104_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1106_run (by decide +kernel)

def box27686_22_gram1104 : Tree 12 := .split 58 0xb297b19760977632b781637096b8b19764a58673a653b0627632b7816370b1977632b78192a084904390b180b098b197a6859783918381737653a0814081a971903163708073765387a185a184a1a27184906370857321737653983163703270a9839783918381737653b0726072a37153717031 1 7 (-31200358707072) box27686_22_gram1105 box27686_22_gram1106
private theorem box27686_22_gram1104_checked : box27686_22_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1103_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1104_run box27686_22_gram1104_left_eq box27686_22_gram1104_right_eq box27686_22_gram1105_checked box27686_22_gram1106_checked

private def box27686_22_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1103_right.bind (run row27686Orientation.signs 32 0x813080b990b88073b072b7819831b197b792b781b28192a021a0b180b098b297b197978391838273817387a182a1b781a081a971a27198319731903192a021a0b180b098b197a98391838173a0738073b072a971a37197317031))).map Grid.toRows)
private def box27686_22_gram1107_run0 : Option (Grid 12) := box27686_22_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1107_run0_eq : (box27686_22_gram1103_right.bind (run row27686Orientation.signs 32 0x813080b990b88073b072b7819831b197b792b781b28192a021a0b180b098b297b197978391838273817387a182a1b781a081a971a27198319731903192a021a0b180b098b197a98391838173a0738073b072a971a37197317031)) = box27686_22_gram1107_run0 := by decide +kernel

private def box27686_22_gram1107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1107_run0.bind (run row27686Orientation.signs 13 0x813080b990b88073b072b7819831b197b792b781b28192a021a0))).map Grid.toRows)
private def box27686_22_gram1107_run32 : Option (Grid 12) := box27686_22_gram1107_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1107_run32_eq : (box27686_22_gram1107_run0.bind (run row27686Orientation.signs 13 0x813080b990b88073b072b7819831b197b792b781b28192a021a0)) = box27686_22_gram1107_run32 := by decide +kernel

private theorem box27686_22_gram1107_run : box27686_22_gram1103_right.bind (run row27686Orientation.signs 45 0x813080b990b88073b072b7819831b197b792b781b28192a021a0b180b098b297b197978391838273817387a182a1b781a081a971a27198319731903192a021a0b180b098b197a98391838173a0738073b072a971a37197317031) = box27686_22_gram1107_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x813080b990b88073b072b7819831b197b792b781b28192a021a0b180b098b297b197978391838273817387a182a1b781a081a971a27198319731903192a021a0b180b098b197a98391838173a0738073b072a971a37197317031 box27686_22_gram1107_run0_eq (box27686_22_gram1107_run32_eq)

def box27686_22_gram1107 : Tree 12 := .close 45 0x813080b990b88073b072b7819831b197b792b781b28192a021a0b180b098b297b197978391838273817387a182a1b781a081a971a27198319731903192a021a0b180b098b197a98391838173a0738073b072a971a37197317031
private theorem box27686_22_gram1107_checked : box27686_22_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1103_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1107_run (by decide +kernel)

def box27686_22_gram1103 : Tree 12 := .split 17 0xb781a08154716371983190316175a9839783918381738073637287a175a1a471a271 3 7 (107304197672051) box27686_22_gram1104 box27686_22_gram1107
private theorem box27686_22_gram1103_checked : box27686_22_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1099_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1103_run box27686_22_gram1103_left_eq box27686_22_gram1103_right_eq box27686_22_gram1104_checked box27686_22_gram1107_checked

def box27686_22_gram1099 : Tree 12 := .split 9 0xb7832173765363723270b0a875a176517031 1 10 (59722300216936) box27686_22_gram1100 box27686_22_gram1103
private theorem box27686_22_gram1099_checked : box27686_22_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1097_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1099_run box27686_22_gram1099_left_eq box27686_22_gram1099_right_eq box27686_22_gram1100_checked box27686_22_gram1103_checked

def box27686_22_gram1097 : Tree 12 := .split 15 0x98319183817387a1a081983092308173807387a13270a073914343717031 1 7 (-36904747009045) box27686_22_gram1098 box27686_22_gram1099
theorem box27686_22_gram1097_checked : box27686_22_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1083_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1097_run box27686_22_gram1097_left_eq box27686_22_gram1097_right_eq box27686_22_gram1098_checked box27686_22_gram1099_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
