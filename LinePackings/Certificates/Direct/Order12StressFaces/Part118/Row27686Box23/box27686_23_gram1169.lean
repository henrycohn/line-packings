module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1155_right.bind (run row27686Orientation.signs 15 0x98319183817387a1a081983092308173807387a13270a073914343717031))).map Grid.toRows)
private def box27686_23_gram1169_run0 : Option (Grid 12) := box27686_23_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1169_run0_eq : (box27686_23_gram1155_right.bind (run row27686Orientation.signs 15 0x98319183817387a1a081983092308173807387a13270a073914343717031)) = box27686_23_gram1169_run0 := by decide +kernel

private theorem box27686_23_gram1169_run : box27686_23_gram1155_right.bind (run row27686Orientation.signs 15 0x98319183817387a1a081983092308173807387a13270a073914343717031) = box27686_23_gram1169_run0 :=
  box27686_23_gram1169_run0_eq

private def box27686_23_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1169_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1169_left : Option (Grid 12) := box27686_23_gram1169_leftRows.map Grid.ofRows
private theorem box27686_23_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1169_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1169_left := by decide +kernel

private def box27686_23_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1169_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1169_right : Option (Grid 12) := box27686_23_gram1169_rightRows.map Grid.ofRows
private theorem box27686_23_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1169_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1169_right := by decide +kernel

private def box27686_23_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1169_left.bind (run row27686Orientation.signs 23 0x71a8817487a187418490984081938173807387a1408184719031849084a7917497839183817387a1a47187317031))).map Grid.toRows)
private def box27686_23_gram1170_run0 : Option (Grid 12) := box27686_23_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1170_run0_eq : (box27686_23_gram1169_left.bind (run row27686Orientation.signs 23 0x71a8817487a187418490984081938173807387a1408184719031849084a7917497839183817387a1a47187317031)) = box27686_23_gram1170_run0 := by decide +kernel

private theorem box27686_23_gram1170_run : box27686_23_gram1169_left.bind (run row27686Orientation.signs 23 0x71a8817487a187418490984081938173807387a1408184719031849084a7917497839183817387a1a47187317031) = box27686_23_gram1170_run0 :=
  box27686_23_gram1170_run0_eq

def box27686_23_gram1170 : Tree 12 := .close 23 0x71a8817487a187418490984081938173807387a1408184719031849084a7917497839183817387a1a47187317031
private theorem box27686_23_gram1170_checked : box27686_23_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1169_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1170_run (by decide +kernel)

private def box27686_23_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1169_right.bind (run row27686Orientation.signs 9 0x7653b783217363723270b0a875a176517031))).map Grid.toRows)
private def box27686_23_gram1171_run0 : Option (Grid 12) := box27686_23_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1171_run0_eq : (box27686_23_gram1169_right.bind (run row27686Orientation.signs 9 0x7653b783217363723270b0a875a176517031)) = box27686_23_gram1171_run0 := by decide +kernel

private theorem box27686_23_gram1171_run : box27686_23_gram1169_right.bind (run row27686Orientation.signs 9 0x7653b783217363723270b0a875a176517031) = box27686_23_gram1171_run0 :=
  box27686_23_gram1171_run0_eq

private def box27686_23_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1171_run0 0 0 1 10 (60200440474820) false).map Grid.toRows)
private def box27686_23_gram1171_left : Option (Grid 12) := box27686_23_gram1171_leftRows.map Grid.ofRows
private theorem box27686_23_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1171_run0 0 0 1 10 (60200440474820) false = box27686_23_gram1171_left := by decide +kernel

private def box27686_23_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1171_run0 0 0 1 10 (60200440474820) true).map Grid.toRows)
private def box27686_23_gram1171_right : Option (Grid 12) := box27686_23_gram1171_rightRows.map Grid.ofRows
private theorem box27686_23_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1171_run0 0 0 1 10 (60200440474820) true = box27686_23_gram1171_right := by decide +kernel

private def box27686_23_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1171_left.bind (run row27686Orientation.signs 32 0xb29760977653b78192a0637063b996b8b1977653b781a2718640b19764a5b183a653b781a08184906370b398b1979783b1837653607287a184a170814081a9719831973190316370b3989183817380737653607287a184a170818490537164519831a6756175a9838173637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1172_run0 : Option (Grid 12) := box27686_23_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1172_run0_eq : (box27686_23_gram1171_left.bind (run row27686Orientation.signs 32 0xb29760977653b78192a0637063b996b8b1977653b781a2718640b19764a5b183a653b781a08184906370b398b1979783b1837653607287a184a170814081a9719831973190316370b3989183817380737653607287a184a170818490537164519831a6756175a9838173637287a175a154a1a471a371)) = box27686_23_gram1172_run0 := by decide +kernel

private def box27686_23_gram1172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1172_run0.bind (run row27686Orientation.signs 27 0xb29760977653b78192a0637063b996b8b1977653b781a2718640b19764a5b183a653b781a08184906370b398b1979783b18376536072))).map Grid.toRows)
private def box27686_23_gram1172_run32 : Option (Grid 12) := box27686_23_gram1172_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1172_run32_eq : (box27686_23_gram1172_run0.bind (run row27686Orientation.signs 27 0xb29760977653b78192a0637063b996b8b1977653b781a2718640b19764a5b183a653b781a08184906370b398b1979783b18376536072)) = box27686_23_gram1172_run32 := by decide +kernel

private theorem box27686_23_gram1172_run : box27686_23_gram1171_left.bind (run row27686Orientation.signs 59 0xb29760977653b78192a0637063b996b8b1977653b781a2718640b19764a5b183a653b781a08184906370b398b1979783b1837653607287a184a170814081a9719831973190316370b3989183817380737653607287a184a170818490537164519831a6756175a9838173637287a175a154a1a471a371) = box27686_23_gram1172_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb29760977653b78192a0637063b996b8b1977653b781a2718640b19764a5b183a653b781a08184906370b398b1979783b1837653607287a184a170814081a9719831973190316370b3989183817380737653607287a184a170818490537164519831a6756175a9838173637287a175a154a1a471a371 box27686_23_gram1172_run0_eq (box27686_23_gram1172_run32_eq)

private def box27686_23_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1172_run32 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1172_left : Option (Grid 12) := box27686_23_gram1172_leftRows.map Grid.ofRows
private theorem box27686_23_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1172_run32 0 0 3 7 (107613615115600) false = box27686_23_gram1172_left := by decide +kernel

private def box27686_23_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1172_run32 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1172_right : Option (Grid 12) := box27686_23_gram1172_rightRows.map Grid.ofRows
private theorem box27686_23_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1172_run32 0 0 3 7 (107613615115600) true = box27686_23_gram1172_right := by decide +kernel

private def box27686_23_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1172_left.bind (run row27686Orientation.signs 32 0x90b88073b06287a1b28182719831b180218060b8b098b197608782b697839183827381738073b062763287a1b781b281983197319031218032708640b197609782b664a597839183827381738073a65360727632703163703270))).map Grid.toRows)
private def box27686_23_gram1173_run0 : Option (Grid 12) := box27686_23_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1173_run0_eq : (box27686_23_gram1172_left.bind (run row27686Orientation.signs 32 0x90b88073b06287a1b28182719831b180218060b8b098b197608782b697839183827381738073b062763287a1b781b281983197319031218032708640b197609782b664a597839183827381738073a65360727632703163703270)) = box27686_23_gram1173_run0 := by decide +kernel

private def box27686_23_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1173_run0.bind (run row27686Orientation.signs 13 0x90b88073b06287a1b28182719831b180218060b8b098b1976087))).map Grid.toRows)
private def box27686_23_gram1173_run32 : Option (Grid 12) := box27686_23_gram1173_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1173_run32_eq : (box27686_23_gram1173_run0.bind (run row27686Orientation.signs 13 0x90b88073b06287a1b28182719831b180218060b8b098b1976087)) = box27686_23_gram1173_run32 := by decide +kernel

private theorem box27686_23_gram1173_run : box27686_23_gram1172_left.bind (run row27686Orientation.signs 45 0x90b88073b06287a1b28182719831b180218060b8b098b197608782b697839183827381738073b062763287a1b781b281983197319031218032708640b197609782b664a597839183827381738073a65360727632703163703270) = box27686_23_gram1173_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x90b88073b06287a1b28182719831b180218060b8b098b197608782b697839183827381738073b062763287a1b781b281983197319031218032708640b197609782b664a597839183827381738073a65360727632703163703270 box27686_23_gram1173_run0_eq (box27686_23_gram1173_run32_eq)

def box27686_23_gram1173 : Tree 12 := .close 45 0x90b88073b06287a1b28182719831b180218060b8b098b197608782b697839183827381738073b062763287a1b781b281983197319031218032708640b197609782b664a597839183827381738073a65360727632703163703270
private theorem box27686_23_gram1173_checked : box27686_23_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1172_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1173_run (by decide +kernel)

private def box27686_23_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1172_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b098807396726072b06287a1b281708198319731903192a021a08640b197609782b664a5a9839783918382738173a0738073a65364536072a371637153714371973187317031))).map Grid.toRows)
private def box27686_23_gram1174_run0 : Option (Grid 12) := box27686_23_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1174_run0_eq : (box27686_23_gram1172_right.bind (run row27686Orientation.signs 32 0x7680762086b996b860b8b098807396726072b06287a1b281708198319731903192a021a08640b197609782b664a5a9839783918382738173a0738073a65364536072a371637153714371973187317031)) = box27686_23_gram1174_run0 := by decide +kernel

private def box27686_23_gram1174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1174_run0.bind (run row27686Orientation.signs 8 0x7680762086b996b860b8b09880739672))).map Grid.toRows)
private def box27686_23_gram1174_run32 : Option (Grid 12) := box27686_23_gram1174_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1174_run32_eq : (box27686_23_gram1174_run0.bind (run row27686Orientation.signs 8 0x7680762086b996b860b8b09880739672)) = box27686_23_gram1174_run32 := by decide +kernel

private theorem box27686_23_gram1174_run : box27686_23_gram1172_right.bind (run row27686Orientation.signs 40 0x7680762086b996b860b8b098807396726072b06287a1b281708198319731903192a021a08640b197609782b664a5a9839783918382738173a0738073a65364536072a371637153714371973187317031) = box27686_23_gram1174_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x7680762086b996b860b8b098807396726072b06287a1b281708198319731903192a021a08640b197609782b664a5a9839783918382738173a0738073a65364536072a371637153714371973187317031 box27686_23_gram1174_run0_eq (box27686_23_gram1174_run32_eq)

def box27686_23_gram1174 : Tree 12 := .close 40 0x7680762086b996b860b8b098807396726072b06287a1b281708198319731903192a021a08640b197609782b664a5a9839783918382738173a0738073a65364536072a371637153714371973187317031
private theorem box27686_23_gram1174_checked : box27686_23_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1172_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1174_run (by decide +kernel)

def box27686_23_gram1172 : Tree 12 := .split 59 0xb29760977653b78192a0637063b996b8b1977653b781a2718640b19764a5b183a653b781a08184906370b398b1979783b1837653607287a184a170814081a9719831973190316370b3989183817380737653607287a184a170818490537164519831a6756175a9838173637287a175a154a1a471a371 3 7 (107613615115600) box27686_23_gram1173 box27686_23_gram1174
private theorem box27686_23_gram1172_checked : box27686_23_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1171_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1172_run box27686_23_gram1172_left_eq box27686_23_gram1172_right_eq box27686_23_gram1173_checked box27686_23_gram1174_checked

private def box27686_23_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1171_right.bind (run row27686Orientation.signs 8 0x6371983161758173637287a175a1a271))).map Grid.toRows)
private def box27686_23_gram1175_run0 : Option (Grid 12) := box27686_23_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1175_run0_eq : (box27686_23_gram1171_right.bind (run row27686Orientation.signs 8 0x6371983161758173637287a175a1a271)) = box27686_23_gram1175_run0 := by decide +kernel

private theorem box27686_23_gram1175_run : box27686_23_gram1171_right.bind (run row27686Orientation.signs 8 0x6371983161758173637287a175a1a271) = box27686_23_gram1175_run0 :=
  box27686_23_gram1175_run0_eq

private def box27686_23_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1175_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1175_left : Option (Grid 12) := box27686_23_gram1175_leftRows.map Grid.ofRows
private theorem box27686_23_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1175_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1175_left := by decide +kernel

private def box27686_23_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1175_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1175_right : Option (Grid 12) := box27686_23_gram1175_rightRows.map Grid.ofRows
private theorem box27686_23_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1175_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1175_right := by decide +kernel

private def box27686_23_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1175_left.bind (run row27686Orientation.signs 32 0xb19760977632637096b886737632b78163707632849063707653983190316370b09897839183817321738073765387a1983163703270a98381737653607253717031))).map Grid.toRows)
private def box27686_23_gram1176_run0 : Option (Grid 12) := box27686_23_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1176_run0_eq : (box27686_23_gram1175_left.bind (run row27686Orientation.signs 32 0xb19760977632637096b886737632b78163707632849063707653983190316370b09897839183817321738073765387a1983163703270a98381737653607253717031)) = box27686_23_gram1176_run0 := by decide +kernel

private def box27686_23_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1176_run0.bind (run row27686Orientation.signs 1 0xb197))).map Grid.toRows)
private def box27686_23_gram1176_run32 : Option (Grid 12) := box27686_23_gram1176_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1176_run32_eq : (box27686_23_gram1176_run0.bind (run row27686Orientation.signs 1 0xb197)) = box27686_23_gram1176_run32 := by decide +kernel

private theorem box27686_23_gram1176_run : box27686_23_gram1175_left.bind (run row27686Orientation.signs 33 0xb19760977632637096b886737632b78163707632849063707653983190316370b09897839183817321738073765387a1983163703270a98381737653607253717031) = box27686_23_gram1176_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb19760977632637096b886737632b78163707632849063707653983190316370b09897839183817321738073765387a1983163703270a98381737653607253717031 box27686_23_gram1176_run0_eq (box27686_23_gram1176_run32_eq)

private def box27686_23_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1176_run32 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1176_left : Option (Grid 12) := box27686_23_gram1176_leftRows.map Grid.ofRows
private theorem box27686_23_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1176_run32 0 0 1 7 (-31734926331189) false = box27686_23_gram1176_left := by decide +kernel

private def box27686_23_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1176_run32 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1176_right : Option (Grid 12) := box27686_23_gram1176_rightRows.map Grid.ofRows
private theorem box27686_23_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1176_run32 0 0 1 7 (-31734926331189) true = box27686_23_gram1176_right := by decide +kernel

private def box27686_23_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1176_left.bind (run row27686Orientation.signs 32 0x409898b684938673965398439672763287a1408184716371537143719741954192a06370327096b843a761756084a9749174a9839783918386738173a0738073645364726072763287a175a184a142a1a4715471a37163715371437170316370))).map Grid.toRows)
private def box27686_23_gram1177_run0 : Option (Grid 12) := box27686_23_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1177_run0_eq : (box27686_23_gram1176_left.bind (run row27686Orientation.signs 32 0x409898b684938673965398439672763287a1408184716371537143719741954192a06370327096b843a761756084a9749174a9839783918386738173a0738073645364726072763287a175a184a142a1a4715471a37163715371437170316370)) = box27686_23_gram1177_run0 := by decide +kernel

private def box27686_23_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1177_run0.bind (run row27686Orientation.signs 16 0x409898b684938673965398439672763287a14081847163715371437197419541))).map Grid.toRows)
private def box27686_23_gram1177_run32 : Option (Grid 12) := box27686_23_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1177_run32_eq : (box27686_23_gram1177_run0.bind (run row27686Orientation.signs 16 0x409898b684938673965398439672763287a14081847163715371437197419541)) = box27686_23_gram1177_run32 := by decide +kernel

private theorem box27686_23_gram1177_run : box27686_23_gram1176_left.bind (run row27686Orientation.signs 48 0x409898b684938673965398439672763287a1408184716371537143719741954192a06370327096b843a761756084a9749174a9839783918386738173a0738073645364726072763287a175a184a142a1a4715471a37163715371437170316370) = box27686_23_gram1177_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b684938673965398439672763287a1408184716371537143719741954192a06370327096b843a761756084a9749174a9839783918386738173a0738073645364726072763287a175a184a142a1a4715471a37163715371437170316370 box27686_23_gram1177_run0_eq (box27686_23_gram1177_run32_eq)

def box27686_23_gram1177 : Tree 12 := .close 48 0x409898b684938673965398439672763287a1408184716371537143719741954192a06370327096b843a761756084a9749174a9839783918386738173a0738073645364726072763287a175a184a142a1a4715471a37163715371437170316370
private theorem box27686_23_gram1177_checked : box27686_23_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1177_run (by decide +kernel)

private def box27686_23_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1176_right.bind (run row27686Orientation.signs 32 0x90b898b6967597838673b062b28195417621637086b996b863a8b297b197608761758673827361732173b79296727632b7815471637192a0b18063703270b098b197a6756175a983a0738073a6536072b062763287a175a1b781a971a3716371a27197317031b1806370))).map Grid.toRows)
private def box27686_23_gram1178_run0 : Option (Grid 12) := box27686_23_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1178_run0_eq : (box27686_23_gram1176_right.bind (run row27686Orientation.signs 32 0x90b898b6967597838673b062b28195417621637086b996b863a8b297b197608761758673827361732173b79296727632b7815471637192a0b18063703270b098b197a6756175a983a0738073a6536072b062763287a175a1b781a971a3716371a27197317031b1806370)) = box27686_23_gram1178_run0 := by decide +kernel

private def box27686_23_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1178_run0.bind (run row27686Orientation.signs 21 0x90b898b6967597838673b062b28195417621637086b996b863a8b297b197608761758673827361732173))).map Grid.toRows)
private def box27686_23_gram1178_run32 : Option (Grid 12) := box27686_23_gram1178_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1178_run32_eq : (box27686_23_gram1178_run0.bind (run row27686Orientation.signs 21 0x90b898b6967597838673b062b28195417621637086b996b863a8b297b197608761758673827361732173)) = box27686_23_gram1178_run32 := by decide +kernel

private theorem box27686_23_gram1178_run : box27686_23_gram1176_right.bind (run row27686Orientation.signs 53 0x90b898b6967597838673b062b28195417621637086b996b863a8b297b197608761758673827361732173b79296727632b7815471637192a0b18063703270b098b197a6756175a983a0738073a6536072b062763287a175a1b781a971a3716371a27197317031b1806370) = box27686_23_gram1178_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x90b898b6967597838673b062b28195417621637086b996b863a8b297b197608761758673827361732173b79296727632b7815471637192a0b18063703270b098b197a6756175a983a0738073a6536072b062763287a175a1b781a971a3716371a27197317031b1806370 box27686_23_gram1178_run0_eq (box27686_23_gram1178_run32_eq)

def box27686_23_gram1178 : Tree 12 := .close 53 0x90b898b6967597838673b062b28195417621637086b996b863a8b297b197608761758673827361732173b79296727632b7815471637192a0b18063703270b098b197a6756175a983a0738073a6536072b062763287a175a1b781a971a3716371a27197317031b1806370
private theorem box27686_23_gram1178_checked : box27686_23_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1176_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1178_run (by decide +kernel)

def box27686_23_gram1176 : Tree 12 := .split 33 0xb19760977632637096b886737632b78163707632849063707653983190316370b09897839183817321738073765387a1983163703270a98381737653607253717031 1 7 (-31734926331189) box27686_23_gram1177 box27686_23_gram1178
private theorem box27686_23_gram1176_checked : box27686_23_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1175_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1176_run box27686_23_gram1176_left_eq box27686_23_gram1176_right_eq box27686_23_gram1177_checked box27686_23_gram1178_checked

private def box27686_23_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1175_right.bind (run row27686Orientation.signs 32 0x98b0b072b781b2719831b197978381738073b79287a1b78192a0b180b098b297b1979783b781a081a971a27198319731903192a021a0b180b098b193a98391838173a0738073a3717031))).map Grid.toRows)
private def box27686_23_gram1179_run0 : Option (Grid 12) := box27686_23_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1179_run0_eq : (box27686_23_gram1175_right.bind (run row27686Orientation.signs 32 0x98b0b072b781b2719831b197978381738073b79287a1b78192a0b180b098b297b1979783b781a081a971a27198319731903192a021a0b180b098b193a98391838173a0738073a3717031)) = box27686_23_gram1179_run0 := by decide +kernel

private def box27686_23_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1179_run0.bind (run row27686Orientation.signs 5 0x98b0b072b781b2719831))).map Grid.toRows)
private def box27686_23_gram1179_run32 : Option (Grid 12) := box27686_23_gram1179_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1179_run32_eq : (box27686_23_gram1179_run0.bind (run row27686Orientation.signs 5 0x98b0b072b781b2719831)) = box27686_23_gram1179_run32 := by decide +kernel

private theorem box27686_23_gram1179_run : box27686_23_gram1175_right.bind (run row27686Orientation.signs 37 0x98b0b072b781b2719831b197978381738073b79287a1b78192a0b180b098b297b1979783b781a081a971a27198319731903192a021a0b180b098b193a98391838173a0738073a3717031) = box27686_23_gram1179_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b0b072b781b2719831b197978381738073b79287a1b78192a0b180b098b297b1979783b781a081a971a27198319731903192a021a0b180b098b193a98391838173a0738073a3717031 box27686_23_gram1179_run0_eq (box27686_23_gram1179_run32_eq)

def box27686_23_gram1179 : Tree 12 := .close 37 0x98b0b072b781b2719831b197978381738073b79287a1b78192a0b180b098b297b1979783b781a081a971a27198319731903192a021a0b180b098b193a98391838173a0738073a3717031
private theorem box27686_23_gram1179_checked : box27686_23_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1175_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1179_run (by decide +kernel)

def box27686_23_gram1175 : Tree 12 := .split 8 0x6371983161758173637287a175a1a271 3 7 (107613615115600) box27686_23_gram1176 box27686_23_gram1179
private theorem box27686_23_gram1175_checked : box27686_23_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1171_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1175_run box27686_23_gram1175_left_eq box27686_23_gram1175_right_eq box27686_23_gram1176_checked box27686_23_gram1179_checked

def box27686_23_gram1171 : Tree 12 := .split 9 0x7653b783217363723270b0a875a176517031 1 10 (60200440474820) box27686_23_gram1172 box27686_23_gram1175
private theorem box27686_23_gram1171_checked : box27686_23_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1169_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1171_run box27686_23_gram1171_left_eq box27686_23_gram1171_right_eq box27686_23_gram1172_checked box27686_23_gram1175_checked

def box27686_23_gram1169 : Tree 12 := .split 15 0x98319183817387a1a081983092308173807387a13270a073914343717031 1 7 (-37428029159915) box27686_23_gram1170 box27686_23_gram1171
theorem box27686_23_gram1169_checked : box27686_23_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1155_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1169_run box27686_23_gram1169_left_eq box27686_23_gram1169_right_eq box27686_23_gram1170_checked box27686_23_gram1171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
