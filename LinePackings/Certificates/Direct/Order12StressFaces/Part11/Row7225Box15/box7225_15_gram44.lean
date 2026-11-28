module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.Bounds

/-! # Gram checks for row 7225 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_15_gram44_run : box7225_15_gram28_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram28_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram28_right

private def box7225_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram28_right 0 0 3 10 (-70192286104452) false).map Grid.toRows)
private def box7225_15_gram44_left : Option (Grid 12) := box7225_15_gram44_leftRows.map Grid.ofRows
private theorem box7225_15_gram44_left_eq : splitChild? row7225Orientation.signs box7225_15_gram28_right 0 0 3 10 (-70192286104452) false = box7225_15_gram44_left := by decide +kernel

private def box7225_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram28_right 0 0 3 10 (-70192286104452) true).map Grid.toRows)
private def box7225_15_gram44_right : Option (Grid 12) := box7225_15_gram44_rightRows.map Grid.ofRows
private theorem box7225_15_gram44_right_eq : splitChild? row7225Orientation.signs box7225_15_gram28_right 0 0 3 10 (-70192286104452) true = box7225_15_gram44_right := by decide +kernel

private def box7225_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram44_left.bind (run row7225Orientation.signs 32 0xa26565a3a673a653a25365212130321053a751a632a5a365a653a261a251752165212130321051a632a5a2617261a651a2516521217051a672517521652151a6a631a16375a3a673))).map Grid.toRows)
private def box7225_15_gram45_run0 : Option (Grid 12) := box7225_15_gram45_run0Rows.map Grid.ofRows
private theorem box7225_15_gram45_run0_eq : (box7225_15_gram44_left.bind (run row7225Orientation.signs 32 0xa26565a3a673a653a25365212130321053a751a632a5a365a653a261a251752165212130321051a632a5a2617261a651a2516521217051a672517521652151a6a631a16375a3a673)) = box7225_15_gram45_run0 := by decide +kernel

private def box7225_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram45_run0.bind (run row7225Orientation.signs 4 0xa26565a3a673a653))).map Grid.toRows)
private def box7225_15_gram45_run32 : Option (Grid 12) := box7225_15_gram45_run32Rows.map Grid.ofRows
private theorem box7225_15_gram45_run32_eq : (box7225_15_gram45_run0.bind (run row7225Orientation.signs 4 0xa26565a3a673a653)) = box7225_15_gram45_run32 := by decide +kernel

private theorem box7225_15_gram45_run : box7225_15_gram44_left.bind (run row7225Orientation.signs 36 0xa26565a3a673a653a25365212130321053a751a632a5a365a653a261a251752165212130321051a632a5a2617261a651a2516521217051a672517521652151a6a631a16375a3a673) = box7225_15_gram45_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0xa26565a3a673a653a25365212130321053a751a632a5a365a653a261a251752165212130321051a632a5a2617261a651a2516521217051a672517521652151a6a631a16375a3a673 box7225_15_gram45_run0_eq (box7225_15_gram45_run32_eq)

def box7225_15_gram45 : Tree 12 := .close 36 0xa26565a3a673a653a25365212130321053a751a632a5a365a653a261a251752165212130321051a632a5a2617261a651a2516521217051a672517521652151a6a631a16375a3a673
private theorem box7225_15_gram45_checked : box7225_15_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram45_run (by decide +kernel)

private theorem box7225_15_gram46_run : box7225_15_gram44_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram44_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram44_right

private def box7225_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram44_right 0 0 0 5 (143187992955308) false).map Grid.toRows)
private def box7225_15_gram46_left : Option (Grid 12) := box7225_15_gram46_leftRows.map Grid.ofRows
private theorem box7225_15_gram46_left_eq : splitChild? row7225Orientation.signs box7225_15_gram44_right 0 0 0 5 (143187992955308) false = box7225_15_gram46_left := by decide +kernel

private def box7225_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram44_right 0 0 0 5 (143187992955308) true).map Grid.toRows)
private def box7225_15_gram46_right : Option (Grid 12) := box7225_15_gram46_rightRows.map Grid.ofRows
private theorem box7225_15_gram46_right_eq : splitChild? row7225Orientation.signs box7225_15_gram44_right 0 0 0 5 (143187992955308) true = box7225_15_gram46_right := by decide +kernel

private theorem box7225_15_gram47_run : box7225_15_gram46_left.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram46_left :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram46_left

private def box7225_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram46_left 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box7225_15_gram47_left : Option (Grid 12) := box7225_15_gram47_leftRows.map Grid.ofRows
private theorem box7225_15_gram47_left_eq : splitChild? row7225Orientation.signs box7225_15_gram46_left 0 0 3 5 (-52354182665582) false = box7225_15_gram47_left := by decide +kernel

private def box7225_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram46_left 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box7225_15_gram47_right : Option (Grid 12) := box7225_15_gram47_rightRows.map Grid.ofRows
private theorem box7225_15_gram47_right_eq : splitChild? row7225Orientation.signs box7225_15_gram46_left 0 0 3 5 (-52354182665582) true = box7225_15_gram47_right := by decide +kernel

private def box7225_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram47_left.bind (run row7225Orientation.signs 1 0x5163))).map Grid.toRows)
private def box7225_15_gram48_run0 : Option (Grid 12) := box7225_15_gram48_run0Rows.map Grid.ofRows
private theorem box7225_15_gram48_run0_eq : (box7225_15_gram47_left.bind (run row7225Orientation.signs 1 0x5163)) = box7225_15_gram48_run0 := by decide +kernel

private theorem box7225_15_gram48_run : box7225_15_gram47_left.bind (run row7225Orientation.signs 1 0x5163) = box7225_15_gram48_run0 :=
  box7225_15_gram48_run0_eq

private def box7225_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram48_run0 0 0 3 10 (-50034329029027) false).map Grid.toRows)
private def box7225_15_gram48_left : Option (Grid 12) := box7225_15_gram48_leftRows.map Grid.ofRows
private theorem box7225_15_gram48_left_eq : splitChild? row7225Orientation.signs box7225_15_gram48_run0 0 0 3 10 (-50034329029027) false = box7225_15_gram48_left := by decide +kernel

private def box7225_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram48_run0 0 0 3 10 (-50034329029027) true).map Grid.toRows)
private def box7225_15_gram48_right : Option (Grid 12) := box7225_15_gram48_rightRows.map Grid.ofRows
private theorem box7225_15_gram48_right_eq : splitChild? row7225Orientation.signs box7225_15_gram48_run0 0 0 3 10 (-50034329029027) true = box7225_15_gram48_right := by decide +kernel

private def box7225_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram48_left.bind (run row7225Orientation.signs 21 0x632032106052217065a37063a65360527251652121707183a6736573765372516521517087a375a3a853))).map Grid.toRows)
private def box7225_15_gram49_run0 : Option (Grid 12) := box7225_15_gram49_run0Rows.map Grid.ofRows
private theorem box7225_15_gram49_run0_eq : (box7225_15_gram48_left.bind (run row7225Orientation.signs 21 0x632032106052217065a37063a65360527251652121707183a6736573765372516521517087a375a3a853)) = box7225_15_gram49_run0 := by decide +kernel

private theorem box7225_15_gram49_run : box7225_15_gram48_left.bind (run row7225Orientation.signs 21 0x632032106052217065a37063a65360527251652121707183a6736573765372516521517087a375a3a853) = box7225_15_gram49_run0 :=
  box7225_15_gram49_run0_eq

def box7225_15_gram49 : Tree 12 := .close 21 0x632032106052217065a37063a65360527251652121707183a6736573765372516521517087a375a3a853
private theorem box7225_15_gram49_checked : box7225_15_gram49.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram49_run (by decide +kernel)

private def box7225_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box7225_15_gram50_run0 : Option (Grid 12) := box7225_15_gram50_run0Rows.map Grid.ofRows
private theorem box7225_15_gram50_run0_eq : (box7225_15_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673)) = box7225_15_gram50_run0 := by decide +kernel

private theorem box7225_15_gram50_run : box7225_15_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673) = box7225_15_gram50_run0 :=
  box7225_15_gram50_run0_eq

private def box7225_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram50_run0 0 0 0 5 (124302722788357) false).map Grid.toRows)
private def box7225_15_gram50_left : Option (Grid 12) := box7225_15_gram50_leftRows.map Grid.ofRows
private theorem box7225_15_gram50_left_eq : splitChild? row7225Orientation.signs box7225_15_gram50_run0 0 0 0 5 (124302722788357) false = box7225_15_gram50_left := by decide +kernel

private def box7225_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram50_run0 0 0 0 5 (124302722788357) true).map Grid.toRows)
private def box7225_15_gram50_right : Option (Grid 12) := box7225_15_gram50_rightRows.map Grid.ofRows
private theorem box7225_15_gram50_right_eq : splitChild? row7225Orientation.signs box7225_15_gram50_run0 0 0 0 5 (124302722788357) true = box7225_15_gram50_right := by decide +kernel

private theorem box7225_15_gram51_run : box7225_15_gram50_left.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram50_left :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram50_left

private def box7225_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram50_left 0 0 3 5 (-63593088021572) false).map Grid.toRows)
private def box7225_15_gram51_left : Option (Grid 12) := box7225_15_gram51_leftRows.map Grid.ofRows
private theorem box7225_15_gram51_left_eq : splitChild? row7225Orientation.signs box7225_15_gram50_left 0 0 3 5 (-63593088021572) false = box7225_15_gram51_left := by decide +kernel

private def box7225_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram50_left 0 0 3 5 (-63593088021572) true).map Grid.toRows)
private def box7225_15_gram51_right : Option (Grid 12) := box7225_15_gram51_rightRows.map Grid.ofRows
private theorem box7225_15_gram51_right_eq : splitChild? row7225Orientation.signs box7225_15_gram50_left 0 0 3 5 (-63593088021572) true = box7225_15_gram51_right := by decide +kernel

private def box7225_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram51_left.bind (run row7225Orientation.signs 18 0x326140312130431032106153326140316521213043103261815361534251405151835163))).map Grid.toRows)
private def box7225_15_gram52_run0 : Option (Grid 12) := box7225_15_gram52_run0Rows.map Grid.ofRows
private theorem box7225_15_gram52_run0_eq : (box7225_15_gram51_left.bind (run row7225Orientation.signs 18 0x326140312130431032106153326140316521213043103261815361534251405151835163)) = box7225_15_gram52_run0 := by decide +kernel

private theorem box7225_15_gram52_run : box7225_15_gram51_left.bind (run row7225Orientation.signs 18 0x326140312130431032106153326140316521213043103261815361534251405151835163) = box7225_15_gram52_run0 :=
  box7225_15_gram52_run0_eq

private def box7225_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram52_run0 0 0 3 10 (-39955350491315) false).map Grid.toRows)
private def box7225_15_gram52_left : Option (Grid 12) := box7225_15_gram52_leftRows.map Grid.ofRows
private theorem box7225_15_gram52_left_eq : splitChild? row7225Orientation.signs box7225_15_gram52_run0 0 0 3 10 (-39955350491315) false = box7225_15_gram52_left := by decide +kernel

private def box7225_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram52_run0 0 0 3 10 (-39955350491315) true).map Grid.toRows)
private def box7225_15_gram52_right : Option (Grid 12) := box7225_15_gram52_rightRows.map Grid.ofRows
private theorem box7225_15_gram52_right_eq : splitChild? row7225Orientation.signs box7225_15_gram52_run0 0 0 3 10 (-39955350491315) true = box7225_15_gram52_right := by decide +kernel

private def box7225_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram52_left.bind (run row7225Orientation.signs 32 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673b573a063a65372514251405140316521517021304310321096b8b3a893a8b8a7b18793a6b58687a386a375a3a983a673a853a653a05332614031213043103210))).map Grid.toRows)
private def box7225_15_gram53_run0 : Option (Grid 12) := box7225_15_gram53_run0Rows.map Grid.ofRows
private theorem box7225_15_gram53_run0_eq : (box7225_15_gram52_left.bind (run row7225Orientation.signs 32 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673b573a063a65372514251405140316521517021304310321096b8b3a893a8b8a7b18793a6b58687a386a375a3a983a673a853a653a05332614031213043103210)) = box7225_15_gram53_run0 := by decide +kernel

private def box7225_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram53_run0.bind (run row7225Orientation.signs 32 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673))).map Grid.toRows)
private def box7225_15_gram53_run32 : Option (Grid 12) := box7225_15_gram53_run32Rows.map Grid.ofRows
private theorem box7225_15_gram53_run32_eq : (box7225_15_gram53_run0.bind (run row7225Orientation.signs 32 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673)) = box7225_15_gram53_run32 := by decide +kernel

private def box7225_15_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram53_run32.bind (run row7225Orientation.signs 32 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6))).map Grid.toRows)
private def box7225_15_gram53_run64 : Option (Grid 12) := box7225_15_gram53_run64Rows.map Grid.ofRows
private theorem box7225_15_gram53_run64_eq : (box7225_15_gram53_run32.bind (run row7225Orientation.signs 32 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6)) = box7225_15_gram53_run64 := by decide +kernel

private def box7225_15_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram53_run64.bind (run row7225Orientation.signs 10 0x65b4b453b5616451b54165212170b365b165b194))).map Grid.toRows)
private def box7225_15_gram53_run96 : Option (Grid 12) := box7225_15_gram53_run96Rows.map Grid.ofRows
private theorem box7225_15_gram53_run96_eq : (box7225_15_gram53_run64.bind (run row7225Orientation.signs 10 0x65b4b453b5616451b54165212170b365b165b194)) = box7225_15_gram53_run96 := by decide +kernel

private theorem box7225_15_gram53_run : box7225_15_gram52_left.bind (run row7225Orientation.signs 106 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673b573a063a65372514251405140316521517021304310321096b8b3a893a8b8a7b18793a6b58687a386a375a3a983a673a853a653a05332614031213043103210) = box7225_15_gram53_run96 :=
  run_from_eq row7225Orientation.signs 32 74 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673b573a063a65372514251405140316521517021304310321096b8b3a893a8b8a7b18793a6b58687a386a375a3a983a673a853a653a05332614031213043103210 box7225_15_gram53_run0_eq (run_from_eq row7225Orientation.signs 32 42 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673 box7225_15_gram53_run32_eq (run_from_eq row7225Orientation.signs 32 10 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6 box7225_15_gram53_run64_eq (box7225_15_gram53_run96_eq)))

def box7225_15_gram53 : Tree 12 := .close 106 0x65b4b453b5616451b54165212170b365b165b19454a36153b57143517251b54165212170b45091a6b586b165b194b084a96484a364a354a3a653845343517251403165214321b4802170645042504210321091a6b586b08654a3a983a183a653845381536153b0717261725142514051643140316521432154a042a051702170a2507250321096b893a6b165a983718360838673b573a063a65372514251405140316521517021304310321096b8b3a893a8b8a7b18793a6b58687a386a375a3a983a673a853a653a05332614031213043103210
private theorem box7225_15_gram53_checked : box7225_15_gram53.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram53_run (by decide +kernel)

private def box7225_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram52_right.bind (run row7225Orientation.signs 13 0xb0634210b3a893a8b8a7b3a7b187b58687a386a375a3a853a653))).map Grid.toRows)
private def box7225_15_gram54_run0 : Option (Grid 12) := box7225_15_gram54_run0Rows.map Grid.ofRows
private theorem box7225_15_gram54_run0_eq : (box7225_15_gram52_right.bind (run row7225Orientation.signs 13 0xb0634210b3a893a8b8a7b3a7b187b58687a386a375a3a853a653)) = box7225_15_gram54_run0 := by decide +kernel

private theorem box7225_15_gram54_run : box7225_15_gram52_right.bind (run row7225Orientation.signs 13 0xb0634210b3a893a8b8a7b3a7b187b58687a386a375a3a853a653) = box7225_15_gram54_run0 :=
  box7225_15_gram54_run0_eq

private def box7225_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram54_run0 0 0 0 5 (114860087704881) false).map Grid.toRows)
private def box7225_15_gram54_left : Option (Grid 12) := box7225_15_gram54_leftRows.map Grid.ofRows
private theorem box7225_15_gram54_left_eq : splitChild? row7225Orientation.signs box7225_15_gram54_run0 0 0 0 5 (114860087704881) false = box7225_15_gram54_left := by decide +kernel

private def box7225_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram54_run0 0 0 0 5 (114860087704881) true).map Grid.toRows)
private def box7225_15_gram54_right : Option (Grid 12) := box7225_15_gram54_rightRows.map Grid.ofRows
private theorem box7225_15_gram54_right_eq : splitChild? row7225Orientation.signs box7225_15_gram54_run0 0 0 0 5 (114860087704881) true = box7225_15_gram54_right := by decide +kernel

private def box7225_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram54_left.bind (run row7225Orientation.signs 28 0x654064b5b4a364a354a3ba73b563b453605340316521432142302130541043103210b3656153425132514051403165214321b57021505130))).map Grid.toRows)
private def box7225_15_gram55_run0 : Option (Grid 12) := box7225_15_gram55_run0Rows.map Grid.ofRows
private theorem box7225_15_gram55_run0_eq : (box7225_15_gram54_left.bind (run row7225Orientation.signs 28 0x654064b5b4a364a354a3ba73b563b453605340316521432142302130541043103210b3656153425132514051403165214321b57021505130)) = box7225_15_gram55_run0 := by decide +kernel

private theorem box7225_15_gram55_run : box7225_15_gram54_left.bind (run row7225Orientation.signs 28 0x654064b5b4a364a354a3ba73b563b453605340316521432142302130541043103210b3656153425132514051403165214321b57021505130) = box7225_15_gram55_run0 :=
  box7225_15_gram55_run0_eq

def box7225_15_gram55 : Tree 12 := .close 28 0x654064b5b4a364a354a3ba73b563b453605340316521432142302130541043103210b3656153425132514051403165214321b57021505130
private theorem box7225_15_gram55_checked : box7225_15_gram55.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram55_run (by decide +kernel)

private def box7225_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram54_right.bind (run row7225Orientation.signs 32 0xb561b54165212170513051b6b165b15454a372614351b541b5a7b19454a3ba7343519170b450b365b16590a454a3a9834031432154a042a09780b5702170a250725065204310b08690a49073a06370636153a053605360527251425140515120))).map Grid.toRows)
private def box7225_15_gram56_run0 : Option (Grid 12) := box7225_15_gram56_run0Rows.map Grid.ofRows
private theorem box7225_15_gram56_run0_eq : (box7225_15_gram54_right.bind (run row7225Orientation.signs 32 0xb561b54165212170513051b6b165b15454a372614351b541b5a7b19454a3ba7343519170b450b365b16590a454a3a9834031432154a042a09780b5702170a250725065204310b08690a49073a06370636153a053605360527251425140515120)) = box7225_15_gram56_run0 := by decide +kernel

private def box7225_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram56_run0.bind (run row7225Orientation.signs 16 0xb561b54165212170513051b6b165b15454a372614351b541b5a7b19454a3ba73))).map Grid.toRows)
private def box7225_15_gram56_run32 : Option (Grid 12) := box7225_15_gram56_run32Rows.map Grid.ofRows
private theorem box7225_15_gram56_run32_eq : (box7225_15_gram56_run0.bind (run row7225Orientation.signs 16 0xb561b54165212170513051b6b165b15454a372614351b541b5a7b19454a3ba73)) = box7225_15_gram56_run32 := by decide +kernel

private theorem box7225_15_gram56_run : box7225_15_gram54_right.bind (run row7225Orientation.signs 48 0xb561b54165212170513051b6b165b15454a372614351b541b5a7b19454a3ba7343519170b450b365b16590a454a3a9834031432154a042a09780b5702170a250725065204310b08690a49073a06370636153a053605360527251425140515120) = box7225_15_gram56_run32 :=
  run_from_eq row7225Orientation.signs 32 16 0xb561b54165212170513051b6b165b15454a372614351b541b5a7b19454a3ba7343519170b450b365b16590a454a3a9834031432154a042a09780b5702170a250725065204310b08690a49073a06370636153a053605360527251425140515120 box7225_15_gram56_run0_eq (box7225_15_gram56_run32_eq)

def box7225_15_gram56 : Tree 12 := .close 48 0xb561b54165212170513051b6b165b15454a372614351b541b5a7b19454a3ba7343519170b450b365b16590a454a3a9834031432154a042a09780b5702170a250725065204310b08690a49073a06370636153a053605360527251425140515120
private theorem box7225_15_gram56_checked : box7225_15_gram56.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram56_run (by decide +kernel)

def box7225_15_gram54 : Tree 12 := .split 13 0xb0634210b3a893a8b8a7b3a7b187b58687a386a375a3a853a653 0 5 (114860087704881) box7225_15_gram55 box7225_15_gram56
private theorem box7225_15_gram54_checked : box7225_15_gram54.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram54_run box7225_15_gram54_left_eq box7225_15_gram54_right_eq box7225_15_gram55_checked box7225_15_gram56_checked

def box7225_15_gram52 : Tree 12 := .split 18 0x326140312130431032106153326140316521213043103261815361534251405151835163 3 10 (-39955350491315) box7225_15_gram53 box7225_15_gram54
private theorem box7225_15_gram52_checked : box7225_15_gram52.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram52_run box7225_15_gram52_left_eq box7225_15_gram52_right_eq box7225_15_gram53_checked box7225_15_gram54_checked

private def box7225_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram51_right.bind (run row7225Orientation.signs 32 0x70b6b065b084b4a3ba73b5737563b0637653b45384536053b54360324031652143214230213042103210b8a7b36554a3b573756384314031652132502130541043103210b3a8a8538753815342513251405121505130))).map Grid.toRows)
private def box7225_15_gram57_run0 : Option (Grid 12) := box7225_15_gram57_run0Rows.map Grid.ofRows
private theorem box7225_15_gram57_run0_eq : (box7225_15_gram51_right.bind (run row7225Orientation.signs 32 0x70b6b065b084b4a3ba73b5737563b0637653b45384536053b54360324031652143214230213042103210b8a7b36554a3b573756384314031652132502130541043103210b3a8a8538753815342513251405121505130)) = box7225_15_gram57_run0 := by decide +kernel

private def box7225_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram57_run0.bind (run row7225Orientation.signs 11 0x70b6b065b084b4a3ba73b5737563b0637653b4538453))).map Grid.toRows)
private def box7225_15_gram57_run32 : Option (Grid 12) := box7225_15_gram57_run32Rows.map Grid.ofRows
private theorem box7225_15_gram57_run32_eq : (box7225_15_gram57_run0.bind (run row7225Orientation.signs 11 0x70b6b065b084b4a3ba73b5737563b0637653b4538453)) = box7225_15_gram57_run32 := by decide +kernel

private theorem box7225_15_gram57_run : box7225_15_gram51_right.bind (run row7225Orientation.signs 43 0x70b6b065b084b4a3ba73b5737563b0637653b45384536053b54360324031652143214230213042103210b8a7b36554a3b573756384314031652132502130541043103210b3a8a8538753815342513251405121505130) = box7225_15_gram57_run32 :=
  run_from_eq row7225Orientation.signs 32 11 0x70b6b065b084b4a3ba73b5737563b0637653b45384536053b54360324031652143214230213042103210b8a7b36554a3b573756384314031652132502130541043103210b3a8a8538753815342513251405121505130 box7225_15_gram57_run0_eq (box7225_15_gram57_run32_eq)

def box7225_15_gram57 : Tree 12 := .close 43 0x70b6b065b084b4a3ba73b5737563b0637653b45384536053b54360324031652143214230213042103210b8a7b36554a3b573756384314031652132502130541043103210b3a8a8538753815342513251405121505130
private theorem box7225_15_gram57_checked : box7225_15_gram57.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram57_run (by decide +kernel)

def box7225_15_gram51 : Tree 12 := .split 0 0x0 3 5 (-63593088021572) box7225_15_gram52 box7225_15_gram57
private theorem box7225_15_gram51_checked : box7225_15_gram51.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram51_run box7225_15_gram51_left_eq box7225_15_gram51_right_eq box7225_15_gram52_checked box7225_15_gram57_checked

private def box7225_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram50_right.bind (run row7225Orientation.signs 23 0x726172514031217043107261725140312170a250873061304310a06370636153a0536053b0626052725140515120))).map Grid.toRows)
private def box7225_15_gram58_run0 : Option (Grid 12) := box7225_15_gram58_run0Rows.map Grid.ofRows
private theorem box7225_15_gram58_run0_eq : (box7225_15_gram50_right.bind (run row7225Orientation.signs 23 0x726172514031217043107261725140312170a250873061304310a06370636153a0536053b0626052725140515120)) = box7225_15_gram58_run0 := by decide +kernel

private theorem box7225_15_gram58_run : box7225_15_gram50_right.bind (run row7225Orientation.signs 23 0x726172514031217043107261725140312170a250873061304310a06370636153a0536053b0626052725140515120) = box7225_15_gram58_run0 :=
  box7225_15_gram58_run0_eq

private def box7225_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram58_run0 0 0 3 5 (-63593088021572) false).map Grid.toRows)
private def box7225_15_gram58_left : Option (Grid 12) := box7225_15_gram58_leftRows.map Grid.ofRows
private theorem box7225_15_gram58_left_eq : splitChild? row7225Orientation.signs box7225_15_gram58_run0 0 0 3 5 (-63593088021572) false = box7225_15_gram58_left := by decide +kernel

private def box7225_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram58_run0 0 0 3 5 (-63593088021572) true).map Grid.toRows)
private def box7225_15_gram58_right : Option (Grid 12) := box7225_15_gram58_rightRows.map Grid.ofRows
private theorem box7225_15_gram58_right_eq : splitChild? row7225Orientation.signs box7225_15_gram58_run0 0 0 3 5 (-63593088021572) true = box7225_15_gram58_right := by decide +kernel

private def box7225_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram58_left.bind (run row7225Orientation.signs 32 0x654165212130321051b664b561b5b15454a3b5713261b451645143516521b45021303210b586b086b16554a38653b571326143516521432154a042a021304310b586b1655163a063a65386534251405140313260a2506130652043103210b8a7b1875163a063a853a653615360534031b5702170753065304310))).map Grid.toRows)
private def box7225_15_gram59_run0 : Option (Grid 12) := box7225_15_gram59_run0Rows.map Grid.ofRows
private theorem box7225_15_gram59_run0_eq : (box7225_15_gram58_left.bind (run row7225Orientation.signs 32 0x654165212130321051b664b561b5b15454a3b5713261b451645143516521b45021303210b586b086b16554a38653b571326143516521432154a042a021304310b586b1655163a063a65386534251405140313260a2506130652043103210b8a7b1875163a063a853a653615360534031b5702170753065304310)) = box7225_15_gram59_run0 := by decide +kernel

private def box7225_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram59_run0.bind (run row7225Orientation.signs 29 0x654165212130321051b664b561b5b15454a3b5713261b451645143516521b45021303210b586b086b16554a38653b571326143516521432154a0))).map Grid.toRows)
private def box7225_15_gram59_run32 : Option (Grid 12) := box7225_15_gram59_run32Rows.map Grid.ofRows
private theorem box7225_15_gram59_run32_eq : (box7225_15_gram59_run0.bind (run row7225Orientation.signs 29 0x654165212130321051b664b561b5b15454a3b5713261b451645143516521b45021303210b586b086b16554a38653b571326143516521432154a0)) = box7225_15_gram59_run32 := by decide +kernel

private theorem box7225_15_gram59_run : box7225_15_gram58_left.bind (run row7225Orientation.signs 61 0x654165212130321051b664b561b5b15454a3b5713261b451645143516521b45021303210b586b086b16554a38653b571326143516521432154a042a021304310b586b1655163a063a65386534251405140313260a2506130652043103210b8a7b1875163a063a853a653615360534031b5702170753065304310) = box7225_15_gram59_run32 :=
  run_from_eq row7225Orientation.signs 32 29 0x654165212130321051b664b561b5b15454a3b5713261b451645143516521b45021303210b586b086b16554a38653b571326143516521432154a042a021304310b586b1655163a063a65386534251405140313260a2506130652043103210b8a7b1875163a063a853a653615360534031b5702170753065304310 box7225_15_gram59_run0_eq (box7225_15_gram59_run32_eq)

def box7225_15_gram59 : Tree 12 := .close 61 0x654165212130321051b664b561b5b15454a3b5713261b451645143516521b45021303210b586b086b16554a38653b571326143516521432154a042a021304310b586b1655163a063a65386534251405140313260a2506130652043103210b8a7b1875163a063a853a653615360534031b5702170753065304310
private theorem box7225_15_gram59_checked : box7225_15_gram59.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram59_run (by decide +kernel)

private def box7225_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram58_right.bind (run row7225Orientation.signs 26 0xb3658265a2537261425165213210b380b57021707250b187b086b0627261725121706130b8a7b28682a575a3a853a25361536053))).map Grid.toRows)
private def box7225_15_gram60_run0 : Option (Grid 12) := box7225_15_gram60_run0Rows.map Grid.ofRows
private theorem box7225_15_gram60_run0_eq : (box7225_15_gram58_right.bind (run row7225Orientation.signs 26 0xb3658265a2537261425165213210b380b57021707250b187b086b0627261725121706130b8a7b28682a575a3a853a25361536053)) = box7225_15_gram60_run0 := by decide +kernel

private theorem box7225_15_gram60_run : box7225_15_gram58_right.bind (run row7225Orientation.signs 26 0xb3658265a2537261425165213210b380b57021707250b187b086b0627261725121706130b8a7b28682a575a3a853a25361536053) = box7225_15_gram60_run0 :=
  box7225_15_gram60_run0_eq

private def box7225_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram60_run0 0 0 3 10 (-39955350491315) false).map Grid.toRows)
private def box7225_15_gram60_left : Option (Grid 12) := box7225_15_gram60_leftRows.map Grid.ofRows
private theorem box7225_15_gram60_left_eq : splitChild? row7225Orientation.signs box7225_15_gram60_run0 0 0 3 10 (-39955350491315) false = box7225_15_gram60_left := by decide +kernel

private def box7225_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram60_run0 0 0 3 10 (-39955350491315) true).map Grid.toRows)
private def box7225_15_gram60_right : Option (Grid 12) := box7225_15_gram60_rightRows.map Grid.ofRows
private theorem box7225_15_gram60_right_eq : splitChild? row7225Orientation.signs box7225_15_gram60_run0 0 0 3 10 (-39955350491315) true = box7225_15_gram60_right := by decide +kernel

private def box7225_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram60_left.bind (run row7225Orientation.signs 7 0x61522170725075a365a3a673a653))).map Grid.toRows)
private def box7225_15_gram61_run0 : Option (Grid 12) := box7225_15_gram61_run0Rows.map Grid.ofRows
private theorem box7225_15_gram61_run0_eq : (box7225_15_gram60_left.bind (run row7225Orientation.signs 7 0x61522170725075a365a3a673a653)) = box7225_15_gram61_run0 := by decide +kernel

private theorem box7225_15_gram61_run : box7225_15_gram60_left.bind (run row7225Orientation.signs 7 0x61522170725075a365a3a673a653) = box7225_15_gram61_run0 :=
  box7225_15_gram61_run0_eq

def box7225_15_gram61 : Tree 12 := .close 7 0x61522170725075a365a3a673a653
private theorem box7225_15_gram61_checked : box7225_15_gram61.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram61_run (by decide +kernel)

private def box7225_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram60_right.bind (run row7225Orientation.signs 32 0xb651b54165212170b5a751b6b58661b5b16551b4b15454a37183ba738673b4534351652187b02170b5a7b086b365b16554a3b083ba73b15372616521432154a042a021707250431076b8b8a7b5a7b3a7a28587a375a340a3ba73a063a853a65340314310))).map Grid.toRows)
private def box7225_15_gram62_run0 : Option (Grid 12) := box7225_15_gram62_run0Rows.map Grid.ofRows
private theorem box7225_15_gram62_run0_eq : (box7225_15_gram60_right.bind (run row7225Orientation.signs 32 0xb651b54165212170b5a751b6b58661b5b16551b4b15454a37183ba738673b4534351652187b02170b5a7b086b365b16554a3b083ba73b15372616521432154a042a021707250431076b8b8a7b5a7b3a7a28587a375a340a3ba73a063a853a65340314310)) = box7225_15_gram62_run0 := by decide +kernel

private def box7225_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram62_run0.bind (run row7225Orientation.signs 18 0xb651b54165212170b5a751b6b58661b5b16551b4b15454a37183ba738673b45343516521))).map Grid.toRows)
private def box7225_15_gram62_run32 : Option (Grid 12) := box7225_15_gram62_run32Rows.map Grid.ofRows
private theorem box7225_15_gram62_run32_eq : (box7225_15_gram62_run0.bind (run row7225Orientation.signs 18 0xb651b54165212170b5a751b6b58661b5b16551b4b15454a37183ba738673b45343516521)) = box7225_15_gram62_run32 := by decide +kernel

private theorem box7225_15_gram62_run : box7225_15_gram60_right.bind (run row7225Orientation.signs 50 0xb651b54165212170b5a751b6b58661b5b16551b4b15454a37183ba738673b4534351652187b02170b5a7b086b365b16554a3b083ba73b15372616521432154a042a021707250431076b8b8a7b5a7b3a7a28587a375a340a3ba73a063a853a65340314310) = box7225_15_gram62_run32 :=
  run_from_eq row7225Orientation.signs 32 18 0xb651b54165212170b5a751b6b58661b5b16551b4b15454a37183ba738673b4534351652187b02170b5a7b086b365b16554a3b083ba73b15372616521432154a042a021707250431076b8b8a7b5a7b3a7a28587a375a340a3ba73a063a853a65340314310 box7225_15_gram62_run0_eq (box7225_15_gram62_run32_eq)

def box7225_15_gram62 : Tree 12 := .close 50 0xb651b54165212170b5a751b6b58661b5b16551b4b15454a37183ba738673b4534351652187b02170b5a7b086b365b16554a3b083ba73b15372616521432154a042a021707250431076b8b8a7b5a7b3a7a28587a375a340a3ba73a063a853a65340314310
private theorem box7225_15_gram62_checked : box7225_15_gram62.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram62_run (by decide +kernel)

def box7225_15_gram60 : Tree 12 := .split 26 0xb3658265a2537261425165213210b380b57021707250b187b086b0627261725121706130b8a7b28682a575a3a853a25361536053 3 10 (-39955350491315) box7225_15_gram61 box7225_15_gram62
private theorem box7225_15_gram60_checked : box7225_15_gram60.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram60_run box7225_15_gram60_left_eq box7225_15_gram60_right_eq box7225_15_gram61_checked box7225_15_gram62_checked

def box7225_15_gram58 : Tree 12 := .split 23 0x726172514031217043107261725140312170a250873061304310a06370636153a0536053b0626052725140515120 3 5 (-63593088021572) box7225_15_gram59 box7225_15_gram60
private theorem box7225_15_gram58_checked : box7225_15_gram58.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram58_run box7225_15_gram58_left_eq box7225_15_gram58_right_eq box7225_15_gram59_checked box7225_15_gram60_checked

def box7225_15_gram50 : Tree 12 := .split 2 0x75a3a673 0 5 (124302722788357) box7225_15_gram51 box7225_15_gram58
private theorem box7225_15_gram50_checked : box7225_15_gram50.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram50_run box7225_15_gram50_left_eq box7225_15_gram50_right_eq box7225_15_gram51_checked box7225_15_gram58_checked

def box7225_15_gram48 : Tree 12 := .split 1 0x5163 3 10 (-50034329029027) box7225_15_gram49 box7225_15_gram50
private theorem box7225_15_gram48_checked : box7225_15_gram48.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram48_run box7225_15_gram48_left_eq box7225_15_gram48_right_eq box7225_15_gram49_checked box7225_15_gram50_checked

private theorem box7225_15_gram63_run : box7225_15_gram47_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram47_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram47_right

private def box7225_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram47_right 0 0 3 10 (-50034329029027) false).map Grid.toRows)
private def box7225_15_gram63_left : Option (Grid 12) := box7225_15_gram63_leftRows.map Grid.ofRows
private theorem box7225_15_gram63_left_eq : splitChild? row7225Orientation.signs box7225_15_gram47_right 0 0 3 10 (-50034329029027) false = box7225_15_gram63_left := by decide +kernel

private def box7225_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram47_right 0 0 3 10 (-50034329029027) true).map Grid.toRows)
private def box7225_15_gram63_right : Option (Grid 12) := box7225_15_gram63_rightRows.map Grid.ofRows
private theorem box7225_15_gram63_right_eq : splitChild? row7225Orientation.signs box7225_15_gram47_right 0 0 3 10 (-50034329029027) true = box7225_15_gram63_right := by decide +kernel

private def box7225_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram63_left.bind (run row7225Orientation.signs 4 0x30626052657375a3))).map Grid.toRows)
private def box7225_15_gram64_run0 : Option (Grid 12) := box7225_15_gram64_run0Rows.map Grid.ofRows
private theorem box7225_15_gram64_run0_eq : (box7225_15_gram63_left.bind (run row7225Orientation.signs 4 0x30626052657375a3)) = box7225_15_gram64_run0 := by decide +kernel

private theorem box7225_15_gram64_run : box7225_15_gram63_left.bind (run row7225Orientation.signs 4 0x30626052657375a3) = box7225_15_gram64_run0 :=
  box7225_15_gram64_run0_eq

def box7225_15_gram64 : Tree 12 := .close 4 0x30626052657375a3
private theorem box7225_15_gram64_checked : box7225_15_gram64.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram64_run (by decide +kernel)

private def box7225_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram63_right.bind (run row7225Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box7225_15_gram65_run0 : Option (Grid 12) := box7225_15_gram65_run0Rows.map Grid.ofRows
private theorem box7225_15_gram65_run0_eq : (box7225_15_gram63_right.bind (run row7225Orientation.signs 1 0x75a3)) = box7225_15_gram65_run0 := by decide +kernel

private theorem box7225_15_gram65_run : box7225_15_gram63_right.bind (run row7225Orientation.signs 1 0x75a3) = box7225_15_gram65_run0 :=
  box7225_15_gram65_run0_eq

private def box7225_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram65_run0 0 0 0 5 (124302722788357) false).map Grid.toRows)
private def box7225_15_gram65_left : Option (Grid 12) := box7225_15_gram65_leftRows.map Grid.ofRows
private theorem box7225_15_gram65_left_eq : splitChild? row7225Orientation.signs box7225_15_gram65_run0 0 0 0 5 (124302722788357) false = box7225_15_gram65_left := by decide +kernel

private def box7225_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram65_run0 0 0 0 5 (124302722788357) true).map Grid.toRows)
private def box7225_15_gram65_right : Option (Grid 12) := box7225_15_gram65_rightRows.map Grid.ofRows
private theorem box7225_15_gram65_right_eq : splitChild? row7225Orientation.signs box7225_15_gram65_run0 0 0 0 5 (124302722788357) true = box7225_15_gram65_right := by decide +kernel

private def box7225_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram65_left.bind (run row7225Orientation.signs 5 0x32503210215332515130))).map Grid.toRows)
private def box7225_15_gram66_run0 : Option (Grid 12) := box7225_15_gram66_run0Rows.map Grid.ofRows
private theorem box7225_15_gram66_run0_eq : (box7225_15_gram65_left.bind (run row7225Orientation.signs 5 0x32503210215332515130)) = box7225_15_gram66_run0 := by decide +kernel

private theorem box7225_15_gram66_run : box7225_15_gram65_left.bind (run row7225Orientation.signs 5 0x32503210215332515130) = box7225_15_gram66_run0 :=
  box7225_15_gram66_run0_eq

def box7225_15_gram66 : Tree 12 := .close 5 0x32503210215332515130
private theorem box7225_15_gram66_checked : box7225_15_gram66.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram66_run (by decide +kernel)

private def box7225_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram65_right.bind (run row7225Orientation.signs 6 0x217072515170706360525120))).map Grid.toRows)
private def box7225_15_gram67_run0 : Option (Grid 12) := box7225_15_gram67_run0Rows.map Grid.ofRows
private theorem box7225_15_gram67_run0_eq : (box7225_15_gram65_right.bind (run row7225Orientation.signs 6 0x217072515170706360525120)) = box7225_15_gram67_run0 := by decide +kernel

private theorem box7225_15_gram67_run : box7225_15_gram65_right.bind (run row7225Orientation.signs 6 0x217072515170706360525120) = box7225_15_gram67_run0 :=
  box7225_15_gram67_run0_eq

private def box7225_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram67_run0 0 0 3 5 (-41115277309592) false).map Grid.toRows)
private def box7225_15_gram67_left : Option (Grid 12) := box7225_15_gram67_leftRows.map Grid.ofRows
private theorem box7225_15_gram67_left_eq : splitChild? row7225Orientation.signs box7225_15_gram67_run0 0 0 3 5 (-41115277309592) false = box7225_15_gram67_left := by decide +kernel

private def box7225_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram67_run0 0 0 3 5 (-41115277309592) true).map Grid.toRows)
private def box7225_15_gram67_right : Option (Grid 12) := box7225_15_gram67_rightRows.map Grid.ofRows
private theorem box7225_15_gram67_right_eq : splitChild? row7225Orientation.signs box7225_15_gram67_run0 0 0 3 5 (-41115277309592) true = box7225_15_gram67_right := by decide +kernel

private def box7225_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram67_left.bind (run row7225Orientation.signs 11 0x908787537563652121705130726151702170725075a3))).map Grid.toRows)
private def box7225_15_gram68_run0 : Option (Grid 12) := box7225_15_gram68_run0Rows.map Grid.ofRows
private theorem box7225_15_gram68_run0_eq : (box7225_15_gram67_left.bind (run row7225Orientation.signs 11 0x908787537563652121705130726151702170725075a3)) = box7225_15_gram68_run0 := by decide +kernel

private theorem box7225_15_gram68_run : box7225_15_gram67_left.bind (run row7225Orientation.signs 11 0x908787537563652121705130726151702170725075a3) = box7225_15_gram68_run0 :=
  box7225_15_gram68_run0_eq

def box7225_15_gram68 : Tree 12 := .close 11 0x908787537563652121705130726151702170725075a3
private theorem box7225_15_gram68_checked : box7225_15_gram68.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram68_run (by decide +kernel)

private def box7225_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram67_right.bind (run row7225Orientation.signs 4 0x2053325151303210))).map Grid.toRows)
private def box7225_15_gram69_run0 : Option (Grid 12) := box7225_15_gram69_run0Rows.map Grid.ofRows
private theorem box7225_15_gram69_run0_eq : (box7225_15_gram67_right.bind (run row7225Orientation.signs 4 0x2053325151303210)) = box7225_15_gram69_run0 := by decide +kernel

private theorem box7225_15_gram69_run : box7225_15_gram67_right.bind (run row7225Orientation.signs 4 0x2053325151303210) = box7225_15_gram69_run0 :=
  box7225_15_gram69_run0_eq

def box7225_15_gram69 : Tree 12 := .close 4 0x2053325151303210
private theorem box7225_15_gram69_checked : box7225_15_gram69.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram69_run (by decide +kernel)

def box7225_15_gram67 : Tree 12 := .split 6 0x217072515170706360525120 3 5 (-41115277309592) box7225_15_gram68 box7225_15_gram69
private theorem box7225_15_gram67_checked : box7225_15_gram67.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram67_run box7225_15_gram67_left_eq box7225_15_gram67_right_eq box7225_15_gram68_checked box7225_15_gram69_checked

def box7225_15_gram65 : Tree 12 := .split 1 0x75a3 0 5 (124302722788357) box7225_15_gram66 box7225_15_gram67
private theorem box7225_15_gram65_checked : box7225_15_gram65.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram65_run box7225_15_gram65_left_eq box7225_15_gram65_right_eq box7225_15_gram66_checked box7225_15_gram67_checked

def box7225_15_gram63 : Tree 12 := .split 0 0x0 3 10 (-50034329029027) box7225_15_gram64 box7225_15_gram65
private theorem box7225_15_gram63_checked : box7225_15_gram63.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram63_run box7225_15_gram63_left_eq box7225_15_gram63_right_eq box7225_15_gram64_checked box7225_15_gram65_checked

def box7225_15_gram47 : Tree 12 := .split 0 0x0 3 5 (-52354182665582) box7225_15_gram48 box7225_15_gram63
private theorem box7225_15_gram47_checked : box7225_15_gram47.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram47_run box7225_15_gram47_left_eq box7225_15_gram47_right_eq box7225_15_gram48_checked box7225_15_gram63_checked

private def box7225_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram46_right.bind (run row7225Orientation.signs 32 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032ba7172613261b2707230213061203210b165a15340316521b870b570213076b8b187b0865163b87043703260873075306130806370635063b062605265215120))).map Grid.toRows)
private def box7225_15_gram70_run0 : Option (Grid 12) := box7225_15_gram70_run0Rows.map Grid.ofRows
private theorem box7225_15_gram70_run0_eq : (box7225_15_gram46_right.bind (run row7225Orientation.signs 32 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032ba7172613261b2707230213061203210b165a15340316521b870b570213076b8b187b0865163b87043703260873075306130806370635063b062605265215120)) = box7225_15_gram70_run0 := by decide +kernel

private def box7225_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram70_run0.bind (run row7225Orientation.signs 32 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032))).map Grid.toRows)
private def box7225_15_gram70_run32 : Option (Grid 12) := box7225_15_gram70_run32Rows.map Grid.ofRows
private theorem box7225_15_gram70_run32_eq : (box7225_15_gram70_run0.bind (run row7225Orientation.signs 32 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032)) = box7225_15_gram70_run32 := by decide +kernel

private def box7225_15_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram70_run32.bind (run row7225Orientation.signs 13 0xb1a4a15454a354b1ba71b571435175214321b480548051608450))).map Grid.toRows)
private def box7225_15_gram70_run64 : Option (Grid 12) := box7225_15_gram70_run64Rows.map Grid.ofRows
private theorem box7225_15_gram70_run64_eq : (box7225_15_gram70_run32.bind (run row7225Orientation.signs 13 0xb1a4a15454a354b1ba71b571435175214321b480548051608450)) = box7225_15_gram70_run64 := by decide +kernel

private theorem box7225_15_gram70_run : box7225_15_gram46_right.bind (run row7225Orientation.signs 77 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032ba7172613261b2707230213061203210b165a15340316521b870b570213076b8b187b0865163b87043703260873075306130806370635063b062605265215120) = box7225_15_gram70_run64 :=
  run_from_eq row7225Orientation.signs 32 45 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032ba7172613261b2707230213061203210b165a15340316521b870b570213076b8b187b0865163b87043703260873075306130806370635063b062605265215120 box7225_15_gram70_run0_eq (run_from_eq row7225Orientation.signs 32 13 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032 box7225_15_gram70_run32_eq (box7225_15_gram70_run64_eq))

def box7225_15_gram70 : Tree 12 := .close 77 0xb1a4a15454a354b1ba71b571435175214321b48054805160845061302130532043104210b165a16550626032b571726142514051403175216521b870437032605160873072307130213061203210a6b7b0867063b17250626032ba7172613261b2707230213061203210b165a15340316521b870b570213076b8b187b0865163b87043703260873075306130806370635063b062605265215120
private theorem box7225_15_gram70_checked : box7225_15_gram70.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram70_run (by decide +kernel)

def box7225_15_gram46 : Tree 12 := .split 0 0x0 0 5 (143187992955308) box7225_15_gram47 box7225_15_gram70
private theorem box7225_15_gram46_checked : box7225_15_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram46_run box7225_15_gram46_left_eq box7225_15_gram46_right_eq box7225_15_gram47_checked box7225_15_gram70_checked

def box7225_15_gram44 : Tree 12 := .split 0 0x0 3 10 (-70192286104452) box7225_15_gram45 box7225_15_gram46
theorem box7225_15_gram44_checked : box7225_15_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram44_run box7225_15_gram44_left_eq box7225_15_gram44_right_eq box7225_15_gram45_checked box7225_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
