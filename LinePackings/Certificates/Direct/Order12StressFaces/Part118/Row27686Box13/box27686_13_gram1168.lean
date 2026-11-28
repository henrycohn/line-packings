module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1167_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_13_gram1168_run0 : Option (Grid 12) := box27686_13_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1168_run0_eq : (box27686_13_gram1167_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_13_gram1168_run0 := by decide +kernel

private theorem box27686_13_gram1168_run : box27686_13_gram1167_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_13_gram1168_run0 :=
  box27686_13_gram1168_run0_eq

private def box27686_13_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1168_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram1168_left : Option (Grid 12) := box27686_13_gram1168_leftRows.map Grid.ofRows
private theorem box27686_13_gram1168_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1168_run0 0 0 3 7 (98555108548923) false = box27686_13_gram1168_left := by decide +kernel

private def box27686_13_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1168_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram1168_right : Option (Grid 12) := box27686_13_gram1168_rightRows.map Grid.ofRows
private theorem box27686_13_gram1168_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1168_run0 0 0 3 7 (98555108548923) true = box27686_13_gram1168_right := by decide +kernel

private def box27686_13_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1168_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_13_gram1169_run0 : Option (Grid 12) := box27686_13_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1169_run0_eq : (box27686_13_gram1168_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_13_gram1169_run0 := by decide +kernel

private theorem box27686_13_gram1169_run : box27686_13_gram1168_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_13_gram1169_run0 :=
  box27686_13_gram1169_run0_eq

private def box27686_13_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1169_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1169_left : Option (Grid 12) := box27686_13_gram1169_leftRows.map Grid.ofRows
private theorem box27686_13_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1169_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1169_left := by decide +kernel

private def box27686_13_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1169_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1169_right : Option (Grid 12) := box27686_13_gram1169_rightRows.map Grid.ofRows
private theorem box27686_13_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1169_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1169_right := by decide +kernel

private def box27686_13_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1169_left.bind (run row27686Orientation.signs 19 0x9840819384a098408493403184a0984084a787a38493a073807350739143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1170_run0 : Option (Grid 12) := box27686_13_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1170_run0_eq : (box27686_13_gram1169_left.bind (run row27686Orientation.signs 19 0x9840819384a098408493403184a0984084a787a38493a073807350739143a471a37143717031)) = box27686_13_gram1170_run0 := by decide +kernel

private theorem box27686_13_gram1170_run : box27686_13_gram1169_left.bind (run row27686Orientation.signs 19 0x9840819384a098408493403184a0984084a787a38493a073807350739143a471a37143717031) = box27686_13_gram1170_run0 :=
  box27686_13_gram1170_run0_eq

private def box27686_13_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1170_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1170_left : Option (Grid 12) := box27686_13_gram1170_leftRows.map Grid.ofRows
private theorem box27686_13_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1170_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1170_left := by decide +kernel

private def box27686_13_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1170_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1170_right : Option (Grid 12) := box27686_13_gram1170_rightRows.map Grid.ofRows
private theorem box27686_13_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1170_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1170_right := by decide +kernel

private def box27686_13_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1170_left.bind (run row27686Orientation.signs 12 0x8174817387a18490819391739031984091749783807387a1))).map Grid.toRows)
private def box27686_13_gram1171_run0 : Option (Grid 12) := box27686_13_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1171_run0_eq : (box27686_13_gram1170_left.bind (run row27686Orientation.signs 12 0x8174817387a18490819391739031984091749783807387a1)) = box27686_13_gram1171_run0 := by decide +kernel

private theorem box27686_13_gram1171_run : box27686_13_gram1170_left.bind (run row27686Orientation.signs 12 0x8174817387a18490819391739031984091749783807387a1) = box27686_13_gram1171_run0 :=
  box27686_13_gram1171_run0_eq

def box27686_13_gram1171 : Tree 12 := .close 12 0x8174817387a18490819391739031984091749783807387a1
private theorem box27686_13_gram1171_checked : box27686_13_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1170_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1171_run (by decide +kernel)

private def box27686_13_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1170_right.bind (run row27686Orientation.signs 30 0xb39882a77692874184a092a0a9809783a273807387a1a0513270a94098408493819391437051403184a043a732a761a5a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1172_run0 : Option (Grid 12) := box27686_13_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1172_run0_eq : (box27686_13_gram1170_right.bind (run row27686Orientation.signs 30 0xb39882a77692874184a092a0a9809783a273807387a1a0513270a94098408493819391437051403184a043a732a761a5a073807387a175a1a471a371)) = box27686_13_gram1172_run0 := by decide +kernel

private theorem box27686_13_gram1172_run : box27686_13_gram1170_right.bind (run row27686Orientation.signs 30 0xb39882a77692874184a092a0a9809783a273807387a1a0513270a94098408493819391437051403184a043a732a761a5a073807387a175a1a471a371) = box27686_13_gram1172_run0 :=
  box27686_13_gram1172_run0_eq

private def box27686_13_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1172_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram1172_left : Option (Grid 12) := box27686_13_gram1172_leftRows.map Grid.ofRows
private theorem box27686_13_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1172_run0 0 0 3 7 (92565173774583) false = box27686_13_gram1172_left := by decide +kernel

private def box27686_13_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1172_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram1172_right : Option (Grid 12) := box27686_13_gram1172_rightRows.map Grid.ofRows
private theorem box27686_13_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1172_run0 0 0 3 7 (92565173774583) true = box27686_13_gram1172_right := by decide +kernel

private def box27686_13_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1172_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281957187419731b19882a7b1849174849381939783b18382735273914387a187419840213043a732a7b793849381939143a371537143713270))).map Grid.toRows)
private def box27686_13_gram1173_run0 : Option (Grid 12) := box27686_13_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1173_run0_eq : (box27686_13_gram1172_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281957187419731b19882a7b1849174849381939783b18382735273914387a187419840213043a732a7b793849381939143a371537143713270)) = box27686_13_gram1173_run0 := by decide +kernel

private def box27686_13_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1173_run0.bind (run row27686Orientation.signs 4 0x97b5b7959783b753))).map Grid.toRows)
private def box27686_13_gram1173_run32 : Option (Grid 12) := box27686_13_gram1173_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1173_run32_eq : (box27686_13_gram1173_run0.bind (run row27686Orientation.signs 4 0x97b5b7959783b753)) = box27686_13_gram1173_run32 := by decide +kernel

private theorem box27686_13_gram1173_run : box27686_13_gram1172_left.bind (run row27686Orientation.signs 36 0x97b5b7959783b753b56287a1b781b281957187419731b19882a7b1849174849381939783b18382735273914387a187419840213043a732a7b793849381939143a371537143713270) = box27686_13_gram1173_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x97b5b7959783b753b56287a1b781b281957187419731b19882a7b1849174849381939783b18382735273914387a187419840213043a732a7b793849381939143a371537143713270 box27686_13_gram1173_run0_eq (box27686_13_gram1173_run32_eq)

def box27686_13_gram1173 : Tree 12 := .close 36 0x97b5b7959783b753b56287a1b781b281957187419731b19882a7b1849174849381939783b18382735273914387a187419840213043a732a7b793849381939143a371537143713270
private theorem box27686_13_gram1173_checked : box27686_13_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1172_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1173_run (by decide +kernel)

private def box27686_13_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1172_right.bind (run row27686Orientation.signs 32 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a6539843914390437692635287a14031862184a092a082a03270a940213043a732a7a675b7938193a2735273a073807391436372a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_13_gram1174_run0 : Option (Grid 12) := box27686_13_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1174_run0_eq : (box27686_13_gram1172_right.bind (run row27686Orientation.signs 32 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a6539843914390437692635287a14031862184a092a082a03270a940213043a732a7a675b7938193a2735273a073807391436372a37163715371437132717051753170313270)) = box27686_13_gram1174_run0 := by decide +kernel

private def box27686_13_gram1174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1174_run0.bind (run row27686Orientation.signs 32 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a65398439143))).map Grid.toRows)
private def box27686_13_gram1174_run32 : Option (Grid 12) := box27686_13_gram1174_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1174_run32_eq : (box27686_13_gram1174_run0.bind (run row27686Orientation.signs 32 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a65398439143)) = box27686_13_gram1174_run32 := by decide +kernel

private def box27686_13_gram1174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1174_run32.bind (run row27686Orientation.signs 1 0x7165))).map Grid.toRows)
private def box27686_13_gram1174_run64 : Option (Grid 12) := box27686_13_gram1174_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1174_run64_eq : (box27686_13_gram1174_run32.bind (run row27686Orientation.signs 1 0x7165)) = box27686_13_gram1174_run64 := by decide +kernel

private theorem box27686_13_gram1174_run : box27686_13_gram1172_right.bind (run row27686Orientation.signs 65 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a6539843914390437692635287a14031862184a092a082a03270a940213043a732a7a675b7938193a2735273a073807391436372a37163715371437132717051753170313270) = box27686_13_gram1174_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a6539843914390437692635287a14031862184a092a082a03270a940213043a732a7a675b7938193a2735273a073807391436372a37163715371437132717051753170313270 box27686_13_gram1174_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a65398439143 box27686_13_gram1174_run32_eq (box27686_13_gram1174_run64_eq))

def box27686_13_gram1174 : Tree 12 := .close 65 0x716576b3b763b753b7926182b5626352b2818261762192a082a0a9809740213086b963b996b8b39861a5b18496a3849381939783b183a27352738073a6539843914390437692635287a14031862184a092a082a03270a940213043a732a7a675b7938193a2735273a073807391436372a37163715371437132717051753170313270
private theorem box27686_13_gram1174_checked : box27686_13_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1172_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1174_run (by decide +kernel)

def box27686_13_gram1172 : Tree 12 := .split 30 0xb39882a77692874184a092a0a9809783a273807387a1a0513270a94098408493819391437051403184a043a732a761a5a073807387a175a1a471a371 3 7 (92565173774583) box27686_13_gram1173 box27686_13_gram1174
private theorem box27686_13_gram1172_checked : box27686_13_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1170_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1172_run box27686_13_gram1172_left_eq box27686_13_gram1172_right_eq box27686_13_gram1173_checked box27686_13_gram1174_checked

def box27686_13_gram1170 : Tree 12 := .split 19 0x9840819384a098408493403184a0984084a787a38493a073807350739143a471a37143717031 1 10 (125100074796425) box27686_13_gram1171 box27686_13_gram1172
private theorem box27686_13_gram1170_checked : box27686_13_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1169_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1170_run box27686_13_gram1170_left_eq box27686_13_gram1170_right_eq box27686_13_gram1171_checked box27686_13_gram1172_checked

private def box27686_13_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1169_right.bind (run row27686Orientation.signs 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_13_gram1175_run0 : Option (Grid 12) := box27686_13_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1175_run0_eq : (box27686_13_gram1169_right.bind (run row27686Orientation.signs 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031)) = box27686_13_gram1175_run0 := by decide +kernel

private theorem box27686_13_gram1175_run : box27686_13_gram1169_right.bind (run row27686Orientation.signs 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031) = box27686_13_gram1175_run0 :=
  box27686_13_gram1175_run0_eq

private def box27686_13_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1175_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1175_left : Option (Grid 12) := box27686_13_gram1175_leftRows.map Grid.ofRows
private theorem box27686_13_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1175_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1175_left := by decide +kernel

private def box27686_13_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1175_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1175_right : Option (Grid 12) := box27686_13_gram1175_rightRows.map Grid.ofRows
private theorem box27686_13_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1175_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1175_right := by decide +kernel

private def box27686_13_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1175_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031b184b7938193b18397319840b39891749783807387a1a0515031984084938193527391435371403184a043a791749783a273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_13_gram1176_run0 : Option (Grid 12) := box27686_13_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1176_run0_eq : (box27686_13_gram1175_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031b184b7938193b18397319840b39891749783807387a1a0515031984084938193527391435371403184a043a791749783a273a073807387a175a184a1a471a371)) = box27686_13_gram1176_run0 := by decide +kernel

private def box27686_13_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1176_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031))).map Grid.toRows)
private def box27686_13_gram1176_run32 : Option (Grid 12) := box27686_13_gram1176_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1176_run32_eq : (box27686_13_gram1176_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031)) = box27686_13_gram1176_run32 := by decide +kernel

private def box27686_13_gram1176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1176_run32.bind (run row27686Orientation.signs 23 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783))).map Grid.toRows)
private def box27686_13_gram1176_run64 : Option (Grid 12) := box27686_13_gram1176_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1176_run64_eq : (box27686_13_gram1176_run32.bind (run row27686Orientation.signs 23 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783)) = box27686_13_gram1176_run64 := by decide +kernel

private theorem box27686_13_gram1176_run : box27686_13_gram1175_left.bind (run row27686Orientation.signs 87 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031b184b7938193b18397319840b39891749783807387a1a0515031984084938193527391435371403184a043a791749783a273a073807387a175a184a1a471a371) = box27686_13_gram1176_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031b184b7938193b18397319840b39891749783807387a1a0515031984084938193527391435371403184a043a791749783a273a073807387a175a184a1a471a371 box27686_13_gram1176_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031 box27686_13_gram1176_run32_eq (box27686_13_gram1176_run64_eq))

def box27686_13_gram1176 : Tree 12 := .close 87 0x52b6b253b562b398b597b29752b6b265b273b792b7819571973192a0a9809840b398b597b297b265b18491749783807387a1b78184718731903192a08490a980a9409840b597b18481939173b7819571847187419731903184a08490b198b19791749783807387a1b78187319031b184b7938193b18397319840b39891749783807387a1a0515031984084938193527391435371403184a043a791749783a273a073807387a175a184a1a471a371
private theorem box27686_13_gram1176_checked : box27686_13_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1175_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1176_run (by decide +kernel)

private def box27686_13_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1175_right.bind (run row27686Orientation.signs 11 0x7653637287a176a2537132a7a273a07375a1a471a371))).map Grid.toRows)
private def box27686_13_gram1177_run0 : Option (Grid 12) := box27686_13_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1177_run0_eq : (box27686_13_gram1175_right.bind (run row27686Orientation.signs 11 0x7653637287a176a2537132a7a273a07375a1a471a371)) = box27686_13_gram1177_run0 := by decide +kernel

private theorem box27686_13_gram1177_run : box27686_13_gram1175_right.bind (run row27686Orientation.signs 11 0x7653637287a176a2537132a7a273a07375a1a471a371) = box27686_13_gram1177_run0 :=
  box27686_13_gram1177_run0_eq

private def box27686_13_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1177_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram1177_left : Option (Grid 12) := box27686_13_gram1177_leftRows.map Grid.ofRows
private theorem box27686_13_gram1177_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1177_run0 0 0 3 7 (92565173774583) false = box27686_13_gram1177_left := by decide +kernel

private def box27686_13_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1177_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram1177_right : Option (Grid 12) := box27686_13_gram1177_rightRows.map Grid.ofRows
private theorem box27686_13_gram1177_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1177_run0 0 0 3 7 (92565173774583) true = box27686_13_gram1177_right := by decide +kernel

private def box27686_13_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1177_left.bind (run row27686Orientation.signs 32 0x98b69675978395719741862176219840213021a761a58193a27382738073a6539143904376929672635287a19731403184a092a03270a94043a732a784938193a98352738073914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram1178_run0 : Option (Grid 12) := box27686_13_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1178_run0_eq : (box27686_13_gram1177_left.bind (run row27686Orientation.signs 32 0x98b69675978395719741862176219840213021a761a58193a27382738073a6539143904376929672635287a19731403184a092a03270a94043a732a784938193a98352738073914390436372a072a3715371437170313270)) = box27686_13_gram1178_run0 := by decide +kernel

private def box27686_13_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1178_run0.bind (run row27686Orientation.signs 12 0x98b69675978395719741862176219840213021a761a58193))).map Grid.toRows)
private def box27686_13_gram1178_run32 : Option (Grid 12) := box27686_13_gram1178_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1178_run32_eq : (box27686_13_gram1178_run0.bind (run row27686Orientation.signs 12 0x98b69675978395719741862176219840213021a761a58193)) = box27686_13_gram1178_run32 := by decide +kernel

private theorem box27686_13_gram1178_run : box27686_13_gram1177_left.bind (run row27686Orientation.signs 44 0x98b69675978395719741862176219840213021a761a58193a27382738073a6539143904376929672635287a19731403184a092a03270a94043a732a784938193a98352738073914390436372a072a3715371437170313270) = box27686_13_gram1178_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b69675978395719741862176219840213021a761a58193a27382738073a6539143904376929672635287a19731403184a092a03270a94043a732a784938193a98352738073914390436372a072a3715371437170313270 box27686_13_gram1178_run0_eq (box27686_13_gram1178_run32_eq)

def box27686_13_gram1178 : Tree 12 := .close 44 0x98b69675978395719741862176219840213021a761a58193a27382738073a6539143904376929672635287a19731403184a092a03270a94043a732a784938193a98352738073914390436372a072a3715371437170313270
private theorem box27686_13_gram1178_checked : box27686_13_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1177_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1178_run (by decide +kernel)

private def box27686_13_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1177_right.bind (run row27686Orientation.signs 32 0x98b686a596759783857387a195719741a62176219840213021a761a584938193a273a6539143635252a184a03270213043a732a75273a07380736372a37153717031))).map Grid.toRows)
private def box27686_13_gram1179_run0 : Option (Grid 12) := box27686_13_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1179_run0_eq : (box27686_13_gram1177_right.bind (run row27686Orientation.signs 32 0x98b686a596759783857387a195719741a62176219840213021a761a584938193a273a6539143635252a184a03270213043a732a75273a07380736372a37153717031)) = box27686_13_gram1179_run0 := by decide +kernel

private def box27686_13_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1179_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_13_gram1179_run32 : Option (Grid 12) := box27686_13_gram1179_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1179_run32_eq : (box27686_13_gram1179_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_13_gram1179_run32 := by decide +kernel

private theorem box27686_13_gram1179_run : box27686_13_gram1177_right.bind (run row27686Orientation.signs 33 0x98b686a596759783857387a195719741a62176219840213021a761a584938193a273a6539143635252a184a03270213043a732a75273a07380736372a37153717031) = box27686_13_gram1179_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b686a596759783857387a195719741a62176219840213021a761a584938193a273a6539143635252a184a03270213043a732a75273a07380736372a37153717031 box27686_13_gram1179_run0_eq (box27686_13_gram1179_run32_eq)

def box27686_13_gram1179 : Tree 12 := .close 33 0x98b686a596759783857387a195719741a62176219840213021a761a584938193a273a6539143635252a184a03270213043a732a75273a07380736372a37153717031
private theorem box27686_13_gram1179_checked : box27686_13_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1177_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1179_run (by decide +kernel)

def box27686_13_gram1177 : Tree 12 := .split 11 0x7653637287a176a2537132a7a273a07375a1a471a371 3 7 (92565173774583) box27686_13_gram1178 box27686_13_gram1179
private theorem box27686_13_gram1177_checked : box27686_13_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1175_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1177_run box27686_13_gram1177_left_eq box27686_13_gram1177_right_eq box27686_13_gram1178_checked box27686_13_gram1179_checked

def box27686_13_gram1175 : Tree 12 := .split 15 0x819398a0a940807391434031327043a787a3a073a072a471a37143717031 1 10 (125100074796425) box27686_13_gram1176 box27686_13_gram1177
private theorem box27686_13_gram1175_checked : box27686_13_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1169_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1175_run box27686_13_gram1175_left_eq box27686_13_gram1175_right_eq box27686_13_gram1176_checked box27686_13_gram1177_checked

def box27686_13_gram1169 : Tree 12 := .split 3 0x923043a7a371 1 7 (-55436766490184) box27686_13_gram1170 box27686_13_gram1175
private theorem box27686_13_gram1169_checked : box27686_13_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1168_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1169_run box27686_13_gram1169_left_eq box27686_13_gram1169_right_eq box27686_13_gram1170_checked box27686_13_gram1175_checked

private def box27686_13_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1168_right.bind (run row27686Orientation.signs 3 0x954192309173))).map Grid.toRows)
private def box27686_13_gram1180_run0 : Option (Grid 12) := box27686_13_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1180_run0_eq : (box27686_13_gram1168_right.bind (run row27686Orientation.signs 3 0x954192309173)) = box27686_13_gram1180_run0 := by decide +kernel

private theorem box27686_13_gram1180_run : box27686_13_gram1168_right.bind (run row27686Orientation.signs 3 0x954192309173) = box27686_13_gram1180_run0 :=
  box27686_13_gram1180_run0_eq

private def box27686_13_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1180_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1180_left : Option (Grid 12) := box27686_13_gram1180_leftRows.map Grid.ofRows
private theorem box27686_13_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1180_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1180_left := by decide +kernel

private def box27686_13_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1180_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1180_right : Option (Grid 12) := box27686_13_gram1180_rightRows.map Grid.ofRows
private theorem box27686_13_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1180_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1180_right := by decide +kernel

private def box27686_13_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1180_left.bind (run row27686Orientation.signs 32 0x804384a0804384a02130804384a03270849380435371705154315031403184a0984084a743a7a273a073807375a1a471a3716371537143713271873175317031))).map Grid.toRows)
private def box27686_13_gram1181_run0 : Option (Grid 12) := box27686_13_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1181_run0_eq : (box27686_13_gram1180_left.bind (run row27686Orientation.signs 32 0x804384a0804384a02130804384a03270849380435371705154315031403184a0984084a743a7a273a073807375a1a471a3716371537143713271873175317031)) = box27686_13_gram1181_run0 := by decide +kernel

private theorem box27686_13_gram1181_run : box27686_13_gram1180_left.bind (run row27686Orientation.signs 32 0x804384a0804384a02130804384a03270849380435371705154315031403184a0984084a743a7a273a073807375a1a471a3716371537143713271873175317031) = box27686_13_gram1181_run0 :=
  box27686_13_gram1181_run0_eq

private def box27686_13_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1181_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1181_left : Option (Grid 12) := box27686_13_gram1181_leftRows.map Grid.ofRows
private theorem box27686_13_gram1181_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1181_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1181_left := by decide +kernel

private def box27686_13_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1181_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1181_right : Option (Grid 12) := box27686_13_gram1181_rightRows.map Grid.ofRows
private theorem box27686_13_gram1181_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1181_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1181_right := by decide +kernel

private def box27686_13_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1181_left.bind (run row27686Orientation.signs 32 0xa0949084408184a0a4908490a980984090a8a0848173807387a1403184a08490a480a940984043a7a08481934351403184a0a4908490a980a940984043a791749783807387a154a1a471a05187a084a09840))).map Grid.toRows)
private def box27686_13_gram1182_run0 : Option (Grid 12) := box27686_13_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1182_run0_eq : (box27686_13_gram1181_left.bind (run row27686Orientation.signs 32 0xa0949084408184a0a4908490a980984090a8a0848173807387a1403184a08490a480a940984043a7a08481934351403184a0a4908490a980a940984043a791749783807387a154a1a471a05187a084a09840)) = box27686_13_gram1182_run0 := by decide +kernel

private def box27686_13_gram1182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1182_run0.bind (run row27686Orientation.signs 9 0xa0949084408184a0a4908490a980984090a8))).map Grid.toRows)
private def box27686_13_gram1182_run32 : Option (Grid 12) := box27686_13_gram1182_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1182_run32_eq : (box27686_13_gram1182_run0.bind (run row27686Orientation.signs 9 0xa0949084408184a0a4908490a980984090a8)) = box27686_13_gram1182_run32 := by decide +kernel

private theorem box27686_13_gram1182_run : box27686_13_gram1181_left.bind (run row27686Orientation.signs 41 0xa0949084408184a0a4908490a980984090a8a0848173807387a1403184a08490a480a940984043a7a08481934351403184a0a4908490a980a940984043a791749783807387a154a1a471a05187a084a09840) = box27686_13_gram1182_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa0949084408184a0a4908490a980984090a8a0848173807387a1403184a08490a480a940984043a7a08481934351403184a0a4908490a980a940984043a791749783807387a154a1a471a05187a084a09840 box27686_13_gram1182_run0_eq (box27686_13_gram1182_run32_eq)

def box27686_13_gram1182 : Tree 12 := .close 41 0xa0949084408184a0a4908490a980984090a8a0848173807387a1403184a08490a480a940984043a7a08481934351403184a0a4908490a980a940984043a791749783807387a154a1a471a05187a084a09840
private theorem box27686_13_gram1182_checked : box27686_13_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1181_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1182_run (by decide +kernel)

private def box27686_13_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1181_right.bind (run row27686Orientation.signs 32 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0))).map Grid.toRows)
private def box27686_13_gram1183_run0 : Option (Grid 12) := box27686_13_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1183_run0_eq : (box27686_13_gram1181_right.bind (run row27686Orientation.signs 32 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0)) = box27686_13_gram1183_run0 := by decide +kernel

private def box27686_13_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1183_run0.bind (run row27686Orientation.signs 32 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273))).map Grid.toRows)
private def box27686_13_gram1183_run32 : Option (Grid 12) := box27686_13_gram1183_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1183_run32_eq : (box27686_13_gram1183_run0.bind (run row27686Orientation.signs 32 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273)) = box27686_13_gram1183_run32 := by decide +kernel

private def box27686_13_gram1183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1183_run32.bind (run row27686Orientation.signs 4 0x8053856282618541))).map Grid.toRows)
private def box27686_13_gram1183_run64 : Option (Grid 12) := box27686_13_gram1183_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1183_run64_eq : (box27686_13_gram1183_run32.bind (run row27686Orientation.signs 4 0x8053856282618541)) = box27686_13_gram1183_run64 := by decide +kernel

private theorem box27686_13_gram1183_run : box27686_13_gram1181_right.bind (run row27686Orientation.signs 68 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0) = box27686_13_gram1183_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0 box27686_13_gram1183_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273 box27686_13_gram1183_run32_eq (box27686_13_gram1183_run64_eq))

def box27686_13_gram1183 : Tree 12 := .close 68 0x8053856282618541862182a05230213086b996b882a732a761a596a38193a6539843914380436352a271a35143518741a621862184a082a03270a9402130632043a7849381935273a07391438043615254715371a271a4514351705154314031602184a032a09840213043a732a7a675a3755273a073804375a154a1a471a371a271a451a05184a0
private theorem box27686_13_gram1183_checked : box27686_13_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1181_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1183_run (by decide +kernel)

def box27686_13_gram1181 : Tree 12 := .split 32 0x804384a0804384a02130804384a03270849380435371705154315031403184a0984084a743a7a273a073807375a1a471a3716371537143713271873175317031 1 10 (125100074796425) box27686_13_gram1182 box27686_13_gram1183
private theorem box27686_13_gram1181_checked : box27686_13_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1180_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1181_run box27686_13_gram1181_left_eq box27686_13_gram1181_right_eq box27686_13_gram1182_checked box27686_13_gram1183_checked

private def box27686_13_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1180_right.bind (run row27686Orientation.signs 9 0x4031327084a743a732a7a273a37187317031))).map Grid.toRows)
private def box27686_13_gram1184_run0 : Option (Grid 12) := box27686_13_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1184_run0_eq : (box27686_13_gram1180_right.bind (run row27686Orientation.signs 9 0x4031327084a743a732a7a273a37187317031)) = box27686_13_gram1184_run0 := by decide +kernel

private theorem box27686_13_gram1184_run : box27686_13_gram1180_right.bind (run row27686Orientation.signs 9 0x4031327084a743a732a7a273a37187317031) = box27686_13_gram1184_run0 :=
  box27686_13_gram1184_run0_eq

private def box27686_13_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1184_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1184_left : Option (Grid 12) := box27686_13_gram1184_leftRows.map Grid.ofRows
private theorem box27686_13_gram1184_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1184_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1184_left := by decide +kernel

private def box27686_13_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1184_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1184_right : Option (Grid 12) := box27686_13_gram1184_rightRows.map Grid.ofRows
private theorem box27686_13_gram1184_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1184_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1184_right := by decide +kernel

private def box27686_13_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1184_left.bind (run row27686Orientation.signs 17 0xa271213087a1819391437051403198a084a0a94043a787a3a073807375a1a471a051))).map Grid.toRows)
private def box27686_13_gram1185_run0 : Option (Grid 12) := box27686_13_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1185_run0_eq : (box27686_13_gram1184_left.bind (run row27686Orientation.signs 17 0xa271213087a1819391437051403198a084a0a94043a787a3a073807375a1a471a051)) = box27686_13_gram1185_run0 := by decide +kernel

private theorem box27686_13_gram1185_run : box27686_13_gram1184_left.bind (run row27686Orientation.signs 17 0xa271213087a1819391437051403198a084a0a94043a787a3a073807375a1a471a051) = box27686_13_gram1185_run0 :=
  box27686_13_gram1185_run0_eq

private def box27686_13_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1185_run0 0 0 3 7 (104545043323263) false).map Grid.toRows)
private def box27686_13_gram1185_left : Option (Grid 12) := box27686_13_gram1185_leftRows.map Grid.ofRows
private theorem box27686_13_gram1185_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1185_run0 0 0 3 7 (104545043323263) false = box27686_13_gram1185_left := by decide +kernel

private def box27686_13_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1185_run0 0 0 3 7 (104545043323263) true).map Grid.toRows)
private def box27686_13_gram1185_right : Option (Grid 12) := box27686_13_gram1185_rightRows.map Grid.ofRows
private theorem box27686_13_gram1185_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1185_run0 0 0 3 7 (104545043323263) true = box27686_13_gram1185_right := by decide +kernel

private def box27686_13_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1185_left.bind (run row27686Orientation.signs 32 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273827352738073914390437692615287a152a14031602184a092a042a03270a940213043a732a7819397835273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram1186_run0 : Option (Grid 12) := box27686_13_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1186_run0_eq : (box27686_13_gram1185_left.bind (run row27686Orientation.signs 32 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273827352738073914390437692615287a152a14031602184a092a042a03270a940213043a732a7819397835273a07380739143a0726072a3715371437170313270)) = box27686_13_gram1186_run0 := by decide +kernel

private def box27686_13_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1186_run0.bind (run row27686Orientation.signs 32 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273))).map Grid.toRows)
private def box27686_13_gram1186_run32 : Option (Grid 12) := box27686_13_gram1186_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1186_run32_eq : (box27686_13_gram1186_run0.bind (run row27686Orientation.signs 32 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273)) = box27686_13_gram1186_run32 := by decide +kernel

private def box27686_13_gram1186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1186_run32.bind (run row27686Orientation.signs 9 0x8053856286428571647182618621762184a0))).map Grid.toRows)
private def box27686_13_gram1186_run64 : Option (Grid 12) := box27686_13_gram1186_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1186_run64_eq : (box27686_13_gram1186_run32.bind (run row27686Orientation.signs 9 0x8053856286428571647182618621762184a0)) = box27686_13_gram1186_run64 := by decide +kernel

private theorem box27686_13_gram1186_run : box27686_13_gram1185_left.bind (run row27686Orientation.signs 73 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273827352738073914390437692615287a152a14031602184a092a042a03270a940213043a732a7819397835273a07380739143a0726072a3715371437170313270) = box27686_13_gram1186_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273827352738073914390437692615287a152a14031602184a092a042a03270a940213043a732a7819397835273a07380739143a0726072a3715371437170313270 box27686_13_gram1186_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273 box27686_13_gram1186_run32_eq (box27686_13_gram1186_run64_eq))

def box27686_13_gram1186 : Tree 12 := .close 73 0x8053856286428571647182618621762184a0648086b996b842a761a5819382738073a653769296726472635287a152a142719731862184a092a082a0a980a480a9409840213063209174849381939783a273827352738073914390437692615287a152a14031602184a092a042a03270a940213043a732a7819397835273a07380739143a0726072a3715371437170313270
private theorem box27686_13_gram1186_checked : box27686_13_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1185_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1186_run (by decide +kernel)

private def box27686_13_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1185_right.bind (run row27686Orientation.signs 32 0x98b69675867597838673857387a19571762198402130632084938193914376929672615252a192314031602184a092a0a98032709840213043a732a797835273a073807397539571a3716371537197317031))).map Grid.toRows)
private def box27686_13_gram1187_run0 : Option (Grid 12) := box27686_13_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1187_run0_eq : (box27686_13_gram1185_right.bind (run row27686Orientation.signs 32 0x98b69675867597838673857387a19571762198402130632084938193914376929672615252a192314031602184a092a0a98032709840213043a732a797835273a073807397539571a3716371537197317031)) = box27686_13_gram1187_run0 := by decide +kernel

private def box27686_13_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1187_run0.bind (run row27686Orientation.signs 9 0x98b69675867597838673857387a195717621))).map Grid.toRows)
private def box27686_13_gram1187_run32 : Option (Grid 12) := box27686_13_gram1187_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1187_run32_eq : (box27686_13_gram1187_run0.bind (run row27686Orientation.signs 9 0x98b69675867597838673857387a195717621)) = box27686_13_gram1187_run32 := by decide +kernel

private theorem box27686_13_gram1187_run : box27686_13_gram1185_right.bind (run row27686Orientation.signs 41 0x98b69675867597838673857387a19571762198402130632084938193914376929672615252a192314031602184a092a0a98032709840213043a732a797835273a073807397539571a3716371537197317031) = box27686_13_gram1187_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b69675867597838673857387a19571762198402130632084938193914376929672615252a192314031602184a092a0a98032709840213043a732a797835273a073807397539571a3716371537197317031 box27686_13_gram1187_run0_eq (box27686_13_gram1187_run32_eq)

def box27686_13_gram1187 : Tree 12 := .close 41 0x98b69675867597838673857387a19571762198402130632084938193914376929672615252a192314031602184a092a0a98032709840213043a732a797835273a073807397539571a3716371537197317031
private theorem box27686_13_gram1187_checked : box27686_13_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1185_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1187_run (by decide +kernel)

def box27686_13_gram1185 : Tree 12 := .split 17 0xa271213087a1819391437051403198a084a0a94043a787a3a073807375a1a471a051 3 7 (104545043323263) box27686_13_gram1186 box27686_13_gram1187
private theorem box27686_13_gram1185_checked : box27686_13_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1184_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1185_run box27686_13_gram1185_left_eq box27686_13_gram1185_right_eq box27686_13_gram1186_checked box27686_13_gram1187_checked

private def box27686_13_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1184_right.bind (run row27686Orientation.signs 32 0x98b686a5967598a385a385739753a372a271a6217621a321a940984095402130321021a761a59571a271a0515031a62184a02130321021a7807397539143615252a154715371a27152714031213043a732a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_13_gram1188_run0 : Option (Grid 12) := box27686_13_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1188_run0_eq : (box27686_13_gram1184_right.bind (run row27686Orientation.signs 32 0x98b686a5967598a385a385739753a372a271a6217621a321a940984095402130321021a761a59571a271a0515031a62184a02130321021a7807397539143615252a154715371a27152714031213043a732a787a3a07375a1a471a371)) = box27686_13_gram1188_run0 := by decide +kernel

private def box27686_13_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1188_run0.bind (run row27686Orientation.signs 14 0x98b686a5967598a385a385739753a372a271a6217621a321a9409840))).map Grid.toRows)
private def box27686_13_gram1188_run32 : Option (Grid 12) := box27686_13_gram1188_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1188_run32_eq : (box27686_13_gram1188_run0.bind (run row27686Orientation.signs 14 0x98b686a5967598a385a385739753a372a271a6217621a321a9409840)) = box27686_13_gram1188_run32 := by decide +kernel

private theorem box27686_13_gram1188_run : box27686_13_gram1184_right.bind (run row27686Orientation.signs 46 0x98b686a5967598a385a385739753a372a271a6217621a321a940984095402130321021a761a59571a271a0515031a62184a02130321021a7807397539143615252a154715371a27152714031213043a732a787a3a07375a1a471a371) = box27686_13_gram1188_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b686a5967598a385a385739753a372a271a6217621a321a940984095402130321021a761a59571a271a0515031a62184a02130321021a7807397539143615252a154715371a27152714031213043a732a787a3a07375a1a471a371 box27686_13_gram1188_run0_eq (box27686_13_gram1188_run32_eq)

def box27686_13_gram1188 : Tree 12 := .close 46 0x98b686a5967598a385a385739753a372a271a6217621a321a940984095402130321021a761a59571a271a0515031a62184a02130321021a7807397539143615252a154715371a27152714031213043a732a787a3a07375a1a471a371
private theorem box27686_13_gram1188_checked : box27686_13_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1184_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1188_run (by decide +kernel)

def box27686_13_gram1184 : Tree 12 := .split 9 0x4031327084a743a732a7a273a37187317031 1 10 (125100074796425) box27686_13_gram1185 box27686_13_gram1188
private theorem box27686_13_gram1184_checked : box27686_13_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1180_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1184_run box27686_13_gram1184_left_eq box27686_13_gram1184_right_eq box27686_13_gram1185_checked box27686_13_gram1188_checked

def box27686_13_gram1180 : Tree 12 := .split 3 0x954192309173 1 7 (-55436766490184) box27686_13_gram1181 box27686_13_gram1184
private theorem box27686_13_gram1180_checked : box27686_13_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1168_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1180_run box27686_13_gram1180_left_eq box27686_13_gram1180_right_eq box27686_13_gram1181_checked box27686_13_gram1184_checked

def box27686_13_gram1168 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (98555108548923) box27686_13_gram1169 box27686_13_gram1180
theorem box27686_13_gram1168_checked : box27686_13_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1167_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1168_run box27686_13_gram1168_left_eq box27686_13_gram1168_right_eq box27686_13_gram1169_checked box27686_13_gram1180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
