module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1217_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_15_gram1218_run0 : Option (Grid 12) := box27686_15_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1218_run0_eq : (box27686_15_gram1217_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_15_gram1218_run0 := by decide +kernel

private theorem box27686_15_gram1218_run : box27686_15_gram1217_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_15_gram1218_run0 :=
  box27686_15_gram1218_run0_eq

private def box27686_15_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1218_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1218_left : Option (Grid 12) := box27686_15_gram1218_leftRows.map Grid.ofRows
private theorem box27686_15_gram1218_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1218_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1218_left := by decide +kernel

private def box27686_15_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1218_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1218_right : Option (Grid 12) := box27686_15_gram1218_rightRows.map Grid.ofRows
private theorem box27686_15_gram1218_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1218_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1218_right := by decide +kernel

private def box27686_15_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1218_left.bind (run row27686Orientation.signs 20 0x874184939840849384a098409140217380734031327084a787a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1219_run0 : Option (Grid 12) := box27686_15_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1219_run0_eq : (box27686_15_gram1218_left.bind (run row27686Orientation.signs 20 0x874184939840849384a098409140217380734031327084a787a3a0739143a072a471a37143717031)) = box27686_15_gram1219_run0 := by decide +kernel

private theorem box27686_15_gram1219_run : box27686_15_gram1218_left.bind (run row27686Orientation.signs 20 0x874184939840849384a098409140217380734031327084a787a3a0739143a072a471a37143717031) = box27686_15_gram1219_run0 :=
  box27686_15_gram1219_run0_eq

private def box27686_15_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1219_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1219_left : Option (Grid 12) := box27686_15_gram1219_leftRows.map Grid.ofRows
private theorem box27686_15_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1219_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1219_left := by decide +kernel

private def box27686_15_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1219_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1219_right : Option (Grid 12) := box27686_15_gram1219_rightRows.map Grid.ofRows
private theorem box27686_15_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1219_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1219_right := by decide +kernel

private def box27686_15_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1219_left.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b193819397839173807387a184718741903198409174819397839173807387a184a18741b398917498a3819397835273847153718741a940984084a787a3a983807387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1220_run0 : Option (Grid 12) := box27686_15_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1220_run0_eq : (box27686_15_gram1219_left.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b193819397839173807387a184718741903198409174819397839173807387a184a18741b398917498a3819397835273847153718741a940984084a787a3a983807387a175a1a471a371)) = box27686_15_gram1220_run0 := by decide +kernel

private def box27686_15_gram1220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1220_run0.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b1938193978391738073))).map Grid.toRows)
private def box27686_15_gram1220_run32 : Option (Grid 12) := box27686_15_gram1220_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1220_run32_eq : (box27686_15_gram1220_run0.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b1938193978391738073)) = box27686_15_gram1220_run32 := by decide +kernel

private def box27686_15_gram1220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1220_run32.bind (run row27686Orientation.signs 1 0xb562))).map Grid.toRows)
private def box27686_15_gram1220_run64 : Option (Grid 12) := box27686_15_gram1220_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1220_run64_eq : (box27686_15_gram1220_run32.bind (run row27686Orientation.signs 1 0xb562)) = box27686_15_gram1220_run64 := by decide +kernel

private theorem box27686_15_gram1220_run : box27686_15_gram1219_left.bind (run row27686Orientation.signs 65 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b193819397839173807387a184718741903198409174819397839173807387a184a18741b398917498a3819397835273847153718741a940984084a787a3a983807387a175a1a471a371) = box27686_15_gram1220_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b193819397839173807387a184718741903198409174819397839173807387a184a18741b398917498a3819397835273847153718741a940984084a787a3a983807387a175a1a471a371 box27686_15_gram1220_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b1938193978391738073 box27686_15_gram1220_run32_eq (box27686_15_gram1220_run64_eq))

def box27686_15_gram1220 : Tree 12 := .close 65 0xb562b281b571b19882a752b6b265b1849174819397839873b573b2738273917387a184a1b7818741973184909840b398b198b1849174b793b193819397839173807387a184718741903198409174819397839173807387a184a18741b398917498a3819397835273847153718741a940984084a787a3a983807387a175a1a471a371
private theorem box27686_15_gram1220_checked : box27686_15_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1219_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1220_run (by decide +kernel)

private def box27686_15_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1219_right.bind (run row27686Orientation.signs 23 0x9840807387a184a18193a0515031a94098408073507376a28471537184a043a787a3a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1221_run0 : Option (Grid 12) := box27686_15_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1221_run0_eq : (box27686_15_gram1219_right.bind (run row27686Orientation.signs 23 0x9840807387a184a18193a0515031a94098408073507376a28471537184a043a787a3a273a07387a175a1a471a371)) = box27686_15_gram1221_run0 := by decide +kernel

private theorem box27686_15_gram1221_run : box27686_15_gram1219_right.bind (run row27686Orientation.signs 23 0x9840807387a184a18193a0515031a94098408073507376a28471537184a043a787a3a273a07387a175a1a471a371) = box27686_15_gram1221_run0 :=
  box27686_15_gram1221_run0_eq

private def box27686_15_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1221_run0 0 0 3 7 (69299219743304) false).map Grid.toRows)
private def box27686_15_gram1221_left : Option (Grid 12) := box27686_15_gram1221_leftRows.map Grid.ofRows
private theorem box27686_15_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1221_run0 0 0 3 7 (69299219743304) false = box27686_15_gram1221_left := by decide +kernel

private def box27686_15_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1221_run0 0 0 3 7 (69299219743304) true).map Grid.toRows)
private def box27686_15_gram1221_right : Option (Grid 12) := box27686_15_gram1221_rightRows.map Grid.ofRows
private theorem box27686_15_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1221_run0 0 0 3 7 (69299219743304) true = box27686_15_gram1221_right := by decide +kernel

private def box27686_15_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1221_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718471862176219740914061a598a38193978382732173a653914390437692635287a18741403192a03270a940974043a798a384938193a9839783a2735273914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1222_run0 : Option (Grid 12) := box27686_15_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1222_run0_eq : (box27686_15_gram1221_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718471862176219740914061a598a38193978382732173a653914390437692635287a18741403192a03270a940974043a798a384938193a9839783a2735273914390436372a072a3715371437170313270)) = box27686_15_gram1222_run0 := by decide +kernel

private def box27686_15_gram1222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1222_run0.bind (run row27686Orientation.signs 16 0x409898b696759783807387a1967195718471862176219740914061a598a38193))).map Grid.toRows)
private def box27686_15_gram1222_run32 : Option (Grid 12) := box27686_15_gram1222_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1222_run32_eq : (box27686_15_gram1222_run0.bind (run row27686Orientation.signs 16 0x409898b696759783807387a1967195718471862176219740914061a598a38193)) = box27686_15_gram1222_run32 := by decide +kernel

private theorem box27686_15_gram1222_run : box27686_15_gram1221_left.bind (run row27686Orientation.signs 48 0x409898b696759783807387a1967195718471862176219740914061a598a38193978382732173a653914390437692635287a18741403192a03270a940974043a798a384938193a9839783a2735273914390436372a072a3715371437170313270) = box27686_15_gram1222_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b696759783807387a1967195718471862176219740914061a598a38193978382732173a653914390437692635287a18741403192a03270a940974043a798a384938193a9839783a2735273914390436372a072a3715371437170313270 box27686_15_gram1222_run0_eq (box27686_15_gram1222_run32_eq)

def box27686_15_gram1222 : Tree 12 := .close 48 0x409898b696759783807387a1967195718471862176219740914061a598a38193978382732173a653914390437692635287a18741403192a03270a940974043a798a384938193a9839783a2735273914390436372a072a3715371437170313270
private theorem box27686_15_gram1222_checked : box27686_15_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1221_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1222_run (by decide +kernel)

private def box27686_15_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1221_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a196719571847186217621974061a5819382732173a6539143904376929672635287a18741403184a092a03270974043a78193a9839783a2735273a0738073914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1223_run0 : Option (Grid 12) := box27686_15_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1223_run0_eq : (box27686_15_gram1221_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a196719571847186217621974061a5819382732173a6539143904376929672635287a18741403184a092a03270974043a78193a9839783a2735273a0738073914390436372a072a3715371437170313270)) = box27686_15_gram1223_run0 := by decide +kernel

private def box27686_15_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1223_run0.bind (run row27686Orientation.signs 14 0x409898b696759783807387a196719571847186217621974061a58193))).map Grid.toRows)
private def box27686_15_gram1223_run32 : Option (Grid 12) := box27686_15_gram1223_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1223_run32_eq : (box27686_15_gram1223_run0.bind (run row27686Orientation.signs 14 0x409898b696759783807387a196719571847186217621974061a58193)) = box27686_15_gram1223_run32 := by decide +kernel

private theorem box27686_15_gram1223_run : box27686_15_gram1221_right.bind (run row27686Orientation.signs 46 0x409898b696759783807387a196719571847186217621974061a5819382732173a6539143904376929672635287a18741403184a092a03270974043a78193a9839783a2735273a0738073914390436372a072a3715371437170313270) = box27686_15_gram1223_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b696759783807387a196719571847186217621974061a5819382732173a6539143904376929672635287a18741403184a092a03270974043a78193a9839783a2735273a0738073914390436372a072a3715371437170313270 box27686_15_gram1223_run0_eq (box27686_15_gram1223_run32_eq)

def box27686_15_gram1223 : Tree 12 := .close 46 0x409898b696759783807387a196719571847186217621974061a5819382732173a6539143904376929672635287a18741403184a092a03270974043a78193a9839783a2735273a0738073914390436372a072a3715371437170313270
private theorem box27686_15_gram1223_checked : box27686_15_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1221_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1223_run (by decide +kernel)

def box27686_15_gram1221 : Tree 12 := .split 23 0x9840807387a184a18193a0515031a94098408073507376a28471537184a043a787a3a273a07387a175a1a471a371 3 7 (69299219743304) box27686_15_gram1222 box27686_15_gram1223
private theorem box27686_15_gram1221_checked : box27686_15_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1219_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1221_run box27686_15_gram1221_left_eq box27686_15_gram1221_right_eq box27686_15_gram1222_checked box27686_15_gram1223_checked

def box27686_15_gram1219 : Tree 12 := .split 20 0x874184939840849384a098409140217380734031327084a787a3a0739143a072a471a37143717031 1 10 (125781897624851) box27686_15_gram1220 box27686_15_gram1221
private theorem box27686_15_gram1219_checked : box27686_15_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1218_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1219_run box27686_15_gram1219_left_eq box27686_15_gram1219_right_eq box27686_15_gram1220_checked box27686_15_gram1221_checked

private def box27686_15_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1218_right.bind (run row27686Orientation.signs 17 0x637276536372534121737653637254715371503140313270a07275a1537143717031))).map Grid.toRows)
private def box27686_15_gram1224_run0 : Option (Grid 12) := box27686_15_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1224_run0_eq : (box27686_15_gram1218_right.bind (run row27686Orientation.signs 17 0x637276536372534121737653637254715371503140313270a07275a1537143717031)) = box27686_15_gram1224_run0 := by decide +kernel

private theorem box27686_15_gram1224_run : box27686_15_gram1218_right.bind (run row27686Orientation.signs 17 0x637276536372534121737653637254715371503140313270a07275a1537143717031) = box27686_15_gram1224_run0 :=
  box27686_15_gram1224_run0_eq

private def box27686_15_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1224_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1224_left : Option (Grid 12) := box27686_15_gram1224_leftRows.map Grid.ofRows
private theorem box27686_15_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1224_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1224_left := by decide +kernel

private def box27686_15_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1224_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1224_right : Option (Grid 12) := box27686_15_gram1224_rightRows.map Grid.ofRows
private theorem box27686_15_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1224_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1224_right := by decide +kernel

private def box27686_15_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1224_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a576928471a6218621984096b861a597838273807387a1a621862192a061a58193a2732173a65363523270a940984063728471a05170519731503184a032708493a98382735273a07380737653914353717051984084a743a787a38073507387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1225_run0 : Option (Grid 12) := box27686_15_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1225_run0_eq : (box27686_15_gram1224_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a576928471a6218621984096b861a597838273807387a1a621862192a061a58193a2732173a65363523270a940984063728471a05170519731503184a032708493a98382735273a07380737653914353717051984084a743a787a38073507387a175a1a471a371)) = box27686_15_gram1225_run0 := by decide +kernel

private def box27686_15_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1225_run0.bind (run row27686Orientation.signs 30 0x63b996b8b39898b66375967186217621984096b861a576928471a6218621984096b861a597838273807387a1a621862192a061a58193a2732173a653))).map Grid.toRows)
private def box27686_15_gram1225_run32 : Option (Grid 12) := box27686_15_gram1225_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1225_run32_eq : (box27686_15_gram1225_run0.bind (run row27686Orientation.signs 30 0x63b996b8b39898b66375967186217621984096b861a576928471a6218621984096b861a597838273807387a1a621862192a061a58193a2732173a653)) = box27686_15_gram1225_run32 := by decide +kernel

private theorem box27686_15_gram1225_run : box27686_15_gram1224_left.bind (run row27686Orientation.signs 62 0x63b996b8b39898b66375967186217621984096b861a576928471a6218621984096b861a597838273807387a1a621862192a061a58193a2732173a65363523270a940984063728471a05170519731503184a032708493a98382735273a07380737653914353717051984084a743a787a38073507387a175a1a471a371) = box27686_15_gram1225_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63b996b8b39898b66375967186217621984096b861a576928471a6218621984096b861a597838273807387a1a621862192a061a58193a2732173a65363523270a940984063728471a05170519731503184a032708493a98382735273a07380737653914353717051984084a743a787a38073507387a175a1a471a371 box27686_15_gram1225_run0_eq (box27686_15_gram1225_run32_eq)

def box27686_15_gram1225 : Tree 12 := .close 62 0x63b996b8b39898b66375967186217621984096b861a576928471a6218621984096b861a597838273807387a1a621862192a061a58193a2732173a65363523270a940984063728471a05170519731503184a032708493a98382735273a07380737653914353717051984084a743a787a38073507387a175a1a471a371
private theorem box27686_15_gram1225_checked : box27686_15_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1224_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1225_run (by decide +kernel)

private def box27686_15_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1224_right.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b861758193967186217621984061a58193827321738471a6213270984061a581932173705197315031a62184a03270984061a58493a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1226_run0 : Option (Grid 12) := box27686_15_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1226_run0_eq : (box27686_15_gram1224_right.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b861758193967186217621984061a58193827321738471a6213270984061a581932173705197315031a62184a03270984061a58493a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371)) = box27686_15_gram1226_run0 := by decide +kernel

private def box27686_15_gram1226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1226_run0.bind (run row27686Orientation.signs 21 0x71a3a382826186b996b861758193967186217621984061a58193827321738471a6213270984061a58193))).map Grid.toRows)
private def box27686_15_gram1226_run32 : Option (Grid 12) := box27686_15_gram1226_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1226_run32_eq : (box27686_15_gram1226_run0.bind (run row27686Orientation.signs 21 0x71a3a382826186b996b861758193967186217621984061a58193827321738471a6213270984061a58193)) = box27686_15_gram1226_run32 := by decide +kernel

private theorem box27686_15_gram1226_run : box27686_15_gram1224_right.bind (run row27686Orientation.signs 53 0x71a3a382826186b996b861758193967186217621984061a58193827321738471a6213270984061a581932173705197315031a62184a03270984061a58493a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371) = box27686_15_gram1226_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x71a3a382826186b996b861758193967186217621984061a58193827321738471a6213270984061a581932173705197315031a62184a03270984061a58493a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371 box27686_15_gram1226_run0_eq (box27686_15_gram1226_run32_eq)

def box27686_15_gram1226 : Tree 12 := .close 53 0x71a3a382826186b996b861758193967186217621984061a58193827321738471a6213270984061a581932173705197315031a62184a03270984061a58493a0738073a6537653914390436352537170514031984084a743a787a3a27352738073507387a175a1a471a371
private theorem box27686_15_gram1226_checked : box27686_15_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1224_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1226_run (by decide +kernel)

def box27686_15_gram1224 : Tree 12 := .split 17 0x637276536372534121737653637254715371503140313270a07275a1537143717031 1 10 (125781897624851) box27686_15_gram1225 box27686_15_gram1226
private theorem box27686_15_gram1224_checked : box27686_15_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1218_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1224_run box27686_15_gram1224_left_eq box27686_15_gram1224_right_eq box27686_15_gram1225_checked box27686_15_gram1226_checked

def box27686_15_gram1218 : Tree 12 := .split 1 0x9230 1 7 (-56386349537031) box27686_15_gram1219 box27686_15_gram1224
theorem box27686_15_gram1218_checked : box27686_15_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1217_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1218_run box27686_15_gram1218_left_eq box27686_15_gram1218_right_eq box27686_15_gram1219_checked box27686_15_gram1224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
