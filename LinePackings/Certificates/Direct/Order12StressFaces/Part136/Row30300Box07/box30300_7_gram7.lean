module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_7_gram7_run : box30300_7_gram6_left.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram6_left :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram6_left

private def box30300_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram6_left 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box30300_7_gram7_left : Option (Grid 12) := box30300_7_gram7_leftRows.map Grid.ofRows
private theorem box30300_7_gram7_left_eq : splitChild? row30300Orientation.signs box30300_7_gram6_left 0 0 4 5 (90745389818228) false = box30300_7_gram7_left := by decide +kernel

private def box30300_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram6_left 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box30300_7_gram7_right : Option (Grid 12) := box30300_7_gram7_rightRows.map Grid.ofRows
private theorem box30300_7_gram7_right_eq : splitChild? row30300Orientation.signs box30300_7_gram6_left 0 0 4 5 (90745389818228) true = box30300_7_gram7_right := by decide +kernel

private def box30300_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram7_left.bind (run row30300Orientation.signs 4 0x96512194a2549154))).map Grid.toRows)
private def box30300_7_gram8_run0 : Option (Grid 12) := box30300_7_gram8_run0Rows.map Grid.ofRows
private theorem box30300_7_gram8_run0_eq : (box30300_7_gram7_left.bind (run row30300Orientation.signs 4 0x96512194a2549154)) = box30300_7_gram8_run0 := by decide +kernel

private theorem box30300_7_gram8_run : box30300_7_gram7_left.bind (run row30300Orientation.signs 4 0x96512194a2549154) = box30300_7_gram8_run0 :=
  box30300_7_gram8_run0_eq

private def box30300_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram8_run0 0 0 5 6 (42351822793260) false).map Grid.toRows)
private def box30300_7_gram8_left : Option (Grid 12) := box30300_7_gram8_leftRows.map Grid.ofRows
private theorem box30300_7_gram8_left_eq : splitChild? row30300Orientation.signs box30300_7_gram8_run0 0 0 5 6 (42351822793260) false = box30300_7_gram8_left := by decide +kernel

private def box30300_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram8_run0 0 0 5 6 (42351822793260) true).map Grid.toRows)
private def box30300_7_gram8_right : Option (Grid 12) := box30300_7_gram8_rightRows.map Grid.ofRows
private theorem box30300_7_gram8_right_eq : splitChild? row30300Orientation.signs box30300_7_gram8_run0 0 0 5 6 (42351822793260) true = box30300_7_gram8_right := by decide +kernel

private def box30300_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram8_left.bind (run row30300Orientation.signs 32 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051321092a5a36531652194a9545062805250426032ba61536140513210b19893864286a2658265a1658165316521656194a96498648564a654965453625062a652))).map Grid.toRows)
private def box30300_7_gram9_run0 : Option (Grid 12) := box30300_7_gram9_run0Rows.map Grid.ofRows
private theorem box30300_7_gram9_run0_eq : (box30300_7_gram8_left.bind (run row30300Orientation.signs 32 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051321092a5a36531652194a9545062805250426032ba61536140513210b19893864286a2658265a1658165316521656194a96498648564a654965453625062a652)) = box30300_7_gram9_run0 := by decide +kernel

private def box30300_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram9_run0.bind (run row30300Orientation.signs 32 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051))).map Grid.toRows)
private def box30300_7_gram9_run32 : Option (Grid 12) := box30300_7_gram9_run32Rows.map Grid.ofRows
private theorem box30300_7_gram9_run32_eq : (box30300_7_gram9_run0.bind (run row30300Orientation.signs 32 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051)) = box30300_7_gram9_run32 := by decide +kernel

private def box30300_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram9_run32.bind (run row30300Orientation.signs 29 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b563506250426032))).map Grid.toRows)
private def box30300_7_gram9_run64 : Option (Grid 12) := box30300_7_gram9_run64Rows.map Grid.ofRows
private theorem box30300_7_gram9_run64_eq : (box30300_7_gram9_run32.bind (run row30300Orientation.signs 29 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b563506250426032)) = box30300_7_gram9_run64 := by decide +kernel

private theorem box30300_7_gram9_run : box30300_7_gram8_left.bind (run row30300Orientation.signs 93 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051321092a5a36531652194a9545062805250426032ba61536140513210b19893864286a2658265a1658165316521656194a96498648564a654965453625062a652) = box30300_7_gram9_run64 :=
  run_from_eq row30300Orientation.signs 32 61 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051321092a5a36531652194a9545062805250426032ba61536140513210b19893864286a2658265a1658165316521656194a96498648564a654965453625062a652 box30300_7_gram9_run0_eq (run_from_eq row30300Orientation.signs 32 29 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051 box30300_7_gram9_run32_eq (box30300_7_gram9_run64_eq))

def box30300_7_gram9 : Tree 12 := .close 93 0xb263b2303210b098b3a7ba9531656194a9649864215496b38093b563b0639342905131203210b3a793b64286ba9531652154b5635062504260325361829031203210b3a753a64286a36543652154ba619051405182904286b165b563506280526032536150619051829031203210b3a721546032506190516051321092a5a36531652194a9545062805250426032ba61536140513210b19893864286a2658265a1658165316521656194a96498648564a654965453625062a652
private theorem box30300_7_gram9_checked : box30300_7_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram9_run (by decide +kernel)

private def box30300_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram8_right.bind (run row30300Orientation.signs 18 0xb3a7a36553a6a365ba61536131a6a165a964a654b1985386a68581656194986485649654))).map Grid.toRows)
private def box30300_7_gram10_run0 : Option (Grid 12) := box30300_7_gram10_run0Rows.map Grid.ofRows
private theorem box30300_7_gram10_run0_eq : (box30300_7_gram8_right.bind (run row30300Orientation.signs 18 0xb3a7a36553a6a365ba61536131a6a165a964a654b1985386a68581656194986485649654)) = box30300_7_gram10_run0 := by decide +kernel

private theorem box30300_7_gram10_run : box30300_7_gram8_right.bind (run row30300Orientation.signs 18 0xb3a7a36553a6a365ba61536131a6a165a964a654b1985386a68581656194986485649654) = box30300_7_gram10_run0 :=
  box30300_7_gram10_run0_eq

private def box30300_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram10_run0 0 0 4 5 (79145591760653) false).map Grid.toRows)
private def box30300_7_gram10_left : Option (Grid 12) := box30300_7_gram10_leftRows.map Grid.ofRows
private theorem box30300_7_gram10_left_eq : splitChild? row30300Orientation.signs box30300_7_gram10_run0 0 0 4 5 (79145591760653) false = box30300_7_gram10_left := by decide +kernel

private def box30300_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram10_run0 0 0 4 5 (79145591760653) true).map Grid.toRows)
private def box30300_7_gram10_right : Option (Grid 12) := box30300_7_gram10_rightRows.map Grid.ofRows
private theorem box30300_7_gram10_right_eq : splitChild? row30300Orientation.signs box30300_7_gram10_run0 0 0 4 5 (79145591760653) true = box30300_7_gram10_right := by decide +kernel

private def box30300_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram10_left.bind (run row30300Orientation.signs 17 0xa3b7a365ba61b3615361312053a8b19881652165619498648564a654965491542154))).map Grid.toRows)
private def box30300_7_gram11_run0 : Option (Grid 12) := box30300_7_gram11_run0Rows.map Grid.ofRows
private theorem box30300_7_gram11_run0_eq : (box30300_7_gram10_left.bind (run row30300Orientation.signs 17 0xa3b7a365ba61b3615361312053a8b19881652165619498648564a654965491542154)) = box30300_7_gram11_run0 := by decide +kernel

private theorem box30300_7_gram11_run : box30300_7_gram10_left.bind (run row30300Orientation.signs 17 0xa3b7a365ba61b3615361312053a8b19881652165619498648564a654965491542154) = box30300_7_gram11_run0 :=
  box30300_7_gram11_run0_eq

def box30300_7_gram11 : Tree 12 := .close 17 0xa3b7a365ba61b3615361312053a8b19881652165619498648564a654965491542154
private theorem box30300_7_gram11_checked : box30300_7_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram11_run (by decide +kernel)

private def box30300_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram10_right.bind (run row30300Orientation.signs 32 0xb195b593b563b163934243b853a8a3b7b3a74365ba73ba61b361a361936153613120b498b198b4969386a1958165316521656194a96498648564a954965491542154))).map Grid.toRows)
private def box30300_7_gram12_run0 : Option (Grid 12) := box30300_7_gram12_run0Rows.map Grid.ofRows
private theorem box30300_7_gram12_run0_eq : (box30300_7_gram10_right.bind (run row30300Orientation.signs 32 0xb195b593b563b163934243b853a8a3b7b3a74365ba73ba61b361a361936153613120b498b198b4969386a1958165316521656194a96498648564a954965491542154)) = box30300_7_gram12_run0 := by decide +kernel

private def box30300_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram12_run0.bind (run row30300Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30300_7_gram12_run32 : Option (Grid 12) := box30300_7_gram12_run32Rows.map Grid.ofRows
private theorem box30300_7_gram12_run32_eq : (box30300_7_gram12_run0.bind (run row30300Orientation.signs 1 0xb195)) = box30300_7_gram12_run32 := by decide +kernel

private theorem box30300_7_gram12_run : box30300_7_gram10_right.bind (run row30300Orientation.signs 33 0xb195b593b563b163934243b853a8a3b7b3a74365ba73ba61b361a361936153613120b498b198b4969386a1958165316521656194a96498648564a954965491542154) = box30300_7_gram12_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0xb195b593b563b163934243b853a8a3b7b3a74365ba73ba61b361a361936153613120b498b198b4969386a1958165316521656194a96498648564a954965491542154 box30300_7_gram12_run0_eq (box30300_7_gram12_run32_eq)

def box30300_7_gram12 : Tree 12 := .close 33 0xb195b593b563b163934243b853a8a3b7b3a74365ba73ba61b361a361936153613120b498b198b4969386a1958165316521656194a96498648564a954965491542154
private theorem box30300_7_gram12_checked : box30300_7_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram12_run (by decide +kernel)

def box30300_7_gram10 : Tree 12 := .split 18 0xb3a7a36553a6a365ba61536131a6a165a964a654b1985386a68581656194986485649654 4 5 (79145591760653) box30300_7_gram11 box30300_7_gram12
private theorem box30300_7_gram10_checked : box30300_7_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram10_run box30300_7_gram10_left_eq box30300_7_gram10_right_eq box30300_7_gram11_checked box30300_7_gram12_checked

def box30300_7_gram8 : Tree 12 := .split 4 0x96512194a2549154 5 6 (42351822793260) box30300_7_gram9 box30300_7_gram10
private theorem box30300_7_gram8_checked : box30300_7_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram8_run box30300_7_gram8_left_eq box30300_7_gram8_right_eq box30300_7_gram9_checked box30300_7_gram10_checked

private def box30300_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram7_right.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_7_gram13_run0 : Option (Grid 12) := box30300_7_gram13_run0Rows.map Grid.ofRows
private theorem box30300_7_gram13_run0_eq : (box30300_7_gram7_right.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_7_gram13_run0 := by decide +kernel

private theorem box30300_7_gram13_run : box30300_7_gram7_right.bind (run row30300Orientation.signs 2 0x21949154) = box30300_7_gram13_run0 :=
  box30300_7_gram13_run0_eq

private def box30300_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram13_run0 0 0 5 6 (42351822793260) false).map Grid.toRows)
private def box30300_7_gram13_left : Option (Grid 12) := box30300_7_gram13_leftRows.map Grid.ofRows
private theorem box30300_7_gram13_left_eq : splitChild? row30300Orientation.signs box30300_7_gram13_run0 0 0 5 6 (42351822793260) false = box30300_7_gram13_left := by decide +kernel

private def box30300_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram13_run0 0 0 5 6 (42351822793260) true).map Grid.toRows)
private def box30300_7_gram13_right : Option (Grid 12) := box30300_7_gram13_rightRows.map Grid.ofRows
private theorem box30300_7_gram13_right_eq : splitChild? row30300Orientation.signs box30300_7_gram13_run0 0 0 5 6 (42351822793260) true = box30300_7_gram13_right := by decide +kernel

private def box30300_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram13_left.bind (run row30300Orientation.signs 32 0x3120428621546032905182903210428621548092506260325061905182903210b1984286316550626032536190518290215032103165536150619051b062506280526032506160513210a68582658165316521656194986485649654536250629651))).map Grid.toRows)
private def box30300_7_gram14_run0 : Option (Grid 12) := box30300_7_gram14_run0Rows.map Grid.ofRows
private theorem box30300_7_gram14_run0_eq : (box30300_7_gram13_left.bind (run row30300Orientation.signs 32 0x3120428621546032905182903210428621548092506260325061905182903210b1984286316550626032536190518290215032103165536150619051b062506280526032506160513210a68582658165316521656194986485649654536250629651)) = box30300_7_gram14_run0 := by decide +kernel

private def box30300_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram14_run0.bind (run row30300Orientation.signs 17 0x3120428621546032905182903210428621548092506260325061905182903210b198))).map Grid.toRows)
private def box30300_7_gram14_run32 : Option (Grid 12) := box30300_7_gram14_run32Rows.map Grid.ofRows
private theorem box30300_7_gram14_run32_eq : (box30300_7_gram14_run0.bind (run row30300Orientation.signs 17 0x3120428621546032905182903210428621548092506260325061905182903210b198)) = box30300_7_gram14_run32 := by decide +kernel

private theorem box30300_7_gram14_run : box30300_7_gram13_left.bind (run row30300Orientation.signs 49 0x3120428621546032905182903210428621548092506260325061905182903210b1984286316550626032536190518290215032103165536150619051b062506280526032506160513210a68582658165316521656194986485649654536250629651) = box30300_7_gram14_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x3120428621546032905182903210428621548092506260325061905182903210b1984286316550626032536190518290215032103165536150619051b062506280526032506160513210a68582658165316521656194986485649654536250629651 box30300_7_gram14_run0_eq (box30300_7_gram14_run32_eq)

private def box30300_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram14_run32 0 0 4 5 (102345187875803) false).map Grid.toRows)
private def box30300_7_gram14_left : Option (Grid 12) := box30300_7_gram14_leftRows.map Grid.ofRows
private theorem box30300_7_gram14_left_eq : splitChild? row30300Orientation.signs box30300_7_gram14_run32 0 0 4 5 (102345187875803) false = box30300_7_gram14_left := by decide +kernel

private def box30300_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram14_run32 0 0 4 5 (102345187875803) true).map Grid.toRows)
private def box30300_7_gram14_right : Option (Grid 12) := box30300_7_gram14_rightRows.map Grid.ofRows
private theorem box30300_7_gram14_right_eq : splitChild? row30300Orientation.signs box30300_7_gram14_run32 0 0 4 5 (102345187875803) true = box30300_7_gram14_right := by decide +kernel

private def box30300_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram14_left.bind (run row30300Orientation.signs 32 0xb5a4ba73b563b362a3613150b230632053203120321053a8b098a3b7b3a7b496a195a685b365a3656194a96498648564a9549654215480625062a94265326032ba615361506190516051213031203210b598b298b1984286a6858265a165316581946194986485649654a25492549154215450626032b5615061829053203210))).map Grid.toRows)
private def box30300_7_gram15_run0 : Option (Grid 12) := box30300_7_gram15_run0Rows.map Grid.ofRows
private theorem box30300_7_gram15_run0_eq : (box30300_7_gram14_left.bind (run row30300Orientation.signs 32 0xb5a4ba73b563b362a3613150b230632053203120321053a8b098a3b7b3a7b496a195a685b365a3656194a96498648564a9549654215480625062a94265326032ba615361506190516051213031203210b598b298b1984286a6858265a165316581946194986485649654a25492549154215450626032b5615061829053203210)) = box30300_7_gram15_run0 := by decide +kernel

private def box30300_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram15_run0.bind (run row30300Orientation.signs 32 0xb5a4ba73b563b362a3613150b230632053203120321053a8b098a3b7b3a7b496a195a685b365a3656194a96498648564a9549654215480625062a94265326032))).map Grid.toRows)
private def box30300_7_gram15_run32 : Option (Grid 12) := box30300_7_gram15_run32Rows.map Grid.ofRows
private theorem box30300_7_gram15_run32_eq : (box30300_7_gram15_run0.bind (run row30300Orientation.signs 32 0xb5a4ba73b563b362a3613150b230632053203120321053a8b098a3b7b3a7b496a195a685b365a3656194a96498648564a9549654215480625062a94265326032)) = box30300_7_gram15_run32 := by decide +kernel

private theorem box30300_7_gram15_run : box30300_7_gram14_left.bind (run row30300Orientation.signs 64 0xb5a4ba73b563b362a3613150b230632053203120321053a8b098a3b7b3a7b496a195a685b365a3656194a96498648564a9549654215480625062a94265326032ba615361506190516051213031203210b598b298b1984286a6858265a165316581946194986485649654a25492549154215450626032b5615061829053203210) = box30300_7_gram15_run32 :=
  run_from_eq row30300Orientation.signs 32 32 0xb5a4ba73b563b362a3613150b230632053203120321053a8b098a3b7b3a7b496a195a685b365a3656194a96498648564a9549654215480625062a94265326032ba615361506190516051213031203210b598b298b1984286a6858265a165316581946194986485649654a25492549154215450626032b5615061829053203210 box30300_7_gram15_run0_eq (box30300_7_gram15_run32_eq)

def box30300_7_gram15 : Tree 12 := .close 64 0xb5a4ba73b563b362a3613150b230632053203120321053a8b098a3b7b3a7b496a195a685b365a3656194a96498648564a9549654215480625062a94265326032ba615361506190516051213031203210b598b298b1984286a6858265a165316581946194986485649654a25492549154215450626032b5615061829053203210
private theorem box30300_7_gram15_checked : box30300_7_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram15_run (by decide +kernel)

private def box30300_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram14_right.bind (run row30300Orientation.signs 32 0xb3a7b3656532ba61b160b130632053203210b198b098b3a7b365a365a16580659054536150619051605140513120b598a685619498648564965491542154ba61b5615061))).map Grid.toRows)
private def box30300_7_gram16_run0 : Option (Grid 12) := box30300_7_gram16_run0Rows.map Grid.ofRows
private theorem box30300_7_gram16_run0_eq : (box30300_7_gram14_right.bind (run row30300Orientation.signs 32 0xb3a7b3656532ba61b160b130632053203210b198b098b3a7b365a365a16580659054536150619051605140513120b598a685619498648564965491542154ba61b5615061)) = box30300_7_gram16_run0 := by decide +kernel

private def box30300_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram16_run0.bind (run row30300Orientation.signs 2 0xb3a7b365))).map Grid.toRows)
private def box30300_7_gram16_run32 : Option (Grid 12) := box30300_7_gram16_run32Rows.map Grid.ofRows
private theorem box30300_7_gram16_run32_eq : (box30300_7_gram16_run0.bind (run row30300Orientation.signs 2 0xb3a7b365)) = box30300_7_gram16_run32 := by decide +kernel

private theorem box30300_7_gram16_run : box30300_7_gram14_right.bind (run row30300Orientation.signs 34 0xb3a7b3656532ba61b160b130632053203210b198b098b3a7b365a365a16580659054536150619051605140513120b598a685619498648564965491542154ba61b5615061) = box30300_7_gram16_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0xb3a7b3656532ba61b160b130632053203210b198b098b3a7b365a365a16580659054536150619051605140513120b598a685619498648564965491542154ba61b5615061 box30300_7_gram16_run0_eq (box30300_7_gram16_run32_eq)

def box30300_7_gram16 : Tree 12 := .close 34 0xb3a7b3656532ba61b160b130632053203210b198b098b3a7b365a365a16580659054536150619051605140513120b598a685619498648564965491542154ba61b5615061
private theorem box30300_7_gram16_checked : box30300_7_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram16_run (by decide +kernel)

def box30300_7_gram14 : Tree 12 := .split 49 0x3120428621546032905182903210428621548092506260325061905182903210b1984286316550626032536190518290215032103165536150619051b062506280526032506160513210a68582658165316521656194986485649654536250629651 4 5 (102345187875803) box30300_7_gram15 box30300_7_gram16
private theorem box30300_7_gram14_checked : box30300_7_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram14_run box30300_7_gram14_left_eq box30300_7_gram14_right_eq box30300_7_gram15_checked box30300_7_gram16_checked

private def box30300_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram13_right.bind (run row30300Orientation.signs 3 0xb5949651b465))).map Grid.toRows)
private def box30300_7_gram17_run0 : Option (Grid 12) := box30300_7_gram17_run0Rows.map Grid.ofRows
private theorem box30300_7_gram17_run0_eq : (box30300_7_gram13_right.bind (run row30300Orientation.signs 3 0xb5949651b465)) = box30300_7_gram17_run0 := by decide +kernel

private theorem box30300_7_gram17_run : box30300_7_gram13_right.bind (run row30300Orientation.signs 3 0xb5949651b465) = box30300_7_gram17_run0 :=
  box30300_7_gram17_run0_eq

private def box30300_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram17_run0 0 0 4 5 (102345187875803) false).map Grid.toRows)
private def box30300_7_gram17_left : Option (Grid 12) := box30300_7_gram17_leftRows.map Grid.ofRows
private theorem box30300_7_gram17_left_eq : splitChild? row30300Orientation.signs box30300_7_gram17_run0 0 0 4 5 (102345187875803) false = box30300_7_gram17_left := by decide +kernel

private def box30300_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram17_run0 0 0 4 5 (102345187875803) true).map Grid.toRows)
private def box30300_7_gram17_right : Option (Grid 12) := box30300_7_gram17_rightRows.map Grid.ofRows
private theorem box30300_7_gram17_right_eq : splitChild? row30300Orientation.signs box30300_7_gram17_run0 0 0 4 5 (102345187875803) true = box30300_7_gram17_right := by decide +kernel

private def box30300_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram17_left.bind (run row30300Orientation.signs 32 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba61905153a8b198a195a96481649254b054b06250626052a36153615061405150213120b598b49693865386a6858265426581652165619498648564a954965491542154))).map Grid.toRows)
private def box30300_7_gram18_run0 : Option (Grid 12) := box30300_7_gram18_run0Rows.map Grid.ofRows
private theorem box30300_7_gram18_run0_eq : (box30300_7_gram17_left.bind (run row30300Orientation.signs 32 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba61905153a8b198a195a96481649254b054b06250626052a36153615061405150213120b598b49693865386a6858265426581652165619498648564a954965491542154)) = box30300_7_gram18_run0 := by decide +kernel

private def box30300_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram18_run0.bind (run row30300Orientation.signs 32 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba619051))).map Grid.toRows)
private def box30300_7_gram18_run32 : Option (Grid 12) := box30300_7_gram18_run32Rows.map Grid.ofRows
private theorem box30300_7_gram18_run32_eq : (box30300_7_gram18_run0.bind (run row30300Orientation.signs 32 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba619051)) = box30300_7_gram18_run32 := by decide +kernel

private def box30300_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram18_run32.bind (run row30300Orientation.signs 8 0xb1a7719697a5a195b19496b375637163))).map Grid.toRows)
private def box30300_7_gram18_run64 : Option (Grid 12) := box30300_7_gram18_run64Rows.map Grid.ofRows
private theorem box30300_7_gram18_run64_eq : (box30300_7_gram18_run32.bind (run row30300Orientation.signs 8 0xb1a7719697a5a195b19496b375637163)) = box30300_7_gram18_run64 := by decide +kernel

private theorem box30300_7_gram18_run : box30300_7_gram17_left.bind (run row30300Orientation.signs 72 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba61905153a8b198a195a96481649254b054b06250626052a36153615061405150213120b598b49693865386a6858265426581652165619498648564a954965491542154) = box30300_7_gram18_run64 :=
  run_from_eq row30300Orientation.signs 32 40 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba61905153a8b198a195a96481649254b054b06250626052a36153615061405150213120b598b49693865386a6858265426581652165619498648564a954965491542154 box30300_7_gram18_run0_eq (run_from_eq row30300Orientation.signs 32 8 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba619051 box30300_7_gram18_run32_eq (box30300_7_gram18_run64_eq))

def box30300_7_gram18 : Tree 12 := .close 72 0xb1a7719697a5a195b19496b37563716376b163b1b4a1ba617130b198b3a793b691b6a9b5b49581b370b3ba73b563b163b3a7ba737163ba61a36193615361b098b3a7a195b3653165a9548092ba61905153a8b198a195a96481649254b054b06250626052a36153615061405150213120b598b49693865386a6858265426581652165619498648564a954965491542154
private theorem box30300_7_gram18_checked : box30300_7_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram18_run (by decide +kernel)

private def box30300_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram17_right.bind (run row30300Orientation.signs 13 0x53a8a36131202165b1942154a685619421948564a95496549154))).map Grid.toRows)
private def box30300_7_gram19_run0 : Option (Grid 12) := box30300_7_gram19_run0Rows.map Grid.ofRows
private theorem box30300_7_gram19_run0_eq : (box30300_7_gram17_right.bind (run row30300Orientation.signs 13 0x53a8a36131202165b1942154a685619421948564a95496549154)) = box30300_7_gram19_run0 := by decide +kernel

private theorem box30300_7_gram19_run : box30300_7_gram17_right.bind (run row30300Orientation.signs 13 0x53a8a36131202165b1942154a685619421948564a95496549154) = box30300_7_gram19_run0 :=
  box30300_7_gram19_run0_eq

private def box30300_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram19_run0 0 0 5 6 (52954433453500) false).map Grid.toRows)
private def box30300_7_gram19_left : Option (Grid 12) := box30300_7_gram19_leftRows.map Grid.ofRows
private theorem box30300_7_gram19_left_eq : splitChild? row30300Orientation.signs box30300_7_gram19_run0 0 0 5 6 (52954433453500) false = box30300_7_gram19_left := by decide +kernel

private def box30300_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram19_run0 0 0 5 6 (52954433453500) true).map Grid.toRows)
private def box30300_7_gram19_right : Option (Grid 12) := box30300_7_gram19_rightRows.map Grid.ofRows
private theorem box30300_7_gram19_right_eq : splitChild? row30300Orientation.signs box30300_7_gram19_run0 0 0 5 6 (52954433453500) true = box30300_7_gram19_right := by decide +kernel

private def box30300_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram19_left.bind (run row30300Orientation.signs 21 0xb3a7b365ba73ba61b361a3615361312053a8b598b3a7b196a6856385b165216561949864856496545361))).map Grid.toRows)
private def box30300_7_gram20_run0 : Option (Grid 12) := box30300_7_gram20_run0Rows.map Grid.ofRows
private theorem box30300_7_gram20_run0_eq : (box30300_7_gram19_left.bind (run row30300Orientation.signs 21 0xb3a7b365ba73ba61b361a3615361312053a8b598b3a7b196a6856385b165216561949864856496545361)) = box30300_7_gram20_run0 := by decide +kernel

private theorem box30300_7_gram20_run : box30300_7_gram19_left.bind (run row30300Orientation.signs 21 0xb3a7b365ba73ba61b361a3615361312053a8b598b3a7b196a6856385b165216561949864856496545361) = box30300_7_gram20_run0 :=
  box30300_7_gram20_run0_eq

def box30300_7_gram20 : Tree 12 := .close 21 0xb3a7b365ba73ba61b361a3615361312053a8b598b3a7b196a6856385b165216561949864856496545361
private theorem box30300_7_gram20_checked : box30300_7_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram20_run (by decide +kernel)

private def box30300_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram19_right.bind (run row30300Orientation.signs 28 0xa253536263a1321053a8a3b7a195b365a2653165a954ba61a9615361312053a8b598a195a6856385b1652165a96498648564a65496545361))).map Grid.toRows)
private def box30300_7_gram21_run0 : Option (Grid 12) := box30300_7_gram21_run0Rows.map Grid.ofRows
private theorem box30300_7_gram21_run0_eq : (box30300_7_gram19_right.bind (run row30300Orientation.signs 28 0xa253536263a1321053a8a3b7a195b365a2653165a954ba61a9615361312053a8b598a195a6856385b1652165a96498648564a65496545361)) = box30300_7_gram21_run0 := by decide +kernel

private theorem box30300_7_gram21_run : box30300_7_gram19_right.bind (run row30300Orientation.signs 28 0xa253536263a1321053a8a3b7a195b365a2653165a954ba61a9615361312053a8b598a195a6856385b1652165a96498648564a65496545361) = box30300_7_gram21_run0 :=
  box30300_7_gram21_run0_eq

def box30300_7_gram21 : Tree 12 := .close 28 0xa253536263a1321053a8a3b7a195b365a2653165a954ba61a9615361312053a8b598a195a6856385b1652165a96498648564a65496545361
private theorem box30300_7_gram21_checked : box30300_7_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram21_run (by decide +kernel)

def box30300_7_gram19 : Tree 12 := .split 13 0x53a8a36131202165b1942154a685619421948564a95496549154 5 6 (52954433453500) box30300_7_gram20 box30300_7_gram21
private theorem box30300_7_gram19_checked : box30300_7_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram19_run box30300_7_gram19_left_eq box30300_7_gram19_right_eq box30300_7_gram20_checked box30300_7_gram21_checked

def box30300_7_gram17 : Tree 12 := .split 3 0xb5949651b465 4 5 (102345187875803) box30300_7_gram18 box30300_7_gram19
private theorem box30300_7_gram17_checked : box30300_7_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram17_run box30300_7_gram17_left_eq box30300_7_gram17_right_eq box30300_7_gram18_checked box30300_7_gram19_checked

def box30300_7_gram13 : Tree 12 := .split 2 0x21949154 5 6 (42351822793260) box30300_7_gram14 box30300_7_gram17
private theorem box30300_7_gram13_checked : box30300_7_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram13_run box30300_7_gram13_left_eq box30300_7_gram13_right_eq box30300_7_gram14_checked box30300_7_gram17_checked

def box30300_7_gram7 : Tree 12 := .split 0 0x0 4 5 (90745389818228) box30300_7_gram8 box30300_7_gram13
theorem box30300_7_gram7_checked : box30300_7_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram7_run box30300_7_gram7_left_eq box30300_7_gram7_right_eq box30300_7_gram8_checked box30300_7_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
