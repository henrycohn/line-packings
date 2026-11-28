module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

/-! # Gram checks for row 30300 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_8_gram9_run : box30300_8_gram8_left.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram8_left :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram8_left

private def box30300_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram8_left 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box30300_8_gram9_left : Option (Grid 12) := box30300_8_gram9_leftRows.map Grid.ofRows
private theorem box30300_8_gram9_left_eq : splitChild? row30300Orientation.signs box30300_8_gram8_left 0 0 4 5 (91561698861648) false = box30300_8_gram9_left := by decide +kernel

private def box30300_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram8_left 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box30300_8_gram9_right : Option (Grid 12) := box30300_8_gram9_rightRows.map Grid.ofRows
private theorem box30300_8_gram9_right_eq : splitChild? row30300Orientation.signs box30300_8_gram8_left 0 0 4 5 (91561698861648) true = box30300_8_gram9_right := by decide +kernel

private def box30300_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram9_left.bind (run row30300Orientation.signs 4 0x96512194a2549154))).map Grid.toRows)
private def box30300_8_gram10_run0 : Option (Grid 12) := box30300_8_gram10_run0Rows.map Grid.ofRows
private theorem box30300_8_gram10_run0_eq : (box30300_8_gram9_left.bind (run row30300Orientation.signs 4 0x96512194a2549154)) = box30300_8_gram10_run0 := by decide +kernel

private theorem box30300_8_gram10_run : box30300_8_gram9_left.bind (run row30300Orientation.signs 4 0x96512194a2549154) = box30300_8_gram10_run0 :=
  box30300_8_gram10_run0_eq

private def box30300_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram10_run0 0 0 5 6 (43207166452687) false).map Grid.toRows)
private def box30300_8_gram10_left : Option (Grid 12) := box30300_8_gram10_leftRows.map Grid.ofRows
private theorem box30300_8_gram10_left_eq : splitChild? row30300Orientation.signs box30300_8_gram10_run0 0 0 5 6 (43207166452687) false = box30300_8_gram10_left := by decide +kernel

private def box30300_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram10_run0 0 0 5 6 (43207166452687) true).map Grid.toRows)
private def box30300_8_gram10_right : Option (Grid 12) := box30300_8_gram10_rightRows.map Grid.ofRows
private theorem box30300_8_gram10_right_eq : splitChild? row30300Orientation.signs box30300_8_gram10_run0 0 0 5 6 (43207166452687) true = box30300_8_gram10_right := by decide +kernel

private def box30300_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram10_left.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a36543653165215450625042603253619051405182903120321042862154506250426032905140518290321042862194506190518290428650626032506190518290321031658052504253619051405150626032ba613210b1988265a165816531652165619498648564a65496545362a652))).map Grid.toRows)
private def box30300_8_gram11_run0 : Option (Grid 12) := box30300_8_gram11_run0Rows.map Grid.ofRows
private theorem box30300_8_gram11_run0_eq : (box30300_8_gram10_left.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a36543653165215450625042603253619051405182903120321042862154506250426032905140518290321042862194506190518290428650626032506190518290321031658052504253619051405150626032ba613210b1988265a165816531652165619498648564a65496545362a652)) = box30300_8_gram11_run0 := by decide +kernel

private def box30300_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram11_run0.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a365436531652154506250426032536190514051829031203210428621545062504260329051405182903210428621945061))).map Grid.toRows)
private def box30300_8_gram11_run32 : Option (Grid 12) := box30300_8_gram11_run32Rows.map Grid.ofRows
private theorem box30300_8_gram11_run32_eq : (box30300_8_gram11_run0.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a365436531652154506250426032536190514051829031203210428621545062504260329051405182903210428621945061)) = box30300_8_gram11_run32 := by decide +kernel

private def box30300_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram11_run32.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051))).map Grid.toRows)
private def box30300_8_gram11_run64 : Option (Grid 12) := box30300_8_gram11_run64Rows.map Grid.ofRows
private theorem box30300_8_gram11_run64_eq : (box30300_8_gram11_run32.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051)) = box30300_8_gram11_run64 := by decide +kernel

private def box30300_8_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram11_run64.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba615361905140518290))).map Grid.toRows)
private def box30300_8_gram11_run96 : Option (Grid 12) := box30300_8_gram11_run96Rows.map Grid.ofRows
private theorem box30300_8_gram11_run96_eq : (box30300_8_gram11_run64.bind (run row30300Orientation.signs 32 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba615361905140518290)) = box30300_8_gram11_run96 := by decide +kernel

private def box30300_8_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram11_run96.bind (run row30300Orientation.signs 11 0xb3a742862154ba73ba618290b3203120b098b3a74286))).map Grid.toRows)
private def box30300_8_gram11_run128 : Option (Grid 12) := box30300_8_gram11_run128Rows.map Grid.ofRows
private theorem box30300_8_gram11_run128_eq : (box30300_8_gram11_run96.bind (run row30300Orientation.signs 11 0xb3a742862154ba73ba618290b3203120b098b3a74286)) = box30300_8_gram11_run128 := by decide +kernel

private theorem box30300_8_gram11_run : box30300_8_gram10_left.bind (run row30300Orientation.signs 139 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a36543653165215450625042603253619051405182903120321042862154506250426032905140518290321042862194506190518290428650626032506190518290321031658052504253619051405150626032ba613210b1988265a165816531652165619498648564a65496545362a652) = box30300_8_gram11_run128 :=
  run_from_eq row30300Orientation.signs 32 107 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a36543653165215450625042603253619051405182903120321042862154506250426032905140518290321042862194506190518290428650626032506190518290321031658052504253619051405150626032ba613210b1988265a165816531652165619498648564a65496545362a652 box30300_8_gram11_run0_eq (run_from_eq row30300Orientation.signs 32 75 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a365436531652154506250426032536190514051829031203210428621545062504260329051405182903210428621945061 box30300_8_gram11_run32_eq (run_from_eq row30300Orientation.signs 32 43 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051 box30300_8_gram11_run64_eq (run_from_eq row30300Orientation.signs 32 11 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba615361905140518290 box30300_8_gram11_run96_eq (box30300_8_gram11_run128_eq))))

private def box30300_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram11_run128 0 0 4 5 (80006588117722) false).map Grid.toRows)
private def box30300_8_gram11_left : Option (Grid 12) := box30300_8_gram11_leftRows.map Grid.ofRows
private theorem box30300_8_gram11_left_eq : splitChild? row30300Orientation.signs box30300_8_gram11_run128 0 0 4 5 (80006588117722) false = box30300_8_gram11_left := by decide +kernel

private def box30300_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram11_run128 0 0 4 5 (80006588117722) true).map Grid.toRows)
private def box30300_8_gram11_right : Option (Grid 12) := box30300_8_gram11_rightRows.map Grid.ofRows
private theorem box30300_8_gram11_right_eq : splitChild? row30300Orientation.signs box30300_8_gram11_run128 0 0 4 5 (80006588117722) true = box30300_8_gram11_right := by decide +kernel

private def box30300_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram11_left.bind (run row30300Orientation.signs 8 0x9165659461949654915496b393423210))).map Grid.toRows)
private def box30300_8_gram12_run0 : Option (Grid 12) := box30300_8_gram12_run0Rows.map Grid.ofRows
private theorem box30300_8_gram12_run0_eq : (box30300_8_gram11_left.bind (run row30300Orientation.signs 8 0x9165659461949654915496b393423210)) = box30300_8_gram12_run0 := by decide +kernel

private theorem box30300_8_gram12_run : box30300_8_gram11_left.bind (run row30300Orientation.signs 8 0x9165659461949654915496b393423210) = box30300_8_gram12_run0 :=
  box30300_8_gram12_run0_eq

def box30300_8_gram12 : Tree 12 := .close 8 0x9165659461949654915496b393423210
private theorem box30300_8_gram12_checked : box30300_8_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram12_run (by decide +kernel)

private def box30300_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram11_right.bind (run row30300Orientation.signs 8 0x9165659461949654915496b393423210))).map Grid.toRows)
private def box30300_8_gram13_run0 : Option (Grid 12) := box30300_8_gram13_run0Rows.map Grid.ofRows
private theorem box30300_8_gram13_run0_eq : (box30300_8_gram11_right.bind (run row30300Orientation.signs 8 0x9165659461949654915496b393423210)) = box30300_8_gram13_run0 := by decide +kernel

private theorem box30300_8_gram13_run : box30300_8_gram11_right.bind (run row30300Orientation.signs 8 0x9165659461949654915496b393423210) = box30300_8_gram13_run0 :=
  box30300_8_gram13_run0_eq

def box30300_8_gram13 : Tree 12 := .close 8 0x9165659461949654915496b393423210
private theorem box30300_8_gram13_checked : box30300_8_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram13_run (by decide +kernel)

def box30300_8_gram11 : Tree 12 := .split 139 0xb3a742862154ba73ba618290b3203120b098b3a74286a36521548093b263b1639342ba61536190518290b32031203210b098b3a793b64286b16521548093b563b263b0635062934250426032ba61536190514051829031203210b3a742868265b16521548093b56385625062934250426032ba6153619051405182903120321093b64286b1652154b563506280525042603253619051405182903120321093b8b3a74286a36543653165215450625042603253619051405182903120321042862154506250426032905140518290321042862194506190518290428650626032506190518290321031658052504253619051405150626032ba613210b1988265a165816531652165619498648564a65496545362a652 4 5 (80006588117722) box30300_8_gram12 box30300_8_gram13
private theorem box30300_8_gram11_checked : box30300_8_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram11_run box30300_8_gram11_left_eq box30300_8_gram11_right_eq box30300_8_gram12_checked box30300_8_gram13_checked

private def box30300_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram10_right.bind (run row30300Orientation.signs 8 0xa964a654a3615386a685619485649654))).map Grid.toRows)
private def box30300_8_gram14_run0 : Option (Grid 12) := box30300_8_gram14_run0Rows.map Grid.ofRows
private theorem box30300_8_gram14_run0_eq : (box30300_8_gram10_right.bind (run row30300Orientation.signs 8 0xa964a654a3615386a685619485649654)) = box30300_8_gram14_run0 := by decide +kernel

private theorem box30300_8_gram14_run : box30300_8_gram10_right.bind (run row30300Orientation.signs 8 0xa964a654a3615386a685619485649654) = box30300_8_gram14_run0 :=
  box30300_8_gram14_run0_eq

private def box30300_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram14_run0 0 0 4 5 (80006588117722) false).map Grid.toRows)
private def box30300_8_gram14_left : Option (Grid 12) := box30300_8_gram14_leftRows.map Grid.ofRows
private theorem box30300_8_gram14_left_eq : splitChild? row30300Orientation.signs box30300_8_gram14_run0 0 0 4 5 (80006588117722) false = box30300_8_gram14_left := by decide +kernel

private def box30300_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram14_run0 0 0 4 5 (80006588117722) true).map Grid.toRows)
private def box30300_8_gram14_right : Option (Grid 12) := box30300_8_gram14_rightRows.map Grid.ofRows
private theorem box30300_8_gram14_right_eq : splitChild? row30300Orientation.signs box30300_8_gram14_run0 0 0 4 5 (80006588117722) true = box30300_8_gram14_right := by decide +kernel

private def box30300_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram14_left.bind (run row30300Orientation.signs 21 0xa6535361a63153a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a654965491542154))).map Grid.toRows)
private def box30300_8_gram15_run0 : Option (Grid 12) := box30300_8_gram15_run0Rows.map Grid.ofRows
private theorem box30300_8_gram15_run0_eq : (box30300_8_gram14_left.bind (run row30300Orientation.signs 21 0xa6535361a63153a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a654965491542154)) = box30300_8_gram15_run0 := by decide +kernel

private theorem box30300_8_gram15_run : box30300_8_gram14_left.bind (run row30300Orientation.signs 21 0xa6535361a63153a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a654965491542154) = box30300_8_gram15_run0 :=
  box30300_8_gram15_run0_eq

def box30300_8_gram15 : Tree 12 := .close 21 0xa6535361a63153a8a3b7ba61b361a3613120b19831a6a16581652165619498648564a654965491542154
private theorem box30300_8_gram15_checked : box30300_8_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram15_run (by decide +kernel)

private def box30300_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram14_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba95b56363b1b361536153a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7316581648154ba61a3615361312053a8b198a19521656194a96498648564a9549654915481542154))).map Grid.toRows)
private def box30300_8_gram16_run0 : Option (Grid 12) := box30300_8_gram16_run0Rows.map Grid.ofRows
private theorem box30300_8_gram16_run0_eq : (box30300_8_gram14_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba95b56363b1b361536153a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7316581648154ba61a3615361312053a8b198a19521656194a96498648564a9549654915481542154)) = box30300_8_gram16_run0 := by decide +kernel

private def box30300_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram16_run0.bind (run row30300Orientation.signs 7 0x53a8a3b7ba95b56363b1b3615361))).map Grid.toRows)
private def box30300_8_gram16_run32 : Option (Grid 12) := box30300_8_gram16_run32Rows.map Grid.ofRows
private theorem box30300_8_gram16_run32_eq : (box30300_8_gram16_run0.bind (run row30300Orientation.signs 7 0x53a8a3b7ba95b56363b1b3615361)) = box30300_8_gram16_run32 := by decide +kernel

private theorem box30300_8_gram16_run : box30300_8_gram14_right.bind (run row30300Orientation.signs 39 0x53a8a3b7ba95b56363b1b361536153a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7316581648154ba61a3615361312053a8b198a19521656194a96498648564a9549654915481542154) = box30300_8_gram16_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x53a8a3b7ba95b56363b1b361536153a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7316581648154ba61a3615361312053a8b198a19521656194a96498648564a9549654915481542154 box30300_8_gram16_run0_eq (box30300_8_gram16_run32_eq)

def box30300_8_gram16 : Tree 12 := .close 39 0x53a8a3b7ba95b56363b1b361536153a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7316581648154ba61a3615361312053a8b198a19521656194a96498648564a9549654915481542154
private theorem box30300_8_gram16_checked : box30300_8_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram16_run (by decide +kernel)

def box30300_8_gram14 : Tree 12 := .split 8 0xa964a654a3615386a685619485649654 4 5 (80006588117722) box30300_8_gram15 box30300_8_gram16
private theorem box30300_8_gram14_checked : box30300_8_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram14_run box30300_8_gram14_left_eq box30300_8_gram14_right_eq box30300_8_gram15_checked box30300_8_gram16_checked

def box30300_8_gram10 : Tree 12 := .split 4 0x96512194a2549154 5 6 (43207166452687) box30300_8_gram11 box30300_8_gram14
private theorem box30300_8_gram10_checked : box30300_8_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram10_run box30300_8_gram10_left_eq box30300_8_gram10_right_eq box30300_8_gram11_checked box30300_8_gram14_checked

private def box30300_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram9_right.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_8_gram17_run0 : Option (Grid 12) := box30300_8_gram17_run0Rows.map Grid.ofRows
private theorem box30300_8_gram17_run0_eq : (box30300_8_gram9_right.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_8_gram17_run0 := by decide +kernel

private theorem box30300_8_gram17_run : box30300_8_gram9_right.bind (run row30300Orientation.signs 2 0x21949154) = box30300_8_gram17_run0 :=
  box30300_8_gram17_run0_eq

private def box30300_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram17_run0 0 0 5 6 (43207166452687) false).map Grid.toRows)
private def box30300_8_gram17_left : Option (Grid 12) := box30300_8_gram17_leftRows.map Grid.ofRows
private theorem box30300_8_gram17_left_eq : splitChild? row30300Orientation.signs box30300_8_gram17_run0 0 0 5 6 (43207166452687) false = box30300_8_gram17_left := by decide +kernel

private def box30300_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram17_run0 0 0 5 6 (43207166452687) true).map Grid.toRows)
private def box30300_8_gram17_right : Option (Grid 12) := box30300_8_gram17_rightRows.map Grid.ofRows
private theorem box30300_8_gram17_right_eq : splitChild? row30300Orientation.signs box30300_8_gram17_run0 0 0 5 6 (43207166452687) true = box30300_8_gram17_right := by decide +kernel

private def box30300_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram17_left.bind (run row30300Orientation.signs 26 0x3120b198215460323210428631658290905121505062536150616051603232108265816531652165619485649654536250629651))).map Grid.toRows)
private def box30300_8_gram18_run0 : Option (Grid 12) := box30300_8_gram18_run0Rows.map Grid.ofRows
private theorem box30300_8_gram18_run0_eq : (box30300_8_gram17_left.bind (run row30300Orientation.signs 26 0x3120b198215460323210428631658290905121505062536150616051603232108265816531652165619485649654536250629651)) = box30300_8_gram18_run0 := by decide +kernel

private theorem box30300_8_gram18_run : box30300_8_gram17_left.bind (run row30300Orientation.signs 26 0x3120b198215460323210428631658290905121505062536150616051603232108265816531652165619485649654536250629651) = box30300_8_gram18_run0 :=
  box30300_8_gram18_run0_eq

private def box30300_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram18_run0 0 0 4 5 (103116809605574) false).map Grid.toRows)
private def box30300_8_gram18_left : Option (Grid 12) := box30300_8_gram18_leftRows.map Grid.ofRows
private theorem box30300_8_gram18_left_eq : splitChild? row30300Orientation.signs box30300_8_gram18_run0 0 0 4 5 (103116809605574) false = box30300_8_gram18_left := by decide +kernel

private def box30300_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram18_run0 0 0 4 5 (103116809605574) true).map Grid.toRows)
private def box30300_8_gram18_right : Option (Grid 12) := box30300_8_gram18_rightRows.map Grid.ofRows
private theorem box30300_8_gram18_right_eq : splitChild? row30300Orientation.signs box30300_8_gram18_run0 0 0 4 5 (103116809605574) true = box30300_8_gram18_right := by decide +kernel

private def box30300_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram18_left.bind (run row30300Orientation.signs 32 0xb3a7ba95b365a954ba73b563b361a980632053203210b598b3a7a365a0528052ba6153615061905160513120b198a6858265a06581946194986485649654a2549154215450626032b5613210))).map Grid.toRows)
private def box30300_8_gram19_run0 : Option (Grid 12) := box30300_8_gram19_run0Rows.map Grid.ofRows
private theorem box30300_8_gram19_run0_eq : (box30300_8_gram18_left.bind (run row30300Orientation.signs 32 0xb3a7ba95b365a954ba73b563b361a980632053203210b598b3a7a365a0528052ba6153615061905160513120b198a6858265a06581946194986485649654a2549154215450626032b5613210)) = box30300_8_gram19_run0 := by decide +kernel

private def box30300_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram19_run0.bind (run row30300Orientation.signs 6 0xb3a7ba95b365a954ba73b563))).map Grid.toRows)
private def box30300_8_gram19_run32 : Option (Grid 12) := box30300_8_gram19_run32Rows.map Grid.ofRows
private theorem box30300_8_gram19_run32_eq : (box30300_8_gram19_run0.bind (run row30300Orientation.signs 6 0xb3a7ba95b365a954ba73b563)) = box30300_8_gram19_run32 := by decide +kernel

private theorem box30300_8_gram19_run : box30300_8_gram18_left.bind (run row30300Orientation.signs 38 0xb3a7ba95b365a954ba73b563b361a980632053203210b598b3a7a365a0528052ba6153615061905160513120b198a6858265a06581946194986485649654a2549154215450626032b5613210) = box30300_8_gram19_run32 :=
  run_from_eq row30300Orientation.signs 32 6 0xb3a7ba95b365a954ba73b563b361a980632053203210b598b3a7a365a0528052ba6153615061905160513120b198a6858265a06581946194986485649654a2549154215450626032b5613210 box30300_8_gram19_run0_eq (box30300_8_gram19_run32_eq)

def box30300_8_gram19 : Tree 12 := .close 38 0xb3a7ba95b365a954ba73b563b361a980632053203210b598b3a7a365a0528052ba6153615061905160513120b198a6858265a06581946194986485649654a2549154215450626032b5613210
private theorem box30300_8_gram19_checked : box30300_8_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram19_run (by decide +kernel)

private def box30300_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram18_right.bind (run row30300Orientation.signs 32 0xb3a7b365a365ba736532ba61b361a361b1603160632053203210b198b098b3a7a195a3658065a964905450626032b0615061905160514051532031203210b598a685819461949864856496549154215450626032b56150613210))).map Grid.toRows)
private def box30300_8_gram20_run0 : Option (Grid 12) := box30300_8_gram20_run0Rows.map Grid.ofRows
private theorem box30300_8_gram20_run0_eq : (box30300_8_gram18_right.bind (run row30300Orientation.signs 32 0xb3a7b365a365ba736532ba61b361a361b1603160632053203210b198b098b3a7a195a3658065a964905450626032b0615061905160514051532031203210b598a685819461949864856496549154215450626032b56150613210)) = box30300_8_gram20_run0 := by decide +kernel

private def box30300_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram20_run0.bind (run row30300Orientation.signs 13 0xb3a7b365a365ba736532ba61b361a361b1603160632053203210))).map Grid.toRows)
private def box30300_8_gram20_run32 : Option (Grid 12) := box30300_8_gram20_run32Rows.map Grid.ofRows
private theorem box30300_8_gram20_run32_eq : (box30300_8_gram20_run0.bind (run row30300Orientation.signs 13 0xb3a7b365a365ba736532ba61b361a361b1603160632053203210)) = box30300_8_gram20_run32 := by decide +kernel

private theorem box30300_8_gram20_run : box30300_8_gram18_right.bind (run row30300Orientation.signs 45 0xb3a7b365a365ba736532ba61b361a361b1603160632053203210b198b098b3a7a195a3658065a964905450626032b0615061905160514051532031203210b598a685819461949864856496549154215450626032b56150613210) = box30300_8_gram20_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0xb3a7b365a365ba736532ba61b361a361b1603160632053203210b198b098b3a7a195a3658065a964905450626032b0615061905160514051532031203210b598a685819461949864856496549154215450626032b56150613210 box30300_8_gram20_run0_eq (box30300_8_gram20_run32_eq)

def box30300_8_gram20 : Tree 12 := .close 45 0xb3a7b365a365ba736532ba61b361a361b1603160632053203210b198b098b3a7a195a3658065a964905450626032b0615061905160514051532031203210b598a685819461949864856496549154215450626032b56150613210
private theorem box30300_8_gram20_checked : box30300_8_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram20_run (by decide +kernel)

def box30300_8_gram18 : Tree 12 := .split 26 0x3120b198215460323210428631658290905121505062536150616051603232108265816531652165619485649654536250629651 4 5 (103116809605574) box30300_8_gram19 box30300_8_gram20
private theorem box30300_8_gram18_checked : box30300_8_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram18_run box30300_8_gram18_left_eq box30300_8_gram18_right_eq box30300_8_gram19_checked box30300_8_gram20_checked

private def box30300_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram17_right.bind (run row30300Orientation.signs 2 0xb5619651))).map Grid.toRows)
private def box30300_8_gram21_run0 : Option (Grid 12) := box30300_8_gram21_run0Rows.map Grid.ofRows
private theorem box30300_8_gram21_run0_eq : (box30300_8_gram17_right.bind (run row30300Orientation.signs 2 0xb5619651)) = box30300_8_gram21_run0 := by decide +kernel

private theorem box30300_8_gram21_run : box30300_8_gram17_right.bind (run row30300Orientation.signs 2 0xb5619651) = box30300_8_gram21_run0 :=
  box30300_8_gram21_run0_eq

private def box30300_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram21_run0 0 0 4 5 (103116809605574) false).map Grid.toRows)
private def box30300_8_gram21_left : Option (Grid 12) := box30300_8_gram21_leftRows.map Grid.ofRows
private theorem box30300_8_gram21_left_eq : splitChild? row30300Orientation.signs box30300_8_gram21_run0 0 0 4 5 (103116809605574) false = box30300_8_gram21_left := by decide +kernel

private def box30300_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram21_run0 0 0 4 5 (103116809605574) true).map Grid.toRows)
private def box30300_8_gram21_right : Option (Grid 12) := box30300_8_gram21_rightRows.map Grid.ofRows
private theorem box30300_8_gram21_right_eq : splitChild? row30300Orientation.signs box30300_8_gram21_run0 0 0 4 5 (103116809605574) true = box30300_8_gram21_right := by decide +kernel

private def box30300_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram21_left.bind (run row30300Orientation.signs 24 0xb3a7ba73b3a7ba61a361a195a95453a8a964b361a3613120b19831a6a685816521658194619421949864856496549154))).map Grid.toRows)
private def box30300_8_gram22_run0 : Option (Grid 12) := box30300_8_gram22_run0Rows.map Grid.ofRows
private theorem box30300_8_gram22_run0_eq : (box30300_8_gram21_left.bind (run row30300Orientation.signs 24 0xb3a7ba73b3a7ba61a361a195a95453a8a964b361a3613120b19831a6a685816521658194619421949864856496549154)) = box30300_8_gram22_run0 := by decide +kernel

private theorem box30300_8_gram22_run : box30300_8_gram21_left.bind (run row30300Orientation.signs 24 0xb3a7ba73b3a7ba61a361a195a95453a8a964b361a3613120b19831a6a685816521658194619421949864856496549154) = box30300_8_gram22_run0 :=
  box30300_8_gram22_run0_eq

private def box30300_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram22_run0 0 0 5 6 (53695232479984) false).map Grid.toRows)
private def box30300_8_gram22_left : Option (Grid 12) := box30300_8_gram22_leftRows.map Grid.ofRows
private theorem box30300_8_gram22_left_eq : splitChild? row30300Orientation.signs box30300_8_gram22_run0 0 0 5 6 (53695232479984) false = box30300_8_gram22_left := by decide +kernel

private def box30300_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram22_run0 0 0 5 6 (53695232479984) true).map Grid.toRows)
private def box30300_8_gram22_right : Option (Grid 12) := box30300_8_gram22_rightRows.map Grid.ofRows
private theorem box30300_8_gram22_right_eq : splitChild? row30300Orientation.signs box30300_8_gram22_run0 0 0 5 6 (53695232479984) true = box30300_8_gram22_right := by decide +kernel

private def box30300_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram22_left.bind (run row30300Orientation.signs 14 0xb3a7ba73ba61b361a3613120b198a685816531652165986485649654))).map Grid.toRows)
private def box30300_8_gram23_run0 : Option (Grid 12) := box30300_8_gram23_run0Rows.map Grid.ofRows
private theorem box30300_8_gram23_run0_eq : (box30300_8_gram22_left.bind (run row30300Orientation.signs 14 0xb3a7ba73ba61b361a3613120b198a685816531652165986485649654)) = box30300_8_gram23_run0 := by decide +kernel

private theorem box30300_8_gram23_run : box30300_8_gram22_left.bind (run row30300Orientation.signs 14 0xb3a7ba73ba61b361a3613120b198a685816531652165986485649654) = box30300_8_gram23_run0 :=
  box30300_8_gram23_run0_eq

def box30300_8_gram23 : Tree 12 := .close 14 0xb3a7ba73ba61b361a3613120b198a685816531652165986485649654
private theorem box30300_8_gram23_checked : box30300_8_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram23_run (by decide +kernel)

private def box30300_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram22_right.bind (run row30300Orientation.signs 22 0xb3a7a365ba73ba61b361a3615361312053a8b196a195a985a685b16531652165619498648564a65496545361))).map Grid.toRows)
private def box30300_8_gram24_run0 : Option (Grid 12) := box30300_8_gram24_run0Rows.map Grid.ofRows
private theorem box30300_8_gram24_run0_eq : (box30300_8_gram22_right.bind (run row30300Orientation.signs 22 0xb3a7a365ba73ba61b361a3615361312053a8b196a195a985a685b16531652165619498648564a65496545361)) = box30300_8_gram24_run0 := by decide +kernel

private theorem box30300_8_gram24_run : box30300_8_gram22_right.bind (run row30300Orientation.signs 22 0xb3a7a365ba73ba61b361a3615361312053a8b196a195a985a685b16531652165619498648564a65496545361) = box30300_8_gram24_run0 :=
  box30300_8_gram24_run0_eq

def box30300_8_gram24 : Tree 12 := .close 22 0xb3a7a365ba73ba61b361a3615361312053a8b196a195a985a685b16531652165619498648564a65496545361
private theorem box30300_8_gram24_checked : box30300_8_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram24_run (by decide +kernel)

def box30300_8_gram22 : Tree 12 := .split 24 0xb3a7ba73b3a7ba61a361a195a95453a8a964b361a3613120b19831a6a685816521658194619421949864856496549154 5 6 (53695232479984) box30300_8_gram23 box30300_8_gram24
private theorem box30300_8_gram22_checked : box30300_8_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram22_run box30300_8_gram22_left_eq box30300_8_gram22_right_eq box30300_8_gram23_checked box30300_8_gram24_checked

private def box30300_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram21_right.bind (run row30300Orientation.signs 16 0x5320312053a82165b1942154a36150619386a6856194219485649654a2549154))).map Grid.toRows)
private def box30300_8_gram25_run0 : Option (Grid 12) := box30300_8_gram25_run0Rows.map Grid.ofRows
private theorem box30300_8_gram25_run0_eq : (box30300_8_gram21_right.bind (run row30300Orientation.signs 16 0x5320312053a82165b1942154a36150619386a6856194219485649654a2549154)) = box30300_8_gram25_run0 := by decide +kernel

private theorem box30300_8_gram25_run : box30300_8_gram21_right.bind (run row30300Orientation.signs 16 0x5320312053a82165b1942154a36150619386a6856194219485649654a2549154) = box30300_8_gram25_run0 :=
  box30300_8_gram25_run0_eq

private def box30300_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram25_run0 0 0 5 6 (53695232479984) false).map Grid.toRows)
private def box30300_8_gram25_left : Option (Grid 12) := box30300_8_gram25_leftRows.map Grid.ofRows
private theorem box30300_8_gram25_left_eq : splitChild? row30300Orientation.signs box30300_8_gram25_run0 0 0 5 6 (53695232479984) false = box30300_8_gram25_left := by decide +kernel

private def box30300_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram25_run0 0 0 5 6 (53695232479984) true).map Grid.toRows)
private def box30300_8_gram25_right : Option (Grid 12) := box30300_8_gram25_rightRows.map Grid.ofRows
private theorem box30300_8_gram25_right_eq : splitChild? row30300Orientation.signs box30300_8_gram25_run0 0 0 5 6 (53695232479984) true = box30300_8_gram25_right := by decide +kernel

private def box30300_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram25_left.bind (run row30300Orientation.signs 14 0xa3b7ba65b365a3655361312053a8b598a68521656194986485649654))).map Grid.toRows)
private def box30300_8_gram26_run0 : Option (Grid 12) := box30300_8_gram26_run0Rows.map Grid.ofRows
private theorem box30300_8_gram26_run0_eq : (box30300_8_gram25_left.bind (run row30300Orientation.signs 14 0xa3b7ba65b365a3655361312053a8b598a68521656194986485649654)) = box30300_8_gram26_run0 := by decide +kernel

private theorem box30300_8_gram26_run : box30300_8_gram25_left.bind (run row30300Orientation.signs 14 0xa3b7ba65b365a3655361312053a8b598a68521656194986485649654) = box30300_8_gram26_run0 :=
  box30300_8_gram26_run0_eq

def box30300_8_gram26 : Tree 12 := .close 14 0xa3b7ba65b365a3655361312053a8b598a68521656194986485649654
private theorem box30300_8_gram26_checked : box30300_8_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram26_run (by decide +kernel)

private def box30300_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram25_right.bind (run row30300Orientation.signs 32 0x65835362635232105398319893b7b3a76385b365a365ba73b3629732936153613210b59893b7b3a797b56385b865a365b265316572a49254ba73b361a3615361312053a8b598b298b3a774b6b496b19676a5a68563857465a36582654265b165a16581653165216598648564a65496545361))).map Grid.toRows)
private def box30300_8_gram27_run0 : Option (Grid 12) := box30300_8_gram27_run0Rows.map Grid.ofRows
private theorem box30300_8_gram27_run0_eq : (box30300_8_gram25_right.bind (run row30300Orientation.signs 32 0x65835362635232105398319893b7b3a76385b365a365ba73b3629732936153613210b59893b7b3a797b56385b865a365b265316572a49254ba73b361a3615361312053a8b598b298b3a774b6b496b19676a5a68563857465a36582654265b165a16581653165216598648564a65496545361)) = box30300_8_gram27_run0 := by decide +kernel

private def box30300_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram27_run0.bind (run row30300Orientation.signs 25 0x65835362635232105398319893b7b3a76385b365a365ba73b3629732936153613210b59893b7b3a797b56385b865a365b265))).map Grid.toRows)
private def box30300_8_gram27_run32 : Option (Grid 12) := box30300_8_gram27_run32Rows.map Grid.ofRows
private theorem box30300_8_gram27_run32_eq : (box30300_8_gram27_run0.bind (run row30300Orientation.signs 25 0x65835362635232105398319893b7b3a76385b365a365ba73b3629732936153613210b59893b7b3a797b56385b865a365b265)) = box30300_8_gram27_run32 := by decide +kernel

private theorem box30300_8_gram27_run : box30300_8_gram25_right.bind (run row30300Orientation.signs 57 0x65835362635232105398319893b7b3a76385b365a365ba73b3629732936153613210b59893b7b3a797b56385b865a365b265316572a49254ba73b361a3615361312053a8b598b298b3a774b6b496b19676a5a68563857465a36582654265b165a16581653165216598648564a65496545361) = box30300_8_gram27_run32 :=
  run_from_eq row30300Orientation.signs 32 25 0x65835362635232105398319893b7b3a76385b365a365ba73b3629732936153613210b59893b7b3a797b56385b865a365b265316572a49254ba73b361a3615361312053a8b598b298b3a774b6b496b19676a5a68563857465a36582654265b165a16581653165216598648564a65496545361 box30300_8_gram27_run0_eq (box30300_8_gram27_run32_eq)

def box30300_8_gram27 : Tree 12 := .close 57 0x65835362635232105398319893b7b3a76385b365a365ba73b3629732936153613210b59893b7b3a797b56385b865a365b265316572a49254ba73b361a3615361312053a8b598b298b3a774b6b496b19676a5a68563857465a36582654265b165a16581653165216598648564a65496545361
private theorem box30300_8_gram27_checked : box30300_8_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram27_run (by decide +kernel)

def box30300_8_gram25 : Tree 12 := .split 16 0x5320312053a82165b1942154a36150619386a6856194219485649654a2549154 5 6 (53695232479984) box30300_8_gram26 box30300_8_gram27
private theorem box30300_8_gram25_checked : box30300_8_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram25_run box30300_8_gram25_left_eq box30300_8_gram25_right_eq box30300_8_gram26_checked box30300_8_gram27_checked

def box30300_8_gram21 : Tree 12 := .split 2 0xb5619651 4 5 (103116809605574) box30300_8_gram22 box30300_8_gram25
private theorem box30300_8_gram21_checked : box30300_8_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram21_run box30300_8_gram21_left_eq box30300_8_gram21_right_eq box30300_8_gram22_checked box30300_8_gram25_checked

def box30300_8_gram17 : Tree 12 := .split 2 0x21949154 5 6 (43207166452687) box30300_8_gram18 box30300_8_gram21
private theorem box30300_8_gram17_checked : box30300_8_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram17_run box30300_8_gram17_left_eq box30300_8_gram17_right_eq box30300_8_gram18_checked box30300_8_gram21_checked

def box30300_8_gram9 : Tree 12 := .split 0 0x0 4 5 (91561698861648) box30300_8_gram10 box30300_8_gram17
theorem box30300_8_gram9_checked : box30300_8_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram9_run box30300_8_gram9_left_eq box30300_8_gram9_right_eq box30300_8_gram10_checked box30300_8_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
