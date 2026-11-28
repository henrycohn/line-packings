module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram6_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
private def box30300_6_gram7_run0 : Option (Grid 12) := box30300_6_gram7_run0Rows.map Grid.ofRows
private theorem box30300_6_gram7_run0_eq : (box30300_6_gram6_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_6_gram7_run0 := by decide +kernel

private theorem box30300_6_gram7_run : box30300_6_gram6_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_6_gram7_run0 :=
  box30300_6_gram7_run0_eq

private def box30300_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram7_run0 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box30300_6_gram7_left : Option (Grid 12) := box30300_6_gram7_leftRows.map Grid.ofRows
private theorem box30300_6_gram7_left_eq : splitChild? row30300Orientation.signs box30300_6_gram7_run0 0 0 4 5 (89930292986377) false = box30300_6_gram7_left := by decide +kernel

private def box30300_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram7_run0 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box30300_6_gram7_right : Option (Grid 12) := box30300_6_gram7_rightRows.map Grid.ofRows
private theorem box30300_6_gram7_right_eq : splitChild? row30300Orientation.signs box30300_6_gram7_run0 0 0 4 5 (89930292986377) true = box30300_6_gram7_right := by decide +kernel

private def box30300_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram7_left.bind (run row30300Orientation.signs 10 0x61949654215496515386b19421948564a2549154))).map Grid.toRows)
private def box30300_6_gram8_run0 : Option (Grid 12) := box30300_6_gram8_run0Rows.map Grid.ofRows
private theorem box30300_6_gram8_run0_eq : (box30300_6_gram7_left.bind (run row30300Orientation.signs 10 0x61949654215496515386b19421948564a2549154)) = box30300_6_gram8_run0 := by decide +kernel

private theorem box30300_6_gram8_run : box30300_6_gram7_left.bind (run row30300Orientation.signs 10 0x61949654215496515386b19421948564a2549154) = box30300_6_gram8_run0 :=
  box30300_6_gram8_run0_eq

private def box30300_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram8_run0 0 0 5 6 (41496664715761) false).map Grid.toRows)
private def box30300_6_gram8_left : Option (Grid 12) := box30300_6_gram8_leftRows.map Grid.ofRows
private theorem box30300_6_gram8_left_eq : splitChild? row30300Orientation.signs box30300_6_gram8_run0 0 0 5 6 (41496664715761) false = box30300_6_gram8_left := by decide +kernel

private def box30300_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram8_run0 0 0 5 6 (41496664715761) true).map Grid.toRows)
private def box30300_6_gram8_right : Option (Grid 12) := box30300_6_gram8_rightRows.map Grid.ofRows
private theorem box30300_6_gram8_right_eq : splitChild? row30300Orientation.signs box30300_6_gram8_run0 0 0 5 6 (41496664715761) true = box30300_6_gram8_right := by decide +kernel

private def box30300_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram8_left.bind (run row30300Orientation.signs 32 0x63212130639893b631b6b195b5946194986496b3b483b563b16393423210b3a793b6ba95b4954365b563ba61b561536121303120b198b3a792a5a365316561a48194a9542154ba615361b19853a693864286a465a2658265a16581653165a96498648564a6549654a652))).map Grid.toRows)
private def box30300_6_gram9_run0 : Option (Grid 12) := box30300_6_gram9_run0Rows.map Grid.ofRows
private theorem box30300_6_gram9_run0_eq : (box30300_6_gram8_left.bind (run row30300Orientation.signs 32 0x63212130639893b631b6b195b5946194986496b3b483b563b16393423210b3a793b6ba95b4954365b563ba61b561536121303120b198b3a792a5a365316561a48194a9542154ba615361b19853a693864286a465a2658265a16581653165a96498648564a6549654a652)) = box30300_6_gram9_run0 := by decide +kernel

private def box30300_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram9_run0.bind (run row30300Orientation.signs 21 0x63212130639893b631b6b195b5946194986496b3b483b563b16393423210b3a793b6ba95b4954365b563))).map Grid.toRows)
private def box30300_6_gram9_run32 : Option (Grid 12) := box30300_6_gram9_run32Rows.map Grid.ofRows
private theorem box30300_6_gram9_run32_eq : (box30300_6_gram9_run0.bind (run row30300Orientation.signs 21 0x63212130639893b631b6b195b5946194986496b3b483b563b16393423210b3a793b6ba95b4954365b563)) = box30300_6_gram9_run32 := by decide +kernel

private theorem box30300_6_gram9_run : box30300_6_gram8_left.bind (run row30300Orientation.signs 53 0x63212130639893b631b6b195b5946194986496b3b483b563b16393423210b3a793b6ba95b4954365b563ba61b561536121303120b198b3a792a5a365316561a48194a9542154ba615361b19853a693864286a465a2658265a16581653165a96498648564a6549654a652) = box30300_6_gram9_run32 :=
  run_from_eq row30300Orientation.signs 32 21 0x63212130639893b631b6b195b5946194986496b3b483b563b16393423210b3a793b6ba95b4954365b563ba61b561536121303120b198b3a792a5a365316561a48194a9542154ba615361b19853a693864286a465a2658265a16581653165a96498648564a6549654a652 box30300_6_gram9_run0_eq (box30300_6_gram9_run32_eq)

def box30300_6_gram9 : Tree 12 := .close 53 0x63212130639893b631b6b195b5946194986496b3b483b563b16393423210b3a793b6ba95b4954365b563ba61b561536121303120b198b3a792a5a365316561a48194a9542154ba615361b19853a693864286a465a2658265a16581653165a96498648564a6549654a652
private theorem box30300_6_gram9_checked : box30300_6_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram9_run (by decide +kernel)

private def box30300_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram8_right.bind (run row30300Orientation.signs 15 0xb3a7a365ba61536153a6a964a654b198a685816531656194986485649654))).map Grid.toRows)
private def box30300_6_gram10_run0 : Option (Grid 12) := box30300_6_gram10_run0Rows.map Grid.ofRows
private theorem box30300_6_gram10_run0_eq : (box30300_6_gram8_right.bind (run row30300Orientation.signs 15 0xb3a7a365ba61536153a6a964a654b198a685816531656194986485649654)) = box30300_6_gram10_run0 := by decide +kernel

private theorem box30300_6_gram10_run : box30300_6_gram8_right.bind (run row30300Orientation.signs 15 0xb3a7a365ba61536153a6a964a654b198a685816531656194986485649654) = box30300_6_gram10_run0 :=
  box30300_6_gram10_run0_eq

private def box30300_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram10_run0 0 0 4 5 (78285928836310) false).map Grid.toRows)
private def box30300_6_gram10_left : Option (Grid 12) := box30300_6_gram10_leftRows.map Grid.ofRows
private theorem box30300_6_gram10_left_eq : splitChild? row30300Orientation.signs box30300_6_gram10_run0 0 0 4 5 (78285928836310) false = box30300_6_gram10_left := by decide +kernel

private def box30300_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram10_run0 0 0 4 5 (78285928836310) true).map Grid.toRows)
private def box30300_6_gram10_right : Option (Grid 12) := box30300_6_gram10_rightRows.map Grid.ofRows
private theorem box30300_6_gram10_right_eq : splitChild? row30300Orientation.signs box30300_6_gram10_run0 0 0 4 5 (78285928836310) true = box30300_6_gram10_right := by decide +kernel

private def box30300_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram10_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b19831a6a16581652165619498648564a65496549154))).map Grid.toRows)
private def box30300_6_gram11_run0 : Option (Grid 12) := box30300_6_gram11_run0Rows.map Grid.ofRows
private theorem box30300_6_gram11_run0_eq : (box30300_6_gram10_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b19831a6a16581652165619498648564a65496549154)) = box30300_6_gram11_run0 := by decide +kernel

private theorem box30300_6_gram11_run : box30300_6_gram10_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b19831a6a16581652165619498648564a65496549154) = box30300_6_gram11_run0 :=
  box30300_6_gram11_run0_eq

def box30300_6_gram11 : Tree 12 := .close 17 0xb3a7ba73ba61b361a3613120b19831a6a16581652165619498648564a65496549154
private theorem box30300_6_gram11_checked : box30300_6_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram11_run (by decide +kernel)

private def box30300_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram10_right.bind (run row30300Orientation.signs 19 0x53a8a3b7ba61b361a36153613120b198a1958165316521656194a96498648564a95496549154))).map Grid.toRows)
private def box30300_6_gram12_run0 : Option (Grid 12) := box30300_6_gram12_run0Rows.map Grid.ofRows
private theorem box30300_6_gram12_run0_eq : (box30300_6_gram10_right.bind (run row30300Orientation.signs 19 0x53a8a3b7ba61b361a36153613120b198a1958165316521656194a96498648564a95496549154)) = box30300_6_gram12_run0 := by decide +kernel

private theorem box30300_6_gram12_run : box30300_6_gram10_right.bind (run row30300Orientation.signs 19 0x53a8a3b7ba61b361a36153613120b198a1958165316521656194a96498648564a95496549154) = box30300_6_gram12_run0 :=
  box30300_6_gram12_run0_eq

def box30300_6_gram12 : Tree 12 := .close 19 0x53a8a3b7ba61b361a36153613120b198a1958165316521656194a96498648564a95496549154
private theorem box30300_6_gram12_checked : box30300_6_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram12_run (by decide +kernel)

def box30300_6_gram10 : Tree 12 := .split 15 0xb3a7a365ba61536153a6a964a654b198a685816531656194986485649654 4 5 (78285928836310) box30300_6_gram11 box30300_6_gram12
private theorem box30300_6_gram10_checked : box30300_6_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram10_run box30300_6_gram10_left_eq box30300_6_gram10_right_eq box30300_6_gram11_checked box30300_6_gram12_checked

def box30300_6_gram8 : Tree 12 := .split 10 0x61949654215496515386b19421948564a2549154 5 6 (41496664715761) box30300_6_gram9 box30300_6_gram10
private theorem box30300_6_gram8_checked : box30300_6_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram8_run box30300_6_gram8_left_eq box30300_6_gram8_right_eq box30300_6_gram9_checked box30300_6_gram10_checked

private def box30300_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram7_right.bind (run row30300Orientation.signs 4 0x9651b19421949154))).map Grid.toRows)
private def box30300_6_gram13_run0 : Option (Grid 12) := box30300_6_gram13_run0Rows.map Grid.ofRows
private theorem box30300_6_gram13_run0_eq : (box30300_6_gram7_right.bind (run row30300Orientation.signs 4 0x9651b19421949154)) = box30300_6_gram13_run0 := by decide +kernel

private theorem box30300_6_gram13_run : box30300_6_gram7_right.bind (run row30300Orientation.signs 4 0x9651b19421949154) = box30300_6_gram13_run0 :=
  box30300_6_gram13_run0_eq

private def box30300_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram13_run0 0 0 5 6 (41496664715761) false).map Grid.toRows)
private def box30300_6_gram13_left : Option (Grid 12) := box30300_6_gram13_leftRows.map Grid.ofRows
private theorem box30300_6_gram13_left_eq : splitChild? row30300Orientation.signs box30300_6_gram13_run0 0 0 5 6 (41496664715761) false = box30300_6_gram13_left := by decide +kernel

private def box30300_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram13_run0 0 0 5 6 (41496664715761) true).map Grid.toRows)
private def box30300_6_gram13_right : Option (Grid 12) := box30300_6_gram13_rightRows.map Grid.ofRows
private theorem box30300_6_gram13_right_eq : splitChild? row30300Orientation.signs box30300_6_gram13_run0 0 0 5 6 (41496664715761) true = box30300_6_gram13_right := by decide +kernel

private def box30300_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram13_left.bind (run row30300Orientation.signs 32 0xb1984286215450626032506182903120321042862154809260329051829031203210428621548092506260325061905182903210428650626032905182903120321021545061905142868092506260328290321021549051215050615062805260323210316553615386a685826581652165619498648564965453625062))).map Grid.toRows)
private def box30300_6_gram14_run0 : Option (Grid 12) := box30300_6_gram14_run0Rows.map Grid.ofRows
private theorem box30300_6_gram14_run0_eq : (box30300_6_gram13_left.bind (run row30300Orientation.signs 32 0xb1984286215450626032506182903120321042862154809260329051829031203210428621548092506260325061905182903210428650626032905182903120321021545061905142868092506260328290321021549051215050615062805260323210316553615386a685826581652165619498648564965453625062)) = box30300_6_gram14_run0 := by decide +kernel

private def box30300_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram14_run0.bind (run row30300Orientation.signs 31 0xb198428621545062603250618290312032104286215480926032905182903120321042862154809250626032506190518290321042865062603290518290))).map Grid.toRows)
private def box30300_6_gram14_run32 : Option (Grid 12) := box30300_6_gram14_run32Rows.map Grid.ofRows
private theorem box30300_6_gram14_run32_eq : (box30300_6_gram14_run0.bind (run row30300Orientation.signs 31 0xb198428621545062603250618290312032104286215480926032905182903120321042862154809250626032506190518290321042865062603290518290)) = box30300_6_gram14_run32 := by decide +kernel

private theorem box30300_6_gram14_run : box30300_6_gram13_left.bind (run row30300Orientation.signs 63 0xb1984286215450626032506182903120321042862154809260329051829031203210428621548092506260325061905182903210428650626032905182903120321021545061905142868092506260328290321021549051215050615062805260323210316553615386a685826581652165619498648564965453625062) = box30300_6_gram14_run32 :=
  run_from_eq row30300Orientation.signs 32 31 0xb1984286215450626032506182903120321042862154809260329051829031203210428621548092506260325061905182903210428650626032905182903120321021545061905142868092506260328290321021549051215050615062805260323210316553615386a685826581652165619498648564965453625062 box30300_6_gram14_run0_eq (box30300_6_gram14_run32_eq)

private def box30300_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram14_run32 0 0 4 5 (101574657136443) false).map Grid.toRows)
private def box30300_6_gram14_left : Option (Grid 12) := box30300_6_gram14_leftRows.map Grid.ofRows
private theorem box30300_6_gram14_left_eq : splitChild? row30300Orientation.signs box30300_6_gram14_run32 0 0 4 5 (101574657136443) false = box30300_6_gram14_left := by decide +kernel

private def box30300_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram14_run32 0 0 4 5 (101574657136443) true).map Grid.toRows)
private def box30300_6_gram14_right : Option (Grid 12) := box30300_6_gram14_rightRows.map Grid.ofRows
private theorem box30300_6_gram14_right_eq : splitChild? row30300Orientation.signs box30300_6_gram14_run32 0 0 4 5 (101574657136443) true = box30300_6_gram14_right := by decide +kernel

private def box30300_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram14_left.bind (run row30300Orientation.signs 18 0xa3b7b365a365ba6153613120b598b198a1658194619498648564a654965491542154b561))).map Grid.toRows)
private def box30300_6_gram15_run0 : Option (Grid 12) := box30300_6_gram15_run0Rows.map Grid.ofRows
private theorem box30300_6_gram15_run0_eq : (box30300_6_gram14_left.bind (run row30300Orientation.signs 18 0xa3b7b365a365ba6153613120b598b198a1658194619498648564a654965491542154b561)) = box30300_6_gram15_run0 := by decide +kernel

private theorem box30300_6_gram15_run : box30300_6_gram14_left.bind (run row30300Orientation.signs 18 0xa3b7b365a365ba6153613120b598b198a1658194619498648564a654965491542154b561) = box30300_6_gram15_run0 :=
  box30300_6_gram15_run0_eq

def box30300_6_gram15 : Tree 12 := .close 18 0xa3b7b365a365ba6153613120b598b198a1658194619498648564a654965491542154b561
private theorem box30300_6_gram15_checked : box30300_6_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram15_run (by decide +kernel)

private def box30300_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram14_right.bind (run row30300Orientation.signs 32 0xa6536532a681a36131508140632053203120321053a8a3b7a195a685b365a365806540656194a9648564a9549654506265326032ba615361506160514051a9412160213031203210b598b198a685a16531658194619498648564a654965491542154605450626032b5615061405131203210))).map Grid.toRows)
private def box30300_6_gram16_run0 : Option (Grid 12) := box30300_6_gram16_run0Rows.map Grid.ofRows
private theorem box30300_6_gram16_run0_eq : (box30300_6_gram14_right.bind (run row30300Orientation.signs 32 0xa6536532a681a36131508140632053203120321053a8a3b7a195a685b365a365806540656194a9648564a9549654506265326032ba615361506160514051a9412160213031203210b598b198a685a16531658194619498648564a654965491542154605450626032b5615061405131203210)) = box30300_6_gram16_run0 := by decide +kernel

private def box30300_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram16_run0.bind (run row30300Orientation.signs 25 0xa6536532a681a36131508140632053203120321053a8a3b7a195a685b365a365806540656194a9648564a954965450626532))).map Grid.toRows)
private def box30300_6_gram16_run32 : Option (Grid 12) := box30300_6_gram16_run32Rows.map Grid.ofRows
private theorem box30300_6_gram16_run32_eq : (box30300_6_gram16_run0.bind (run row30300Orientation.signs 25 0xa6536532a681a36131508140632053203120321053a8a3b7a195a685b365a365806540656194a9648564a954965450626532)) = box30300_6_gram16_run32 := by decide +kernel

private theorem box30300_6_gram16_run : box30300_6_gram14_right.bind (run row30300Orientation.signs 57 0xa6536532a681a36131508140632053203120321053a8a3b7a195a685b365a365806540656194a9648564a9549654506265326032ba615361506160514051a9412160213031203210b598b198a685a16531658194619498648564a654965491542154605450626032b5615061405131203210) = box30300_6_gram16_run32 :=
  run_from_eq row30300Orientation.signs 32 25 0xa6536532a681a36131508140632053203120321053a8a3b7a195a685b365a365806540656194a9648564a9549654506265326032ba615361506160514051a9412160213031203210b598b198a685a16531658194619498648564a654965491542154605450626032b5615061405131203210 box30300_6_gram16_run0_eq (box30300_6_gram16_run32_eq)

def box30300_6_gram16 : Tree 12 := .close 57 0xa6536532a681a36131508140632053203120321053a8a3b7a195a685b365a365806540656194a9648564a9549654506265326032ba615361506160514051a9412160213031203210b598b198a685a16531658194619498648564a654965491542154605450626032b5615061405131203210
private theorem box30300_6_gram16_checked : box30300_6_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram16_run (by decide +kernel)

def box30300_6_gram14 : Tree 12 := .split 63 0xb1984286215450626032506182903120321042862154809260329051829031203210428621548092506260325061905182903210428650626032905182903120321021545061905142868092506260328290321021549051215050615062805260323210316553615386a685826581652165619498648564965453625062 4 5 (101574657136443) box30300_6_gram15 box30300_6_gram16
private theorem box30300_6_gram14_checked : box30300_6_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram14_run box30300_6_gram14_left_eq box30300_6_gram14_right_eq box30300_6_gram15_checked box30300_6_gram16_checked

private def box30300_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram13_right.bind (run row30300Orientation.signs 8 0xb561a361b19853868165619485649654))).map Grid.toRows)
private def box30300_6_gram17_run0 : Option (Grid 12) := box30300_6_gram17_run0Rows.map Grid.ofRows
private theorem box30300_6_gram17_run0_eq : (box30300_6_gram13_right.bind (run row30300Orientation.signs 8 0xb561a361b19853868165619485649654)) = box30300_6_gram17_run0 := by decide +kernel

private theorem box30300_6_gram17_run : box30300_6_gram13_right.bind (run row30300Orientation.signs 8 0xb561a361b19853868165619485649654) = box30300_6_gram17_run0 :=
  box30300_6_gram17_run0_eq

private def box30300_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram17_run0 0 0 4 5 (101574657136443) false).map Grid.toRows)
private def box30300_6_gram17_left : Option (Grid 12) := box30300_6_gram17_leftRows.map Grid.ofRows
private theorem box30300_6_gram17_left_eq : splitChild? row30300Orientation.signs box30300_6_gram17_run0 0 0 4 5 (101574657136443) false = box30300_6_gram17_left := by decide +kernel

private def box30300_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram17_run0 0 0 4 5 (101574657136443) true).map Grid.toRows)
private def box30300_6_gram17_right : Option (Grid 12) := box30300_6_gram17_rightRows.map Grid.ofRows
private theorem box30300_6_gram17_right_eq : splitChild? row30300Orientation.signs box30300_6_gram17_run0 0 0 4 5 (101574657136443) true = box30300_6_gram17_right := by decide +kernel

private def box30300_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram17_left.bind (run row30300Orientation.signs 32 0xb186b8a5ba95b19581b3ba73b563a361536153a8a3b7b3a7a195b3653165a954ba73ba61a36153a8b198b3a7a195b365a3653165a9648164ba6153613120b598b19853a6a6858165316521658194619498648564a954965491542154))).map Grid.toRows)
private def box30300_6_gram18_run0 : Option (Grid 12) := box30300_6_gram18_run0Rows.map Grid.ofRows
private theorem box30300_6_gram18_run0_eq : (box30300_6_gram17_left.bind (run row30300Orientation.signs 32 0xb186b8a5ba95b19581b3ba73b563a361536153a8a3b7b3a7a195b3653165a954ba73ba61a36153a8b198b3a7a195b365a3653165a9648164ba6153613120b598b19853a6a6858165316521658194619498648564a954965491542154)) = box30300_6_gram18_run0 := by decide +kernel

private def box30300_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram18_run0.bind (run row30300Orientation.signs 14 0xb186b8a5ba95b19581b3ba73b563a361536153a8a3b7b3a7a195b365))).map Grid.toRows)
private def box30300_6_gram18_run32 : Option (Grid 12) := box30300_6_gram18_run32Rows.map Grid.ofRows
private theorem box30300_6_gram18_run32_eq : (box30300_6_gram18_run0.bind (run row30300Orientation.signs 14 0xb186b8a5ba95b19581b3ba73b563a361536153a8a3b7b3a7a195b365)) = box30300_6_gram18_run32 := by decide +kernel

private theorem box30300_6_gram18_run : box30300_6_gram17_left.bind (run row30300Orientation.signs 46 0xb186b8a5ba95b19581b3ba73b563a361536153a8a3b7b3a7a195b3653165a954ba73ba61a36153a8b198b3a7a195b365a3653165a9648164ba6153613120b598b19853a6a6858165316521658194619498648564a954965491542154) = box30300_6_gram18_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0xb186b8a5ba95b19581b3ba73b563a361536153a8a3b7b3a7a195b3653165a954ba73ba61a36153a8b198b3a7a195b365a3653165a9648164ba6153613120b598b19853a6a6858165316521658194619498648564a954965491542154 box30300_6_gram18_run0_eq (box30300_6_gram18_run32_eq)

def box30300_6_gram18 : Tree 12 := .close 46 0xb186b8a5ba95b19581b3ba73b563a361536153a8a3b7b3a7a195b3653165a954ba73ba61a36153a8b198b3a7a195b365a3653165a9648164ba6153613120b598b19853a6a6858165316521658194619498648564a954965491542154
private theorem box30300_6_gram18_checked : box30300_6_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram18_run (by decide +kernel)

private def box30300_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram17_right.bind (run row30300Orientation.signs 20 0xa941a195a941a19553a8a964ba61a3613120b598b196a68521656194219498648564a95496549154))).map Grid.toRows)
private def box30300_6_gram19_run0 : Option (Grid 12) := box30300_6_gram19_run0Rows.map Grid.ofRows
private theorem box30300_6_gram19_run0_eq : (box30300_6_gram17_right.bind (run row30300Orientation.signs 20 0xa941a195a941a19553a8a964ba61a3613120b598b196a68521656194219498648564a95496549154)) = box30300_6_gram19_run0 := by decide +kernel

private theorem box30300_6_gram19_run : box30300_6_gram17_right.bind (run row30300Orientation.signs 20 0xa941a195a941a19553a8a964ba61a3613120b598b196a68521656194219498648564a95496549154) = box30300_6_gram19_run0 :=
  box30300_6_gram19_run0_eq

private def box30300_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram19_run0 0 0 5 6 (52212943030653) false).map Grid.toRows)
private def box30300_6_gram19_left : Option (Grid 12) := box30300_6_gram19_leftRows.map Grid.ofRows
private theorem box30300_6_gram19_left_eq : splitChild? row30300Orientation.signs box30300_6_gram19_run0 0 0 5 6 (52212943030653) false = box30300_6_gram19_left := by decide +kernel

private def box30300_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram19_run0 0 0 5 6 (52212943030653) true).map Grid.toRows)
private def box30300_6_gram19_right : Option (Grid 12) := box30300_6_gram19_rightRows.map Grid.ofRows
private theorem box30300_6_gram19_right_eq : splitChild? row30300Orientation.signs box30300_6_gram19_run0 0 0 5 6 (52212943030653) true = box30300_6_gram19_right := by decide +kernel

private def box30300_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram19_left.bind (run row30300Orientation.signs 12 0x6351312053a8a3b7ba85b865b36521656194856496545361))).map Grid.toRows)
private def box30300_6_gram20_run0 : Option (Grid 12) := box30300_6_gram20_run0Rows.map Grid.ofRows
private theorem box30300_6_gram20_run0_eq : (box30300_6_gram19_left.bind (run row30300Orientation.signs 12 0x6351312053a8a3b7ba85b865b36521656194856496545361)) = box30300_6_gram20_run0 := by decide +kernel

private theorem box30300_6_gram20_run : box30300_6_gram19_left.bind (run row30300Orientation.signs 12 0x6351312053a8a3b7ba85b865b36521656194856496545361) = box30300_6_gram20_run0 :=
  box30300_6_gram20_run0_eq

def box30300_6_gram20 : Tree 12 := .close 12 0x6351312053a8a3b7ba85b865b36521656194856496545361
private theorem box30300_6_gram20_checked : box30300_6_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram20_run (by decide +kernel)

private def box30300_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram19_right.bind (run row30300Orientation.signs 24 0xb3a7b365ba73ba61b361a36153613120321053a8b598b3a7b196a195a6856385b1653165216598648564a36153619651))).map Grid.toRows)
private def box30300_6_gram21_run0 : Option (Grid 12) := box30300_6_gram21_run0Rows.map Grid.ofRows
private theorem box30300_6_gram21_run0_eq : (box30300_6_gram19_right.bind (run row30300Orientation.signs 24 0xb3a7b365ba73ba61b361a36153613120321053a8b598b3a7b196a195a6856385b1653165216598648564a36153619651)) = box30300_6_gram21_run0 := by decide +kernel

private theorem box30300_6_gram21_run : box30300_6_gram19_right.bind (run row30300Orientation.signs 24 0xb3a7b365ba73ba61b361a36153613120321053a8b598b3a7b196a195a6856385b1653165216598648564a36153619651) = box30300_6_gram21_run0 :=
  box30300_6_gram21_run0_eq

def box30300_6_gram21 : Tree 12 := .close 24 0xb3a7b365ba73ba61b361a36153613120321053a8b598b3a7b196a195a6856385b1653165216598648564a36153619651
private theorem box30300_6_gram21_checked : box30300_6_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram21_run (by decide +kernel)

def box30300_6_gram19 : Tree 12 := .split 20 0xa941a195a941a19553a8a964ba61a3613120b598b196a68521656194219498648564a95496549154 5 6 (52212943030653) box30300_6_gram20 box30300_6_gram21
private theorem box30300_6_gram19_checked : box30300_6_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram19_run box30300_6_gram19_left_eq box30300_6_gram19_right_eq box30300_6_gram20_checked box30300_6_gram21_checked

def box30300_6_gram17 : Tree 12 := .split 8 0xb561a361b19853868165619485649654 4 5 (101574657136443) box30300_6_gram18 box30300_6_gram19
private theorem box30300_6_gram17_checked : box30300_6_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram17_run box30300_6_gram17_left_eq box30300_6_gram17_right_eq box30300_6_gram18_checked box30300_6_gram19_checked

def box30300_6_gram13 : Tree 12 := .split 4 0x9651b19421949154 5 6 (41496664715761) box30300_6_gram14 box30300_6_gram17
private theorem box30300_6_gram13_checked : box30300_6_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram13_run box30300_6_gram13_left_eq box30300_6_gram13_right_eq box30300_6_gram14_checked box30300_6_gram17_checked

def box30300_6_gram7 : Tree 12 := .split 1 0x5362 4 5 (89930292986377) box30300_6_gram8 box30300_6_gram13
theorem box30300_6_gram7_checked : box30300_6_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram7_run box30300_6_gram7_left_eq box30300_6_gram7_right_eq box30300_6_gram8_checked box30300_6_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
