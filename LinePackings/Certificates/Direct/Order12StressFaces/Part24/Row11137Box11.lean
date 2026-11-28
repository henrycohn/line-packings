module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11137_11_start : Option (Grid 12) := box11137_11_startRows.map Grid.ofRows
private theorem box11137_11_start_eq : (some (angleStart row11137Pattern row11137Cuts (207851678114774, 208221114021707))) = box11137_11_start := by decide +kernel

private def box11137_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_start.bind (run row11137Orientation.signs 14 0x402185a995b795a753a7ba97b38493846384b1849864a083a1425142))).map Grid.toRows)
private def box11137_11_gram0_run0 : Option (Grid 12) := box11137_11_gram0_run0Rows.map Grid.ofRows
private theorem box11137_11_gram0_run0_eq : (box11137_11_start.bind (run row11137Orientation.signs 14 0x402185a995b795a753a7ba97b38493846384b1849864a083a1425142)) = box11137_11_gram0_run0 := by decide +kernel

private theorem box11137_11_gram0_run : box11137_11_start.bind (run row11137Orientation.signs 14 0x402185a995b795a753a7ba97b38493846384b1849864a083a1425142) = box11137_11_gram0_run0 :=
  box11137_11_gram0_run0_eq

private def box11137_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram0_run0 0 0 1 10 (101547116483913) false).map Grid.toRows)
private def box11137_11_gram0_left : Option (Grid 12) := box11137_11_gram0_leftRows.map Grid.ofRows
private theorem box11137_11_gram0_left_eq : splitChild? row11137Orientation.signs box11137_11_gram0_run0 0 0 1 10 (101547116483913) false = box11137_11_gram0_left := by decide +kernel

private def box11137_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram0_run0 0 0 1 10 (101547116483913) true).map Grid.toRows)
private def box11137_11_gram0_right : Option (Grid 12) := box11137_11_gram0_rightRows.map Grid.ofRows
private theorem box11137_11_gram0_right_eq : splitChild? row11137Orientation.signs box11137_11_gram0_run0 0 0 1 10 (101547116483913) true = box11137_11_gram0_right := by decide +kernel

private def box11137_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram0_left.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183718381434381843181a3b3a781a7ba9761a4a964a16471a38143a671a16471a3a671a641438661a4a16471a3a671a16471a363a791a761a4a164a671904171a3))).map Grid.toRows)
private def box11137_11_gram1_run0 : Option (Grid 12) := box11137_11_gram1_run0Rows.map Grid.ofRows
private theorem box11137_11_gram1_run0_eq : (box11137_11_gram0_left.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183718381434381843181a3b3a781a7ba9761a4a964a16471a38143a671a16471a3a671a641438661a4a16471a3a671a16471a363a791a761a4a164a671904171a3)) = box11137_11_gram1_run0 := by decide +kernel

private def box11137_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram1_run0.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183))).map Grid.toRows)
private def box11137_11_gram1_run32 : Option (Grid 12) := box11137_11_gram1_run32Rows.map Grid.ofRows
private theorem box11137_11_gram1_run32_eq : (box11137_11_gram1_run0.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183)) = box11137_11_gram1_run32 := by decide +kernel

private def box11137_11_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram1_run32.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194))).map Grid.toRows)
private def box11137_11_gram1_run64 : Option (Grid 12) := box11137_11_gram1_run64Rows.map Grid.ofRows
private theorem box11137_11_gram1_run64_eq : (box11137_11_gram1_run32.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194)) = box11137_11_gram1_run64 := by decide +kernel

private def box11137_11_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram1_run64.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a9649864))).map Grid.toRows)
private def box11137_11_gram1_run96 : Option (Grid 12) := box11137_11_gram1_run96Rows.map Grid.ofRows
private theorem box11137_11_gram1_run96_eq : (box11137_11_gram1_run64.bind (run row11137Orientation.signs 32 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a9649864)) = box11137_11_gram1_run96 := by decide +kernel

private def box11137_11_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram1_run96.bind (run row11137Orientation.signs 6 0x50a995b751b763a7b186a2b5))).map Grid.toRows)
private def box11137_11_gram1_run128 : Option (Grid 12) := box11137_11_gram1_run128Rows.map Grid.ofRows
private theorem box11137_11_gram1_run128_eq : (box11137_11_gram1_run96.bind (run row11137Orientation.signs 6 0x50a995b751b763a7b186a2b5)) = box11137_11_gram1_run128 := by decide +kernel

private theorem box11137_11_gram1_run : box11137_11_gram0_left.bind (run row11137Orientation.signs 134 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183718381434381843181a3b3a781a7ba9761a4a964a16471a38143a671a16471a3a671a641438661a4a16471a3a671a16471a363a791a761a4a164a671904171a3) = box11137_11_gram1_run128 :=
  run_from_eq row11137Orientation.signs 32 102 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183718381434381843181a3b3a781a7ba9761a4a964a16471a38143a671a16471a3a671a641438661a4a16471a3a671a16471a363a791a761a4a164a671904171a3 box11137_11_gram1_run0_eq (run_from_eq row11137Orientation.signs 32 70 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183 box11137_11_gram1_run32_eq (run_from_eq row11137Orientation.signs 32 38 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194 box11137_11_gram1_run64_eq (run_from_eq row11137Orientation.signs 32 6 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a9649864 box11137_11_gram1_run96_eq (box11137_11_gram1_run128_eq))))

private def box11137_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram1_run128 0 0 1 10 (86985356799001) false).map Grid.toRows)
private def box11137_11_gram1_left : Option (Grid 12) := box11137_11_gram1_leftRows.map Grid.ofRows
private theorem box11137_11_gram1_left_eq : splitChild? row11137Orientation.signs box11137_11_gram1_run128 0 0 1 10 (86985356799001) false = box11137_11_gram1_left := by decide +kernel

private def box11137_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram1_run128 0 0 1 10 (86985356799001) true).map Grid.toRows)
private def box11137_11_gram1_right : Option (Grid 12) := box11137_11_gram1_rightRows.map Grid.ofRows
private theorem box11137_11_gram1_right_eq : splitChild? row11137Orientation.signs box11137_11_gram1_run128 0 0 1 10 (86985356799001) true = box11137_11_gram1_right := by decide +kernel

private def box11137_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram1_left.bind (run row11137Orientation.signs 15 0x60526532503265a163a153a132a1a671a2717261a64151a0213053203210))).map Grid.toRows)
private def box11137_11_gram2_run0 : Option (Grid 12) := box11137_11_gram2_run0Rows.map Grid.ofRows
private theorem box11137_11_gram2_run0_eq : (box11137_11_gram1_left.bind (run row11137Orientation.signs 15 0x60526532503265a163a153a132a1a671a2717261a64151a0213053203210)) = box11137_11_gram2_run0 := by decide +kernel

private theorem box11137_11_gram2_run : box11137_11_gram1_left.bind (run row11137Orientation.signs 15 0x60526532503265a163a153a132a1a671a2717261a64151a0213053203210) = box11137_11_gram2_run0 :=
  box11137_11_gram2_run0_eq

def box11137_11_gram2 : Tree 12 := .close 15 0x60526532503265a163a153a132a1a671a2717261a64151a0213053203210
private theorem box11137_11_gram2_checked : box11137_11_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11137_11_gram2_run (by decide +kernel)

private def box11137_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram1_right.bind (run row11137Orientation.signs 6 0xa152a271726151a021303210))).map Grid.toRows)
private def box11137_11_gram3_run0 : Option (Grid 12) := box11137_11_gram3_run0Rows.map Grid.ofRows
private theorem box11137_11_gram3_run0_eq : (box11137_11_gram1_right.bind (run row11137Orientation.signs 6 0xa152a271726151a021303210)) = box11137_11_gram3_run0 := by decide +kernel

private theorem box11137_11_gram3_run : box11137_11_gram1_right.bind (run row11137Orientation.signs 6 0xa152a271726151a021303210) = box11137_11_gram3_run0 :=
  box11137_11_gram3_run0_eq

def box11137_11_gram3 : Tree 12 := .close 6 0xa152a271726151a021303210
private theorem box11137_11_gram3_checked : box11137_11_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram3_run (by decide +kernel)

def box11137_11_gram1 : Tree 12 := .split 134 0x50a995b751b763a7b186a2b572b590a5a09561a4b694b194ba84a6846084a964a164ba9332a190a1a671b271a0318031403121a084b975a9b3a895b786a793a7b496a2b5a095b694a96498649764a164916484a374a3ba93b4937183ba43a643814393a143a190a1b671a671b2717261a03121a050a9b3a886a793a763a7ba97b19750974386b17561a4b194a964a164916490a370a3b4937183a643a243814393a190a1a671a031b3a886a793a763a743a7ba97519774a661a4a964a1649164718381434381a671a641a183718381434381843181a3b3a781a7ba9761a4a964a16471a38143a671a16471a3a671a641438661a4a16471a3a671a16471a363a791a761a4a164a671904171a3 1 10 (86985356799001) box11137_11_gram2 box11137_11_gram3
private theorem box11137_11_gram1_checked : box11137_11_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11137_11_gram1_run box11137_11_gram1_left_eq box11137_11_gram1_right_eq box11137_11_gram2_checked box11137_11_gram3_checked

private def box11137_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram0_right.bind (run row11137Orientation.signs 2 0x32109041))).map Grid.toRows)
private def box11137_11_gram4_run0 : Option (Grid 12) := box11137_11_gram4_run0Rows.map Grid.ofRows
private theorem box11137_11_gram4_run0_eq : (box11137_11_gram0_right.bind (run row11137Orientation.signs 2 0x32109041)) = box11137_11_gram4_run0 := by decide +kernel

private theorem box11137_11_gram4_run : box11137_11_gram0_right.bind (run row11137Orientation.signs 2 0x32109041) = box11137_11_gram4_run0 :=
  box11137_11_gram4_run0_eq

private def box11137_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram4_run0 0 0 1 10 (132535497126085) false).map Grid.toRows)
private def box11137_11_gram4_left : Option (Grid 12) := box11137_11_gram4_leftRows.map Grid.ofRows
private theorem box11137_11_gram4_left_eq : splitChild? row11137Orientation.signs box11137_11_gram4_run0 0 0 1 10 (132535497126085) false = box11137_11_gram4_left := by decide +kernel

private def box11137_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram4_run0 0 0 1 10 (132535497126085) true).map Grid.toRows)
private def box11137_11_gram4_right : Option (Grid 12) := box11137_11_gram4_rightRows.map Grid.ofRows
private theorem box11137_11_gram4_right_eq : splitChild? row11137Orientation.signs box11137_11_gram4_run0 0 0 1 10 (132535497126085) true = box11137_11_gram4_right := by decide +kernel

private theorem box11137_11_gram5_run : box11137_11_gram4_left.bind (run row11137Orientation.signs 0 0x0) = box11137_11_gram4_left :=
  run_from_zero row11137Orientation.signs 0 box11137_11_gram4_left

private def box11137_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram4_left 0 0 1 10 (117041306804999) false).map Grid.toRows)
private def box11137_11_gram5_left : Option (Grid 12) := box11137_11_gram5_leftRows.map Grid.ofRows
private theorem box11137_11_gram5_left_eq : splitChild? row11137Orientation.signs box11137_11_gram4_left 0 0 1 10 (117041306804999) false = box11137_11_gram5_left := by decide +kernel

private def box11137_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram4_left 0 0 1 10 (117041306804999) true).map Grid.toRows)
private def box11137_11_gram5_right : Option (Grid 12) := box11137_11_gram5_rightRows.map Grid.ofRows
private theorem box11137_11_gram5_right_eq : splitChild? row11137Orientation.signs box11137_11_gram4_left 0 0 1 10 (117041306804999) true = box11137_11_gram5_right := by decide +kernel

private def box11137_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram5_left.bind (run row11137Orientation.signs 32 0xa287a2b582b572b5b2a5a243ba528571b27182717261a24151a021a0324051b7ba97b1974276a2b582b572b5b175a964b243a671b3a8b498b3a7ba975197509761a4a9649864976484a374a381a343a190a1a671867174803240431091a781a771a370a340a1a031))).map Grid.toRows)
private def box11137_11_gram6_run0 : Option (Grid 12) := box11137_11_gram6_run0Rows.map Grid.ofRows
private theorem box11137_11_gram6_run0_eq : (box11137_11_gram5_left.bind (run row11137Orientation.signs 32 0xa287a2b582b572b5b2a5a243ba528571b27182717261a24151a021a0324051b7ba97b1974276a2b582b572b5b175a964b243a671b3a8b498b3a7ba975197509761a4a9649864976484a374a381a343a190a1a671867174803240431091a781a771a370a340a1a031)) = box11137_11_gram6_run0 := by decide +kernel

private def box11137_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram6_run0.bind (run row11137Orientation.signs 20 0xa287a2b582b572b5b2a5a243ba528571b27182717261a24151a021a0324051b7ba97b1974276a2b5))).map Grid.toRows)
private def box11137_11_gram6_run32 : Option (Grid 12) := box11137_11_gram6_run32Rows.map Grid.ofRows
private theorem box11137_11_gram6_run32_eq : (box11137_11_gram6_run0.bind (run row11137Orientation.signs 20 0xa287a2b582b572b5b2a5a243ba528571b27182717261a24151a021a0324051b7ba97b1974276a2b5)) = box11137_11_gram6_run32 := by decide +kernel

private theorem box11137_11_gram6_run : box11137_11_gram5_left.bind (run row11137Orientation.signs 52 0xa287a2b582b572b5b2a5a243ba528571b27182717261a24151a021a0324051b7ba97b1974276a2b582b572b5b175a964b243a671b3a8b498b3a7ba975197509761a4a9649864976484a374a381a343a190a1a671867174803240431091a781a771a370a340a1a031) = box11137_11_gram6_run32 :=
  run_from_eq row11137Orientation.signs 32 20 0xa287a2b582b572b5b2a5a243ba528571b27182717261a24151a021a0324051b7ba97b1974276a2b582b572b5b175a964b243a671b3a8b498b3a7ba975197509761a4a9649864976484a374a381a343a190a1a671867174803240431091a781a771a370a340a1a031 box11137_11_gram6_run0_eq (box11137_11_gram6_run32_eq)

def box11137_11_gram6 : Tree 12 := .close 52 0xa287a2b582b572b5b2a5a243ba528571b27182717261a24151a021a0324051b7ba97b1974276a2b582b572b5b175a964b243a671b3a8b498b3a7ba975197509761a4a9649864976484a374a381a343a190a1a671867174803240431091a781a771a370a340a1a031
private theorem box11137_11_gram6_checked : box11137_11_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11137_11_gram6_run (by decide +kernel)

private def box11137_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram5_right.bind (run row11137Orientation.signs 5 0xa07365a1708181a351a3))).map Grid.toRows)
private def box11137_11_gram7_run0 : Option (Grid 12) := box11137_11_gram7_run0Rows.map Grid.ofRows
private theorem box11137_11_gram7_run0_eq : (box11137_11_gram5_right.bind (run row11137Orientation.signs 5 0xa07365a1708181a351a3)) = box11137_11_gram7_run0 := by decide +kernel

private theorem box11137_11_gram7_run : box11137_11_gram5_right.bind (run row11137Orientation.signs 5 0xa07365a1708181a351a3) = box11137_11_gram7_run0 :=
  box11137_11_gram7_run0_eq

private def box11137_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram7_run0 0 0 1 10 (124788401965542) false).map Grid.toRows)
private def box11137_11_gram7_left : Option (Grid 12) := box11137_11_gram7_leftRows.map Grid.ofRows
private theorem box11137_11_gram7_left_eq : splitChild? row11137Orientation.signs box11137_11_gram7_run0 0 0 1 10 (124788401965542) false = box11137_11_gram7_left := by decide +kernel

private def box11137_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram7_run0 0 0 1 10 (124788401965542) true).map Grid.toRows)
private def box11137_11_gram7_right : Option (Grid 12) := box11137_11_gram7_rightRows.map Grid.ofRows
private theorem box11137_11_gram7_right_eq : splitChild? row11137Orientation.signs box11137_11_gram7_run0 0 0 1 10 (124788401965542) true = box11137_11_gram7_right := by decide +kernel

private theorem box11137_11_gram8_run : box11137_11_gram7_left.bind (run row11137Orientation.signs 0 0x0) = box11137_11_gram7_left :=
  run_from_zero row11137Orientation.signs 0 box11137_11_gram7_left

private def box11137_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram7_left 0 0 1 10 (120914854385270) false).map Grid.toRows)
private def box11137_11_gram8_left : Option (Grid 12) := box11137_11_gram8_leftRows.map Grid.ofRows
private theorem box11137_11_gram8_left_eq : splitChild? row11137Orientation.signs box11137_11_gram7_left 0 0 1 10 (120914854385270) false = box11137_11_gram8_left := by decide +kernel

private def box11137_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram7_left 0 0 1 10 (120914854385270) true).map Grid.toRows)
private def box11137_11_gram8_right : Option (Grid 12) := box11137_11_gram8_rightRows.map Grid.ofRows
private theorem box11137_11_gram8_right_eq : splitChild? row11137Orientation.signs box11137_11_gram7_left 0 0 1 10 (120914854385270) true = box11137_11_gram8_right := by decide +kernel

private theorem box11137_11_gram9_run : box11137_11_gram8_left.bind (run row11137Orientation.signs 0 0x0) = box11137_11_gram8_left :=
  run_from_zero row11137Orientation.signs 0 box11137_11_gram8_left

private def box11137_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram8_left 0 0 1 10 (118978080595134) false).map Grid.toRows)
private def box11137_11_gram9_left : Option (Grid 12) := box11137_11_gram9_leftRows.map Grid.ofRows
private theorem box11137_11_gram9_left_eq : splitChild? row11137Orientation.signs box11137_11_gram8_left 0 0 1 10 (118978080595134) false = box11137_11_gram9_left := by decide +kernel

private def box11137_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram8_left 0 0 1 10 (118978080595134) true).map Grid.toRows)
private def box11137_11_gram9_right : Option (Grid 12) := box11137_11_gram9_rightRows.map Grid.ofRows
private theorem box11137_11_gram9_right_eq : splitChild? row11137Orientation.signs box11137_11_gram8_left 0 0 1 10 (118978080595134) true = box11137_11_gram9_right := by decide +kernel

private def box11137_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram9_left.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_11_gram10_run0 : Option (Grid 12) := box11137_11_gram10_run0Rows.map Grid.ofRows
private theorem box11137_11_gram10_run0_eq : (box11137_11_gram9_left.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_11_gram10_run0 := by decide +kernel

private theorem box11137_11_gram10_run : box11137_11_gram9_left.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_11_gram10_run0 :=
  box11137_11_gram10_run0_eq

def box11137_11_gram10 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_11_gram10_checked : box11137_11_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box11137_11_gram10_run (by decide +kernel)

private def box11137_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram9_right.bind (run row11137Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box11137_11_gram11_run0 : Option (Grid 12) := box11137_11_gram11_run0Rows.map Grid.ofRows
private theorem box11137_11_gram11_run0_eq : (box11137_11_gram9_right.bind (run row11137Orientation.signs 1 0x40a1)) = box11137_11_gram11_run0 := by decide +kernel

private theorem box11137_11_gram11_run : box11137_11_gram9_right.bind (run row11137Orientation.signs 1 0x40a1) = box11137_11_gram11_run0 :=
  box11137_11_gram11_run0_eq

private def box11137_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram11_run0 0 0 0 10 (20399602071589) false).map Grid.toRows)
private def box11137_11_gram11_left : Option (Grid 12) := box11137_11_gram11_leftRows.map Grid.ofRows
private theorem box11137_11_gram11_left_eq : splitChild? row11137Orientation.signs box11137_11_gram11_run0 0 0 0 10 (20399602071589) false = box11137_11_gram11_left := by decide +kernel

private def box11137_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram11_run0 0 0 0 10 (20399602071589) true).map Grid.toRows)
private def box11137_11_gram11_right : Option (Grid 12) := box11137_11_gram11_rightRows.map Grid.ofRows
private theorem box11137_11_gram11_right_eq : splitChild? row11137Orientation.signs box11137_11_gram11_run0 0 0 0 10 (20399602071589) true = box11137_11_gram11_right := by decide +kernel

private def box11137_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram11_left.bind (run row11137Orientation.signs 30 0x705350b250a2b052b2818271a23153a082a0b1a021a02170a240824021407230813071305320b0a850a8b08782a380a370a350a240a1a03132a0a240))).map Grid.toRows)
private def box11137_11_gram12_run0 : Option (Grid 12) := box11137_11_gram12_run0Rows.map Grid.ofRows
private theorem box11137_11_gram12_run0_eq : (box11137_11_gram11_left.bind (run row11137Orientation.signs 30 0x705350b250a2b052b2818271a23153a082a0b1a021a02170a240824021407230813071305320b0a850a8b08782a380a370a350a240a1a03132a0a240)) = box11137_11_gram12_run0 := by decide +kernel

private theorem box11137_11_gram12_run : box11137_11_gram11_left.bind (run row11137Orientation.signs 30 0x705350b250a2b052b2818271a23153a082a0b1a021a02170a240824021407230813071305320b0a850a8b08782a380a370a350a240a1a03132a0a240) = box11137_11_gram12_run0 :=
  box11137_11_gram12_run0_eq

def box11137_11_gram12 : Tree 12 := .close 30 0x705350b250a2b052b2818271a23153a082a0b1a021a02170a240824021407230813071305320b0a850a8b08782a380a370a350a240a1a03132a0a240
private theorem box11137_11_gram12_checked : box11137_11_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box11137_11_gram12_run (by decide +kernel)

private def box11137_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram11_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_11_gram13_run0 : Option (Grid 12) := box11137_11_gram13_run0Rows.map Grid.ofRows
private theorem box11137_11_gram13_run0_eq : (box11137_11_gram11_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_11_gram13_run0 := by decide +kernel

private theorem box11137_11_gram13_run : box11137_11_gram11_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_11_gram13_run0 :=
  box11137_11_gram13_run0_eq

def box11137_11_gram13 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_11_gram13_checked : box11137_11_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram13_run (by decide +kernel)

def box11137_11_gram11 : Tree 12 := .split 1 0x40a1 0 10 (20399602071589) box11137_11_gram12 box11137_11_gram13
private theorem box11137_11_gram11_checked : box11137_11_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box11137_11_gram11_run box11137_11_gram11_left_eq box11137_11_gram11_right_eq box11137_11_gram12_checked box11137_11_gram13_checked

def box11137_11_gram9 : Tree 12 := .split 0 0x0 1 10 (118978080595134) box11137_11_gram10 box11137_11_gram11
private theorem box11137_11_gram9_checked : box11137_11_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box11137_11_gram9_run box11137_11_gram9_left_eq box11137_11_gram9_right_eq box11137_11_gram10_checked box11137_11_gram11_checked

private def box11137_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram8_right.bind (run row11137Orientation.signs 1 0xa041))).map Grid.toRows)
private def box11137_11_gram14_run0 : Option (Grid 12) := box11137_11_gram14_run0Rows.map Grid.ofRows
private theorem box11137_11_gram14_run0_eq : (box11137_11_gram8_right.bind (run row11137Orientation.signs 1 0xa041)) = box11137_11_gram14_run0 := by decide +kernel

private theorem box11137_11_gram14_run : box11137_11_gram8_right.bind (run row11137Orientation.signs 1 0xa041) = box11137_11_gram14_run0 :=
  box11137_11_gram14_run0_eq

private def box11137_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram14_run0 0 0 1 10 (122851628175406) false).map Grid.toRows)
private def box11137_11_gram14_left : Option (Grid 12) := box11137_11_gram14_leftRows.map Grid.ofRows
private theorem box11137_11_gram14_left_eq : splitChild? row11137Orientation.signs box11137_11_gram14_run0 0 0 1 10 (122851628175406) false = box11137_11_gram14_left := by decide +kernel

private def box11137_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram14_run0 0 0 1 10 (122851628175406) true).map Grid.toRows)
private def box11137_11_gram14_right : Option (Grid 12) := box11137_11_gram14_rightRows.map Grid.ofRows
private theorem box11137_11_gram14_right_eq : splitChild? row11137Orientation.signs box11137_11_gram14_run0 0 0 1 10 (122851628175406) true = box11137_11_gram14_right := by decide +kernel

private def box11137_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram14_left.bind (run row11137Orientation.signs 6 0x927672a3324043a140a1a031))).map Grid.toRows)
private def box11137_11_gram15_run0 : Option (Grid 12) := box11137_11_gram15_run0Rows.map Grid.ofRows
private theorem box11137_11_gram15_run0_eq : (box11137_11_gram14_left.bind (run row11137Orientation.signs 6 0x927672a3324043a140a1a031)) = box11137_11_gram15_run0 := by decide +kernel

private theorem box11137_11_gram15_run : box11137_11_gram14_left.bind (run row11137Orientation.signs 6 0x927672a3324043a140a1a031) = box11137_11_gram15_run0 :=
  box11137_11_gram15_run0_eq

private def box11137_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram15_run0 0 0 0 10 (21209882163585) false).map Grid.toRows)
private def box11137_11_gram15_left : Option (Grid 12) := box11137_11_gram15_leftRows.map Grid.ofRows
private theorem box11137_11_gram15_left_eq : splitChild? row11137Orientation.signs box11137_11_gram15_run0 0 0 0 10 (21209882163585) false = box11137_11_gram15_left := by decide +kernel

private def box11137_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram15_run0 0 0 0 10 (21209882163585) true).map Grid.toRows)
private def box11137_11_gram15_right : Option (Grid 12) := box11137_11_gram15_rightRows.map Grid.ofRows
private theorem box11137_11_gram15_right_eq : splitChild? row11137Orientation.signs box11137_11_gram15_run0 0 0 0 10 (21209882163585) true = box11137_11_gram15_right := by decide +kernel

private def box11137_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram15_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b4839062b352b05243a17481b281408184a053a043a032a0b1a021a05340a2408240813054205320b0a850a8b087b295608482a380a370a350a240a1a031))).map Grid.toRows)
private def box11137_11_gram16_run0 : Option (Grid 12) := box11137_11_gram16_run0Rows.map Grid.ofRows
private theorem box11137_11_gram16_run0_eq : (box11137_11_gram15_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b4839062b352b05243a17481b281408184a053a043a032a0b1a021a05340a2408240813054205320b0a850a8b087b295608482a380a370a350a240a1a031)) = box11137_11_gram16_run0 := by decide +kernel

private def box11137_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram16_run0.bind (run row11137Orientation.signs 3 0xb09490749764))).map Grid.toRows)
private def box11137_11_gram16_run32 : Option (Grid 12) := box11137_11_gram16_run32Rows.map Grid.ofRows
private theorem box11137_11_gram16_run32_eq : (box11137_11_gram16_run0.bind (run row11137Orientation.signs 3 0xb09490749764)) = box11137_11_gram16_run32 := by decide +kernel

private theorem box11137_11_gram16_run : box11137_11_gram15_left.bind (run row11137Orientation.signs 35 0xb0949074976474a3b4839062b352b05243a17481b281408184a053a043a032a0b1a021a05340a2408240813054205320b0a850a8b087b295608482a380a370a350a240a1a031) = box11137_11_gram16_run32 :=
  run_from_eq row11137Orientation.signs 32 3 0xb0949074976474a3b4839062b352b05243a17481b281408184a053a043a032a0b1a021a05340a2408240813054205320b0a850a8b087b295608482a380a370a350a240a1a031 box11137_11_gram16_run0_eq (box11137_11_gram16_run32_eq)

def box11137_11_gram16 : Tree 12 := .close 35 0xb0949074976474a3b4839062b352b05243a17481b281408184a053a043a032a0b1a021a05340a2408240813054205320b0a850a8b087b295608482a380a370a350a240a1a031
private theorem box11137_11_gram16_checked : box11137_11_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box11137_11_gram16_run (by decide +kernel)

private def box11137_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram15_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_11_gram17_run0 : Option (Grid 12) := box11137_11_gram17_run0Rows.map Grid.ofRows
private theorem box11137_11_gram17_run0_eq : (box11137_11_gram15_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_11_gram17_run0 := by decide +kernel

private theorem box11137_11_gram17_run : box11137_11_gram15_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_11_gram17_run0 :=
  box11137_11_gram17_run0_eq

def box11137_11_gram17 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_11_gram17_checked : box11137_11_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram17_run (by decide +kernel)

def box11137_11_gram15 : Tree 12 := .split 6 0x927672a3324043a140a1a031 0 10 (21209882163585) box11137_11_gram16 box11137_11_gram17
private theorem box11137_11_gram15_checked : box11137_11_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box11137_11_gram15_run box11137_11_gram15_left_eq box11137_11_gram15_right_eq box11137_11_gram16_checked box11137_11_gram17_checked

private def box11137_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram14_right.bind (run row11137Orientation.signs 15 0x63a7536250626081a671324063a761a481a371a343a140a1a671a041a031))).map Grid.toRows)
private def box11137_11_gram18_run0 : Option (Grid 12) := box11137_11_gram18_run0Rows.map Grid.ofRows
private theorem box11137_11_gram18_run0_eq : (box11137_11_gram14_right.bind (run row11137Orientation.signs 15 0x63a7536250626081a671324063a761a481a371a343a140a1a671a041a031)) = box11137_11_gram18_run0 := by decide +kernel

private theorem box11137_11_gram18_run : box11137_11_gram14_right.bind (run row11137Orientation.signs 15 0x63a7536250626081a671324063a761a481a371a343a140a1a671a041a031) = box11137_11_gram18_run0 :=
  box11137_11_gram18_run0_eq

private def box11137_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram18_run0 0 0 0 10 (22017888254424) false).map Grid.toRows)
private def box11137_11_gram18_left : Option (Grid 12) := box11137_11_gram18_leftRows.map Grid.ofRows
private theorem box11137_11_gram18_left_eq : splitChild? row11137Orientation.signs box11137_11_gram18_run0 0 0 0 10 (22017888254424) false = box11137_11_gram18_left := by decide +kernel

private def box11137_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram18_run0 0 0 0 10 (22017888254424) true).map Grid.toRows)
private def box11137_11_gram18_right : Option (Grid 12) := box11137_11_gram18_rightRows.map Grid.ofRows
private theorem box11137_11_gram18_right_eq : splitChild? row11137Orientation.signs box11137_11_gram18_run0 0 0 0 10 (22017888254424) true = box11137_11_gram18_right := by decide +kernel

private def box11137_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram18_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b483b352b05243a17481b281b271726184a053a043a032a0b1a021a05340a24082408130713021305420b0a8b0879065608470a350a350a25362653280a140a1a03184a082a032a0a240))).map Grid.toRows)
private def box11137_11_gram19_run0 : Option (Grid 12) := box11137_11_gram19_run0Rows.map Grid.ofRows
private theorem box11137_11_gram19_run0_eq : (box11137_11_gram18_left.bind (run row11137Orientation.signs 32 0xb0949074976474a3b483b352b05243a17481b281b271726184a053a043a032a0b1a021a05340a24082408130713021305420b0a8b0879065608470a350a350a25362653280a140a1a03184a082a032a0a240)) = box11137_11_gram19_run0 := by decide +kernel

private def box11137_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram19_run0.bind (run row11137Orientation.signs 9 0xb0949074976474a3b483b352b05243a17481))).map Grid.toRows)
private def box11137_11_gram19_run32 : Option (Grid 12) := box11137_11_gram19_run32Rows.map Grid.ofRows
private theorem box11137_11_gram19_run32_eq : (box11137_11_gram19_run0.bind (run row11137Orientation.signs 9 0xb0949074976474a3b483b352b05243a17481)) = box11137_11_gram19_run32 := by decide +kernel

private theorem box11137_11_gram19_run : box11137_11_gram18_left.bind (run row11137Orientation.signs 41 0xb0949074976474a3b483b352b05243a17481b281b271726184a053a043a032a0b1a021a05340a24082408130713021305420b0a8b0879065608470a350a350a25362653280a140a1a03184a082a032a0a240) = box11137_11_gram19_run32 :=
  run_from_eq row11137Orientation.signs 32 9 0xb0949074976474a3b483b352b05243a17481b281b271726184a053a043a032a0b1a021a05340a24082408130713021305420b0a8b0879065608470a350a350a25362653280a140a1a03184a082a032a0a240 box11137_11_gram19_run0_eq (box11137_11_gram19_run32_eq)

def box11137_11_gram19 : Tree 12 := .close 41 0xb0949074976474a3b483b352b05243a17481b281b271726184a053a043a032a0b1a021a05340a24082408130713021305420b0a8b0879065608470a350a350a25362653280a140a1a03184a082a032a0a240
private theorem box11137_11_gram19_checked : box11137_11_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11137_11_gram19_run (by decide +kernel)

private def box11137_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram18_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031))).map Grid.toRows)
private def box11137_11_gram20_run0 : Option (Grid 12) := box11137_11_gram20_run0Rows.map Grid.ofRows
private theorem box11137_11_gram20_run0_eq : (box11137_11_gram18_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031)) = box11137_11_gram20_run0 := by decide +kernel

private theorem box11137_11_gram20_run : box11137_11_gram18_right.bind (run row11137Orientation.signs 6 0xa05250a151a0a24040a1a031) = box11137_11_gram20_run0 :=
  box11137_11_gram20_run0_eq

def box11137_11_gram20 : Tree 12 := .close 6 0xa05250a151a0a24040a1a031
private theorem box11137_11_gram20_checked : box11137_11_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram20_run (by decide +kernel)

def box11137_11_gram18 : Tree 12 := .split 15 0x63a7536250626081a671324063a761a481a371a343a140a1a671a041a031 0 10 (22017888254424) box11137_11_gram19 box11137_11_gram20
private theorem box11137_11_gram18_checked : box11137_11_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box11137_11_gram18_run box11137_11_gram18_left_eq box11137_11_gram18_right_eq box11137_11_gram19_checked box11137_11_gram20_checked

def box11137_11_gram14 : Tree 12 := .split 1 0xa041 1 10 (122851628175406) box11137_11_gram15 box11137_11_gram18
private theorem box11137_11_gram14_checked : box11137_11_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_11_gram14_run box11137_11_gram14_left_eq box11137_11_gram14_right_eq box11137_11_gram15_checked box11137_11_gram18_checked

def box11137_11_gram8 : Tree 12 := .split 0 0x0 1 10 (120914854385270) box11137_11_gram9 box11137_11_gram14
private theorem box11137_11_gram8_checked : box11137_11_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box11137_11_gram8_run box11137_11_gram8_left_eq box11137_11_gram8_right_eq box11137_11_gram9_checked box11137_11_gram14_checked

private def box11137_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram7_right.bind (run row11137Orientation.signs 20 0x549672a3a2636532324021309164748140817261324063a761a481a371a353a143a140a1a671a031))).map Grid.toRows)
private def box11137_11_gram21_run0 : Option (Grid 12) := box11137_11_gram21_run0Rows.map Grid.ofRows
private theorem box11137_11_gram21_run0_eq : (box11137_11_gram7_right.bind (run row11137Orientation.signs 20 0x549672a3a2636532324021309164748140817261324063a761a481a371a353a143a140a1a671a031)) = box11137_11_gram21_run0 := by decide +kernel

private theorem box11137_11_gram21_run : box11137_11_gram7_right.bind (run row11137Orientation.signs 20 0x549672a3a2636532324021309164748140817261324063a761a481a371a353a143a140a1a671a031) = box11137_11_gram21_run0 :=
  box11137_11_gram21_run0_eq

private def box11137_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram21_run0 0 0 1 10 (128661949545813) false).map Grid.toRows)
private def box11137_11_gram21_left : Option (Grid 12) := box11137_11_gram21_leftRows.map Grid.ofRows
private theorem box11137_11_gram21_left_eq : splitChild? row11137Orientation.signs box11137_11_gram21_run0 0 0 1 10 (128661949545813) false = box11137_11_gram21_left := by decide +kernel

private def box11137_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram21_run0 0 0 1 10 (128661949545813) true).map Grid.toRows)
private def box11137_11_gram21_right : Option (Grid 12) := box11137_11_gram21_rightRows.map Grid.ofRows
private theorem box11137_11_gram21_right_eq : splitChild? row11137Orientation.signs box11137_11_gram21_run0 0 0 1 10 (128661949545813) true = box11137_11_gram21_right := by decide +kernel

private def box11137_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram21_left.bind (run row11137Orientation.signs 3 0xa687867171a3))).map Grid.toRows)
private def box11137_11_gram22_run0 : Option (Grid 12) := box11137_11_gram22_run0Rows.map Grid.ofRows
private theorem box11137_11_gram22_run0_eq : (box11137_11_gram21_left.bind (run row11137Orientation.signs 3 0xa687867171a3)) = box11137_11_gram22_run0 := by decide +kernel

private theorem box11137_11_gram22_run : box11137_11_gram21_left.bind (run row11137Orientation.signs 3 0xa687867171a3) = box11137_11_gram22_run0 :=
  box11137_11_gram22_run0_eq

private def box11137_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram22_run0 0 0 1 10 (126725175755677) false).map Grid.toRows)
private def box11137_11_gram22_left : Option (Grid 12) := box11137_11_gram22_leftRows.map Grid.ofRows
private theorem box11137_11_gram22_left_eq : splitChild? row11137Orientation.signs box11137_11_gram22_run0 0 0 1 10 (126725175755677) false = box11137_11_gram22_left := by decide +kernel

private def box11137_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram22_run0 0 0 1 10 (126725175755677) true).map Grid.toRows)
private def box11137_11_gram22_right : Option (Grid 12) := box11137_11_gram22_rightRows.map Grid.ofRows
private theorem box11137_11_gram22_right_eq : splitChild? row11137Orientation.signs box11137_11_gram22_run0 0 0 1 10 (126725175755677) true = box11137_11_gram22_right := by decide +kernel

private def box11137_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram22_left.bind (run row11137Orientation.signs 11 0x93a7ba9791a4a964a671867163a761a45362a67171a3))).map Grid.toRows)
private def box11137_11_gram23_run0 : Option (Grid 12) := box11137_11_gram23_run0Rows.map Grid.ofRows
private theorem box11137_11_gram23_run0_eq : (box11137_11_gram22_left.bind (run row11137Orientation.signs 11 0x93a7ba9791a4a964a671867163a761a45362a67171a3)) = box11137_11_gram23_run0 := by decide +kernel

private theorem box11137_11_gram23_run : box11137_11_gram22_left.bind (run row11137Orientation.signs 11 0x93a7ba9791a4a964a671867163a761a45362a67171a3) = box11137_11_gram23_run0 :=
  box11137_11_gram23_run0_eq

private def box11137_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram23_run0 0 0 0 10 (22821873091385) false).map Grid.toRows)
private def box11137_11_gram23_left : Option (Grid 12) := box11137_11_gram23_leftRows.map Grid.ofRows
private theorem box11137_11_gram23_left_eq : splitChild? row11137Orientation.signs box11137_11_gram23_run0 0 0 0 10 (22821873091385) false = box11137_11_gram23_left := by decide +kernel

private def box11137_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_11_gram23_run0 0 0 0 10 (22821873091385) true).map Grid.toRows)
private def box11137_11_gram23_right : Option (Grid 12) := box11137_11_gram23_rightRows.map Grid.ofRows
private theorem box11137_11_gram23_right_eq : splitChild? row11137Orientation.signs box11137_11_gram23_run0 0 0 0 10 (22821873091385) true = box11137_11_gram23_right := by decide +kernel

private def box11137_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram23_left.bind (run row11137Orientation.signs 32 0x40b3b4a3b0a3ba83b352b05243a153a043a032a0b490b240a2405320b3a8b0a850a8b398b496b0a590a5b295b095b67590a4986490a380a350a38563924350a25362653240a1a03184a032a0a240))).map Grid.toRows)
private def box11137_11_gram24_run0 : Option (Grid 12) := box11137_11_gram24_run0Rows.map Grid.ofRows
private theorem box11137_11_gram24_run0_eq : (box11137_11_gram23_left.bind (run row11137Orientation.signs 32 0x40b3b4a3b0a3ba83b352b05243a153a043a032a0b490b240a2405320b3a8b0a850a8b398b496b0a590a5b295b095b67590a4986490a380a350a38563924350a25362653240a1a03184a032a0a240)) = box11137_11_gram24_run0 := by decide +kernel

private def box11137_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram24_run0.bind (run row11137Orientation.signs 7 0x40b3b4a3b0a3ba83b352b05243a1))).map Grid.toRows)
private def box11137_11_gram24_run32 : Option (Grid 12) := box11137_11_gram24_run32Rows.map Grid.ofRows
private theorem box11137_11_gram24_run32_eq : (box11137_11_gram24_run0.bind (run row11137Orientation.signs 7 0x40b3b4a3b0a3ba83b352b05243a1)) = box11137_11_gram24_run32 := by decide +kernel

private theorem box11137_11_gram24_run : box11137_11_gram23_left.bind (run row11137Orientation.signs 39 0x40b3b4a3b0a3ba83b352b05243a153a043a032a0b490b240a2405320b3a8b0a850a8b398b496b0a590a5b295b095b67590a4986490a380a350a38563924350a25362653240a1a03184a032a0a240) = box11137_11_gram24_run32 :=
  run_from_eq row11137Orientation.signs 32 7 0x40b3b4a3b0a3ba83b352b05243a153a043a032a0b490b240a2405320b3a8b0a850a8b398b496b0a590a5b295b095b67590a4986490a380a350a38563924350a25362653240a1a03184a032a0a240 box11137_11_gram24_run0_eq (box11137_11_gram24_run32_eq)

def box11137_11_gram24 : Tree 12 := .close 39 0x40b3b4a3b0a3ba83b352b05243a153a043a032a0b490b240a2405320b3a8b0a850a8b398b496b0a590a5b295b095b67590a4986490a380a350a38563924350a25362653240a1a03184a032a0a240
private theorem box11137_11_gram24_checked : box11137_11_gram24.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box11137_11_gram24_run (by decide +kernel)

private def box11137_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram23_right.bind (run row11137Orientation.signs 7 0xa052a24050a990a390a140a1a031))).map Grid.toRows)
private def box11137_11_gram25_run0 : Option (Grid 12) := box11137_11_gram25_run0Rows.map Grid.ofRows
private theorem box11137_11_gram25_run0_eq : (box11137_11_gram23_right.bind (run row11137Orientation.signs 7 0xa052a24050a990a390a140a1a031)) = box11137_11_gram25_run0 := by decide +kernel

private theorem box11137_11_gram25_run : box11137_11_gram23_right.bind (run row11137Orientation.signs 7 0xa052a24050a990a390a140a1a031) = box11137_11_gram25_run0 :=
  box11137_11_gram25_run0_eq

def box11137_11_gram25 : Tree 12 := .close 7 0xa052a24050a990a390a140a1a031
private theorem box11137_11_gram25_checked : box11137_11_gram25.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram25_run (by decide +kernel)

def box11137_11_gram23 : Tree 12 := .split 11 0x93a7ba9791a4a964a671867163a761a45362a67171a3 0 10 (22821873091385) box11137_11_gram24 box11137_11_gram25
private theorem box11137_11_gram23_checked : box11137_11_gram23.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11137_11_gram23_run box11137_11_gram23_left_eq box11137_11_gram23_right_eq box11137_11_gram24_checked box11137_11_gram25_checked

private def box11137_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram22_right.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97b19791a461a4a964916472a3b183807392435362a671324085a9b3a8b39893a7ba9761a4b384b184a964986484a374a381a371a370a350a243a140a1a671a031))).map Grid.toRows)
private def box11137_11_gram26_run0 : Option (Grid 12) := box11137_11_gram26_run0Rows.map Grid.ofRows
private theorem box11137_11_gram26_run0_eq : (box11137_11_gram22_right.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97b19791a461a4a964916472a3b183807392435362a671324085a9b3a8b39893a7ba9761a4b384b184a964986484a374a381a371a370a350a243a140a1a671a031)) = box11137_11_gram26_run0 := by decide +kernel

private def box11137_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram26_run0.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97))).map Grid.toRows)
private def box11137_11_gram26_run32 : Option (Grid 12) := box11137_11_gram26_run32Rows.map Grid.ofRows
private theorem box11137_11_gram26_run32_eq : (box11137_11_gram26_run0.bind (run row11137Orientation.signs 32 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97)) = box11137_11_gram26_run32 := by decide +kernel

private def box11137_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram26_run32.bind (run row11137Orientation.signs 8 0xb694b681b490b480b18090b890a3b073))).map Grid.toRows)
private def box11137_11_gram26_run64 : Option (Grid 12) := box11137_11_gram26_run64Rows.map Grid.ofRows
private theorem box11137_11_gram26_run64_eq : (box11137_11_gram26_run32.bind (run row11137Orientation.signs 8 0xb694b681b490b480b18090b890a3b073)) = box11137_11_gram26_run64 := by decide +kernel

private theorem box11137_11_gram26_run : box11137_11_gram22_right.bind (run row11137Orientation.signs 72 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97b19791a461a4a964916472a3b183807392435362a671324085a9b3a8b39893a7ba9761a4b384b184a964986484a374a381a371a370a350a243a140a1a671a031) = box11137_11_gram26_run64 :=
  run_from_eq row11137Orientation.signs 32 40 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97b19791a461a4a964916472a3b183807392435362a671324085a9b3a8b39893a7ba9761a4b384b184a964986484a374a381a371a370a350a243a140a1a671a031 box11137_11_gram26_run0_eq (run_from_eq row11137Orientation.signs 32 8 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97 box11137_11_gram26_run32_eq (box11137_11_gram26_run64_eq))

def box11137_11_gram26 : Tree 12 := .close 72 0xb694b681b490b480b18090b890a3b073b052b342b240b3a850a893a7ba97b497b197b496a96498649164b0738563536290625062b0526532b68160814081a6718671b271b0412130b3a850a863a7ba97b19791a461a4a964916472a3b183807392435362a671324085a9b3a8b39893a7ba9761a4b384b184a964986484a374a381a371a370a350a243a140a1a671a031
private theorem box11137_11_gram26_checked : box11137_11_gram26.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram26_run (by decide +kernel)

def box11137_11_gram22 : Tree 12 := .split 3 0xa687867171a3 1 10 (126725175755677) box11137_11_gram23 box11137_11_gram26
private theorem box11137_11_gram22_checked : box11137_11_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box11137_11_gram22_run box11137_11_gram22_left_eq box11137_11_gram22_right_eq box11137_11_gram23_checked box11137_11_gram26_checked

private def box11137_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram21_right.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671b271b04182403240b3a8b498b39893a763a7b197b17561a4b1849184a6749864976484a374a382a381a371a351a380a370a3504350a253a143a140a1a671a031))).map Grid.toRows)
private def box11137_11_gram27_run0 : Option (Grid 12) := box11137_11_gram27_run0Rows.map Grid.ofRows
private theorem box11137_11_gram27_run0_eq : (box11137_11_gram21_right.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671b271b04182403240b3a8b498b39893a763a7b197b17561a4b1849184a6749864976484a374a382a381a371a351a380a370a3504350a253a143a140a1a671a031)) = box11137_11_gram27_run0 := by decide +kernel

private def box11137_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram27_run0.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671))).map Grid.toRows)
private def box11137_11_gram27_run32 : Option (Grid 12) := box11137_11_gram27_run32Rows.map Grid.ofRows
private theorem box11137_11_gram27_run32_eq : (box11137_11_gram27_run0.bind (run row11137Orientation.signs 32 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671)) = box11137_11_gram27_run32 := by decide +kernel

private def box11137_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram27_run32.bind (run row11137Orientation.signs 3 0x40b8b496b694))).map Grid.toRows)
private def box11137_11_gram27_run64 : Option (Grid 12) := box11137_11_gram27_run64Rows.map Grid.ofRows
private theorem box11137_11_gram27_run64_eq : (box11137_11_gram27_run32.bind (run row11137Orientation.signs 3 0x40b8b496b694)) = box11137_11_gram27_run64 := by decide +kernel

private theorem box11137_11_gram27_run : box11137_11_gram21_right.bind (run row11137Orientation.signs 67 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671b271b04182403240b3a8b498b39893a763a7b197b17561a4b1849184a6749864976484a374a382a381a371a351a380a370a3504350a253a143a140a1a671a031) = box11137_11_gram27_run64 :=
  run_from_eq row11137Orientation.signs 32 35 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671b271b04182403240b3a8b498b39893a763a7b197b17561a4b1849184a6749864976484a374a382a381a371a351a380a370a3504350a253a143a140a1a671a031 box11137_11_gram27_run0_eq (run_from_eq row11137Orientation.signs 32 3 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671 box11137_11_gram27_run32_eq (box11137_11_gram27_run64_eq))

def box11137_11_gram27 : Tree 12 := .close 67 0x40b8b496b694b052b68140818671b2717261b1a0ba80218084b950a8b497b197b496217682b572b561a498649164b07380738563b24353625062b0526532b6816081a6718671b271b04182403240b3a8b498b39893a763a7b197b17561a4b1849184a6749864976484a374a382a381a371a351a380a370a3504350a253a143a140a1a671a031
private theorem box11137_11_gram27_checked : box11137_11_gram27.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram27_run (by decide +kernel)

def box11137_11_gram21 : Tree 12 := .split 20 0x549672a3a2636532324021309164748140817261324063a761a481a371a353a143a140a1a671a031 1 10 (128661949545813) box11137_11_gram22 box11137_11_gram27
private theorem box11137_11_gram21_checked : box11137_11_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box11137_11_gram21_run box11137_11_gram21_left_eq box11137_11_gram21_right_eq box11137_11_gram22_checked box11137_11_gram27_checked

def box11137_11_gram7 : Tree 12 := .split 5 0xa07365a1708181a351a3 1 10 (124788401965542) box11137_11_gram8 box11137_11_gram21
private theorem box11137_11_gram7_checked : box11137_11_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_11_gram7_run box11137_11_gram7_left_eq box11137_11_gram7_right_eq box11137_11_gram8_checked box11137_11_gram21_checked

def box11137_11_gram5 : Tree 12 := .split 0 0x0 1 10 (117041306804999) box11137_11_gram6 box11137_11_gram7
private theorem box11137_11_gram5_checked : box11137_11_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11137_11_gram5_run box11137_11_gram5_left_eq box11137_11_gram5_right_eq box11137_11_gram6_checked box11137_11_gram7_checked

private def box11137_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_11_gram4_right.bind (run row11137Orientation.signs 1 0xa031))).map Grid.toRows)
private def box11137_11_gram28_run0 : Option (Grid 12) := box11137_11_gram28_run0Rows.map Grid.ofRows
private theorem box11137_11_gram28_run0_eq : (box11137_11_gram4_right.bind (run row11137Orientation.signs 1 0xa031)) = box11137_11_gram28_run0 := by decide +kernel

private theorem box11137_11_gram28_run : box11137_11_gram4_right.bind (run row11137Orientation.signs 1 0xa031) = box11137_11_gram28_run0 :=
  box11137_11_gram28_run0_eq

def box11137_11_gram28 : Tree 12 := .close 1 0xa031
private theorem box11137_11_gram28_checked : box11137_11_gram28.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box11137_11_gram28_run (by decide +kernel)

def box11137_11_gram4 : Tree 12 := .split 2 0x32109041 1 10 (132535497126085) box11137_11_gram5 box11137_11_gram28
private theorem box11137_11_gram4_checked : box11137_11_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_11_gram4_run box11137_11_gram4_left_eq box11137_11_gram4_right_eq box11137_11_gram5_checked box11137_11_gram28_checked

def box11137_11_gram0 : Tree 12 := .split 14 0x402185a995b795a753a7ba97b38493846384b1849864a083a1425142 1 10 (101547116483913) box11137_11_gram1 box11137_11_gram4
private theorem box11137_11_gram0_checked : box11137_11_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_11_start = true :=
  Tree.checkToFrom_split_eq box11137_11_gram0_run box11137_11_gram0_left_eq box11137_11_gram0_right_eq box11137_11_gram1_checked box11137_11_gram4_checked

def box11137_11 : CoherenceTree 12 := .box box11137_11_gram0

theorem box11137_11_checked : box11137_11.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11137_11_gram0)
    box11137_11_start_eq box11137_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
