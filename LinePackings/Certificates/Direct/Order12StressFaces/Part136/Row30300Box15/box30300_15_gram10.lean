module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

/-! # Gram checks for row 30300 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram6_right.bind (run row30300Orientation.signs 3 0x965153868564))).map Grid.toRows)
private def box30300_15_gram10_run0 : Option (Grid 12) := box30300_15_gram10_run0Rows.map Grid.ofRows
private theorem box30300_15_gram10_run0_eq : (box30300_15_gram6_right.bind (run row30300Orientation.signs 3 0x965153868564)) = box30300_15_gram10_run0 := by decide +kernel

private theorem box30300_15_gram10_run : box30300_15_gram6_right.bind (run row30300Orientation.signs 3 0x965153868564) = box30300_15_gram10_run0 :=
  box30300_15_gram10_run0_eq

private def box30300_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram10_run0 0 0 4 5 (81330347418106) false).map Grid.toRows)
private def box30300_15_gram10_left : Option (Grid 12) := box30300_15_gram10_leftRows.map Grid.ofRows
private theorem box30300_15_gram10_left_eq : splitChild? row30300Orientation.signs box30300_15_gram10_run0 0 0 4 5 (81330347418106) false = box30300_15_gram10_left := by decide +kernel

private def box30300_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram10_run0 0 0 4 5 (81330347418106) true).map Grid.toRows)
private def box30300_15_gram10_right : Option (Grid 12) := box30300_15_gram10_rightRows.map Grid.ofRows
private theorem box30300_15_gram10_right_eq : splitChild? row30300Orientation.signs box30300_15_gram10_run0 0 0 4 5 (81330347418106) true = box30300_15_gram10_right := by decide +kernel

private def box30300_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram10_left.bind (run row30300Orientation.signs 9 0x603232103165215421944265619496549154))).map Grid.toRows)
private def box30300_15_gram11_run0 : Option (Grid 12) := box30300_15_gram11_run0Rows.map Grid.ofRows
private theorem box30300_15_gram11_run0_eq : (box30300_15_gram10_left.bind (run row30300Orientation.signs 9 0x603232103165215421944265619496549154)) = box30300_15_gram11_run0 := by decide +kernel

private theorem box30300_15_gram11_run : box30300_15_gram10_left.bind (run row30300Orientation.signs 9 0x603232103165215421944265619496549154) = box30300_15_gram11_run0 :=
  box30300_15_gram11_run0_eq

private def box30300_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram11_run0 0 0 5 6 (58856783884585) false).map Grid.toRows)
private def box30300_15_gram11_left : Option (Grid 12) := box30300_15_gram11_leftRows.map Grid.ofRows
private theorem box30300_15_gram11_left_eq : splitChild? row30300Orientation.signs box30300_15_gram11_run0 0 0 5 6 (58856783884585) false = box30300_15_gram11_left := by decide +kernel

private def box30300_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram11_run0 0 0 5 6 (58856783884585) true).map Grid.toRows)
private def box30300_15_gram11_right : Option (Grid 12) := box30300_15_gram11_rightRows.map Grid.ofRows
private theorem box30300_15_gram11_right_eq : splitChild? row30300Orientation.signs box30300_15_gram11_run0 0 0 5 6 (58856783884585) true = box30300_15_gram11_right := by decide +kernel

private def box30300_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram11_left.bind (run row30300Orientation.signs 32 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061321093b8b198b098b3a7a365a1653165816480526032ba61b8615361905131203210b198a6858265816531652165819461949864856496545362506253615061))).map Grid.toRows)
private def box30300_15_gram12_run0 : Option (Grid 12) := box30300_15_gram12_run0Rows.map Grid.ofRows
private theorem box30300_15_gram12_run0_eq : (box30300_15_gram11_left.bind (run row30300Orientation.signs 32 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061321093b8b198b098b3a7a365a1653165816480526032ba61b8615361905131203210b198a6858265816531652165819461949864856496545362506253615061)) = box30300_15_gram12_run0 := by decide +kernel

private def box30300_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram12_run0.bind (run row30300Orientation.signs 32 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061))).map Grid.toRows)
private def box30300_15_gram12_run32 : Option (Grid 12) := box30300_15_gram12_run32Rows.map Grid.ofRows
private theorem box30300_15_gram12_run32_eq : (box30300_15_gram12_run0.bind (run row30300Orientation.signs 32 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061)) = box30300_15_gram12_run32 := by decide +kernel

private def box30300_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram12_run32.bind (run row30300Orientation.signs 13 0x51b9b198b8968194986496b381b3b563b163b53263b1b8619361))).map Grid.toRows)
private def box30300_15_gram12_run64 : Option (Grid 12) := box30300_15_gram12_run64Rows.map Grid.ofRows
private theorem box30300_15_gram12_run64_eq : (box30300_15_gram12_run32.bind (run row30300Orientation.signs 13 0x51b9b198b8968194986496b381b3b563b163b53263b1b8619361)) = box30300_15_gram12_run64 := by decide +kernel

private theorem box30300_15_gram12_run : box30300_15_gram11_left.bind (run row30300Orientation.signs 77 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061321093b8b198b098b3a7a365a1653165816480526032ba61b8615361905131203210b198a6858265816531652165819461949864856496545362506253615061) = box30300_15_gram12_run64 :=
  run_from_eq row30300Orientation.signs 32 45 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061321093b8b198b098b3a7a365a1653165816480526032ba61b8615361905131203210b198a6858265816531652165819461949864856496545362506253615061 box30300_15_gram12_run0_eq (run_from_eq row30300Orientation.signs 32 13 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061 box30300_15_gram12_run32_eq (box30300_15_gram12_run64_eq))

def box30300_15_gram12 : Tree 12 := .close 77 0x51b9b198b8968194986496b381b3b563b163b53263b1b86193615361b230321053a86398b198b098a3b7b3a793b631b68093b163ba71ba61b861b361936190517130b198a3b7b3a793b670b3b16350626032ba61b861b3615061321093b8b198b098b3a7a365a1653165816480526032ba61b8615361905131203210b198a6858265816531652165819461949864856496545362506253615061
private theorem box30300_15_gram12_checked : box30300_15_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram12_run (by decide +kernel)

private def box30300_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram11_right.bind (run row30300Orientation.signs 32 0xb098b3a7b163ba61b3a7b163ba61b3a7b163ba6180929051b3a7a365a1653165925450626032ba615361502131203210b198a6858265426581653165216581946194986485649654))).map Grid.toRows)
private def box30300_15_gram13_run0 : Option (Grid 12) := box30300_15_gram13_run0Rows.map Grid.ofRows
private theorem box30300_15_gram13_run0_eq : (box30300_15_gram11_right.bind (run row30300Orientation.signs 32 0xb098b3a7b163ba61b3a7b163ba61b3a7b163ba6180929051b3a7a365a1653165925450626032ba615361502131203210b198a6858265426581653165216581946194986485649654)) = box30300_15_gram13_run0 := by decide +kernel

private def box30300_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram13_run0.bind (run row30300Orientation.signs 4 0xb098b3a7b163ba61))).map Grid.toRows)
private def box30300_15_gram13_run32 : Option (Grid 12) := box30300_15_gram13_run32Rows.map Grid.ofRows
private theorem box30300_15_gram13_run32_eq : (box30300_15_gram13_run0.bind (run row30300Orientation.signs 4 0xb098b3a7b163ba61)) = box30300_15_gram13_run32 := by decide +kernel

private theorem box30300_15_gram13_run : box30300_15_gram11_right.bind (run row30300Orientation.signs 36 0xb098b3a7b163ba61b3a7b163ba61b3a7b163ba6180929051b3a7a365a1653165925450626032ba615361502131203210b198a6858265426581653165216581946194986485649654) = box30300_15_gram13_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0xb098b3a7b163ba61b3a7b163ba61b3a7b163ba6180929051b3a7a365a1653165925450626032ba615361502131203210b198a6858265426581653165216581946194986485649654 box30300_15_gram13_run0_eq (box30300_15_gram13_run32_eq)

private def box30300_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram13_run32 0 0 4 5 (76184949871655) false).map Grid.toRows)
private def box30300_15_gram13_left : Option (Grid 12) := box30300_15_gram13_leftRows.map Grid.ofRows
private theorem box30300_15_gram13_left_eq : splitChild? row30300Orientation.signs box30300_15_gram13_run32 0 0 4 5 (76184949871655) false = box30300_15_gram13_left := by decide +kernel

private def box30300_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram13_run32 0 0 4 5 (76184949871655) true).map Grid.toRows)
private def box30300_15_gram13_right : Option (Grid 12) := box30300_15_gram13_rightRows.map Grid.ofRows
private theorem box30300_15_gram13_right_eq : splitChild? row30300Orientation.signs box30300_15_gram13_run32 0 0 4 5 (76184949871655) true = box30300_15_gram13_right := by decide +kernel

private def box30300_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram13_left.bind (run row30300Orientation.signs 15 0xa3b7a365ba61b3615361312053a831b6b196a68521656194856496549154))).map Grid.toRows)
private def box30300_15_gram14_run0 : Option (Grid 12) := box30300_15_gram14_run0Rows.map Grid.ofRows
private theorem box30300_15_gram14_run0_eq : (box30300_15_gram13_left.bind (run row30300Orientation.signs 15 0xa3b7a365ba61b3615361312053a831b6b196a68521656194856496549154)) = box30300_15_gram14_run0 := by decide +kernel

private theorem box30300_15_gram14_run : box30300_15_gram13_left.bind (run row30300Orientation.signs 15 0xa3b7a365ba61b3615361312053a831b6b196a68521656194856496549154) = box30300_15_gram14_run0 :=
  box30300_15_gram14_run0_eq

def box30300_15_gram14 : Tree 12 := .close 15 0xa3b7a365ba61b3615361312053a831b6b196a68521656194856496549154
private theorem box30300_15_gram14_checked : box30300_15_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram14_run (by decide +kernel)

private def box30300_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram13_right.bind (run row30300Orientation.signs 32 0x653163b993b831b853a8b198a3b7b3a781b3ba71ba61b361a361936153617130312093b831b8b3a7b896b196a685a1658165216561949864856496549154815470b3b163ba61b361))).map Grid.toRows)
private def box30300_15_gram15_run0 : Option (Grid 12) := box30300_15_gram15_run0Rows.map Grid.ofRows
private theorem box30300_15_gram15_run0_eq : (box30300_15_gram13_right.bind (run row30300Orientation.signs 32 0x653163b993b831b853a8b198a3b7b3a781b3ba71ba61b361a361936153617130312093b831b8b3a7b896b196a685a1658165216561949864856496549154815470b3b163ba61b361)) = box30300_15_gram15_run0 := by decide +kernel

private def box30300_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram15_run0.bind (run row30300Orientation.signs 4 0x653163b993b831b8))).map Grid.toRows)
private def box30300_15_gram15_run32 : Option (Grid 12) := box30300_15_gram15_run32Rows.map Grid.ofRows
private theorem box30300_15_gram15_run32_eq : (box30300_15_gram15_run0.bind (run row30300Orientation.signs 4 0x653163b993b831b8)) = box30300_15_gram15_run32 := by decide +kernel

private theorem box30300_15_gram15_run : box30300_15_gram13_right.bind (run row30300Orientation.signs 36 0x653163b993b831b853a8b198a3b7b3a781b3ba71ba61b361a361936153617130312093b831b8b3a7b896b196a685a1658165216561949864856496549154815470b3b163ba61b361) = box30300_15_gram15_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x653163b993b831b853a8b198a3b7b3a781b3ba71ba61b361a361936153617130312093b831b8b3a7b896b196a685a1658165216561949864856496549154815470b3b163ba61b361 box30300_15_gram15_run0_eq (box30300_15_gram15_run32_eq)

def box30300_15_gram15 : Tree 12 := .close 36 0x653163b993b831b853a8b198a3b7b3a781b3ba71ba61b361a361936153617130312093b831b8b3a7b896b196a685a1658165216561949864856496549154815470b3b163ba61b361
private theorem box30300_15_gram15_checked : box30300_15_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram15_run (by decide +kernel)

def box30300_15_gram13 : Tree 12 := .split 36 0xb098b3a7b163ba61b3a7b163ba61b3a7b163ba6180929051b3a7a365a1653165925450626032ba615361502131203210b198a6858265426581653165216581946194986485649654 4 5 (76184949871655) box30300_15_gram14 box30300_15_gram15
private theorem box30300_15_gram13_checked : box30300_15_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram13_run box30300_15_gram13_left_eq box30300_15_gram13_right_eq box30300_15_gram14_checked box30300_15_gram15_checked

def box30300_15_gram11 : Tree 12 := .split 9 0x603232103165215421944265619496549154 5 6 (58856783884585) box30300_15_gram12 box30300_15_gram13
private theorem box30300_15_gram11_checked : box30300_15_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram11_run box30300_15_gram11_left_eq box30300_15_gram11_right_eq box30300_15_gram12_checked box30300_15_gram13_checked

private def box30300_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram10_right.bind (run row30300Orientation.signs 11 0x2194a96453619386a685426531656194856496549154))).map Grid.toRows)
private def box30300_15_gram16_run0 : Option (Grid 12) := box30300_15_gram16_run0Rows.map Grid.ofRows
private theorem box30300_15_gram16_run0_eq : (box30300_15_gram10_right.bind (run row30300Orientation.signs 11 0x2194a96453619386a685426531656194856496549154)) = box30300_15_gram16_run0 := by decide +kernel

private theorem box30300_15_gram16_run : box30300_15_gram10_right.bind (run row30300Orientation.signs 11 0x2194a96453619386a685426531656194856496549154) = box30300_15_gram16_run0 :=
  box30300_15_gram16_run0_eq

private def box30300_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram16_run0 0 0 5 6 (58856783884585) false).map Grid.toRows)
private def box30300_15_gram16_left : Option (Grid 12) := box30300_15_gram16_leftRows.map Grid.ofRows
private theorem box30300_15_gram16_left_eq : splitChild? row30300Orientation.signs box30300_15_gram16_run0 0 0 5 6 (58856783884585) false = box30300_15_gram16_left := by decide +kernel

private def box30300_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram16_run0 0 0 5 6 (58856783884585) true).map Grid.toRows)
private def box30300_15_gram16_right : Option (Grid 12) := box30300_15_gram16_rightRows.map Grid.ofRows
private theorem box30300_15_gram16_right_eq : splitChild? row30300Orientation.signs box30300_15_gram16_run0 0 0 5 6 (58856783884585) true = box30300_15_gram16_right := by decide +kernel

private def box30300_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram16_left.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051b3a793b6a365b1635062ba61936153615061b3a7a365a16531656032ba61536131203210b198b496b196a685a165816531652165619498648564a65496545362))).map Grid.toRows)
private def box30300_15_gram17_run0 : Option (Grid 12) := box30300_15_gram17_run0Rows.map Grid.ofRows
private theorem box30300_15_gram17_run0_eq : (box30300_15_gram16_left.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051b3a793b6a365b1635062ba61936153615061b3a7a365a16531656032ba61536131203210b198b496b196a685a165816531652165619498648564a65496545362)) = box30300_15_gram17_run0 := by decide +kernel

private def box30300_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram17_run0.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051))).map Grid.toRows)
private def box30300_15_gram17_run32 : Option (Grid 12) := box30300_15_gram17_run32Rows.map Grid.ofRows
private theorem box30300_15_gram17_run32_eq : (box30300_15_gram17_run0.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051)) = box30300_15_gram17_run32 := by decide +kernel

private def box30300_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram17_run32.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a7))).map Grid.toRows)
private def box30300_15_gram17_run64 : Option (Grid 12) := box30300_15_gram17_run64Rows.map Grid.ofRows
private theorem box30300_15_gram17_run64_eq : (box30300_15_gram17_run32.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a7)) = box30300_15_gram17_run64 := by decide +kernel

private def box30300_15_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram17_run64.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71))).map Grid.toRows)
private def box30300_15_gram17_run96 : Option (Grid 12) := box30300_15_gram17_run96Rows.map Grid.ofRows
private theorem box30300_15_gram17_run96_eq : (box30300_15_gram17_run64.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71)) = box30300_15_gram17_run96 := by decide +kernel

private def box30300_15_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram17_run96.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71))).map Grid.toRows)
private def box30300_15_gram17_run128 : Option (Grid 12) := box30300_15_gram17_run128Rows.map Grid.ofRows
private theorem box30300_15_gram17_run128_eq : (box30300_15_gram17_run96.bind (run row30300Orientation.signs 32 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71)) = box30300_15_gram17_run128 := by decide +kernel

private def box30300_15_gram17_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram17_run128.bind (run row30300Orientation.signs 7 0xb1a7a1b5ba95b19571b3ba73b563))).map Grid.toRows)
private def box30300_15_gram17_run160 : Option (Grid 12) := box30300_15_gram17_run160Rows.map Grid.ofRows
private theorem box30300_15_gram17_run160_eq : (box30300_15_gram17_run128.bind (run row30300Orientation.signs 7 0xb1a7a1b5ba95b19571b3ba73b563)) = box30300_15_gram17_run160 := by decide +kernel

private theorem box30300_15_gram17_run : box30300_15_gram16_left.bind (run row30300Orientation.signs 167 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051b3a793b6a365b1635062ba61936153615061b3a7a365a16531656032ba61536131203210b198b496b196a685a165816531652165619498648564a65496545362) = box30300_15_gram17_run160 :=
  run_from_eq row30300Orientation.signs 32 135 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051b3a793b6a365b1635062ba61936153615061b3a7a365a16531656032ba61536131203210b198b496b196a685a165816531652165619498648564a65496545362 box30300_15_gram17_run0_eq (run_from_eq row30300Orientation.signs 32 103 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051 box30300_15_gram17_run32_eq (run_from_eq row30300Orientation.signs 32 71 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a7 box30300_15_gram17_run64_eq (run_from_eq row30300Orientation.signs 32 39 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71 box30300_15_gram17_run96_eq (run_from_eq row30300Orientation.signs 32 7 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71 box30300_15_gram17_run128_eq (box30300_15_gram17_run160_eq)))))

def box30300_15_gram17 : Tree 12 := .close 167 0xb1a7a1b5ba95b19571b3ba73b563b16363b2b362b5325361a980b230b3203120321053a8b098a3b7b3a731b6b195a3652165a0656194b864986496b38093a073b563b263b1636032a6b163b1ba71ba6193615361506190517130b320321053a8b598b098a3b7b3a793b631b6b495b465a365a165b194b86470b38093b563b263b163536250626032a6b163b1ba71ba61b361936153615061905171303210b5986398b098b3a793b631b6b465a365b194b86470b38093b563b163536250626032ba61b361536132106398b098b3a793b631b6b465b1948093b563b163ba6193b8b3a7b465b194b563b163ba71ba617130b3a7b465b19470b3b563b163ba61b098b3a7b4658093b563b163ba619051b3a793b6a365b1635062ba61936153615061b3a7a365a16531656032ba61536131203210b198b496b196a685a165816531652165619498648564a65496545362
private theorem box30300_15_gram17_checked : box30300_15_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram17_run (by decide +kernel)

private def box30300_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram16_right.bind (run row30300Orientation.signs 24 0xb163b3a7ba61b163b3a7ba61a3655361a16531655361312053a8b198b196a685a36581652165619498648564a6549654))).map Grid.toRows)
private def box30300_15_gram18_run0 : Option (Grid 12) := box30300_15_gram18_run0Rows.map Grid.ofRows
private theorem box30300_15_gram18_run0_eq : (box30300_15_gram16_right.bind (run row30300Orientation.signs 24 0xb163b3a7ba61b163b3a7ba61a3655361a16531655361312053a8b198b196a685a36581652165619498648564a6549654)) = box30300_15_gram18_run0 := by decide +kernel

private theorem box30300_15_gram18_run : box30300_15_gram16_right.bind (run row30300Orientation.signs 24 0xb163b3a7ba61b163b3a7ba61a3655361a16531655361312053a8b198b196a685a36581652165619498648564a6549654) = box30300_15_gram18_run0 :=
  box30300_15_gram18_run0_eq

private def box30300_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram18_run0 0 0 4 5 (86475744964556) false).map Grid.toRows)
private def box30300_15_gram18_left : Option (Grid 12) := box30300_15_gram18_leftRows.map Grid.ofRows
private theorem box30300_15_gram18_left_eq : splitChild? row30300Orientation.signs box30300_15_gram18_run0 0 0 4 5 (86475744964556) false = box30300_15_gram18_left := by decide +kernel

private def box30300_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram18_run0 0 0 4 5 (86475744964556) true).map Grid.toRows)
private def box30300_15_gram18_right : Option (Grid 12) := box30300_15_gram18_rightRows.map Grid.ofRows
private theorem box30300_15_gram18_right_eq : splitChild? row30300Orientation.signs box30300_15_gram18_run0 0 0 4 5 (86475744964556) true = box30300_15_gram18_right := by decide +kernel

private def box30300_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram18_left.bind (run row30300Orientation.signs 29 0x653163b993b831b853a8a3b7b3a78154ba73ba61b361a361936153613120b198b896b196a195a985a68531652165619498648564a95496549154))).map Grid.toRows)
private def box30300_15_gram19_run0 : Option (Grid 12) := box30300_15_gram19_run0Rows.map Grid.ofRows
private theorem box30300_15_gram19_run0_eq : (box30300_15_gram18_left.bind (run row30300Orientation.signs 29 0x653163b993b831b853a8a3b7b3a78154ba73ba61b361a361936153613120b198b896b196a195a985a68531652165619498648564a95496549154)) = box30300_15_gram19_run0 := by decide +kernel

private theorem box30300_15_gram19_run : box30300_15_gram18_left.bind (run row30300Orientation.signs 29 0x653163b993b831b853a8a3b7b3a78154ba73ba61b361a361936153613120b198b896b196a195a985a68531652165619498648564a95496549154) = box30300_15_gram19_run0 :=
  box30300_15_gram19_run0_eq

def box30300_15_gram19 : Tree 12 := .close 29 0x653163b993b831b853a8a3b7b3a78154ba73ba61b361a361936153613120b198b896b196a195a985a68531652165619498648564a95496549154
private theorem box30300_15_gram19_checked : box30300_15_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram19_run (by decide +kernel)

private def box30300_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram18_right.bind (run row30300Orientation.signs 26 0x53a8a3b7ba61b3615361312031b8b198b3a7b896b196a195a985a685a36581652165619498648564a954a654965491548154ba61))).map Grid.toRows)
private def box30300_15_gram20_run0 : Option (Grid 12) := box30300_15_gram20_run0Rows.map Grid.ofRows
private theorem box30300_15_gram20_run0_eq : (box30300_15_gram18_right.bind (run row30300Orientation.signs 26 0x53a8a3b7ba61b3615361312031b8b198b3a7b896b196a195a985a685a36581652165619498648564a954a654965491548154ba61)) = box30300_15_gram20_run0 := by decide +kernel

private theorem box30300_15_gram20_run : box30300_15_gram18_right.bind (run row30300Orientation.signs 26 0x53a8a3b7ba61b3615361312031b8b198b3a7b896b196a195a985a685a36581652165619498648564a954a654965491548154ba61) = box30300_15_gram20_run0 :=
  box30300_15_gram20_run0_eq

def box30300_15_gram20 : Tree 12 := .close 26 0x53a8a3b7ba61b3615361312031b8b198b3a7b896b196a195a985a685a36581652165619498648564a954a654965491548154ba61
private theorem box30300_15_gram20_checked : box30300_15_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram20_run (by decide +kernel)

def box30300_15_gram18 : Tree 12 := .split 24 0xb163b3a7ba61b163b3a7ba61a3655361a16531655361312053a8b198b196a685a36581652165619498648564a6549654 4 5 (86475744964556) box30300_15_gram19 box30300_15_gram20
private theorem box30300_15_gram18_checked : box30300_15_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram18_run box30300_15_gram18_left_eq box30300_15_gram18_right_eq box30300_15_gram19_checked box30300_15_gram20_checked

def box30300_15_gram16 : Tree 12 := .split 11 0x2194a96453619386a685426531656194856496549154 5 6 (58856783884585) box30300_15_gram17 box30300_15_gram18
private theorem box30300_15_gram16_checked : box30300_15_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram16_run box30300_15_gram16_left_eq box30300_15_gram16_right_eq box30300_15_gram17_checked box30300_15_gram18_checked

def box30300_15_gram10 : Tree 12 := .split 3 0x965153868564 4 5 (81330347418106) box30300_15_gram11 box30300_15_gram16
theorem box30300_15_gram10_checked : box30300_15_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram10_run box30300_15_gram10_left_eq box30300_15_gram10_right_eq box30300_15_gram11_checked box30300_15_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
