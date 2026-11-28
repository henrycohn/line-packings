module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

/-! # Gram checks for row 30300 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_2_gram76_run : box30300_2_gram75_left.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram75_left :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram75_left

private def box30300_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram75_left 0 0 5 6 (46750287775626) false).map Grid.toRows)
private def box30300_2_gram76_left : Option (Grid 12) := box30300_2_gram76_leftRows.map Grid.ofRows
private theorem box30300_2_gram76_left_eq : splitChild? row30300Orientation.signs box30300_2_gram75_left 0 0 5 6 (46750287775626) false = box30300_2_gram76_left := by decide +kernel

private def box30300_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram75_left 0 0 5 6 (46750287775626) true).map Grid.toRows)
private def box30300_2_gram76_right : Option (Grid 12) := box30300_2_gram76_rightRows.map Grid.ofRows
private theorem box30300_2_gram76_right_eq : splitChild? row30300Orientation.signs box30300_2_gram75_left 0 0 5 6 (46750287775626) true = box30300_2_gram76_right := by decide +kernel

private def box30300_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram76_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062))).map Grid.toRows)
private def box30300_2_gram77_run0 : Option (Grid 12) := box30300_2_gram77_run0Rows.map Grid.ofRows
private theorem box30300_2_gram77_run0_eq : (box30300_2_gram76_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062)) = box30300_2_gram77_run0 := by decide +kernel

private theorem box30300_2_gram77_run : box30300_2_gram76_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062) = box30300_2_gram77_run0 :=
  box30300_2_gram77_run0_eq

private def box30300_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram77_run0 0 0 4 5 (128280456769822) false).map Grid.toRows)
private def box30300_2_gram77_left : Option (Grid 12) := box30300_2_gram77_leftRows.map Grid.ofRows
private theorem box30300_2_gram77_left_eq : splitChild? row30300Orientation.signs box30300_2_gram77_run0 0 0 4 5 (128280456769822) false = box30300_2_gram77_left := by decide +kernel

private def box30300_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram77_run0 0 0 4 5 (128280456769822) true).map Grid.toRows)
private def box30300_2_gram77_right : Option (Grid 12) := box30300_2_gram77_rightRows.map Grid.ofRows
private theorem box30300_2_gram77_right_eq : splitChild? row30300Orientation.signs box30300_2_gram77_run0 0 0 4 5 (128280456769822) true = box30300_2_gram77_right := by decide +kernel

private def box30300_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram77_left.bind (run row30300Orientation.signs 32 0x6032215031203210506121506032506131203210b59831656194986450626032965121506194b063506196516051321093863165619496549651b594b194219485649154))).map Grid.toRows)
private def box30300_2_gram78_run0 : Option (Grid 12) := box30300_2_gram78_run0Rows.map Grid.ofRows
private theorem box30300_2_gram78_run0_eq : (box30300_2_gram77_left.bind (run row30300Orientation.signs 32 0x6032215031203210506121506032506131203210b59831656194986450626032965121506194b063506196516051321093863165619496549651b594b194219485649154)) = box30300_2_gram78_run0 := by decide +kernel

private def box30300_2_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram78_run0.bind (run row30300Orientation.signs 2 0x60322150))).map Grid.toRows)
private def box30300_2_gram78_run32 : Option (Grid 12) := box30300_2_gram78_run32Rows.map Grid.ofRows
private theorem box30300_2_gram78_run32_eq : (box30300_2_gram78_run0.bind (run row30300Orientation.signs 2 0x60322150)) = box30300_2_gram78_run32 := by decide +kernel

private theorem box30300_2_gram78_run : box30300_2_gram77_left.bind (run row30300Orientation.signs 34 0x6032215031203210506121506032506131203210b59831656194986450626032965121506194b063506196516051321093863165619496549651b594b194219485649154) = box30300_2_gram78_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x6032215031203210506121506032506131203210b59831656194986450626032965121506194b063506196516051321093863165619496549651b594b194219485649154 box30300_2_gram78_run0_eq (box30300_2_gram78_run32_eq)

private def box30300_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram78_run32 0 0 5 6 (31251908849756) false).map Grid.toRows)
private def box30300_2_gram78_left : Option (Grid 12) := box30300_2_gram78_leftRows.map Grid.ofRows
private theorem box30300_2_gram78_left_eq : splitChild? row30300Orientation.signs box30300_2_gram78_run32 0 0 5 6 (31251908849756) false = box30300_2_gram78_left := by decide +kernel

private def box30300_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram78_run32 0 0 5 6 (31251908849756) true).map Grid.toRows)
private def box30300_2_gram78_right : Option (Grid 12) := box30300_2_gram78_rightRows.map Grid.ofRows
private theorem box30300_2_gram78_right_eq : splitChild? row30300Orientation.signs box30300_2_gram78_run32 0 0 5 6 (31251908849756) true = box30300_2_gram78_right := by decide +kernel

private def box30300_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram78_left.bind (run row30300Orientation.signs 30 0x965496b1546196516541b1606150b1306510b098b3a790b6b365a365b165316580656194986485649654905453625062a65260526032506153203210))).map Grid.toRows)
private def box30300_2_gram79_run0 : Option (Grid 12) := box30300_2_gram79_run0Rows.map Grid.ofRows
private theorem box30300_2_gram79_run0_eq : (box30300_2_gram78_left.bind (run row30300Orientation.signs 30 0x965496b1546196516541b1606150b1306510b098b3a790b6b365a365b165316580656194986485649654905453625062a65260526032506153203210)) = box30300_2_gram79_run0 := by decide +kernel

private theorem box30300_2_gram79_run : box30300_2_gram78_left.bind (run row30300Orientation.signs 30 0x965496b1546196516541b1606150b1306510b098b3a790b6b365a365b165316580656194986485649654905453625062a65260526032506153203210) = box30300_2_gram79_run0 :=
  box30300_2_gram79_run0_eq

def box30300_2_gram79 : Tree 12 := .close 30 0x965496b1546196516541b1606150b1306510b098b3a790b6b365a365b165316580656194986485649654905453625062a65260526032506153203210
private theorem box30300_2_gram79_checked : box30300_2_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram79_run (by decide +kernel)

private def box30300_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram78_right.bind (run row30300Orientation.signs 32 0x98539361536185ba539893b763b7b3a797a5b865b365a36575b3ba73a653a942b561b3615361b130312053a8b598a3b7b3a76385b865b365a365a2654265b16531652165b06561949864ba73a3619361536150619651312053a8b598b098b3a74286a685b365826521658065619498648564a35260529042965153203210))).map Grid.toRows)
private def box30300_2_gram80_run0 : Option (Grid 12) := box30300_2_gram80_run0Rows.map Grid.ofRows
private theorem box30300_2_gram80_run0_eq : (box30300_2_gram78_right.bind (run row30300Orientation.signs 32 0x98539361536185ba539893b763b7b3a797a5b865b365a36575b3ba73a653a942b561b3615361b130312053a8b598a3b7b3a76385b865b365a365a2654265b16531652165b06561949864ba73a3619361536150619651312053a8b598b098b3a74286a685b365826521658065619498648564a35260529042965153203210)) = box30300_2_gram80_run0 := by decide +kernel

private def box30300_2_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram80_run0.bind (run row30300Orientation.signs 31 0x98539361536185ba539893b763b7b3a797a5b865b365a36575b3ba73a653a942b561b3615361b130312053a8b598a3b7b3a76385b865b365a365a2654265))).map Grid.toRows)
private def box30300_2_gram80_run32 : Option (Grid 12) := box30300_2_gram80_run32Rows.map Grid.ofRows
private theorem box30300_2_gram80_run32_eq : (box30300_2_gram80_run0.bind (run row30300Orientation.signs 31 0x98539361536185ba539893b763b7b3a797a5b865b365a36575b3ba73a653a942b561b3615361b130312053a8b598a3b7b3a76385b865b365a365a2654265)) = box30300_2_gram80_run32 := by decide +kernel

private theorem box30300_2_gram80_run : box30300_2_gram78_right.bind (run row30300Orientation.signs 63 0x98539361536185ba539893b763b7b3a797a5b865b365a36575b3ba73a653a942b561b3615361b130312053a8b598a3b7b3a76385b865b365a365a2654265b16531652165b06561949864ba73a3619361536150619651312053a8b598b098b3a74286a685b365826521658065619498648564a35260529042965153203210) = box30300_2_gram80_run32 :=
  run_from_eq row30300Orientation.signs 32 31 0x98539361536185ba539893b763b7b3a797a5b865b365a36575b3ba73a653a942b561b3615361b130312053a8b598a3b7b3a76385b865b365a365a2654265b16531652165b06561949864ba73a3619361536150619651312053a8b598b098b3a74286a685b365826521658065619498648564a35260529042965153203210 box30300_2_gram80_run0_eq (box30300_2_gram80_run32_eq)

def box30300_2_gram80 : Tree 12 := .close 63 0x98539361536185ba539893b763b7b3a797a5b865b365a36575b3ba73a653a942b561b3615361b130312053a8b598a3b7b3a76385b865b365a365a2654265b16531652165b06561949864ba73a3619361536150619651312053a8b598b098b3a74286a685b365826521658065619498648564a35260529042965153203210
private theorem box30300_2_gram80_checked : box30300_2_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram78_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram80_run (by decide +kernel)

def box30300_2_gram78 : Tree 12 := .split 34 0x6032215031203210506121506032506131203210b59831656194986450626032965121506194b063506196516051321093863165619496549651b594b194219485649154 5 6 (31251908849756) box30300_2_gram79 box30300_2_gram80
private theorem box30300_2_gram78_checked : box30300_2_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram77_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram78_run box30300_2_gram78_left_eq box30300_2_gram78_right_eq box30300_2_gram79_checked box30300_2_gram80_checked

private def box30300_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram77_right.bind (run row30300Orientation.signs 9 0x60323210b59821a4b5948564a2549154b063))).map Grid.toRows)
private def box30300_2_gram81_run0 : Option (Grid 12) := box30300_2_gram81_run0Rows.map Grid.ofRows
private theorem box30300_2_gram81_run0_eq : (box30300_2_gram77_right.bind (run row30300Orientation.signs 9 0x60323210b59821a4b5948564a2549154b063)) = box30300_2_gram81_run0 := by decide +kernel

private theorem box30300_2_gram81_run : box30300_2_gram77_right.bind (run row30300Orientation.signs 9 0x60323210b59821a4b5948564a2549154b063) = box30300_2_gram81_run0 :=
  box30300_2_gram81_run0_eq

private def box30300_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram81_run0 0 0 5 6 (31251908849756) false).map Grid.toRows)
private def box30300_2_gram81_left : Option (Grid 12) := box30300_2_gram81_leftRows.map Grid.ofRows
private theorem box30300_2_gram81_left_eq : splitChild? row30300Orientation.signs box30300_2_gram81_run0 0 0 5 6 (31251908849756) false = box30300_2_gram81_left := by decide +kernel

private def box30300_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram81_run0 0 0 5 6 (31251908849756) true).map Grid.toRows)
private def box30300_2_gram81_right : Option (Grid 12) := box30300_2_gram81_rightRows.map Grid.ofRows
private theorem box30300_2_gram81_right_eq : splitChild? row30300Orientation.signs box30300_2_gram81_run0 0 0 5 6 (31251908849756) true = box30300_2_gram81_right := by decide +kernel

private def box30300_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram81_left.bind (run row30300Orientation.signs 27 0x964060b990b8b098b8658065906480645064b054905460325061605140513210b598b465316521656194986485649654536250629651))).map Grid.toRows)
private def box30300_2_gram82_run0 : Option (Grid 12) := box30300_2_gram82_run0Rows.map Grid.ofRows
private theorem box30300_2_gram82_run0_eq : (box30300_2_gram81_left.bind (run row30300Orientation.signs 27 0x964060b990b8b098b8658065906480645064b054905460325061605140513210b598b465316521656194986485649654536250629651)) = box30300_2_gram82_run0 := by decide +kernel

private theorem box30300_2_gram82_run : box30300_2_gram81_left.bind (run row30300Orientation.signs 27 0x964060b990b8b098b8658065906480645064b054905460325061605140513210b598b465316521656194986485649654536250629651) = box30300_2_gram82_run0 :=
  box30300_2_gram82_run0_eq

def box30300_2_gram82 : Tree 12 := .close 27 0x964060b990b8b098b8658065906480645064b054905460325061605140513210b598b465316521656194986485649654536250629651
private theorem box30300_2_gram82_checked : box30300_2_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram82_run (by decide +kernel)

private def box30300_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram81_right.bind (run row30300Orientation.signs 16 0x60323210b598b86521a493b8b5984286b3658265316561949864856496549651))).map Grid.toRows)
private def box30300_2_gram83_run0 : Option (Grid 12) := box30300_2_gram83_run0Rows.map Grid.ofRows
private theorem box30300_2_gram83_run0_eq : (box30300_2_gram81_right.bind (run row30300Orientation.signs 16 0x60323210b598b86521a493b8b5984286b3658265316561949864856496549651)) = box30300_2_gram83_run0 := by decide +kernel

private theorem box30300_2_gram83_run : box30300_2_gram81_right.bind (run row30300Orientation.signs 16 0x60323210b598b86521a493b8b5984286b3658265316561949864856496549651) = box30300_2_gram83_run0 :=
  box30300_2_gram83_run0_eq

private def box30300_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram83_run0 0 0 4 5 (137258254958934) false).map Grid.toRows)
private def box30300_2_gram83_left : Option (Grid 12) := box30300_2_gram83_leftRows.map Grid.ofRows
private theorem box30300_2_gram83_left_eq : splitChild? row30300Orientation.signs box30300_2_gram83_run0 0 0 4 5 (137258254958934) false = box30300_2_gram83_left := by decide +kernel

private def box30300_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram83_run0 0 0 4 5 (137258254958934) true).map Grid.toRows)
private def box30300_2_gram83_right : Option (Grid 12) := box30300_2_gram83_rightRows.map Grid.ofRows
private theorem box30300_2_gram83_right_eq : splitChild? row30300Orientation.signs box30300_2_gram83_run0 0 0 4 5 (137258254958934) true = box30300_2_gram83_right := by decide +kernel

private def box30300_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram83_left.bind (run row30300Orientation.signs 32 0x539893b7b3a7b3859864973296b1a36193615361b1203120321093b763b772b697b5b385b865b2652165b06572a42154b05460525361506174b9b598b2984286a685b865b4658265619421949864856496549154))).map Grid.toRows)
private def box30300_2_gram84_run0 : Option (Grid 12) := box30300_2_gram84_run0Rows.map Grid.ofRows
private theorem box30300_2_gram84_run0_eq : (box30300_2_gram83_left.bind (run row30300Orientation.signs 32 0x539893b7b3a7b3859864973296b1a36193615361b1203120321093b763b772b697b5b385b865b2652165b06572a42154b05460525361506174b9b598b2984286a685b865b4658265619421949864856496549154)) = box30300_2_gram84_run0 := by decide +kernel

private def box30300_2_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram84_run0.bind (run row30300Orientation.signs 10 0x539893b7b3a7b3859864973296b1a36193615361))).map Grid.toRows)
private def box30300_2_gram84_run32 : Option (Grid 12) := box30300_2_gram84_run32Rows.map Grid.ofRows
private theorem box30300_2_gram84_run32_eq : (box30300_2_gram84_run0.bind (run row30300Orientation.signs 10 0x539893b7b3a7b3859864973296b1a36193615361)) = box30300_2_gram84_run32 := by decide +kernel

private theorem box30300_2_gram84_run : box30300_2_gram83_left.bind (run row30300Orientation.signs 42 0x539893b7b3a7b3859864973296b1a36193615361b1203120321093b763b772b697b5b385b865b2652165b06572a42154b05460525361506174b9b598b2984286a685b865b4658265619421949864856496549154) = box30300_2_gram84_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x539893b7b3a7b3859864973296b1a36193615361b1203120321093b763b772b697b5b385b865b2652165b06572a42154b05460525361506174b9b598b2984286a685b865b4658265619421949864856496549154 box30300_2_gram84_run0_eq (box30300_2_gram84_run32_eq)

def box30300_2_gram84 : Tree 12 := .close 42 0x539893b7b3a7b3859864973296b1a36193615361b1203120321093b763b772b697b5b385b865b2652165b06572a42154b05460525361506174b9b598b2984286a685b865b4658265619421949864856496549154
private theorem box30300_2_gram84_checked : box30300_2_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram83_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram84_run (by decide +kernel)

private def box30300_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram83_right.bind (run row30300Orientation.signs 32 0x63b7b36553203210b5985398319893b763b7b37697b576b576a5b385b865219493615361506175bab5984286ba65b86582658165619498648564a65496549154))).map Grid.toRows)
private def box30300_2_gram85_run0 : Option (Grid 12) := box30300_2_gram85_run0Rows.map Grid.ofRows
private theorem box30300_2_gram85_run0_eq : (box30300_2_gram83_right.bind (run row30300Orientation.signs 32 0x63b7b36553203210b5985398319893b763b7b37697b576b576a5b385b865219493615361506175bab5984286ba65b86582658165619498648564a65496549154)) = box30300_2_gram85_run0 := by decide +kernel

private theorem box30300_2_gram85_run : box30300_2_gram83_right.bind (run row30300Orientation.signs 32 0x63b7b36553203210b5985398319893b763b7b37697b576b576a5b385b865219493615361506175bab5984286ba65b86582658165619498648564a65496549154) = box30300_2_gram85_run0 :=
  box30300_2_gram85_run0_eq

def box30300_2_gram85 : Tree 12 := .close 32 0x63b7b36553203210b5985398319893b763b7b37697b576b576a5b385b865219493615361506175bab5984286ba65b86582658165619498648564a65496549154
private theorem box30300_2_gram85_checked : box30300_2_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram83_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram85_run (by decide +kernel)

def box30300_2_gram83 : Tree 12 := .split 16 0x60323210b598b86521a493b8b5984286b3658265316561949864856496549651 4 5 (137258254958934) box30300_2_gram84 box30300_2_gram85
private theorem box30300_2_gram83_checked : box30300_2_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram81_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram83_run box30300_2_gram83_left_eq box30300_2_gram83_right_eq box30300_2_gram84_checked box30300_2_gram85_checked

def box30300_2_gram81 : Tree 12 := .split 9 0x60323210b59821a4b5948564a2549154b063 5 6 (31251908849756) box30300_2_gram82 box30300_2_gram83
private theorem box30300_2_gram81_checked : box30300_2_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram77_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram81_run box30300_2_gram81_left_eq box30300_2_gram81_right_eq box30300_2_gram82_checked box30300_2_gram83_checked

def box30300_2_gram77 : Tree 12 := .split 6 0x316553615310316553625062 4 5 (128280456769822) box30300_2_gram78 box30300_2_gram81
private theorem box30300_2_gram77_checked : box30300_2_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram77_run box30300_2_gram77_left_eq box30300_2_gram77_right_eq box30300_2_gram78_checked box30300_2_gram81_checked

private theorem box30300_2_gram86_run : box30300_2_gram76_right.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram76_right :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram76_right

private def box30300_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram76_right 0 0 4 5 (128280456769822) false).map Grid.toRows)
private def box30300_2_gram86_left : Option (Grid 12) := box30300_2_gram86_leftRows.map Grid.ofRows
private theorem box30300_2_gram86_left_eq : splitChild? row30300Orientation.signs box30300_2_gram76_right 0 0 4 5 (128280456769822) false = box30300_2_gram86_left := by decide +kernel

private def box30300_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram76_right 0 0 4 5 (128280456769822) true).map Grid.toRows)
private def box30300_2_gram86_right : Option (Grid 12) := box30300_2_gram86_rightRows.map Grid.ofRows
private theorem box30300_2_gram86_right_eq : splitChild? row30300Orientation.signs box30300_2_gram76_right 0 0 4 5 (128280456769822) true = box30300_2_gram86_right := by decide +kernel

private def box30300_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram86_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_2_gram87_run0 : Option (Grid 12) := box30300_2_gram87_run0Rows.map Grid.ofRows
private theorem box30300_2_gram87_run0_eq : (box30300_2_gram86_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_2_gram87_run0 := by decide +kernel

private theorem box30300_2_gram87_run : box30300_2_gram86_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_2_gram87_run0 :=
  box30300_2_gram87_run0_eq

private def box30300_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram87_run0 0 0 5 6 (62248666701496) false).map Grid.toRows)
private def box30300_2_gram87_left : Option (Grid 12) := box30300_2_gram87_leftRows.map Grid.ofRows
private theorem box30300_2_gram87_left_eq : splitChild? row30300Orientation.signs box30300_2_gram87_run0 0 0 5 6 (62248666701496) false = box30300_2_gram87_left := by decide +kernel

private def box30300_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram87_run0 0 0 5 6 (62248666701496) true).map Grid.toRows)
private def box30300_2_gram87_right : Option (Grid 12) := box30300_2_gram87_rightRows.map Grid.ofRows
private theorem box30300_2_gram87_right_eq : splitChild? row30300Orientation.signs box30300_2_gram87_run0 0 0 5 6 (62248666701496) true = box30300_2_gram87_right := by decide +kernel

private def box30300_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram87_left.bind (run row30300Orientation.signs 7 0xa361312021656194965453629651))).map Grid.toRows)
private def box30300_2_gram88_run0 : Option (Grid 12) := box30300_2_gram88_run0Rows.map Grid.ofRows
private theorem box30300_2_gram88_run0_eq : (box30300_2_gram87_left.bind (run row30300Orientation.signs 7 0xa361312021656194965453629651)) = box30300_2_gram88_run0 := by decide +kernel

private theorem box30300_2_gram88_run : box30300_2_gram87_left.bind (run row30300Orientation.signs 7 0xa361312021656194965453629651) = box30300_2_gram88_run0 :=
  box30300_2_gram88_run0_eq

private def box30300_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram88_run0 0 0 4 5 (119302658580710) false).map Grid.toRows)
private def box30300_2_gram88_left : Option (Grid 12) := box30300_2_gram88_leftRows.map Grid.ofRows
private theorem box30300_2_gram88_left_eq : splitChild? row30300Orientation.signs box30300_2_gram88_run0 0 0 4 5 (119302658580710) false = box30300_2_gram88_left := by decide +kernel

private def box30300_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram88_run0 0 0 4 5 (119302658580710) true).map Grid.toRows)
private def box30300_2_gram88_right : Option (Grid 12) := box30300_2_gram88_rightRows.map Grid.ofRows
private theorem box30300_2_gram88_right_eq : splitChild? row30300Orientation.signs box30300_2_gram88_run0 0 0 4 5 (119302658580710) true = box30300_2_gram88_right := by decide +kernel

private def box30300_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram88_left.bind (run row30300Orientation.signs 16 0xa3b7b385ba65b865a36553613120b59853a6a685316521656194986485649654))).map Grid.toRows)
private def box30300_2_gram89_run0 : Option (Grid 12) := box30300_2_gram89_run0Rows.map Grid.ofRows
private theorem box30300_2_gram89_run0_eq : (box30300_2_gram88_left.bind (run row30300Orientation.signs 16 0xa3b7b385ba65b865a36553613120b59853a6a685316521656194986485649654)) = box30300_2_gram89_run0 := by decide +kernel

private theorem box30300_2_gram89_run : box30300_2_gram88_left.bind (run row30300Orientation.signs 16 0xa3b7b385ba65b865a36553613120b59853a6a685316521656194986485649654) = box30300_2_gram89_run0 :=
  box30300_2_gram89_run0_eq

def box30300_2_gram89 : Tree 12 := .close 16 0xa3b7b385ba65b865a36553613120b59853a6a685316521656194986485649654
private theorem box30300_2_gram89_checked : box30300_2_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram88_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram89_run (by decide +kernel)

private def box30300_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram88_right.bind (run row30300Orientation.signs 32 0x32b7b365729397329361321093b763b7b3a772b697b5b385b865b265316572a4a36153619251312053a8b598b29874b6b496a685826531652165619421949864856496549154))).map Grid.toRows)
private def box30300_2_gram90_run0 : Option (Grid 12) := box30300_2_gram90_run0Rows.map Grid.ofRows
private theorem box30300_2_gram90_run0_eq : (box30300_2_gram88_right.bind (run row30300Orientation.signs 32 0x32b7b365729397329361321093b763b7b3a772b697b5b385b865b265316572a4a36153619251312053a8b598b29874b6b496a685826531652165619421949864856496549154)) = box30300_2_gram90_run0 := by decide +kernel

private def box30300_2_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram90_run0.bind (run row30300Orientation.signs 3 0x32b7b3657293))).map Grid.toRows)
private def box30300_2_gram90_run32 : Option (Grid 12) := box30300_2_gram90_run32Rows.map Grid.ofRows
private theorem box30300_2_gram90_run32_eq : (box30300_2_gram90_run0.bind (run row30300Orientation.signs 3 0x32b7b3657293)) = box30300_2_gram90_run32 := by decide +kernel

private theorem box30300_2_gram90_run : box30300_2_gram88_right.bind (run row30300Orientation.signs 35 0x32b7b365729397329361321093b763b7b3a772b697b5b385b865b265316572a4a36153619251312053a8b598b29874b6b496a685826531652165619421949864856496549154) = box30300_2_gram90_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0x32b7b365729397329361321093b763b7b3a772b697b5b385b865b265316572a4a36153619251312053a8b598b29874b6b496a685826531652165619421949864856496549154 box30300_2_gram90_run0_eq (box30300_2_gram90_run32_eq)

def box30300_2_gram90 : Tree 12 := .close 35 0x32b7b365729397329361321093b763b7b3a772b697b5b385b865b265316572a4a36153619251312053a8b598b29874b6b496a685826531652165619421949864856496549154
private theorem box30300_2_gram90_checked : box30300_2_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram88_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram90_run (by decide +kernel)

def box30300_2_gram88 : Tree 12 := .split 7 0xa361312021656194965453629651 4 5 (119302658580710) box30300_2_gram89 box30300_2_gram90
private theorem box30300_2_gram88_checked : box30300_2_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram87_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram88_run box30300_2_gram88_left_eq box30300_2_gram88_right_eq box30300_2_gram89_checked box30300_2_gram90_checked

private def box30300_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram87_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165))).map Grid.toRows)
private def box30300_2_gram91_run0 : Option (Grid 12) := box30300_2_gram91_run0Rows.map Grid.ofRows
private theorem box30300_2_gram91_run0_eq : (box30300_2_gram87_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165)) = box30300_2_gram91_run0 := by decide +kernel

private theorem box30300_2_gram91_run : box30300_2_gram87_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165) = box30300_2_gram91_run0 :=
  box30300_2_gram91_run0_eq

private def box30300_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram91_run0 0 0 4 5 (119302658580710) false).map Grid.toRows)
private def box30300_2_gram91_left : Option (Grid 12) := box30300_2_gram91_leftRows.map Grid.ofRows
private theorem box30300_2_gram91_left_eq : splitChild? row30300Orientation.signs box30300_2_gram91_run0 0 0 4 5 (119302658580710) false = box30300_2_gram91_left := by decide +kernel

private def box30300_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram91_run0 0 0 4 5 (119302658580710) true).map Grid.toRows)
private def box30300_2_gram91_right : Option (Grid 12) := box30300_2_gram91_rightRows.map Grid.ofRows
private theorem box30300_2_gram91_right_eq : splitChild? row30300Orientation.signs box30300_2_gram91_run0 0 0 4 5 (119302658580710) true = box30300_2_gram91_right := by decide +kernel

private def box30300_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram91_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a3619361321053a893b7b3a772b697b5316572a4ba61b361a36153619251312053a8b5985398b298a1958195426581652165619421949864a9549654a6b1a361936196514251a94182652165b1948564965491546154))).map Grid.toRows)
private def box30300_2_gram92_run0 : Option (Grid 12) := box30300_2_gram92_run0Rows.map Grid.ofRows
private theorem box30300_2_gram92_run0_eq : (box30300_2_gram91_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a3619361321053a893b7b3a772b697b5316572a4ba61b361a36153619251312053a8b5985398b298a1958195426581652165619421949864a9549654a6b1a361936196514251a94182652165b1948564965491546154)) = box30300_2_gram92_run0 := by decide +kernel

private def box30300_2_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram92_run0.bind (run row30300Orientation.signs 18 0x32103298319893b7b3a7b3859732a3619361321053a893b7b3a772b697b5316572a4ba61))).map Grid.toRows)
private def box30300_2_gram92_run32 : Option (Grid 12) := box30300_2_gram92_run32Rows.map Grid.ofRows
private theorem box30300_2_gram92_run32_eq : (box30300_2_gram92_run0.bind (run row30300Orientation.signs 18 0x32103298319893b7b3a7b3859732a3619361321053a893b7b3a772b697b5316572a4ba61)) = box30300_2_gram92_run32 := by decide +kernel

private theorem box30300_2_gram92_run : box30300_2_gram91_left.bind (run row30300Orientation.signs 50 0x32103298319893b7b3a7b3859732a3619361321053a893b7b3a772b697b5316572a4ba61b361a36153619251312053a8b5985398b298a1958195426581652165619421949864a9549654a6b1a361936196514251a94182652165b1948564965491546154) = box30300_2_gram92_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0x32103298319893b7b3a7b3859732a3619361321053a893b7b3a772b697b5316572a4ba61b361a36153619251312053a8b5985398b298a1958195426581652165619421949864a9549654a6b1a361936196514251a94182652165b1948564965491546154 box30300_2_gram92_run0_eq (box30300_2_gram92_run32_eq)

def box30300_2_gram92 : Tree 12 := .close 50 0x32103298319893b7b3a7b3859732a3619361321053a893b7b3a772b697b5316572a4ba61b361a36153619251312053a8b5985398b298a1958195426581652165619421949864a9549654a6b1a361936196514251a94182652165b1948564965491546154
private theorem box30300_2_gram92_checked : box30300_2_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram92_run (by decide +kernel)

private def box30300_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram91_right.bind (run row30300Orientation.signs 32 0x74b997b5b4959685b194536142513140312075bab598b4952165618498644051b5989685986453425042ba61425153989685816521656184986481549361b29881968195968574658265b165619421948564a6549654a2549154))).map Grid.toRows)
private def box30300_2_gram93_run0 : Option (Grid 12) := box30300_2_gram93_run0Rows.map Grid.ofRows
private theorem box30300_2_gram93_run0_eq : (box30300_2_gram91_right.bind (run row30300Orientation.signs 32 0x74b997b5b4959685b194536142513140312075bab598b4952165618498644051b5989685986453425042ba61425153989685816521656184986481549361b29881968195968574658265b165619421948564a6549654a2549154)) = box30300_2_gram93_run0 := by decide +kernel

private def box30300_2_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram93_run0.bind (run row30300Orientation.signs 13 0x74b997b5b4959685b194536142513140312075bab598b4952165))).map Grid.toRows)
private def box30300_2_gram93_run32 : Option (Grid 12) := box30300_2_gram93_run32Rows.map Grid.ofRows
private theorem box30300_2_gram93_run32_eq : (box30300_2_gram93_run0.bind (run row30300Orientation.signs 13 0x74b997b5b4959685b194536142513140312075bab598b4952165)) = box30300_2_gram93_run32 := by decide +kernel

private theorem box30300_2_gram93_run : box30300_2_gram91_right.bind (run row30300Orientation.signs 45 0x74b997b5b4959685b194536142513140312075bab598b4952165618498644051b5989685986453425042ba61425153989685816521656184986481549361b29881968195968574658265b165619421948564a6549654a2549154) = box30300_2_gram93_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0x74b997b5b4959685b194536142513140312075bab598b4952165618498644051b5989685986453425042ba61425153989685816521656184986481549361b29881968195968574658265b165619421948564a6549654a2549154 box30300_2_gram93_run0_eq (box30300_2_gram93_run32_eq)

private def box30300_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram93_run32 0 0 5 6 (69997856164431) false).map Grid.toRows)
private def box30300_2_gram93_left : Option (Grid 12) := box30300_2_gram93_leftRows.map Grid.ofRows
private theorem box30300_2_gram93_left_eq : splitChild? row30300Orientation.signs box30300_2_gram93_run32 0 0 5 6 (69997856164431) false = box30300_2_gram93_left := by decide +kernel

private def box30300_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram93_run32 0 0 5 6 (69997856164431) true).map Grid.toRows)
private def box30300_2_gram93_right : Option (Grid 12) := box30300_2_gram93_rightRows.map Grid.ofRows
private theorem box30300_2_gram93_right_eq : splitChild? row30300Orientation.signs box30300_2_gram93_run32 0 0 5 6 (69997856164431) true = box30300_2_gram93_right := by decide +kernel

private def box30300_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram93_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a797b5b385b865a36575a4925453427432a6b1a36153613120321075bab59872b64365b2658265426581653165216572a461949864856496545361))).map Grid.toRows)
private def box30300_2_gram94_run0 : Option (Grid 12) := box30300_2_gram94_run0Rows.map Grid.ofRows
private theorem box30300_2_gram94_run0_eq : (box30300_2_gram93_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a797b5b385b865a36575a4925453427432a6b1a36153613120321075bab59872b64365b2658265426581653165216572a461949864856496545361)) = box30300_2_gram94_run0 := by decide +kernel

private def box30300_2_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram94_run0.bind (run row30300Orientation.signs 2 0x31203298))).map Grid.toRows)
private def box30300_2_gram94_run32 : Option (Grid 12) := box30300_2_gram94_run32Rows.map Grid.ofRows
private theorem box30300_2_gram94_run32_eq : (box30300_2_gram94_run0.bind (run row30300Orientation.signs 2 0x31203298)) = box30300_2_gram94_run32 := by decide +kernel

private theorem box30300_2_gram94_run : box30300_2_gram93_left.bind (run row30300Orientation.signs 34 0x31203298319893b7b3a797b5b385b865a36575a4925453427432a6b1a36153613120321075bab59872b64365b2658265426581653165216572a461949864856496545361) = box30300_2_gram94_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x31203298319893b7b3a797b5b385b865a36575a4925453427432a6b1a36153613120321075bab59872b64365b2658265426581653165216572a461949864856496545361 box30300_2_gram94_run0_eq (box30300_2_gram94_run32_eq)

def box30300_2_gram94 : Tree 12 := .close 34 0x31203298319893b7b3a797b5b385b865a36575a4925453427432a6b1a36153613120321075bab59872b64365b2658265426581653165216572a461949864856496545361
private theorem box30300_2_gram94_checked : box30300_2_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram93_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram94_run (by decide +kernel)

private def box30300_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram93_right.bind (run row30300Orientation.signs 32 0x32b772b6b365b26576939732936153613120321063a8b59893b7b3a797b5b3859285b865a3653165216575a472a46184986481647432a6b1536142513120321075ba63a853a8b59872b696857465a3654365b2658265b165216572a4b194619498648564a6549654a6b1ba61a361))).map Grid.toRows)
private def box30300_2_gram95_run0 : Option (Grid 12) := box30300_2_gram95_run0Rows.map Grid.ofRows
private theorem box30300_2_gram95_run0_eq : (box30300_2_gram93_right.bind (run row30300Orientation.signs 32 0x32b772b6b365b26576939732936153613120321063a8b59893b7b3a797b5b3859285b865a3653165216575a472a46184986481647432a6b1536142513120321075ba63a853a8b59872b696857465a3654365b2658265b165216572a4b194619498648564a6549654a6b1ba61a361)) = box30300_2_gram95_run0 := by decide +kernel

private def box30300_2_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram95_run0.bind (run row30300Orientation.signs 23 0x32b772b6b365b26576939732936153613120321063a8b59893b7b3a797b5b3859285b865a3653165216575a472a4))).map Grid.toRows)
private def box30300_2_gram95_run32 : Option (Grid 12) := box30300_2_gram95_run32Rows.map Grid.ofRows
private theorem box30300_2_gram95_run32_eq : (box30300_2_gram95_run0.bind (run row30300Orientation.signs 23 0x32b772b6b365b26576939732936153613120321063a8b59893b7b3a797b5b3859285b865a3653165216575a472a4)) = box30300_2_gram95_run32 := by decide +kernel

private theorem box30300_2_gram95_run : box30300_2_gram93_right.bind (run row30300Orientation.signs 55 0x32b772b6b365b26576939732936153613120321063a8b59893b7b3a797b5b3859285b865a3653165216575a472a46184986481647432a6b1536142513120321075ba63a853a8b59872b696857465a3654365b2658265b165216572a4b194619498648564a6549654a6b1ba61a361) = box30300_2_gram95_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0x32b772b6b365b26576939732936153613120321063a8b59893b7b3a797b5b3859285b865a3653165216575a472a46184986481647432a6b1536142513120321075ba63a853a8b59872b696857465a3654365b2658265b165216572a4b194619498648564a6549654a6b1ba61a361 box30300_2_gram95_run0_eq (box30300_2_gram95_run32_eq)

def box30300_2_gram95 : Tree 12 := .close 55 0x32b772b6b365b26576939732936153613120321063a8b59893b7b3a797b5b3859285b865a3653165216575a472a46184986481647432a6b1536142513120321075ba63a853a8b59872b696857465a3654365b2658265b165216572a4b194619498648564a6549654a6b1ba61a361
private theorem box30300_2_gram95_checked : box30300_2_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram93_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram95_run (by decide +kernel)

def box30300_2_gram93 : Tree 12 := .split 45 0x74b997b5b4959685b194536142513140312075bab598b4952165618498644051b5989685986453425042ba61425153989685816521656184986481549361b29881968195968574658265b165619421948564a6549654a2549154 5 6 (69997856164431) box30300_2_gram94 box30300_2_gram95
private theorem box30300_2_gram93_checked : box30300_2_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram93_run box30300_2_gram93_left_eq box30300_2_gram93_right_eq box30300_2_gram94_checked box30300_2_gram95_checked

def box30300_2_gram91 : Tree 12 := .split 7 0x93b8b361b1943120b465b1652165 4 5 (119302658580710) box30300_2_gram92 box30300_2_gram93
private theorem box30300_2_gram91_checked : box30300_2_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram87_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram91_run box30300_2_gram91_left_eq box30300_2_gram91_right_eq box30300_2_gram92_checked box30300_2_gram93_checked

def box30300_2_gram87 : Tree 12 := .split 2 0x21949154 5 6 (62248666701496) box30300_2_gram88 box30300_2_gram91
private theorem box30300_2_gram87_checked : box30300_2_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram86_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram87_run box30300_2_gram87_left_eq box30300_2_gram87_right_eq box30300_2_gram88_checked box30300_2_gram91_checked

private def box30300_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram86_right.bind (run row30300Orientation.signs 10 0x314040518195b46521949654a254915450425041))).map Grid.toRows)
private def box30300_2_gram96_run0 : Option (Grid 12) := box30300_2_gram96_run0Rows.map Grid.ofRows
private theorem box30300_2_gram96_run0_eq : (box30300_2_gram86_right.bind (run row30300Orientation.signs 10 0x314040518195b46521949654a254915450425041)) = box30300_2_gram96_run0 := by decide +kernel

private theorem box30300_2_gram96_run : box30300_2_gram86_right.bind (run row30300Orientation.signs 10 0x314040518195b46521949654a254915450425041) = box30300_2_gram96_run0 :=
  box30300_2_gram96_run0_eq

private def box30300_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram96_run0 0 0 5 6 (62248666701496) false).map Grid.toRows)
private def box30300_2_gram96_left : Option (Grid 12) := box30300_2_gram96_leftRows.map Grid.ofRows
private theorem box30300_2_gram96_left_eq : splitChild? row30300Orientation.signs box30300_2_gram96_run0 0 0 5 6 (62248666701496) false = box30300_2_gram96_left := by decide +kernel

private def box30300_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram96_run0 0 0 5 6 (62248666701496) true).map Grid.toRows)
private def box30300_2_gram96_right : Option (Grid 12) := box30300_2_gram96_rightRows.map Grid.ofRows
private theorem box30300_2_gram96_right_eq : splitChild? row30300Orientation.signs box30300_2_gram96_run0 0 0 5 6 (62248666701496) true = box30300_2_gram96_right := by decide +kernel

private def box30300_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram96_left.bind (run row30300Orientation.signs 32 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685b865b26581652165b19461842184986493b8b59842b6b4959685b865b365b265816561849864b598b2989685816561849864a685968574658265816585645362))).map Grid.toRows)
private def box30300_2_gram97_run0 : Option (Grid 12) := box30300_2_gram97_run0Rows.map Grid.ofRows
private theorem box30300_2_gram97_run0_eq : (box30300_2_gram96_left.bind (run row30300Orientation.signs 32 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685b865b26581652165b19461842184986493b8b59842b6b4959685b865b365b265816561849864b598b2989685816561849864a685968574658265816585645362)) = box30300_2_gram97_run0 := by decide +kernel

private def box30300_2_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram97_run0.bind (run row30300Orientation.signs 32 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685))).map Grid.toRows)
private def box30300_2_gram97_run32 : Option (Grid 12) := box30300_2_gram97_run32Rows.map Grid.ofRows
private theorem box30300_2_gram97_run32_eq : (box30300_2_gram97_run0.bind (run row30300Orientation.signs 32 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685)) = box30300_2_gram97_run32 := by decide +kernel

private def box30300_2_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram97_run32.bind (run row30300Orientation.signs 32 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165))).map Grid.toRows)
private def box30300_2_gram97_run64 : Option (Grid 12) := box30300_2_gram97_run64Rows.map Grid.ofRows
private theorem box30300_2_gram97_run64_eq : (box30300_2_gram97_run32.bind (run row30300Orientation.signs 32 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165)) = box30300_2_gram97_run64 := by decide +kernel

private def box30300_2_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram97_run64.bind (run row30300Orientation.signs 24 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732))).map Grid.toRows)
private def box30300_2_gram97_run96 : Option (Grid 12) := box30300_2_gram97_run96Rows.map Grid.ofRows
private theorem box30300_2_gram97_run96_eq : (box30300_2_gram97_run64.bind (run row30300Orientation.signs 24 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732)) = box30300_2_gram97_run96 := by decide +kernel

private theorem box30300_2_gram97_run : box30300_2_gram96_left.bind (run row30300Orientation.signs 120 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685b865b26581652165b19461842184986493b8b59842b6b4959685b865b365b265816561849864b598b2989685816561849864a685968574658265816585645362) = box30300_2_gram97_run96 :=
  run_from_eq row30300Orientation.signs 32 88 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685b865b26581652165b19461842184986493b8b59842b6b4959685b865b365b265816561849864b598b2989685816561849864a685968574658265816585645362 box30300_2_gram97_run0_eq (run_from_eq row30300Orientation.signs 32 56 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685 box30300_2_gram97_run32_eq (run_from_eq row30300Orientation.signs 32 24 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165 box30300_2_gram97_run64_eq (box30300_2_gram97_run96_eq)))

def box30300_2_gram97 : Tree 12 := .close 120 0x914343824372936182309130321074b990b8319893b763b7b37672a5b495b3856385b86576547583b073807370429732743293615361905140515021321087b974b9b5985398319893b772a4618498645042973274323120321074b993b772b642b697b5b4959685b385b865b2658165216575a472a46184986453427432321075ba74b9b59872b642b697b5b4959685b8654365b26572a49864ba6193615361312074b9b598b19842b697b5b4959685b865b26581652165b19461842184986493b8b59842b6b4959685b865b365b265816561849864b598b2989685816561849864a685968574658265816585645362
private theorem box30300_2_gram97_checked : box30300_2_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram96_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram97_run (by decide +kernel)

private def box30300_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram96_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676a5b385928575a498649732936153613120321075ba93b8b59893b772b697b59685b38592857465b2658265216575a472a4618498648564816496545342ba61536153203210b598b298219874b6548676a5968574658265816561948564a6549654))).map Grid.toRows)
private def box30300_2_gram98_run0 : Option (Grid 12) := box30300_2_gram98_run0Rows.map Grid.ofRows
private theorem box30300_2_gram98_run0_eq : (box30300_2_gram96_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37676a5b385928575a498649732936153613120321075ba93b8b59893b772b697b59685b38592857465b2658265216575a472a4618498648564816496545342ba61536153203210b598b298219874b6548676a5968574658265816561948564a6549654)) = box30300_2_gram98_run0 := by decide +kernel

private def box30300_2_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram98_run0.bind (run row30300Orientation.signs 22 0x32103298319893b7b37676a5b385928575a498649732936153613120321075ba93b8b59893b772b697b59685))).map Grid.toRows)
private def box30300_2_gram98_run32 : Option (Grid 12) := box30300_2_gram98_run32Rows.map Grid.ofRows
private theorem box30300_2_gram98_run32_eq : (box30300_2_gram98_run0.bind (run row30300Orientation.signs 22 0x32103298319893b7b37676a5b385928575a498649732936153613120321075ba93b8b59893b772b697b59685)) = box30300_2_gram98_run32 := by decide +kernel

private theorem box30300_2_gram98_run : box30300_2_gram96_right.bind (run row30300Orientation.signs 54 0x32103298319893b7b37676a5b385928575a498649732936153613120321075ba93b8b59893b772b697b59685b38592857465b2658265216575a472a4618498648564816496545342ba61536153203210b598b298219874b6548676a5968574658265816561948564a6549654) = box30300_2_gram98_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0x32103298319893b7b37676a5b385928575a498649732936153613120321075ba93b8b59893b772b697b59685b38592857465b2658265216575a472a4618498648564816496545342ba61536153203210b598b298219874b6548676a5968574658265816561948564a6549654 box30300_2_gram98_run0_eq (box30300_2_gram98_run32_eq)

def box30300_2_gram98 : Tree 12 := .close 54 0x32103298319893b7b37676a5b385928575a498649732936153613120321075ba93b8b59893b772b697b59685b38592857465b2658265216575a472a4618498648564816496545342ba61536153203210b598b298219874b6548676a5968574658265816561948564a6549654
private theorem box30300_2_gram98_checked : box30300_2_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram96_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram98_run (by decide +kernel)

def box30300_2_gram96 : Tree 12 := .split 10 0x314040518195b46521949654a254915450425041 5 6 (62248666701496) box30300_2_gram97 box30300_2_gram98
private theorem box30300_2_gram96_checked : box30300_2_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram86_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram96_run box30300_2_gram96_left_eq box30300_2_gram96_right_eq box30300_2_gram97_checked box30300_2_gram98_checked

def box30300_2_gram86 : Tree 12 := .split 0 0x0 4 5 (128280456769822) box30300_2_gram87 box30300_2_gram96
private theorem box30300_2_gram86_checked : box30300_2_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram76_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram86_run box30300_2_gram86_left_eq box30300_2_gram86_right_eq box30300_2_gram87_checked box30300_2_gram96_checked

def box30300_2_gram76 : Tree 12 := .split 0 0x0 5 6 (46750287775626) box30300_2_gram77 box30300_2_gram86
theorem box30300_2_gram76_checked : box30300_2_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram75_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram76_run box30300_2_gram76_left_eq box30300_2_gram76_right_eq box30300_2_gram77_checked box30300_2_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
