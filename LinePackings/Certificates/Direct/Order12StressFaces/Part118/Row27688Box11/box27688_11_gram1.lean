module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds

/-! # Gram checks for row 27688 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram0_left.bind (run row27688Orientation.signs 7 0x3210213032102130321021303271))).map Grid.toRows)
private def box27688_11_gram1_run0 : Option (Grid 12) := box27688_11_gram1_run0Rows.map Grid.ofRows
private theorem box27688_11_gram1_run0_eq : (box27688_11_gram0_left.bind (run row27688Orientation.signs 7 0x3210213032102130321021303271)) = box27688_11_gram1_run0 := by decide +kernel

private theorem box27688_11_gram1_run : box27688_11_gram0_left.bind (run row27688Orientation.signs 7 0x3210213032102130321021303271) = box27688_11_gram1_run0 :=
  box27688_11_gram1_run0_eq

private def box27688_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram1_run0 0 0 3 7 (72290905997883) false).map Grid.toRows)
private def box27688_11_gram1_left : Option (Grid 12) := box27688_11_gram1_leftRows.map Grid.ofRows
private theorem box27688_11_gram1_left_eq : splitChild? row27688Orientation.signs box27688_11_gram1_run0 0 0 3 7 (72290905997883) false = box27688_11_gram1_left := by decide +kernel

private def box27688_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram1_run0 0 0 3 7 (72290905997883) true).map Grid.toRows)
private def box27688_11_gram1_right : Option (Grid 12) := box27688_11_gram1_rightRows.map Grid.ofRows
private theorem box27688_11_gram1_right_eq : splitChild? row27688Orientation.signs box27688_11_gram1_run0 0 0 3 7 (72290905997883) true = box27688_11_gram1_right := by decide +kernel

private theorem box27688_11_gram2_run : box27688_11_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram1_left

private def box27688_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram1_left 0 0 1 7 (-148710563247995) false).map Grid.toRows)
private def box27688_11_gram2_left : Option (Grid 12) := box27688_11_gram2_leftRows.map Grid.ofRows
private theorem box27688_11_gram2_left_eq : splitChild? row27688Orientation.signs box27688_11_gram1_left 0 0 1 7 (-148710563247995) false = box27688_11_gram2_left := by decide +kernel

private def box27688_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram1_left 0 0 1 7 (-148710563247995) true).map Grid.toRows)
private def box27688_11_gram2_right : Option (Grid 12) := box27688_11_gram2_rightRows.map Grid.ofRows
private theorem box27688_11_gram2_right_eq : splitChild? row27688Orientation.signs box27688_11_gram1_left 0 0 1 7 (-148710563247995) true = box27688_11_gram2_right := by decide +kernel

private def box27688_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram2_left.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_11_gram3_run0 : Option (Grid 12) := box27688_11_gram3_run0Rows.map Grid.ofRows
private theorem box27688_11_gram3_run0_eq : (box27688_11_gram2_left.bind (run row27688Orientation.signs 1 0x3271)) = box27688_11_gram3_run0 := by decide +kernel

private theorem box27688_11_gram3_run : box27688_11_gram2_left.bind (run row27688Orientation.signs 1 0x3271) = box27688_11_gram3_run0 :=
  box27688_11_gram3_run0_eq

def box27688_11_gram3 : Tree 12 := .close 1 0x3271
private theorem box27688_11_gram3_checked : box27688_11_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram3_run (by decide +kernel)

private theorem box27688_11_gram4_run : box27688_11_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram2_right

private def box27688_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram2_right 0 0 3 7 (48893438201490) false).map Grid.toRows)
private def box27688_11_gram4_left : Option (Grid 12) := box27688_11_gram4_leftRows.map Grid.ofRows
private theorem box27688_11_gram4_left_eq : splitChild? row27688Orientation.signs box27688_11_gram2_right 0 0 3 7 (48893438201490) false = box27688_11_gram4_left := by decide +kernel

private def box27688_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram2_right 0 0 3 7 (48893438201490) true).map Grid.toRows)
private def box27688_11_gram4_right : Option (Grid 12) := box27688_11_gram4_rightRows.map Grid.ofRows
private theorem box27688_11_gram4_right_eq : splitChild? row27688Orientation.signs box27688_11_gram2_right 0 0 3 7 (48893438201490) true = box27688_11_gram4_right := by decide +kernel

private theorem box27688_11_gram5_run : box27688_11_gram4_left.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram4_left :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram4_left

private def box27688_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram4_left 0 0 1 7 (-131881543390820) false).map Grid.toRows)
private def box27688_11_gram5_left : Option (Grid 12) := box27688_11_gram5_leftRows.map Grid.ofRows
private theorem box27688_11_gram5_left_eq : splitChild? row27688Orientation.signs box27688_11_gram4_left 0 0 1 7 (-131881543390820) false = box27688_11_gram5_left := by decide +kernel

private def box27688_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram4_left 0 0 1 7 (-131881543390820) true).map Grid.toRows)
private def box27688_11_gram5_right : Option (Grid 12) := box27688_11_gram5_rightRows.map Grid.ofRows
private theorem box27688_11_gram5_right_eq : splitChild? row27688Orientation.signs box27688_11_gram4_left 0 0 1 7 (-131881543390820) true = box27688_11_gram5_right := by decide +kernel

private def box27688_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram5_left.bind (run row27688Orientation.signs 31 0xb397a172763270324031632153216021974021303210b4976173907343724271423197402130632032104031602143702130321021304371327175317031))).map Grid.toRows)
private def box27688_11_gram6_run0 : Option (Grid 12) := box27688_11_gram6_run0Rows.map Grid.ofRows
private theorem box27688_11_gram6_run0_eq : (box27688_11_gram5_left.bind (run row27688Orientation.signs 31 0xb397a172763270324031632153216021974021303210b4976173907343724271423197402130632032104031602143702130321021304371327175317031)) = box27688_11_gram6_run0 := by decide +kernel

private theorem box27688_11_gram6_run : box27688_11_gram5_left.bind (run row27688Orientation.signs 31 0xb397a172763270324031632153216021974021303210b4976173907343724271423197402130632032104031602143702130321021304371327175317031) = box27688_11_gram6_run0 :=
  box27688_11_gram6_run0_eq

private def box27688_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram6_run0 0 0 3 7 (37194704303294) false).map Grid.toRows)
private def box27688_11_gram6_left : Option (Grid 12) := box27688_11_gram6_leftRows.map Grid.ofRows
private theorem box27688_11_gram6_left_eq : splitChild? row27688Orientation.signs box27688_11_gram6_run0 0 0 3 7 (37194704303294) false = box27688_11_gram6_left := by decide +kernel

private def box27688_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram6_run0 0 0 3 7 (37194704303294) true).map Grid.toRows)
private def box27688_11_gram6_right : Option (Grid 12) := box27688_11_gram6_rightRows.map Grid.ofRows
private theorem box27688_11_gram6_right_eq : splitChild? row27688Orientation.signs box27688_11_gram6_run0 0 0 3 7 (37194704303294) true = box27688_11_gram6_right := by decide +kernel

private def box27688_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram6_left.bind (run row27688Orientation.signs 32 0xb1a5b174b7a3a352a152a251b3215321b490b39752b6b276b1a576b3b573b2735273b0739073b062a152b13253219740b39752b6b276b1a5a175b36576b375a352a3b573b2739073756376324031632197406320b397a387b365b57361739073607375637032437170314031437097406320))).map Grid.toRows)
private def box27688_11_gram7_run0 : Option (Grid 12) := box27688_11_gram7_run0Rows.map Grid.ofRows
private theorem box27688_11_gram7_run0_eq : (box27688_11_gram6_left.bind (run row27688Orientation.signs 32 0xb1a5b174b7a3a352a152a251b3215321b490b39752b6b276b1a576b3b573b2735273b0739073b062a152b13253219740b39752b6b276b1a5a175b36576b375a352a3b573b2739073756376324031632197406320b397a387b365b57361739073607375637032437170314031437097406320)) = box27688_11_gram7_run0 := by decide +kernel

private def box27688_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram7_run0.bind (run row27688Orientation.signs 25 0xb1a5b174b7a3a352a152a251b3215321b490b39752b6b276b1a576b3b573b2735273b0739073b062a152b13253219740b397))).map Grid.toRows)
private def box27688_11_gram7_run32 : Option (Grid 12) := box27688_11_gram7_run32Rows.map Grid.ofRows
private theorem box27688_11_gram7_run32_eq : (box27688_11_gram7_run0.bind (run row27688Orientation.signs 25 0xb1a5b174b7a3a352a152a251b3215321b490b39752b6b276b1a576b3b573b2735273b0739073b062a152b13253219740b397)) = box27688_11_gram7_run32 := by decide +kernel

private theorem box27688_11_gram7_run : box27688_11_gram6_left.bind (run row27688Orientation.signs 57 0xb1a5b174b7a3a352a152a251b3215321b490b39752b6b276b1a576b3b573b2735273b0739073b062a152b13253219740b39752b6b276b1a5a175b36576b375a352a3b573b2739073756376324031632197406320b397a387b365b57361739073607375637032437170314031437097406320) = box27688_11_gram7_run32 :=
  run_from_eq row27688Orientation.signs 32 25 0xb1a5b174b7a3a352a152a251b3215321b490b39752b6b276b1a576b3b573b2735273b0739073b062a152b13253219740b39752b6b276b1a5a175b36576b375a352a3b573b2739073756376324031632197406320b397a387b365b57361739073607375637032437170314031437097406320 box27688_11_gram7_run0_eq (box27688_11_gram7_run32_eq)

def box27688_11_gram7 : Tree 12 := .close 57 0xb1a5b174b7a3a352a152a251b3215321b490b39752b6b276b1a576b3b573b2735273b0739073b062a152b13253219740b39752b6b276b1a5a175b36576b375a352a3b573b2739073756376324031632197406320b397a387b365b57361739073607375637032437170314031437097406320
private theorem box27688_11_gram7_checked : box27688_11_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram7_run (by decide +kernel)

private def box27688_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram6_right.bind (run row27688Orientation.signs 3 0x53a7a3877563))).map Grid.toRows)
private def box27688_11_gram8_run0 : Option (Grid 12) := box27688_11_gram8_run0Rows.map Grid.ofRows
private theorem box27688_11_gram8_run0_eq : (box27688_11_gram6_right.bind (run row27688Orientation.signs 3 0x53a7a3877563)) = box27688_11_gram8_run0 := by decide +kernel

private theorem box27688_11_gram8_run : box27688_11_gram6_right.bind (run row27688Orientation.signs 3 0x53a7a3877563) = box27688_11_gram8_run0 :=
  box27688_11_gram8_run0_eq

def box27688_11_gram8 : Tree 12 := .close 3 0x53a7a3877563
private theorem box27688_11_gram8_checked : box27688_11_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram8_run (by decide +kernel)

def box27688_11_gram6 : Tree 12 := .split 31 0xb397a172763270324031632153216021974021303210b4976173907343724271423197402130632032104031602143702130321021304371327175317031 3 7 (37194704303294) box27688_11_gram7 box27688_11_gram8
private theorem box27688_11_gram6_checked : box27688_11_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram6_run box27688_11_gram6_left_eq box27688_11_gram6_right_eq box27688_11_gram7_checked box27688_11_gram8_checked

private theorem box27688_11_gram9_run : box27688_11_gram5_right.bind (run row27688Orientation.signs 0 0x0) = box27688_11_gram5_right :=
  run_from_zero row27688Orientation.signs 0 box27688_11_gram5_right

private def box27688_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram5_right 0 0 3 7 (37194704303294) false).map Grid.toRows)
private def box27688_11_gram9_left : Option (Grid 12) := box27688_11_gram9_leftRows.map Grid.ofRows
private theorem box27688_11_gram9_left_eq : splitChild? row27688Orientation.signs box27688_11_gram5_right 0 0 3 7 (37194704303294) false = box27688_11_gram9_left := by decide +kernel

private def box27688_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram5_right 0 0 3 7 (37194704303294) true).map Grid.toRows)
private def box27688_11_gram9_right : Option (Grid 12) := box27688_11_gram9_rightRows.map Grid.ofRows
private theorem box27688_11_gram9_right_eq : splitChild? row27688Orientation.signs box27688_11_gram5_right 0 0 3 7 (37194704303294) true = box27688_11_gram9_right := by decide +kernel

private def box27688_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram9_left.bind (run row27688Orientation.signs 11 0xb573b1939740b3979173907397404031a38743717031))).map Grid.toRows)
private def box27688_11_gram10_run0 : Option (Grid 12) := box27688_11_gram10_run0Rows.map Grid.ofRows
private theorem box27688_11_gram10_run0_eq : (box27688_11_gram9_left.bind (run row27688Orientation.signs 11 0xb573b1939740b3979173907397404031a38743717031)) = box27688_11_gram10_run0 := by decide +kernel

private theorem box27688_11_gram10_run : box27688_11_gram9_left.bind (run row27688Orientation.signs 11 0xb573b1939740b3979173907397404031a38743717031) = box27688_11_gram10_run0 :=
  box27688_11_gram10_run0_eq

private def box27688_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram10_run0 0 0 1 7 (-123467033462233) false).map Grid.toRows)
private def box27688_11_gram10_left : Option (Grid 12) := box27688_11_gram10_leftRows.map Grid.ofRows
private theorem box27688_11_gram10_left_eq : splitChild? row27688Orientation.signs box27688_11_gram10_run0 0 0 1 7 (-123467033462233) false = box27688_11_gram10_left := by decide +kernel

private def box27688_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_11_gram10_run0 0 0 1 7 (-123467033462233) true).map Grid.toRows)
private def box27688_11_gram10_right : Option (Grid 12) := box27688_11_gram10_rightRows.map Grid.ofRows
private theorem box27688_11_gram10_right_eq : splitChild? row27688Orientation.signs box27688_11_gram10_run0 0 0 1 7 (-123467033462233) true = box27688_11_gram10_right := by decide +kernel

private def box27688_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram10_left.bind (run row27688Orientation.signs 32 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b371974021306320321063b9b3976097b1a596739073b57140317521632163709740213063203210a287a187b1a55083b173a173217390738073607243718271327175317031))).map Grid.toRows)
private def box27688_11_gram11_run0 : Option (Grid 12) := box27688_11_gram11_run0Rows.map Grid.ofRows
private theorem box27688_11_gram11_run0_eq : (box27688_11_gram10_left.bind (run row27688Orientation.signs 32 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b371974021306320321063b9b3976097b1a596739073b57140317521632163709740213063203210a287a187b1a55083b173a173217390738073607243718271327175317031)) = box27688_11_gram11_run0 := by decide +kernel

private def box27688_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram11_run0.bind (run row27688Orientation.signs 32 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b37197402130))).map Grid.toRows)
private def box27688_11_gram11_run32 : Option (Grid 12) := box27688_11_gram11_run32Rows.map Grid.ofRows
private theorem box27688_11_gram11_run32_eq : (box27688_11_gram11_run0.bind (run row27688Orientation.signs 32 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b37197402130)) = box27688_11_gram11_run32 := by decide +kernel

private def box27688_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram11_run32.bind (run row27688Orientation.signs 12 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073))).map Grid.toRows)
private def box27688_11_gram11_run64 : Option (Grid 12) := box27688_11_gram11_run64Rows.map Grid.ofRows
private theorem box27688_11_gram11_run64_eq : (box27688_11_gram11_run32.bind (run row27688Orientation.signs 12 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073)) = box27688_11_gram11_run64 := by decide +kernel

private theorem box27688_11_gram11_run : box27688_11_gram10_left.bind (run row27688Orientation.signs 76 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b371974021306320321063b9b3976097b1a596739073b57140317521632163709740213063203210a287a187b1a55083b173a173217390738073607243718271327175317031) = box27688_11_gram11_run64 :=
  run_from_eq row27688Orientation.signs 32 44 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b371974021306320321063b9b3976097b1a596739073b57140317521632163709740213063203210a287a187b1a55083b173a173217390738073607243718271327175317031 box27688_11_gram11_run0_eq (run_from_eq row27688Orientation.signs 32 12 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b37197402130 box27688_11_gram11_run32_eq (box27688_11_gram11_run64_eq))

def box27688_11_gram11 : Tree 12 := .close 76 0x917497b391b3b7a3b793a371b341b490b397b1a5b0739073b062a15260525031974053bab39752b6b276b573b2739073756376b2b37197406320321053ba63b9b3976097b276b1a59673b573b27390737563b371974021306320321063b9b3976097b1a596739073b57140317521632163709740213063203210a287a187b1a55083b173a173217390738073607243718271327175317031
private theorem box27688_11_gram11_checked : box27688_11_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27688_11_gram11_run (by decide +kernel)

private def box27688_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram10_right.bind (run row27688Orientation.signs 32 0x917491b397b1b7a1b341b49091b7b1a5b1739173b073b062a152b37152b6b1a5b573b27375a37563637063b996739073607376b2b371637063b9b397b276b1a5b4939673b573b2736073756376b2b371637097402130632063b9b3976097b1a5b2739073b37140319670327097406097a187b1a5b173a17343717031))).map Grid.toRows)
private def box27688_11_gram12_run0 : Option (Grid 12) := box27688_11_gram12_run0Rows.map Grid.ofRows
private theorem box27688_11_gram12_run0_eq : (box27688_11_gram10_right.bind (run row27688Orientation.signs 32 0x917491b397b1b7a1b341b49091b7b1a5b1739173b073b062a152b37152b6b1a5b573b27375a37563637063b996739073607376b2b371637063b9b397b276b1a5b4939673b573b2736073756376b2b371637097402130632063b9b3976097b1a5b2739073b37140319670327097406097a187b1a5b173a17343717031)) = box27688_11_gram12_run0 := by decide +kernel

private def box27688_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram12_run0.bind (run row27688Orientation.signs 30 0x917491b397b1b7a1b341b49091b7b1a5b1739173b073b062a152b37152b6b1a5b573b27375a37563637063b996739073607376b2b371637063b9b397))).map Grid.toRows)
private def box27688_11_gram12_run32 : Option (Grid 12) := box27688_11_gram12_run32Rows.map Grid.ofRows
private theorem box27688_11_gram12_run32_eq : (box27688_11_gram12_run0.bind (run row27688Orientation.signs 30 0x917491b397b1b7a1b341b49091b7b1a5b1739173b073b062a152b37152b6b1a5b573b27375a37563637063b996739073607376b2b371637063b9b397)) = box27688_11_gram12_run32 := by decide +kernel

private theorem box27688_11_gram12_run : box27688_11_gram10_right.bind (run row27688Orientation.signs 62 0x917491b397b1b7a1b341b49091b7b1a5b1739173b073b062a152b37152b6b1a5b573b27375a37563637063b996739073607376b2b371637063b9b397b276b1a5b4939673b573b2736073756376b2b371637097402130632063b9b3976097b1a5b2739073b37140319670327097406097a187b1a5b173a17343717031) = box27688_11_gram12_run32 :=
  run_from_eq row27688Orientation.signs 32 30 0x917491b397b1b7a1b341b49091b7b1a5b1739173b073b062a152b37152b6b1a5b573b27375a37563637063b996739073607376b2b371637063b9b397b276b1a5b4939673b573b2736073756376b2b371637097402130632063b9b3976097b1a5b2739073b37140319670327097406097a187b1a5b173a17343717031 box27688_11_gram12_run0_eq (box27688_11_gram12_run32_eq)

def box27688_11_gram12 : Tree 12 := .close 62 0x917491b397b1b7a1b341b49091b7b1a5b1739173b073b062a152b37152b6b1a5b573b27375a37563637063b996739073607376b2b371637063b9b397b276b1a5b4939673b573b2736073756376b2b371637097402130632063b9b3976097b1a5b2739073b37140319670327097406097a187b1a5b173a17343717031
private theorem box27688_11_gram12_checked : box27688_11_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram12_run (by decide +kernel)

def box27688_11_gram10 : Tree 12 := .split 11 0xb573b1939740b3979173907397404031a38743717031 1 7 (-123467033462233) box27688_11_gram11 box27688_11_gram12
private theorem box27688_11_gram10_checked : box27688_11_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram10_run box27688_11_gram10_left_eq box27688_11_gram10_right_eq box27688_11_gram11_checked box27688_11_gram12_checked

private def box27688_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram9_right.bind (run row27688Orientation.signs 6 0x53a7a38773a575a3a3877531))).map Grid.toRows)
private def box27688_11_gram13_run0 : Option (Grid 12) := box27688_11_gram13_run0Rows.map Grid.ofRows
private theorem box27688_11_gram13_run0_eq : (box27688_11_gram9_right.bind (run row27688Orientation.signs 6 0x53a7a38773a575a3a3877531)) = box27688_11_gram13_run0 := by decide +kernel

private theorem box27688_11_gram13_run : box27688_11_gram9_right.bind (run row27688Orientation.signs 6 0x53a7a38773a575a3a3877531) = box27688_11_gram13_run0 :=
  box27688_11_gram13_run0_eq

def box27688_11_gram13 : Tree 12 := .close 6 0x53a7a38773a575a3a3877531
private theorem box27688_11_gram13_checked : box27688_11_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram13_run (by decide +kernel)

def box27688_11_gram9 : Tree 12 := .split 0 0x0 3 7 (37194704303294) box27688_11_gram10 box27688_11_gram13
private theorem box27688_11_gram9_checked : box27688_11_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram9_run box27688_11_gram9_left_eq box27688_11_gram9_right_eq box27688_11_gram10_checked box27688_11_gram13_checked

def box27688_11_gram5 : Tree 12 := .split 0 0x0 1 7 (-131881543390820) box27688_11_gram6 box27688_11_gram9
private theorem box27688_11_gram5_checked : box27688_11_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram5_run box27688_11_gram5_left_eq box27688_11_gram5_right_eq box27688_11_gram6_checked box27688_11_gram9_checked

private def box27688_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531))).map Grid.toRows)
private def box27688_11_gram14_run0 : Option (Grid 12) := box27688_11_gram14_run0Rows.map Grid.ofRows
private theorem box27688_11_gram14_run0_eq : (box27688_11_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531)) = box27688_11_gram14_run0 := by decide +kernel

private theorem box27688_11_gram14_run : box27688_11_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531) = box27688_11_gram14_run0 :=
  box27688_11_gram14_run0_eq

def box27688_11_gram14 : Tree 12 := .close 3 0x75a3a3877531
private theorem box27688_11_gram14_checked : box27688_11_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram14_run (by decide +kernel)

def box27688_11_gram4 : Tree 12 := .split 0 0x0 3 7 (48893438201490) box27688_11_gram5 box27688_11_gram14
private theorem box27688_11_gram4_checked : box27688_11_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram4_run box27688_11_gram4_left_eq box27688_11_gram4_right_eq box27688_11_gram5_checked box27688_11_gram14_checked

def box27688_11_gram2 : Tree 12 := .split 0 0x0 1 7 (-148710563247995) box27688_11_gram3 box27688_11_gram4
private theorem box27688_11_gram2_checked : box27688_11_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram2_run box27688_11_gram2_left_eq box27688_11_gram2_right_eq box27688_11_gram3_checked box27688_11_gram4_checked

private def box27688_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_11_gram1_right.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_11_gram15_run0 : Option (Grid 12) := box27688_11_gram15_run0Rows.map Grid.ofRows
private theorem box27688_11_gram15_run0_eq : (box27688_11_gram1_right.bind (run row27688Orientation.signs 1 0x3271)) = box27688_11_gram15_run0 := by decide +kernel

private theorem box27688_11_gram15_run : box27688_11_gram1_right.bind (run row27688Orientation.signs 1 0x3271) = box27688_11_gram15_run0 :=
  box27688_11_gram15_run0_eq

def box27688_11_gram15 : Tree 12 := .close 1 0x3271
private theorem box27688_11_gram15_checked : box27688_11_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_11_gram15_run (by decide +kernel)

def box27688_11_gram1 : Tree 12 := .split 7 0x3210213032102130321021303271 3 7 (72290905997883) box27688_11_gram2 box27688_11_gram15
theorem box27688_11_gram1_checked : box27688_11_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram1_run box27688_11_gram1_left_eq box27688_11_gram1_right_eq box27688_11_gram2_checked box27688_11_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
