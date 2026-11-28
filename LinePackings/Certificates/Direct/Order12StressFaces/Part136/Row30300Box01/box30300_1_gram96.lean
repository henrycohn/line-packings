module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

/-! # Gram checks for row 30300 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram64_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_1_gram96_run0 : Option (Grid 12) := box30300_1_gram96_run0Rows.map Grid.ofRows
private theorem box30300_1_gram96_run0_eq : (box30300_1_gram64_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_1_gram96_run0 := by decide +kernel

private theorem box30300_1_gram96_run : box30300_1_gram64_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_1_gram96_run0 :=
  box30300_1_gram96_run0_eq

private def box30300_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram96_run0 0 0 5 6 (109159963343042) false).map Grid.toRows)
private def box30300_1_gram96_left : Option (Grid 12) := box30300_1_gram96_leftRows.map Grid.ofRows
private theorem box30300_1_gram96_left_eq : splitChild? row30300Orientation.signs box30300_1_gram96_run0 0 0 5 6 (109159963343042) false = box30300_1_gram96_left := by decide +kernel

private def box30300_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram96_run0 0 0 5 6 (109159963343042) true).map Grid.toRows)
private def box30300_1_gram96_right : Option (Grid 12) := box30300_1_gram96_rightRows.map Grid.ofRows
private theorem box30300_1_gram96_right_eq : splitChild? row30300Orientation.signs box30300_1_gram96_run0 0 0 5 6 (109159963343042) true = box30300_1_gram96_right := by decide +kernel

private def box30300_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram96_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_1_gram97_run0 : Option (Grid 12) := box30300_1_gram97_run0Rows.map Grid.ofRows
private theorem box30300_1_gram97_run0_eq : (box30300_1_gram96_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_1_gram97_run0 := by decide +kernel

private theorem box30300_1_gram97_run : box30300_1_gram96_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_1_gram97_run0 :=
  box30300_1_gram97_run0_eq

private def box30300_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram97_run0 0 0 4 5 (125377503609275) false).map Grid.toRows)
private def box30300_1_gram97_left : Option (Grid 12) := box30300_1_gram97_leftRows.map Grid.ofRows
private theorem box30300_1_gram97_left_eq : splitChild? row30300Orientation.signs box30300_1_gram97_run0 0 0 4 5 (125377503609275) false = box30300_1_gram97_left := by decide +kernel

private def box30300_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram97_run0 0 0 4 5 (125377503609275) true).map Grid.toRows)
private def box30300_1_gram97_right : Option (Grid 12) := box30300_1_gram97_rightRows.map Grid.ofRows
private theorem box30300_1_gram97_right_eq : splitChild? row30300Orientation.signs box30300_1_gram97_run0 0 0 4 5 (125377503609275) true = box30300_1_gram97_right := by decide +kernel

private def box30300_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram97_left.bind (run row30300Orientation.signs 7 0x93b8b2988265b194219485649154))).map Grid.toRows)
private def box30300_1_gram98_run0 : Option (Grid 12) := box30300_1_gram98_run0Rows.map Grid.ofRows
private theorem box30300_1_gram98_run0_eq : (box30300_1_gram97_left.bind (run row30300Orientation.signs 7 0x93b8b2988265b194219485649154)) = box30300_1_gram98_run0 := by decide +kernel

private theorem box30300_1_gram98_run : box30300_1_gram97_left.bind (run row30300Orientation.signs 7 0x93b8b2988265b194219485649154) = box30300_1_gram98_run0 :=
  box30300_1_gram98_run0_eq

private def box30300_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram98_run0 0 0 5 6 (93413425157475) false).map Grid.toRows)
private def box30300_1_gram98_left : Option (Grid 12) := box30300_1_gram98_leftRows.map Grid.ofRows
private theorem box30300_1_gram98_left_eq : splitChild? row30300Orientation.signs box30300_1_gram98_run0 0 0 5 6 (93413425157475) false = box30300_1_gram98_left := by decide +kernel

private def box30300_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram98_run0 0 0 5 6 (93413425157475) true).map Grid.toRows)
private def box30300_1_gram98_right : Option (Grid 12) := box30300_1_gram98_rightRows.map Grid.ofRows
private theorem box30300_1_gram98_right_eq : splitChild? row30300Orientation.signs box30300_1_gram98_run0 0 0 5 6 (93413425157475) true = box30300_1_gram98_right := by decide +kernel

private def box30300_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram98_left.bind (run row30300Orientation.signs 4 0xa942a265a6b17465))).map Grid.toRows)
private def box30300_1_gram99_run0 : Option (Grid 12) := box30300_1_gram99_run0Rows.map Grid.ofRows
private theorem box30300_1_gram99_run0_eq : (box30300_1_gram98_left.bind (run row30300Orientation.signs 4 0xa942a265a6b17465)) = box30300_1_gram99_run0 := by decide +kernel

private theorem box30300_1_gram99_run : box30300_1_gram98_left.bind (run row30300Orientation.signs 4 0xa942a265a6b17465) = box30300_1_gram99_run0 :=
  box30300_1_gram99_run0_eq

private def box30300_1_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram99_run0 0 0 4 5 (117490624100142) false).map Grid.toRows)
private def box30300_1_gram99_left : Option (Grid 12) := box30300_1_gram99_leftRows.map Grid.ofRows
private theorem box30300_1_gram99_left_eq : splitChild? row30300Orientation.signs box30300_1_gram99_run0 0 0 4 5 (117490624100142) false = box30300_1_gram99_left := by decide +kernel

private def box30300_1_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram99_run0 0 0 4 5 (117490624100142) true).map Grid.toRows)
private def box30300_1_gram99_right : Option (Grid 12) := box30300_1_gram99_rightRows.map Grid.ofRows
private theorem box30300_1_gram99_right_eq : splitChild? row30300Orientation.signs box30300_1_gram99_run0 0 0 4 5 (117490624100142) true = box30300_1_gram99_right := by decide +kernel

private def box30300_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram99_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042a6b1a941502175ba63a8a195ba61a36142514051a941312072b6a195b2652165219461848154a6b1a941b59892a5a19581958265b19461948564a95496549154))).map Grid.toRows)
private def box30300_1_gram100_run0 : Option (Grid 12) := box30300_1_gram100_run0Rows.map Grid.ofRows
private theorem box30300_1_gram100_run0_eq : (box30300_1_gram99_left.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042a6b1a941502175ba63a8a195ba61a36142514051a941312072b6a195b2652165219461848154a6b1a941b59892a5a19581958265b19461948564a95496549154)) = box30300_1_gram100_run0 := by decide +kernel

private def box30300_1_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram100_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042))).map Grid.toRows)
private def box30300_1_gram100_run32 : Option (Grid 12) := box30300_1_gram100_run32Rows.map Grid.ofRows
private theorem box30300_1_gram100_run32_eq : (box30300_1_gram100_run0.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042)) = box30300_1_gram100_run32 := by decide +kernel

private def box30300_1_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram100_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043))).map Grid.toRows)
private def box30300_1_gram100_run64 : Option (Grid 12) := box30300_1_gram100_run64Rows.map Grid.ofRows
private theorem box30300_1_gram100_run64_eq : (box30300_1_gram100_run32.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043)) = box30300_1_gram100_run64 := by decide +kernel

private def box30300_1_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram100_run64.bind (run row30300Orientation.signs 1 0x9321))).map Grid.toRows)
private def box30300_1_gram100_run96 : Option (Grid 12) := box30300_1_gram100_run96Rows.map Grid.ofRows
private theorem box30300_1_gram100_run96_eq : (box30300_1_gram100_run64.bind (run row30300Orientation.signs 1 0x9321)) = box30300_1_gram100_run96 := by decide +kernel

private theorem box30300_1_gram100_run : box30300_1_gram99_left.bind (run row30300Orientation.signs 97 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042a6b1a941502175ba63a8a195ba61a36142514051a941312072b6a195b2652165219461848154a6b1a941b59892a5a19581958265b19461948564a95496549154) = box30300_1_gram100_run96 :=
  run_from_eq row30300Orientation.signs 32 65 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042a6b1a941502175ba63a8a195ba61a36142514051a941312072b6a195b2652165219461848154a6b1a941b59892a5a19581958265b19461948564a95496549154 box30300_1_gram100_run0_eq (run_from_eq row30300Orientation.signs 32 33 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042 box30300_1_gram100_run32_eq (run_from_eq row30300Orientation.signs 32 1 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043 box30300_1_gram100_run64_eq (box30300_1_gram100_run96_eq)))

def box30300_1_gram100 : Tree 12 := .close 97 0x9321213031203298319893b7b3a797a592a575a49842a3427432b361a941a210321063a872a892a5a195a26531a4a0434382a652a6b140a1a941a210321031a4a043438240a1a3613210a19531a4a0434382a941321031a4a083809243823210a19531a421944392a042a361936190514051a94163a83196a19593a797b592a58042a6b1a941502175ba63a8a195ba61a36142514051a941312072b6a195b2652165219461848154a6b1a941b59892a5a19581958265b19461948564a95496549154
private theorem box30300_1_gram100_checked : box30300_1_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram99_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram100_run (by decide +kernel)

private def box30300_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram99_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7319697b5928575a4b361a36193613140312075bab59893b797b5a1957465216575a46184816498548154a6b1ba61b36140513120b59874658265b16581652165b194619421948564a954a654965491545042))).map Grid.toRows)
private def box30300_1_gram101_run0 : Option (Grid 12) := box30300_1_gram101_run0Rows.map Grid.ofRows
private theorem box30300_1_gram101_run0_eq : (box30300_1_gram99_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7319697b5928575a4b361a36193613140312075bab59893b797b5a1957465216575a46184816498548154a6b1ba61b36140513120b59874658265b16581652165b194619421948564a954a654965491545042)) = box30300_1_gram101_run0 := by decide +kernel

private def box30300_1_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram101_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7319697b5928575a4b361a361936131403120))).map Grid.toRows)
private def box30300_1_gram101_run32 : Option (Grid 12) := box30300_1_gram101_run32Rows.map Grid.ofRows
private theorem box30300_1_gram101_run32_eq : (box30300_1_gram101_run0.bind (run row30300Orientation.signs 14 0x32103298319893b7b3a7319697b5928575a4b361a361936131403120)) = box30300_1_gram101_run32 := by decide +kernel

private theorem box30300_1_gram101_run : box30300_1_gram99_right.bind (run row30300Orientation.signs 46 0x32103298319893b7b3a7319697b5928575a4b361a36193613140312075bab59893b797b5a1957465216575a46184816498548154a6b1ba61b36140513120b59874658265b16581652165b194619421948564a954a654965491545042) = box30300_1_gram101_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0x32103298319893b7b3a7319697b5928575a4b361a36193613140312075bab59893b797b5a1957465216575a46184816498548154a6b1ba61b36140513120b59874658265b16581652165b194619421948564a954a654965491545042 box30300_1_gram101_run0_eq (box30300_1_gram101_run32_eq)

def box30300_1_gram101 : Tree 12 := .close 46 0x32103298319893b7b3a7319697b5928575a4b361a36193613140312075bab59893b797b5a1957465216575a46184816498548154a6b1ba61b36140513120b59874658265b16581652165b194619421948564a954a654965491545042
private theorem box30300_1_gram101_checked : box30300_1_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram99_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram101_run (by decide +kernel)

def box30300_1_gram99 : Tree 12 := .split 4 0xa942a265a6b17465 4 5 (117490624100142) box30300_1_gram100 box30300_1_gram101
private theorem box30300_1_gram99_checked : box30300_1_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram98_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram99_run box30300_1_gram99_left_eq box30300_1_gram99_right_eq box30300_1_gram100_checked box30300_1_gram101_checked

private def box30300_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram98_right.bind (run row30300Orientation.signs 32 0x9673976376a16391936196313120329893b7b37697b5a1b576a571959285216575a461849842ba61b361312075bab59842b6ba868195b2859285b86574658265b165216561949864b5648564a6549654))).map Grid.toRows)
private def box30300_1_gram102_run0 : Option (Grid 12) := box30300_1_gram102_run0Rows.map Grid.ofRows
private theorem box30300_1_gram102_run0_eq : (box30300_1_gram98_right.bind (run row30300Orientation.signs 32 0x9673976376a16391936196313120329893b7b37697b5a1b576a571959285216575a461849842ba61b361312075bab59842b6ba868195b2859285b86574658265b165216561949864b5648564a6549654)) = box30300_1_gram102_run0 := by decide +kernel

private def box30300_1_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram102_run0.bind (run row30300Orientation.signs 8 0x9673976376a163919361963131203298))).map Grid.toRows)
private def box30300_1_gram102_run32 : Option (Grid 12) := box30300_1_gram102_run32Rows.map Grid.ofRows
private theorem box30300_1_gram102_run32_eq : (box30300_1_gram102_run0.bind (run row30300Orientation.signs 8 0x9673976376a163919361963131203298)) = box30300_1_gram102_run32 := by decide +kernel

private theorem box30300_1_gram102_run : box30300_1_gram98_right.bind (run row30300Orientation.signs 40 0x9673976376a16391936196313120329893b7b37697b5a1b576a571959285216575a461849842ba61b361312075bab59842b6ba868195b2859285b86574658265b165216561949864b5648564a6549654) = box30300_1_gram102_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x9673976376a16391936196313120329893b7b37697b5a1b576a571959285216575a461849842ba61b361312075bab59842b6ba868195b2859285b86574658265b165216561949864b5648564a6549654 box30300_1_gram102_run0_eq (box30300_1_gram102_run32_eq)

def box30300_1_gram102 : Tree 12 := .close 40 0x9673976376a16391936196313120329893b7b37697b5a1b576a571959285216575a461849842ba61b361312075bab59842b6ba868195b2859285b86574658265b165216561949864b5648564a6549654
private theorem box30300_1_gram102_checked : box30300_1_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram102_run (by decide +kernel)

def box30300_1_gram98 : Tree 12 := .split 7 0x93b8b2988265b194219485649154 5 6 (93413425157475) box30300_1_gram99 box30300_1_gram102
private theorem box30300_1_gram98_checked : box30300_1_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram97_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram98_run box30300_1_gram98_left_eq box30300_1_gram98_right_eq box30300_1_gram99_checked box30300_1_gram102_checked

private def box30300_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram97_right.bind (run row30300Orientation.signs 32 0x93b7b37697b576b5b38575a465848564536293613120321075ba54b993b876a853a8b59831969685b865b46574652165619421946584ba649864b5648564a65496549154))).map Grid.toRows)
private def box30300_1_gram103_run0 : Option (Grid 12) := box30300_1_gram103_run0Rows.map Grid.ofRows
private theorem box30300_1_gram103_run0_eq : (box30300_1_gram97_right.bind (run row30300Orientation.signs 32 0x93b7b37697b576b5b38575a465848564536293613120321075ba54b993b876a853a8b59831969685b865b46574652165619421946584ba649864b5648564a65496549154)) = box30300_1_gram103_run0 := by decide +kernel

private def box30300_1_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram103_run0.bind (run row30300Orientation.signs 2 0x93b7b376))).map Grid.toRows)
private def box30300_1_gram103_run32 : Option (Grid 12) := box30300_1_gram103_run32Rows.map Grid.ofRows
private theorem box30300_1_gram103_run32_eq : (box30300_1_gram103_run0.bind (run row30300Orientation.signs 2 0x93b7b376)) = box30300_1_gram103_run32 := by decide +kernel

private theorem box30300_1_gram103_run : box30300_1_gram97_right.bind (run row30300Orientation.signs 34 0x93b7b37697b576b5b38575a465848564536293613120321075ba54b993b876a853a8b59831969685b865b46574652165619421946584ba649864b5648564a65496549154) = box30300_1_gram103_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x93b7b37697b576b5b38575a465848564536293613120321075ba54b993b876a853a8b59831969685b865b46574652165619421946584ba649864b5648564a65496549154 box30300_1_gram103_run0_eq (box30300_1_gram103_run32_eq)

def box30300_1_gram103 : Tree 12 := .close 34 0x93b7b37697b576b5b38575a465848564536293613120321075ba54b993b876a853a8b59831969685b865b46574652165619421946584ba649864b5648564a65496549154
private theorem box30300_1_gram103_checked : box30300_1_gram103.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram97_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram103_run (by decide +kernel)

def box30300_1_gram97 : Tree 12 := .split 1 0x5486 4 5 (125377503609275) box30300_1_gram98 box30300_1_gram103
private theorem box30300_1_gram97_checked : box30300_1_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram96_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram97_run box30300_1_gram97_left_eq box30300_1_gram97_right_eq box30300_1_gram98_checked box30300_1_gram103_checked

private def box30300_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram96_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_1_gram104_run0 : Option (Grid 12) := box30300_1_gram104_run0Rows.map Grid.ofRows
private theorem box30300_1_gram104_run0_eq : (box30300_1_gram96_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_1_gram104_run0 := by decide +kernel

private theorem box30300_1_gram104_run : box30300_1_gram96_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_1_gram104_run0 :=
  box30300_1_gram104_run0_eq

def box30300_1_gram104 : Tree 12 := .close 1 0x6054
private theorem box30300_1_gram104_checked : box30300_1_gram104.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram96_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram104_run (by decide +kernel)

def box30300_1_gram96 : Tree 12 := .split 2 0xb465a654 5 6 (109159963343042) box30300_1_gram97 box30300_1_gram104
theorem box30300_1_gram96_checked : box30300_1_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram96_run box30300_1_gram96_left_eq box30300_1_gram96_right_eq box30300_1_gram97_checked box30300_1_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
