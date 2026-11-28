module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram72_right.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329691625062603293212130))).map Grid.toRows)
private def box5674_8_gram134_run0 : Option (Grid 12) := box5674_8_gram134_run0Rows.map Grid.ofRows
private theorem box5674_8_gram134_run0_eq : (box5674_8_gram72_right.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329691625062603293212130)) = box5674_8_gram134_run0 := by decide +kernel

private def box5674_8_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram134_run0.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296))).map Grid.toRows)
private def box5674_8_gram134_run8 : Option (Grid 12) := box5674_8_gram134_run8Rows.map Grid.ofRows
private theorem box5674_8_gram134_run8_eq : (box5674_8_gram134_run0.bind (run row5674Orientation.signs 8 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296)) = box5674_8_gram134_run8 := by decide +kernel

private def box5674_8_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram134_run8.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_8_gram134_run16 : Option (Grid 12) := box5674_8_gram134_run16Rows.map Grid.ofRows
private theorem box5674_8_gram134_run16_eq : (box5674_8_gram134_run8.bind (run row5674Orientation.signs 8 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_8_gram134_run16 := by decide +kernel

private def box5674_8_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram134_run16.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_8_gram134_run24 : Option (Grid 12) := box5674_8_gram134_run24Rows.map Grid.ofRows
private theorem box5674_8_gram134_run24_eq : (box5674_8_gram134_run16.bind (run row5674Orientation.signs 8 0x32969162932121303210329691629321213032103296916293212130)) = box5674_8_gram134_run24 := by decide +kernel

private def box5674_8_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram134_run24.bind (run row5674Orientation.signs 6 0x329691629321213032103296))).map Grid.toRows)
private def box5674_8_gram134_run32 : Option (Grid 12) := box5674_8_gram134_run32Rows.map Grid.ofRows
private theorem box5674_8_gram134_run32_eq : (box5674_8_gram134_run24.bind (run row5674Orientation.signs 6 0x329691629321213032103296)) = box5674_8_gram134_run32 := by decide +kernel

private theorem box5674_8_gram134_run : box5674_8_gram72_right.bind (run row5674Orientation.signs 38 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329691625062603293212130) = box5674_8_gram134_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329691625062603293212130 box5674_8_gram134_run0_eq (run_from_eq row5674Orientation.signs 8 22 0x329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296 box5674_8_gram134_run8_eq (run_from_eq row5674Orientation.signs 8 14 0x3296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_8_gram134_run16_eq (run_from_eq row5674Orientation.signs 8 6 0x32969162932121303210329691629321213032103296916293212130 box5674_8_gram134_run24_eq (box5674_8_gram134_run32_eq))))

private def box5674_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram134_run32 0 0 7 9 (-68451477373796) false).map Grid.toRows)
private def box5674_8_gram134_left : Option (Grid 12) := box5674_8_gram134_leftRows.map Grid.ofRows
private theorem box5674_8_gram134_left_eq : splitChild? row5674Orientation.signs box5674_8_gram134_run32 0 0 7 9 (-68451477373796) false = box5674_8_gram134_left := by decide +kernel

private def box5674_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram134_run32 0 0 7 9 (-68451477373796) true).map Grid.toRows)
private def box5674_8_gram134_right : Option (Grid 12) := box5674_8_gram134_rightRows.map Grid.ofRows
private theorem box5674_8_gram134_right_eq : splitChild? row5674Orientation.signs box5674_8_gram134_run32 0 0 7 9 (-68451477373796) true = box5674_8_gram134_right := by decide +kernel

private def box5674_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram134_left.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_8_gram135_run0 : Option (Grid 12) := box5674_8_gram135_run0Rows.map Grid.ofRows
private theorem box5674_8_gram135_run0_eq : (box5674_8_gram134_left.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_8_gram135_run0 := by decide +kernel

private def box5674_8_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run0.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_8_gram135_run8 : Option (Grid 12) := box5674_8_gram135_run8Rows.map Grid.ofRows
private theorem box5674_8_gram135_run8_eq : (box5674_8_gram135_run0.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_8_gram135_run8 := by decide +kernel

private def box5674_8_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run8.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_8_gram135_run16 : Option (Grid 12) := box5674_8_gram135_run16Rows.map Grid.ofRows
private theorem box5674_8_gram135_run16_eq : (box5674_8_gram135_run8.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_8_gram135_run16 := by decide +kernel

private def box5674_8_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run16.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_8_gram135_run24 : Option (Grid 12) := box5674_8_gram135_run24Rows.map Grid.ofRows
private theorem box5674_8_gram135_run24_eq : (box5674_8_gram135_run16.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_8_gram135_run24 := by decide +kernel

private def box5674_8_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run24.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_8_gram135_run32 : Option (Grid 12) := box5674_8_gram135_run32Rows.map Grid.ofRows
private theorem box5674_8_gram135_run32_eq : (box5674_8_gram135_run24.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_8_gram135_run32 := by decide +kernel

private def box5674_8_gram135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run32.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_8_gram135_run40 : Option (Grid 12) := box5674_8_gram135_run40Rows.map Grid.ofRows
private theorem box5674_8_gram135_run40_eq : (box5674_8_gram135_run32.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210)) = box5674_8_gram135_run40 := by decide +kernel

private def box5674_8_gram135_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run40.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162))).map Grid.toRows)
private def box5674_8_gram135_run48 : Option (Grid 12) := box5674_8_gram135_run48Rows.map Grid.ofRows
private theorem box5674_8_gram135_run48_eq : (box5674_8_gram135_run40.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162)) = box5674_8_gram135_run48 := by decide +kernel

private def box5674_8_gram135_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run48.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296))).map Grid.toRows)
private def box5674_8_gram135_run56 : Option (Grid 12) := box5674_8_gram135_run56Rows.map Grid.ofRows
private theorem box5674_8_gram135_run56_eq : (box5674_8_gram135_run48.bind (run row5674Orientation.signs 8 0x329671b3b2939362b16291629321213032103296)) = box5674_8_gram135_run56 := by decide +kernel

private def box5674_8_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_run56.bind (run row5674Orientation.signs 2 0x329671b3))).map Grid.toRows)
private def box5674_8_gram135_run64 : Option (Grid 12) := box5674_8_gram135_run64Rows.map Grid.ofRows
private theorem box5674_8_gram135_run64_eq : (box5674_8_gram135_run56.bind (run row5674Orientation.signs 2 0x329671b3)) = box5674_8_gram135_run64 := by decide +kernel

private theorem box5674_8_gram135_run : box5674_8_gram134_left.bind (run row5674Orientation.signs 66 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_8_gram135_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_8_gram135_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x329671b3b2939362b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_8_gram135_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x329671b3b2939362b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_8_gram135_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_8_gram135_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x329671b3b2939362b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_8_gram135_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x329671b3b2939362b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210 box5674_8_gram135_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162 box5674_8_gram135_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x329671b3b2939362b16291629321213032103296 box5674_8_gram135_run56_eq (box5674_8_gram135_run64_eq))))))))

private def box5674_8_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram135_run64 0 0 3 9 (-97670412270562) false).map Grid.toRows)
private def box5674_8_gram135_left : Option (Grid 12) := box5674_8_gram135_leftRows.map Grid.ofRows
private theorem box5674_8_gram135_left_eq : splitChild? row5674Orientation.signs box5674_8_gram135_run64 0 0 3 9 (-97670412270562) false = box5674_8_gram135_left := by decide +kernel

private def box5674_8_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram135_run64 0 0 3 9 (-97670412270562) true).map Grid.toRows)
private def box5674_8_gram135_right : Option (Grid 12) := box5674_8_gram135_rightRows.map Grid.ofRows
private theorem box5674_8_gram135_right_eq : splitChild? row5674Orientation.signs box5674_8_gram135_run64 0 0 3 9 (-97670412270562) true = box5674_8_gram135_right := by decide +kernel

private def box5674_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_left.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062b9326032439140919031932121303210))).map Grid.toRows)
private def box5674_8_gram136_run0 : Option (Grid 12) := box5674_8_gram136_run0Rows.map Grid.ofRows
private theorem box5674_8_gram136_run0_eq : (box5674_8_gram135_left.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062b9326032439140919031932121303210)) = box5674_8_gram136_run0 := by decide +kernel

private def box5674_8_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram136_run0.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062))).map Grid.toRows)
private def box5674_8_gram136_run8 : Option (Grid 12) := box5674_8_gram136_run8Rows.map Grid.ofRows
private theorem box5674_8_gram136_run8_eq : (box5674_8_gram136_run0.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062)) = box5674_8_gram136_run8 := by decide +kernel

private def box5674_8_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram136_run8.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b430))).map Grid.toRows)
private def box5674_8_gram136_run16 : Option (Grid 12) := box5674_8_gram136_run16Rows.map Grid.ofRows
private theorem box5674_8_gram136_run16_eq : (box5674_8_gram136_run8.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b430)) = box5674_8_gram136_run16 := by decide +kernel

private def box5674_8_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram136_run16.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162))).map Grid.toRows)
private def box5674_8_gram136_run24 : Option (Grid 12) := box5674_8_gram136_run24Rows.map Grid.ofRows
private theorem box5674_8_gram136_run24_eq : (box5674_8_gram136_run16.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162)) = box5674_8_gram136_run24 := by decide +kernel

private def box5674_8_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram136_run24.bind (run row5674Orientation.signs 5 0xb194b162b2919261b941))).map Grid.toRows)
private def box5674_8_gram136_run32 : Option (Grid 12) := box5674_8_gram136_run32Rows.map Grid.ofRows
private theorem box5674_8_gram136_run32_eq : (box5674_8_gram136_run24.bind (run row5674Orientation.signs 5 0xb194b162b2919261b941)) = box5674_8_gram136_run32 := by decide +kernel

private theorem box5674_8_gram136_run : box5674_8_gram135_left.bind (run row5674Orientation.signs 37 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062b9326032439140919031932121303210) = box5674_8_gram136_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062b9326032439140919031932121303210 box5674_8_gram136_run0_eq (run_from_eq row5674Orientation.signs 8 21 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062 box5674_8_gram136_run8_eq (run_from_eq row5674Orientation.signs 8 13 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b430 box5674_8_gram136_run16_eq (run_from_eq row5674Orientation.signs 8 5 0xb194b162b2919261b941b4302130b3963296b194b0949173b162 box5674_8_gram136_run24_eq (box5674_8_gram136_run32_eq))))

def box5674_8_gram136 : Tree 12 := .close 37 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b29371939173b062b9326032439140919031932121303210
private theorem box5674_8_gram136_checked : box5674_8_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram135_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram136_run (by decide +kernel)

private def box5674_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram135_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b29362b9325320a39795b653963296b2939263b932))).map Grid.toRows)
private def box5674_8_gram137_run0 : Option (Grid 12) := box5674_8_gram137_run0Rows.map Grid.ofRows
private theorem box5674_8_gram137_run0_eq : (box5674_8_gram135_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b29362b9325320a39795b653963296b2939263b932)) = box5674_8_gram137_run0 := by decide +kernel

private def box5674_8_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram137_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b29362b932))).map Grid.toRows)
private def box5674_8_gram137_run8 : Option (Grid 12) := box5674_8_gram137_run8Rows.map Grid.ofRows
private theorem box5674_8_gram137_run8_eq : (box5674_8_gram137_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b29362b932)) = box5674_8_gram137_run8 := by decide +kernel

private def box5674_8_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram137_run8.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_8_gram137_run16 : Option (Grid 12) := box5674_8_gram137_run16Rows.map Grid.ofRows
private theorem box5674_8_gram137_run16_eq : (box5674_8_gram137_run8.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_8_gram137_run16 := by decide +kernel

private theorem box5674_8_gram137_run : box5674_8_gram135_right.bind (run row5674Orientation.signs 17 0x72a5a295a2b3ba937593729353b29362b9325320a39795b653963296b2939263b932) = box5674_8_gram137_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x72a5a295a2b3ba937593729353b29362b9325320a39795b653963296b2939263b932 box5674_8_gram137_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a2b3ba937593729353b29362b932 box5674_8_gram137_run8_eq (box5674_8_gram137_run16_eq))

def box5674_8_gram137 : Tree 12 := .close 17 0x72a5a295a2b3ba937593729353b29362b9325320a39795b653963296b2939263b932
private theorem box5674_8_gram137_checked : box5674_8_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram135_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram137_run (by decide +kernel)

def box5674_8_gram135 : Tree 12 := .split 66 0x329671b3b2939362b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-97670412270562) box5674_8_gram136 box5674_8_gram137
private theorem box5674_8_gram135_checked : box5674_8_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram134_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram135_run box5674_8_gram135_left_eq box5674_8_gram135_right_eq box5674_8_gram136_checked box5674_8_gram137_checked

private def box5674_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram134_right.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969321213032109162213032103296932121303210))).map Grid.toRows)
private def box5674_8_gram138_run0 : Option (Grid 12) := box5674_8_gram138_run0Rows.map Grid.ofRows
private theorem box5674_8_gram138_run0_eq : (box5674_8_gram134_right.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969321213032109162213032103296932121303210)) = box5674_8_gram138_run0 := by decide +kernel

private def box5674_8_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_run0.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130))).map Grid.toRows)
private def box5674_8_gram138_run8 : Option (Grid 12) := box5674_8_gram138_run8Rows.map Grid.ofRows
private theorem box5674_8_gram138_run8_eq : (box5674_8_gram138_run0.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130)) = box5674_8_gram138_run8 := by decide +kernel

private def box5674_8_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_run8.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_8_gram138_run16 : Option (Grid 12) := box5674_8_gram138_run16Rows.map Grid.ofRows
private theorem box5674_8_gram138_run16_eq : (box5674_8_gram138_run8.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_8_gram138_run16 := by decide +kernel

private def box5674_8_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_run16.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_8_gram138_run24 : Option (Grid 12) := box5674_8_gram138_run24Rows.map Grid.ofRows
private theorem box5674_8_gram138_run24_eq : (box5674_8_gram138_run16.bind (run row5674Orientation.signs 8 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_8_gram138_run24 := by decide +kernel

private def box5674_8_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_run24.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329693212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_8_gram138_run32 : Option (Grid 12) := box5674_8_gram138_run32Rows.map Grid.ofRows
private theorem box5674_8_gram138_run32_eq : (box5674_8_gram138_run24.bind (run row5674Orientation.signs 8 0x3296b29393629162932121303210329693212130321032969162932121303210329691629321)) = box5674_8_gram138_run32 := by decide +kernel

private def box5674_8_gram138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_run32.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296932121303210))).map Grid.toRows)
private def box5674_8_gram138_run40 : Option (Grid 12) := box5674_8_gram138_run40Rows.map Grid.ofRows
private theorem box5674_8_gram138_run40_eq : (box5674_8_gram138_run32.bind (run row5674Orientation.signs 8 0x3296b293936291629321213032103296932121303210)) = box5674_8_gram138_run40 := by decide +kernel

private def box5674_8_gram138_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_run40.bind (run row5674Orientation.signs 3 0x3296b2939362))).map Grid.toRows)
private def box5674_8_gram138_run48 : Option (Grid 12) := box5674_8_gram138_run48Rows.map Grid.ofRows
private theorem box5674_8_gram138_run48_eq : (box5674_8_gram138_run40.bind (run row5674Orientation.signs 3 0x3296b2939362)) = box5674_8_gram138_run48 := by decide +kernel

private theorem box5674_8_gram138_run : box5674_8_gram134_right.bind (run row5674Orientation.signs 51 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969321213032109162213032103296932121303210) = box5674_8_gram138_run48 :=
  run_from_eq row5674Orientation.signs 8 43 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969321213032109162213032103296932121303210 box5674_8_gram138_run0_eq (run_from_eq row5674Orientation.signs 8 35 0x3296b29393629162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130 box5674_8_gram138_run8_eq (run_from_eq row5674Orientation.signs 8 27 0x3296b293936291629321213032103296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_8_gram138_run16_eq (run_from_eq row5674Orientation.signs 8 19 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_8_gram138_run24_eq (run_from_eq row5674Orientation.signs 8 11 0x3296b29393629162932121303210329693212130321032969162932121303210329691629321 box5674_8_gram138_run32_eq (run_from_eq row5674Orientation.signs 8 3 0x3296b293936291629321213032103296932121303210 box5674_8_gram138_run40_eq (box5674_8_gram138_run48_eq))))))

private def box5674_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram138_run48 0 0 3 9 (-97670412270562) false).map Grid.toRows)
private def box5674_8_gram138_left : Option (Grid 12) := box5674_8_gram138_leftRows.map Grid.ofRows
private theorem box5674_8_gram138_left_eq : splitChild? row5674Orientation.signs box5674_8_gram138_run48 0 0 3 9 (-97670412270562) false = box5674_8_gram138_left := by decide +kernel

private def box5674_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram138_run48 0 0 3 9 (-97670412270562) true).map Grid.toRows)
private def box5674_8_gram138_right : Option (Grid 12) := box5674_8_gram138_rightRows.map Grid.ofRows
private theorem box5674_8_gram138_right_eq : splitChild? row5674Orientation.signs box5674_8_gram138_run48 0 0 3 9 (-97670412270562) true = box5674_8_gram138_right := by decide +kernel

private def box5674_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_left.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062b9326032439140919031932121303210))).map Grid.toRows)
private def box5674_8_gram139_run0 : Option (Grid 12) := box5674_8_gram139_run0Rows.map Grid.ofRows
private theorem box5674_8_gram139_run0_eq : (box5674_8_gram138_left.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062b9326032439140919031932121303210)) = box5674_8_gram139_run0 := by decide +kernel

private def box5674_8_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram139_run0.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062))).map Grid.toRows)
private def box5674_8_gram139_run8 : Option (Grid 12) := box5674_8_gram139_run8Rows.map Grid.ofRows
private theorem box5674_8_gram139_run8_eq : (box5674_8_gram139_run0.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062)) = box5674_8_gram139_run8 := by decide +kernel

private def box5674_8_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram139_run8.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321))).map Grid.toRows)
private def box5674_8_gram139_run16 : Option (Grid 12) := box5674_8_gram139_run16Rows.map Grid.ofRows
private theorem box5674_8_gram139_run16_eq : (box5674_8_gram139_run8.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321)) = box5674_8_gram139_run16 := by decide +kernel

private def box5674_8_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram139_run16.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173))).map Grid.toRows)
private def box5674_8_gram139_run24 : Option (Grid 12) := box5674_8_gram139_run24Rows.map Grid.ofRows
private theorem box5674_8_gram139_run24_eq : (box5674_8_gram139_run16.bind (run row5674Orientation.signs 8 0xb194b162b2919261b941b4302130b3963296b194b0949173)) = box5674_8_gram139_run24 := by decide +kernel

private def box5674_8_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram139_run24.bind (run row5674Orientation.signs 4 0xb194b162b2919261))).map Grid.toRows)
private def box5674_8_gram139_run32 : Option (Grid 12) := box5674_8_gram139_run32Rows.map Grid.ofRows
private theorem box5674_8_gram139_run32_eq : (box5674_8_gram139_run24.bind (run row5674Orientation.signs 4 0xb194b162b2919261)) = box5674_8_gram139_run32 := by decide +kernel

private theorem box5674_8_gram139_run : box5674_8_gram138_left.bind (run row5674Orientation.signs 36 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062b9326032439140919031932121303210) = box5674_8_gram139_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062b9326032439140919031932121303210 box5674_8_gram139_run0_eq (run_from_eq row5674Orientation.signs 8 20 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062 box5674_8_gram139_run8_eq (run_from_eq row5674Orientation.signs 8 12 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321 box5674_8_gram139_run16_eq (run_from_eq row5674Orientation.signs 8 4 0xb194b162b2919261b941b4302130b3963296b194b0949173 box5674_8_gram139_run24_eq (box5674_8_gram139_run32_eq))))

def box5674_8_gram139 : Tree 12 := .close 36 0xb194b162b2919261b941b4302130b3963296b194b0949173b162b062b93243914091926190319321b43021303210b3963296b2939173b062b9326032439140919031932121303210
private theorem box5674_8_gram139_checked : box5674_8_gram139.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram138_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram139_run (by decide +kernel)

private def box5674_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram138_right.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b93261326032926121305320321095b653963296b2939263b932))).map Grid.toRows)
private def box5674_8_gram140_run0 : Option (Grid 12) := box5674_8_gram140_run0Rows.map Grid.ofRows
private theorem box5674_8_gram140_run0_eq : (box5674_8_gram138_right.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b93261326032926121305320321095b653963296b2939263b932)) = box5674_8_gram140_run0 := by decide +kernel

private def box5674_8_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram140_run0.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b9326132603292612130))).map Grid.toRows)
private def box5674_8_gram140_run8 : Option (Grid 12) := box5674_8_gram140_run8Rows.map Grid.ofRows
private theorem box5674_8_gram140_run8_eq : (box5674_8_gram140_run0.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b9326132603292612130)) = box5674_8_gram140_run8 := by decide +kernel

private def box5674_8_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram140_run8.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362))).map Grid.toRows)
private def box5674_8_gram140_run16 : Option (Grid 12) := box5674_8_gram140_run16Rows.map Grid.ofRows
private theorem box5674_8_gram140_run16_eq : (box5674_8_gram140_run8.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362)) = box5674_8_gram140_run16 := by decide +kernel

private def box5674_8_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram140_run16.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6))).map Grid.toRows)
private def box5674_8_gram140_run24 : Option (Grid 12) := box5674_8_gram140_run24Rows.map Grid.ofRows
private theorem box5674_8_gram140_run24_eq : (box5674_8_gram140_run16.bind (run row5674Orientation.signs 8 0xb593957393625362b932652165b02130512032105397509795b6)) = box5674_8_gram140_run24 := by decide +kernel

private def box5674_8_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram140_run24.bind (run row5674Orientation.signs 5 0xb593957393625362b932))).map Grid.toRows)
private def box5674_8_gram140_run32 : Option (Grid 12) := box5674_8_gram140_run32Rows.map Grid.ofRows
private theorem box5674_8_gram140_run32_eq : (box5674_8_gram140_run24.bind (run row5674Orientation.signs 5 0xb593957393625362b932)) = box5674_8_gram140_run32 := by decide +kernel

private theorem box5674_8_gram140_run : box5674_8_gram138_right.bind (run row5674Orientation.signs 37 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b93261326032926121305320321095b653963296b2939263b932) = box5674_8_gram140_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b93261326032926121305320321095b653963296b2939263b932 box5674_8_gram140_run0_eq (run_from_eq row5674Orientation.signs 8 21 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b9326132603292612130 box5674_8_gram140_run8_eq (run_from_eq row5674Orientation.signs 8 13 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362 box5674_8_gram140_run16_eq (run_from_eq row5674Orientation.signs 8 5 0xb593957393625362b932652165b02130512032105397509795b6 box5674_8_gram140_run24_eq (box5674_8_gram140_run32_eq))))

def box5674_8_gram140 : Tree 12 := .close 37 0xb593957393625362b932652165b02130512032105397509795b6b29651b375939263906365b253b29362b162b0625062b93261326032926121305320321095b653963296b2939263b932
private theorem box5674_8_gram140_checked : box5674_8_gram140.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram138_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram140_run (by decide +kernel)

def box5674_8_gram138 : Tree 12 := .split 51 0x3296b2939362916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969321213032109162213032103296932121303210 3 9 (-97670412270562) box5674_8_gram139 box5674_8_gram140
private theorem box5674_8_gram138_checked : box5674_8_gram138.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram134_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram138_run box5674_8_gram138_left_eq box5674_8_gram138_right_eq box5674_8_gram139_checked box5674_8_gram140_checked

def box5674_8_gram134 : Tree 12 := .split 38 0x32969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329693212130329691625062603293212130 7 9 (-68451477373796) box5674_8_gram135 box5674_8_gram138
theorem box5674_8_gram134_checked : box5674_8_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram72_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram134_run box5674_8_gram134_left_eq box5674_8_gram134_right_eq box5674_8_gram135_checked box5674_8_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
